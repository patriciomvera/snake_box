import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8707800059272789360708) (lf 57349)) (node (lf 128104984289417) (lf 1117015862554853472) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634004080183119200394) (lf 9298113888429124780108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 1153022668803866632) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 132503030833297) (lf 864791188308672542) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 950357387439915022) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 1071971067906097164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1243039678052057092) (lf 3506559) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 116010288382000) (lf 14564368585) (lf 14564368585)) (node (lf 16577896691) (lf 8560081973902582349860) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348921001831055364) (lf 1116976280136253464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 1080977167783411758) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1071986468652433516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615731) (lf 8560118009296671146032) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1204363) (lf 3211559) (lf 8781713156148537688168) (lf 1204363)) (node (lf 1053936882281627786) (lf 864774695634190360) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323589) (lf 1004399483054063624) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 1153049057083326472) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1135020364117164062) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1004399484933111844) (lf 1728707) (lf 1728707)) (node (lf 131957436268750) (lf 6494001589552452780046) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10268893319) (lf 13086605342) (lf 10268893319) (lf 10268893319)) (node (lf 3959840811) (lf 123156845821998) (lf 3959840811) (lf 3959840811)) (node (lf 1810635) (lf 1062965522482430002) (lf 1810635) (lf 1810635)) (node (lf 136905641320661) (lf 1153049058962374692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88859811120685952352403462) (lf 837761899331797032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1071931485486940168) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 9002947953457562779696) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 9298023787849274884120) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967695) (lf 122605478772748) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 936838887815544844) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 1135001675372658728) (lf 134152768077972) (lf 134152768077972)) (node (lf 729111) (lf 116009617293350) (lf 729111) (lf 729111)) (node (lf 13577312605488242360368) (lf 1062927584633257998) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269787) (lf 112163273670732) (lf 1269787) (lf 1269787)) (node (lf 532539) (lf 1135019267827138636) (lf 532539) (lf 532539)) (node (lf 6241820749) (lf 140751649833016) (lf 6241820749) (lf 6241820749)) (node (lf 8121147447) (lf 8781478932684030279718) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786663433) (lf 116557896908846) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745221) (lf 9298276008120105762874) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344150720) (lf 1062950674377441336) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 1134999473395925022) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192781) (lf 116012436029452) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 140749299908620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026940559) (lf 3252619) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 7527109343968265453608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 116009885728810) (lf 2023623) (lf 2023623)) (node (lf 141303419347121) (lf 1062930883168141332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1843353) (lf 927848738507571264) (lf 1843353) (lf 1843353)) (node (lf 4362575929) (lf 1135009369000722478) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401323098192) (lf 950373883738456132) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456441) (lf 8560090984400371990570) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716168335525) (lf 1116994971833925690) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311039013001) (lf 8855392024062220468288) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 1044942872669356092) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3490073) (lf 9003056050843736145988) (lf 548871)) (node (lf 8560081976655523119240) (lf 83565970964504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 9298167932724164952142) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 1062924286098374664) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110510650499205) (lf 3490133) (lf 110510650499205) (lf 110510650499205)) (node (lf 1080969475564863656) (lf 1080966172666970142) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085524113) (lf 936826793389326350) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 1071986461069115404) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 13087408174) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 9298077839840896450600) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 1004417077924724784) (lf 16711950553) (lf 16711950553)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 11342749829) (lf 9664053278) (lf 11342749829) (lf 11342749829)) (node (lf 97926090784102505085681668) (lf 1117015860944044078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 140753461993582) (lf 1876163) (lf 1876163)) (node (lf 16980599019) (lf 1044931877553012784) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 1153055660864077932) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 6863008534118911098904) (lf 130304007577771) (lf 130304007577771)) (node (lf 990906280989769924) (lf 116007604027400) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052578913616040) (lf 1153055654153191432) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885804043) (lf 3260771) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 1080987063388209182) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 950373881590972452) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 6494019603950962294798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 105564055535646) (lf 1253401) (lf 1253401)) (node (lf 137451504287914) (lf 918834391085056054) (lf 137451504287914) (lf 137451504287914)) (node (lf 2056415) (lf 122607895019576) (lf 2056415) (lf 2056415)) (node (lf 16443662549) (lf 1153055656032239652) (lf 16443662549) (lf 16443662549))) (node (node (lf 127005875298439) (lf 1116985076229275688) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 9298077847537477845046) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 6493893499862860808200) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609606910172) (lf 1153049059767681072) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 13221666949) (lf 13221666949)) (node (lf 3288719375) (lf 8265096191712208519192) (lf 3288719375) (lf 3288719375)) (node (lf 8781650092566125297806) (lf 116009885581324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 828753594659684364) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863866925062) (lf 3285391) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825655859) (lf 900812289283047464) (lf 3825655859) (lf 3825655859)) (node (lf 12618104419557378146326) (lf 1044957720237375526) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507192107217) (lf 1153029266276384782) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404224882845061103626) (lf 109964249595950) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 532527) (lf 837769590141796398) (lf 532527) (lf 532527)) (node (lf 15101305037) (lf 116012436029500) (lf 15101305037) (lf 15101305037)) (node (lf 16712130743) (lf 1153029267886997542) (lf 16712130743) (lf 16712130743))) (node (node (lf 57727112241161) (lf 138548129792046) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 9150485886046581620800) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 8707746009480191049784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 100059182383134) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078755400) (lf 129756532932620) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 140749836845068) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114910844559497) (lf 3449251) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558569) (lf 9150422822457658785832) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 1044951123436044330) (lf 1777753) (lf 1777753)) (node (lf 132506789224625) (lf 1153055654958497812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123158188458128) (lf 1116999922857476160) (lf 123158188458128) (lf 123158188458128)) (node (lf 12953526449) (lf 954868679756480558) (lf 12953526449) (lf 12953526449)) (node (lf 193520556769360) (lf 140751649931332) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905641238713) (lf 140748897353770) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97318121824393) (lf 1135012668878323776) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 9150593972437638709312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 1062963868517138492) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 8707908152260916215888) (lf 1138821)) (node (lf 10994520702000933650442) (lf 1134990677302820888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458639373) (lf 116007603634184) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 1153029265873731592) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 954868679756480542) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 140752454795278) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856700463) (lf 7674512145478718750734) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295408773) (lf 123158389719136) (lf 14295408773) (lf 14295408773)) (node (lf 12416524441) (lf 8855446054063609479208) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187708924056) (lf 1071979318672736304) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867109) (lf 7674728330355460833316) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8412490009117514285188) (lf 109960827043870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 7527109351664846848054) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 639585914816921608) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 7674728336952530599984) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 9150404799263056248856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815684) (lf 1004417075240370184) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315742763) (lf 936826793187459084) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 12013838485) (lf 1135039055815114782) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 140752454975524) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 8560081961807954444302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988180) (lf 113262784528414) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 1008908582655885370) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 1044951124375568440) (lf 1728667) (lf 1728667)) (node (lf 16712114405) (lf 7674638259462424887334) (lf 16712114405) (lf 16712114405))) (node (node (lf 8486322021408760414342) (lf 112161729937484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 7379562422871689527354) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751857) (lf 1153052358302613552) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 819747494782369822) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 116010422517772) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930637) (lf 1062940778772611084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927820697673220230) (lf 3482023) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104703966975552176150) (lf 1116985074618056744) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 1098994318696153126) (lf 2023641) (lf 2023641)) (node (lf 132507192074417) (lf 8781695092272004923406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 136352529055790) (lf 12550627475) (lf 12550627475)) (node (lf 3959808031) (lf 1008906378532012078) (lf 3959808031) (lf 3959808031)) (node (lf 16980353237) (lf 129756532932668) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 8781695105466144456742) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833158153) (lf 1008906381753581622) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 8265060184905422045248) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8781587028970692018232) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209157) (lf 3391821) (lf 40133852209157) (lf 40133852209157)) (node (lf 1369155862660497448) (lf 112155286683678) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709085573321) (lf 134155384815628) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091565) (lf 130849266171916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 7822284270745919422504) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 1071979318270083114) (lf 5973385241) (lf 5973385241)) (node (lf 8892402629997261095088) (lf 7674593222366639472676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 140750441873584) (lf 1135012667535654958) (lf 140750441873584) (lf 140750441873584)) (node (lf 843877) (lf 1071979320820219984) (lf 843877) (lf 843877)) (node (lf 9445854497302812360920) (lf 8560226092389193351210) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101716705222821) (lf 927853683088670796) (lf 101716705222821) (lf 101716705222821)) (node (lf 1663051) (lf 9298276011418640646208) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7674647250169005228040) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 1071984262045827132) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 8781713142954398154832) (lf 1138823)) (node (lf 102815948431499) (lf 9150341748868272947224) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 950350789967396872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 9002947931467330224136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289920815357025861650) (lf 1135012667535654942) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 1004393987374891044) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 7674584203072756809742) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 102266124582958) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 140752455073840) (lf 614427) (lf 614427)) (node (lf 13724918087124272316500) (lf 8781587017975575740452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88858040197222780681601030) (lf 136349106503710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 7527136373262611120182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 74770817318920) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675216444) (lf 1153029268558086192) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 129754184655012) (lf 7600923333064909127704) (lf 129754184655012) (lf 129754184655012)) (node (lf 12322785372643846045710) (lf 1071979315988381704) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040960235) (lf 882786895388639244) (lf 16040960235) (lf 16040960235))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187349) (lf 918828893258481704) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 1004399485067329574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 1153018271159943182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876937) (lf 136352529055774) (lf 10268876937) (lf 10268876937)) (node (lf 173731159187514) (lf 954875282731991116) (lf 173731159187514) (lf 173731159187514)) (node (lf 9224371956932425629850) (lf 1071972722139840568) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549845) (lf 1153018272770555942) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338833174565) (lf 100065222246446) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 8855301948771138011194) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477)) (node (lf 141303956250849) (lf 1153035865762168882) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 918826688060915742) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 14160461836) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144652) (lf 936845484885409804) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956873) (lf 3195253) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 8264961092519480180776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728663) (lf 1004399485335765034) (lf 1728663) (lf 1728663)) (node (lf 141303419347177) (lf 1153052356020912142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14765211796) (lf 864791188510081078) (lf 14765211796) (lf 14765211796)) (node (lf 450607) (lf 900822184887795758) (lf 450607) (lf 450607)) (node (lf 2072797) (lf 134154579509308) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466033208) (lf 6789194546121779052586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57728186064937) (lf 864793392700719162) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 1153012773199069192) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1153051259327840312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3457359) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390276241) (lf 131948911902750) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595473) (lf 1004393985898496014) (lf 132505178595473) (lf 132505178595473)) (node (lf 130307497500845) (lf 1071964470836232204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 9298023796645367906344) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 950357389721616432) (lf 8120901705) (lf 8120901705)) (node (lf 1990771) (lf 1153012775078117412) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 819738704729260056) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1080976068271767598) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1071984269629177960) (lf 876647) (lf 876647)) (node (lf 9445854497302006923448) (lf 7674647272159237783600) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128105521160357) (lf 1135019265948090444) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 9298077857433082495048) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 8560117987306438590472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326223) (lf 140753326932028) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8781587035567761784900) (lf 90117)) (node (lf 128105521160329) (lf 1135030261064368224) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 882780298319200264) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607913) (lf 1080963973643681822) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085556881) (lf 1004403881503293454) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368015970476) (lf 1098992666072973324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1243039678253408260) (lf 89620399390744) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 9150485872852442087464) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 122607358148656) (lf 16711885013) (lf 16711885013)) (node (lf 16443662515) (lf 8781442902787499622436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1315106069256880132) (lf 1134990678645768216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336097181701) (lf 1135020364117164078) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581)) (node (lf 8389615675) (lf 8781478938181588418608) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1153051262549065832) (lf 1335435)) (node (lf 8633913990596238000266) (lf 954846689523777560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960662733) (lf 950357387037261832) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 8781713103371979554824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812045835) (lf 3539297) (lf 1812045835) (lf 1812045835)) (node (lf 16308986035) (lf 1008922871206674462) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 1004403882979688484) (lf 1990867) (lf 1990867)) (node (lf 131957436235982) (lf 7674593210272011567118) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12282175639) (lf 100066497314846) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 131952938975278) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 1071972721737187378) (lf 2056413) (lf 2056413)) (node (lf 16712114419) (lf 8781713118765142343716) (lf 16712114419) (lf 16712114419))) (node (node (lf 100616656707719) (lf 864783497096069160) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 9298023804341949300790) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 140746615259144) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 1153035865627951152) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8265060162915189489688) (lf 3288719399) (lf 3288719399)) (node (lf 131405532717199) (lf 122606552645644) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1062939679260966924) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 3309933) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152365310100) (lf 819747494782418984) (lf 134152365310100) (lf 134152365310100)) (node (lf 974919) (lf 122606687060006) (lf 974919) (lf 974919)) (node (lf 13577312604388730732592) (lf 140747018305550) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080595987) (lf 131952938975299) (lf 2080595987) (lf 2080595987)) (node (lf 4362526751) (lf 1080980470345105492) (lf 4362526751) (lf 4362526751)) (node (lf 8389369941) (lf 140752455139384) (lf 8389369941) (lf 8389369941)) (node (lf 974963) (lf 1153022670817132582) (lf 974963) (lf 974963))) (node (node (lf 57727649128487) (lf 123154966773806) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845)) (node (lf 1157563658807279808) (lf 140749836877880) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 11543101470) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 122609505796108) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 882806686598234124) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559503) (lf 3375481) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107986675685179542) (lf 7600896320263237877800) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1630359) (lf 122606955495466) (lf 1630359) (lf 1630359)) (node (lf 132507057660081) (lf 140747420958740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1581201) (lf 954868685058244672) (lf 1581201) (lf 1581201)) (node (lf 4362575921) (lf 900825483422728238) (lf 4362575921) (lf 4362575921)) (node (lf 1585320401323098192) (lf 1044951125180874820) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283625) (lf 8707664936990316838954) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 92919941079177) (lf 900825488254632000) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 9150539929242110165056) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 6789194527430081380360) (lf 16577847527) (lf 16577847527)) (node (lf 3293449) (lf 1062957271447273532) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 1153049061109858372) (lf 155659)) (node (lf 8560118009301034123400) (lf 864774695634059288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 9150593983432754987092) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 140746615652360) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110511187370117) (lf 3359063) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080961228892078224) (lf 900825483422728222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178546321) (lf 1044957718626762766) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856897071) (lf 140753326931980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253525) (lf 107215269789760) (lf 1253525) (lf 1253525)) (node (lf 12953526441) (lf 8265069178910537269288) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 1044957720908464176) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867123) (lf 1153022670682914852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15369314469) (lf 100065222246430) (lf 15369314469) (lf 15369314469)) (node (lf 97926681079912863791333380) (lf 1135030259721961518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 140753462091886) (lf 1876131) (lf 1876131)) (node (lf 16980598971) (lf 1062946276330930224) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 7084369463003828371480) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 122604673794056) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1925227) (lf 747675606019325964) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 12416606373) (lf 1117015860944044062) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632900) (lf 1004417077119418404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 6789194530728616263694) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 107215269134366) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287898) (lf 1116992774689718326) (lf 137451504287898) (lf 137451504287898)) (node (lf 1826971) (lf 950367285863284792) (lf 1826971) (lf 1826971)) (node (lf 139104933028069) (lf 1153014974235623462) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 819747502366670982) (lf 1134999474738790440) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512007) (lf 9298113876334496874550) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 6789041405042750504968) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 8781713125362212110384) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 9150539907251877609496) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125265038) (lf 122606955347980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 91263491948556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431691) (lf 3342703) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 954855485616799784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 8560226076996030562318) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 112163272884270) (lf 1269907) (lf 1269907)) (node (lf 532511) (lf 864791188308672558) (lf 532511) (lf 532511)) (node (lf 16980386013) (lf 122609505796156) (lf 16980386013) (lf 16980386013)) (node (lf 16577880247) (lf 8560226090190170095654) (lf 16577880247) (lf 16577880247))) (node (node (lf 31339370061861) (lf 837769595913191478) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 9298059838636526469184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 8781388844198808289288) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1153029269094957112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 102258474074142) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 129757338238988) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823949) (lf 107756703416332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558553) (lf 9297996775047603634216) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 1044957720505810986) (lf 6510288981) (lf 6510288981)) (node (lf 141303419117745) (lf 6494001601647080685604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 1008911876090232878) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821465) (lf 1044951125986181200) (lf 17248821465) (lf 17248821465)) (node (lf 141303956185305) (lf 7674728333653995716650) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 128104984289447) (lf 918844284810657864) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 9298167925027583557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1071971067906097212) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8781695128555888640080) (lf 1204357)) (node (lf 10994736881380318601250) (lf 6715371531134182948888) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 122604673400840) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6198790635083801870468) (lf 3440987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11289668611578869858322) (lf 1008911876090232862) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8855446076609906933904) (lf 1004393986301149204) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7449731119) (lf 6125057700878335901710) (lf 7449731119) (lf 7449731119))) (node (node (lf 1745045) (lf 131954482741360) (lf 1745045) (lf 1745045)) (node (lf 16711622825) (lf 9150593959243499175976) (lf 16711622825) (lf 16711622825)) (node (lf 761931) (lf 1098994319367241776) (lf 761931) (lf 761931)) (node (lf 68727597867093) (lf 8781532974780047196196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 116557896908830) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 7822257256844736544822) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 738665108095467528) (lf 1892515) (lf 1892515)) (node (lf 68727732084797) (lf 8560172052492199690288) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 9297978751853001097240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 1044957718224109576) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1071934784021839884) (lf 7449960491) (lf 7449960491))) (node (node (lf 909820593553129611) (lf 3228009) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16443138213) (lf 1135043453861691422) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 8707655914397899292686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560988168) (lf 116561319460894) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 173727132655674) (lf 1116994973712973882) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056395) (lf 1044957721445335096) (lf 2056395) (lf 2056395)) (node (lf 16712114389) (lf 8560081975002093977638) (lf 16712114389) (lf 16712114389))) (node (node (lf 1035927981061849222) (lf 113261241565262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 7527136375461634375738) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 8707502788712033533960) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751809) (lf 1153055656837546032) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 837761893560287262) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412365) (lf 122607492284428) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792429645) (lf 140748628738060) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113259362508938) (lf 3506545) (lf 113259362508938) (lf 113259362508938)) (node (lf 101717107957927) (lf 1134999473395974184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1099000915765919782) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 1153049057485979662) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627467) (lf 138549404860462) (lf 12550627467) (lf 12550627467)) (node (lf 483375) (lf 1080963973643681838) (lf 483375) (lf 483375)) (node (lf 1810645) (lf 129757338239036) (lf 1810645) (lf 1810645)) (node (lf 66528306077753) (lf 8781713119864653971494) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999397) (lf 1080963975791640630) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 8855355995265201438784) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 7674593206973476683784) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 1153035866164822072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369155863667154990) (lf 113254932529182) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132505178595529) (lf 17181597708) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057627309) (lf 134148203708428) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 8265006128515753967656) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1098994318964588586) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107209818288) (lf 8560036937906308562980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1351843) (lf 927853686511222860) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 918844280247222318) (lf 565315) (lf 565315)) (node (lf 876645) (lf 140752455336016) (lf 876645) (lf 876645)) (node (lf 9445854497302812360888) (lf 1153035865225297962) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 97318121808009) (lf 954875280852942924) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 828737102253850632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162383) (lf 140753058463804) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1153051260938453072) (lf 1204359)) (node (lf 129205167038635) (lf 819749700382408728) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 1004393985495842824) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 1153035862943596552) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7379454317793767399558) (lf 3440993) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12550856883) (lf 918844280247222302) (lf 12550856883) (lf 12550856883)) (node (lf 942163) (lf 950352990869733412) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 8560027918612425900046) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677910023) (lf 107212584501272) (lf 1677910023) (lf 1677910023)) (node (lf 4094124083) (lf 105564659515438) (lf 4094124083) (lf 4094124083)) (node (lf 12765696388744587329562) (lf 950360688390766642) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 13724936101522781798484) (lf 1153035864822644772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811120685952419553314) (lf 138548129792030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 7600923349557583544374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 882780298318807048) (lf 1990851) (lf 1990851)) (node (lf 14020088513050138345532) (lf 8560226095687728234544) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 7822284261949826400280) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 1098994316682887176) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846266603) (lf 747687700647411724) (lf 16846266603) (lf 16846266603))) (node (node (lf 147339658502154) (lf 3178861) (lf 147339658502154) (lf 147339658502154)) (node (lf 16443023509) (lf 954857690277511208) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 950357389050527782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 7674647253467540111374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 138551552344094) (lf 101715094446217) (lf 101715094446217)) (node (lf 173731159212093) (lf 1008918478260535372) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510321749) (lf 1071979319209607224) (lf 6510321749) (lf 6510321749)) (node (lf 16443547861) (lf 7674674288259443916838) (lf 16443547861) (lf 16443547861))) (node (node (lf 22542605918217) (lf 102264245534766) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 9298023806540972556346) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 6789068426640514777096) (lf 15638241445) (lf 15638241445)) (node (lf 141303956250817) (lf 1153051258925187122) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 927833887449874462) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192783) (lf 14965768204) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408012) (lf 1044931877552914444) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 97316511015049) (lf 3228021) (lf 97316511015049) (lf 97316511015049)) (node (lf 828762948696850582) (lf 9150404808059149271080) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827015) (lf 950357389318963242) (lf 1827015) (lf 1827015)) (node (lf 132507057856721) (lf 6493992585651732906004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288046537603203086) (lf 864793393975787578) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 450591) (lf 954865381221548078) (lf 450591) (lf 450591)) (node (lf 1843423) (lf 17180549180) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 7674638261661448142890) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57727649128457) (lf 918836588229263418) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 8265069192104676802624) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 6789167505832317108232) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1153052358839484472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132503030833321) (lf 136347495284766) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556937) (lf 950352989393338382) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 1098986069003108364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 7527172394363048755240) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 1004400585250062384) (lf 5973286937) (lf 5973286937)) (node (lf 7986913395) (lf 6789194542823244169252) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 837753103238774808) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1135019264605519918) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1099005866588143720) (lf 942183) (lf 942183)) (node (lf 9445854496202495295672) (lf 1153019372953288752) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128104447385737) (lf 1008922874427998292) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 8855365006862502707272) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 8707691939896383438856) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 140753461166140) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1153035866970128452) (lf 90119)) (node (lf 6789194545579406164104) (lf 1135039057157390448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 8855392031758801862734) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 936823494652952584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187370119) (lf 3424597) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030800529) (lf 864793387331960862) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 116008006680590) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298226494919463764140) (lf 140751447654412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876947) (lf 107212585435160) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 8265060171711282511912) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 950367285326413872) (lf 14564368537) (lf 14564368537)) (node (lf 16846348531) (lf 9002803831672416895012) (lf 16846348531) (lf 16846348531))) (node (node (lf 11611218085) (lf 92368640737310) (lf 11611218085) (lf 11611218085)) (node (lf 55531042054213) (lf 1080980466318344238) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 140753327775852) (lf 1925349) (lf 1925349)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1153052362060709992) (lf 1597579)) (node (lf 1053944578863022218) (lf 1008889885857529880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 950360685572194312) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 1153051256106614792) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 1117009263874179102) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 122606552842276) (lf 1728659) (lf 1728659)) (node (lf 131407344877774) (lf 8707610878401625505806) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 107214597963806) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 138550008840238) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1098994319501459506) (lf 1810587) (lf 1810587)) (node (lf 139104664576213) (lf 1153051257985663012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005875314855) (lf 927833891879370792) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 7527172402059630149686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (node (lf 1153060609606975724) (lf 8707908134668730171440) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 9298077831044803428376) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 116009617113100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 1071946878649925644) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 3342701) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134152767963284) (lf 837761893560336424) (lf 134152767963284) (lf 134152767963284)) (node (lf 581655) (lf 950367284655325222) (lf 581655) (lf 581655)) (node (lf 132507192107241) (lf 7674728318260832927758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595979) (lf 107214866432046) (lf 2080595979) (lf 2080595979)) (node (lf 532535) (lf 1080987067414872160) (lf 532535) (lf 532535)) (node (lf 8389369933) (lf 116011630624828) (lf 8389369933) (lf 8389369933)) (node (lf 16712130803) (lf 1062940778772791334) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174537) (lf 131951059927086) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 7822320312737077985344) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813)) (node (lf 1157561459784024256) (lf 7674728341350577111096) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 105564659515422) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716465226540220488) (lf 127557509644300) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127639725) (lf 936849882931986444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3408249) (lf 11879456905) (lf 11879456905)) (node (lf 1107986125593821334) (lf 7822257249148155150376) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575)) (node (lf 141303419314385) (lf 8781587009179482718228) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1843345) (lf 954870336271843392) (lf 1843345) (lf 1843345)) (node (lf 4362543153) (lf 918839882200645678) (lf 4362543153) (lf 4362543153)) (node (lf 193520556802136) (lf 1062965523690389572) (lf 193520556802136) (lf 193520556802136)) (node (lf 141303956283577) (lf 1153019372550635562) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 128104447402149) (lf 927847086018904128) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9298113881832055013440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 792708305234821128) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 140750642249788) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293467) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 8560118009301034107016) (lf 1008889885857398808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388872717) (lf 9150666041026793046100) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 7674728314962298044424) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 1080969475564863632) (lf 918839882200645662) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906966728) (lf 1062965520066510862) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211023) (lf 140753461166092) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295441557) (lf 112163273441356) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 8855364989270316662824) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1062965522348212272) (lf 14564270233) (lf 14564270233)) (node (lf 66528306159701) (lf 1062939679261163556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11611185285) (lf 102264245534750) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1135039055815114798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 140753864646772) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 1071953475719888944) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 7822239225953552613400) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298815690) (lf 950367282642059272) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449976939) (lf 792711602964119564) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 1135030259721961502) (lf 12416606357) (lf 12416606357)) (node (lf 102762089264516544363790356) (lf 1044957720103157796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 7231916388498450808846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428896601853558792) (lf 109964249595934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451504222362) (lf 900822191598796858) (lf 137451504222362) (lf 137451504222362)) (node (lf 1728715) (lf 950373882933149752) (lf 1728715) (lf 1728715)) (node (lf 139104933028053) (lf 6789194543922755797030) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035927981128999074) (lf 11543904302) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503843527) (lf 9150593966940080570422) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 639585917903945736) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609204256988) (lf 1153051258790969392) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 882795696851320965) (lf 3277113) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 61026184060943) (lf 9150593950447406153752) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 116010288283660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 882796790993436684) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655847) (lf 1008898681950552104) (lf 3825655847) (lf 3825655847)) (node (lf 1827033) (lf 1062972118746890278) (lf 1827033) (lf 1827033)) (node (lf 141303419363561) (lf 9002947934765865107470) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 116561319460910) (lf 1269899) (lf 1269899)) (node (lf 3959873567) (lf 927841584031383598) (lf 3959873567) (lf 3959873567)) (node (lf 1843421) (lf 127557509644348) (lf 1843421) (lf 1843421)) (node (lf 16577781943) (lf 1153035864956862502) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786647049) (lf 864791193677463606) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 7600977398250670227520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986815079) (lf 1153011673687425032) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 8560226100085774745656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 105557411610654) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132505178595533) (lf 130856849883148) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823917) (lf 114354578489356) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936845489248256136) (lf 3187075) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524816023607) (lf 7527136365566029725736) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 1062965521945559082) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107210014928) (lf 6789149506826970382372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 319523) (lf 918844280247222307) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 1080969471201902638) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 1044957723055947856) (lf 17248821457) (lf 17248821457)) (node (lf 141303956185273) (lf 8560172049193664806954) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128105521160359) (lf 1008916277358231624) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 9150666030031676768320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8781442887394336833544) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 140751447654460) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 9003056057440805912656) (lf 1335429)) (node (lf 10994736874783047434250) (lf 7084306412609045069848) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 1004380791356112904) (lf 59929625468941) (lf 59929625468941)) (node (lf 136904835899561) (lf 8707800026287440527368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289920815357227327522) (lf 1080969471201902622) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8855446076609772716176) (lf 950352989795991572) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 110620845065368920025317422) (lf 6493992582353198022670) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 136352529252472) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184553) (lf 9298239969427482083368) (lf 136902151184553) (lf 136902151184553)) (node (lf 680011) (lf 1099000916437008432) (lf 680011) (lf 680011)) (node (lf 66528306045013) (lf 8560226089090658467876) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 30239724216359) (lf 123154966773790) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 9297996782744185028662) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 792708304429219848) (lf 1990891) (lf 1990891)) (node (lf 68727329366077) (lf 8707746005082144538672) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655018) (lf 7084387477402337886232) (lf 129754184655018) (lf 129754184655018)) (node (lf 61028331806735) (lf 1062965519663857672) (lf 61028331806735) (lf 61028331806735)) (node (lf 8255266859) (lf 792714901499052044) (lf 8255266859) (lf 8255266859))) (node (node (lf 147335430619140) (lf 3260777) (lf 147335430619140) (lf 147335430619140)) (node (lf 12416491669) (lf 94569274654760) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1004396186532397094) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 8781442890692871716878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560971784) (lf 123158389325854) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423205656265465914) (lf 918844286689706056) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 1062965522885083192) (lf 1663131) (lf 1663131)) (node (lf 139104664461525) (lf 8707655927592038826022) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1384489) (lf 123156846215264) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7600923351756606799930) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8781289765007005958152) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686305) (lf 1062947375842558002) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (node (lf 3154468879) (lf 864783491727163422) (lf 3154468879) (lf 3154468879)) (node (lf 62127843434573) (lf 116010825220108) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630988) (lf 792726996127137804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113259362508934) (lf 3424627) (lf 113259362508934) (lf 113259362508934)) (node (lf 101717107859607) (lf 6863008542915004121128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 140752454991910) (lf 1728711) (lf 1728711)) (node (lf 141303419363505) (lf 8781713106670514438158) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269909) (lf 138551552344110) (lf 1269909) (lf 1269909)) (node (lf 483359) (lf 1135007169977434158) (lf 483359) (lf 483359)) (node (lf 16980353229) (lf 130856044576828) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 1153051258119880742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112224777) (lf 1116992772810670134) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9150503900445091135552) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 8781695115361749106744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098481635332) (lf 3359055) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667154984) (lf 116553870065694) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 114912858284177) (lf 17181696012) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127590605) (lf 17180360716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 140751649718314) (lf 8120967257) (lf 8120967257)) (node (lf 9445818464106941382832) (lf 8707610890496253411364) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1368227) (lf 83572547633176) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 927853678659469358) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1062977069569114216) (lf 942181) (lf 942181)) (node (lf 9445854497302812229816) (lf 1153052357899960362) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104984289445) (lf 1008918476381487180) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 66527500509225) (lf 7231952413996934955016) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211535) (lf 1071986461069115452) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1153052360450097232) (lf 1335431)) (node (lf 837764100167843978) (lf 1080958478770372632) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 950352988990685192) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 8707908112678497615880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399556) (lf 3473761) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12282388627) (lf 954875276826345502) (lf 12282388627) (lf 12282388627)) (node (lf 679955) (lf 1004396186398179364) (lf 679955) (lf 679955)) (node (lf 131957436268774) (lf 8707601871202370748430) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3691192343) (lf 92369915805726) (lf 3691192343) (lf 3691192343)) (node (lf 4094124075) (lf 109962706092078) (lf 4094124075) (lf 4094124075)) (node (lf 1827037) (lf 950367285460631602) (lf 1827037) (lf 1827037)) (node (lf 13724936103172250566740) (lf 8707908128071660404772) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88859811084653856798556166) (lf 94569275457576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 936823494652559368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224768237) (lf 8707800048277673082928) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 8855301930079440338968) (lf 3288719403) (lf 3288719403)) (node (lf 12322920481182758518798) (lf 140752454746120) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906726091) (lf 792723697592205324) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006482449645572) (lf 3195245) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101167016476820) (lf 1080958479844114472) (lf 101167016476820) (lf 101167016476820)) (node (lf 729159) (lf 950360687585460262) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 1153022669206519822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393353) (lf 864783491727163427) (lf 12416393353) (lf 12416393353)) (node (lf 4362559535) (lf 1080976072298594380) (lf 4362559535) (lf 4362559535)) (node (lf 6510321741) (lf 1098994319904112696) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513108) (lf 8560118003799113007142) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727112241189) (lf 105562780467246) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 9150666026733141884986) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 7674512142180183867400) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281824) (lf 1153055656971763762) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 7449468967) (lf 954855485616750622) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 116011630624780) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788191944845590604) (lf 1062946276330831884) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 3277173) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685277862) (lf 9297978760649094119464) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2023647) (lf 950360687853895722) (lf 2023647) (lf 2023647)) (node (lf 132507057856689) (lf 7674638249566820237332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253521) (lf 878307492936286266) (lf 1253521) (lf 1253521)) (node (lf 385055) (lf 1008908577555300398) (lf 385055) (lf 385055)) (node (lf 1827023) (lf 17181597756) (lf 1827023) (lf 1827023)) (node (lf 13872496542763149099064) (lf 8560081977201117233194) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57728185999369) (lf 1008908580776837178) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 9150512907644345892928) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 7231889363602151653384) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1153055657374416952) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083657170950) (lf 3244369) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106114751766673) (lf 138546786975774) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 1004396184921784334) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 140750642249740) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46730922074117) (lf 3383707) (lf 46730922074117) (lf 46730922074117)) (node (lf 11511308769138242404392) (lf 7600959370658021179432) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901657) (lf 950360688256548912) (lf 8120901657) (lf 8120901657)) (node (lf 7852679219) (lf 7231916400593078714404) (lf 7852679219) (lf 7852679219))) (node (node (lf 1315073083908046852) (lf 864774701003046936) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663171) (lf 954876376337989678) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 140753059438696) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 828759092486406192) (lf 2056315) (lf 2056315))) (node (node (lf 101716705222793) (lf 1135023663994601556) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772278987) (lf 9298167929425630068808) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 8781478916191355863048) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 140753863868476) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 8781695121958818873412) (lf 155655)) (node (lf 8560118009301034123428) (lf 756688302966554648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 9150593980134220103758) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 1044909887320457224) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 864788446778294416) (lf 1008908577555300382) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132506252353737) (lf 122605076447246) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 140753058463756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220755) (lf 13087408158) (lf 1220755) (lf 1220755)) (node (lf 136902151184567) (lf 9150503887250951602216) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 950373882396278832) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 1153018272636338212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 11543904286) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412128261) (lf 1080987063388209198) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 140753327874156) (lf 1990885) (lf 1990885)) (node (lf 16980599027) (lf 936845484885508144) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1153052362329145452) (lf 1597587)) (node (lf 97318390292645) (lf 1134990677302951960) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1004403881100640264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 1153052355618258952) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033271307) (lf 3228003) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 1135023662652096542) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 1004410480049553444) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1153012773601722382) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 107214866432030) (lf 12282159239) (lf 12282159239)) (node (lf 102816283967642) (lf 837769597792239670) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827019) (lf 116010825252920) (lf 1827019) (lf 1827019)) (node (lf 16980549875) (lf 1153052357497307172) (lf 16980549875) (lf 16980549875))) (node (node (lf 127004935774343) (lf 1008898685172187176) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893181639) (lf 8265060179407863906358) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 6124958618387998687240) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606975708) (lf 8781695110963702595632) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 8265069170114444247064) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 122606686879756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 792724797103849484) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593097067773902854) (lf 3162479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 864783491727212584) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 950373881725190182) (lf 974871) (lf 974871)) (node (lf 141303419363565) (lf 8781532962685419290638) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3959676955) (lf 107215269134382) (lf 3959676955) (lf 3959676955)) (node (lf 4362461215) (lf 1117024660526923888) (lf 4362461215) (lf 4362461215)) (node (lf 15101305045) (lf 122608700391484) (lf 15101305045) (lf 15101305045)) (node (lf 16712130791) (lf 140748628918310) (lf 16712130791) (lf 16712130791))) (node (node (lf 57728185999399) (lf 136349106503726) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 8855337980866691924032) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 8560027915313891016712) (lf 15369543845) (lf 15369543845)) (node (lf 9482761497348356702400) (lf 8560172056890246201400) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688745) (lf 138550008840222) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078771784) (lf 127558314950668) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 130307900154029) (lf 1062950674377408524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940553) (lf 3424633) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 8264979106917989695528) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 950373881993625642) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419314353) (lf 1153051256911921172) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1843393) (lf 1008913531800387648) (lf 1843393) (lf 1843393)) (node (lf 35738222010417) (lf 927847081589604398) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556802128) (lf 1098994320709419076) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905641238745) (lf 1062942977796046890) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101716705222823) (lf 1080969473349779520) (lf 101716705222823) (lf 101716705222823)) (node (lf 7969930299079227113608) (lf 8855446067257749012544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 1044949469739221052) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1153052359644790852) (lf 1106053)) (node (lf 1400875) (lf 1116976278524903448) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298276037806919712880) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 8781532959386884407304) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261177481) (lf 3359067) (lf 110512261177481) (lf 110512261177481)) (node (lf 1080969475564830864) (lf 927847081589604382) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8265082710607389065360) (lf 1071979316391034894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584210991) (lf 140753863868428) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220741) (lf 113262785069134) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 8265096200508301541416) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 1062972119417978928) (lf 16711884953) (lf 16711884953)) (node (lf 68727329415253) (lf 140748494700580) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15369347237) (lf 105562780467230) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 7084387493895012302902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 140753864745076) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 140749300006960) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 8264961083723387158552) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062970472097464516) (lf 950373879711924232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255283307) (lf 882783596853706764) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 16443187379) (lf 1117024657037197342) (lf 16443187379) (lf 16443187379)) (node (lf 102762974726248130400632852) (lf 1071979317867429924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 112163272884254) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 954865387127341114) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1004417078461595704) (lf 2056403) (lf 2056403)) (node (lf 16980582645) (lf 792724797909237798) (lf 16980582645) (lf 16980582645))) (node (node (lf 1035920284480454790) (lf 109962706681928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 9298276005921082507318) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 7231763262812585050120) (lf 7852564549) (lf 7852564549)) (node (lf 210014909153390) (lf 9003083061446384140336) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 92362064068638) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 122607358050316) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 936839987327189004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79174434898054) (lf 3457393) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691405351) (lf 1080956277062221864) (lf 3691405351) (lf 3691405351)) (node (lf 1777863) (lf 1071979318001647654) (lf 1777863) (lf 1777863)) (node (lf 132507192074449) (lf 1153035863346249742) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1532059) (lf 131954482479150) (lf 1532059) (lf 1532059)) (node (lf 483383) (lf 954863182198259758) (lf 483383) (lf 483383)) (node (lf 14832804045) (lf 127558314950716) (lf 14832804045) (lf 14832804045)) (node (lf 2039929) (lf 8707908129171172032550) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128485) (lf 918834389206007862) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 7822338327135587500096) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 6494001586253917896712) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 8707800052675719594040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 40133852209159) (lf 40133852209159)) (node (lf 11216124835161333678120) (lf 109955994992670) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912858316945) (lf 134154579509260) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104396091597) (lf 129749620326412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 7600923341861002149928) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 1071972721200316458) (lf 8120901717) (lf 8120901717)) (node (lf 9445818464107210014896) (lf 7231871364596804927524) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 17248559281) (lf 1116998268757737518) (lf 17248559281) (lf 17248559281)) (node (lf 9445746397716005191888) (lf 1062965524495695952) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 136904835801273) (lf 1153029268155433002) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128104447402121) (lf 1080973871396290632) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9298239982621621616704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1153018270757289992) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 1062977062656868412) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1153049061915164752) (lf 1597573)) (node (lf 10994736881380117200906) (lf 8264898033328603856920) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114947140) (lf 1004392885984198664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 8781587002582412951560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11289920813158002606098) (lf 1116998268757737502) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 1004399483859370004) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 7231862345302922264590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 138549405024380) (lf 1237015) (lf 1237015)) (node (lf 9150449853405433495704) (lf 9298275998224501112872) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007691) (lf 140751649767472) (lf 1007691) (lf 1007691)) (node (lf 13724936103172250681444) (lf 8707800041680603316260) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 56628540203047) (lf 131951059927070) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 7379562420672666271798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 828737101985054728) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347548) (lf 8781532981377116962864) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303844) (lf 7527136356769936703512) (lf 129753983303844) (lf 129753983303844)) (node (lf 12322920481182758551622) (lf 1062972116733624328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7181262891) (lf 81367887151116) (lf 7181262891) (lf 7181262891))) (node (node (lf 1207006482449645572) (lf 3309929) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187365) (lf 864785697729937448) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 950356289538883622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 9002803819577788989454) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84122774184073) (lf 131954482479134) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423205656265465914) (lf 1080973873275338824) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056347) (lf 1062972119954849848) (lf 2056347) (lf 2056347)) (node (lf 16980549861) (lf 9002803832771928522790) (lf 16980549861) (lf 16980549861))) (node (node (lf 26940786663461) (lf 138550009004156) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 7822284280641524072506) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 9002650693891923230728) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 140749434224690) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3309885) (lf 2617368583) (lf 2617368583)) (node (lf 7449468971) (lf 900812289282998302) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 122607894986764) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314408036) (lf 882802288551657484) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113259295359110) (lf 3178869) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669479) (lf 7084369471799921393704) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 950356289807319082) (lf 2023635) (lf 2023635)) (node (lf 132507191877809) (lf 1153051256509267982) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1810581) (lf 864791188308672547) (lf 1810581) (lf 1810581)) (node (lf 3691372575) (lf 864793387331960878) (lf 3691372575) (lf 3691372575)) (node (lf 1810637) (lf 130856849883196) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 1153052357631524902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061833) (lf 1135007171320184886) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 9298077853035035983936) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 8781397851398063046664) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 1153049060304551992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 3440975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751766697) (lf 123151745138718) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 1004392886386851854) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590573) (lf 936856480001851404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150449844055423057960) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 140752455024682) (lf 6510288921) (lf 6510288921)) (node (lf 9445818463007429755056) (lf 8781397866791225835556) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1400995) (lf 83572547764248) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1008918473160097838) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1062977070374420584) (lf 827427) (lf 827427)) (node (lf 9187586568371679461560) (lf 1153055656434892842) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101716168319113) (lf 1080976070419546188) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 9150503904843137646664) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820872) (lf 7674674271766769500168) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293455) (lf 1099008059235991612) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1153055658985029712) (lf 1597575)) (node (lf 1053944578930204834) (lf 1116987275789402136) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510062301381) (lf 1004396184519131144) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 8781695088973470040072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 1008919572671741982) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 950356289404665892) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 8781388847497343172622) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691241495) (lf 13087637534) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 113261241024558) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 1044951123972915250) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 8781695104366632828964) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120682653817520134) (lf 92368640786472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 8855301946572114755638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1062924286097981448) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 8781587024572645507120) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 9150449835259330035736) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 122605076070412) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906726059) (lf 882795691481792524) (lf 15906726059) (lf 15906726059))) (node (node (lf 147339658502148) (lf 3244397) (lf 147339658502148) (lf 147339658502148)) (node (lf 134152768077988) (lf 1116987276863143976) (lf 134152768077988) (lf 134152768077988)) (node (lf 974937) (lf 1004403883113906214) (lf 974937) (lf 974937)) (node (lf 13577312605488510795824) (lf 882783596854083598) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822186296669536392) (lf 112161730093132) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362559519) (lf 1117004869317623884) (lf 4362559519) (lf 4362559519)) (node (lf 8389402717) (lf 1099000916973879352) (lf 8389402717) (lf 8389402717)) (node (lf 991351) (lf 8707691956389057855526) (lf 991351) (lf 991351))) (node (node (lf 31339370061863) (lf 113259361976366) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 9298239979323086733370) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933)) (node (lf 1157563659344281792) (lf 882806686598266936) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 1008898681950502942) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 122608700391436) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788193594314358860) (lf 1071953475719790604) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11879456911) (lf 3309941) (lf 11879456911) (lf 11879456911)) (node (lf 1107986675685277846) (lf 7084387486198430908456) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826967) (lf 1004403883382341674) (lf 1826967) (lf 1826967)) (node (lf 141303419347153) (lf 1153022669609173012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1581209) (lf 900827140743299136) (lf 1581209) (lf 1581209)) (node (lf 1581121) (lf 1080966172666970158) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 17181696060) (lf 1843297) (lf 1843297)) (node (lf 141303956300009) (lf 1153018273038991402) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 97318121824421) (lf 1080966174814896186) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668971721) (lf 9298086860234290741312) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 7674611221371986198536) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 936856480001851452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170948) (lf 3293521) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 132504104607917) (lf 837769590141796382) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 1004399483456716814) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368016167084) (lf 1044949469739221004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1243006692703223812) (lf 3473791) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 8265042157312772997160) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1004403883784994864) (lf 15101272277) (lf 15101272277)) (node (lf 111830139851395719213236274) (lf 7674638258362913259556) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1315106069458231330) (lf 1008889889079164952) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1613893) (lf 1008919572671741998) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 1071986467847127148) (lf 876611) (lf 876611)) (node (lf 1024123) (lf 7674674293757002055728) (lf 1024123) (lf 1024123))) (node (node (lf 128105521225897) (lf 1080987065535823968) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893197963) (lf 8855365009061525962828) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 9002839845076273135624) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227925) (lf 8560226106682844512324) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p31593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde402585c7073e0e7420183b50bfa381445788b1116a1f2c3e787d5103e22f442683ef00ae386c6d88ab90d4e1b8436a8e151c2e1e5431686548c53374c40181f51c261744844907f1bee1d4c2d181b50e1210c46de8c2f0c5238341bc804b0b8e1ff42fc85fd0d4e0ed41ce839b0a9e12dc28184ff11ae0bf442587cf11b21c743c88e1b06de1f1a46bc6a706be1f1470d47fd82da22bc45887cb0f9e207c3fe83ef0002235a314c80303ea384c2e8908920fe37dc3a985a3036a05b42188dbd007a18a435385f9115e22c43e587cf103e1ff41f788d7800e0402314c4311b7a00f41bf8373100607d470985d1211241fc6fb87530b4606d40b688d70f96207c0cd83ef00ae36c455c884b0f9e217446c838d0c521c7255ccdf705fa0d7c55c4629a1121e443148e150f2a381225cc503097118a62e0867f0c7218fc31448d786e6168c42d88af11ae0e3c2fc871d080619443c89092900710c46de908920fe37dc83e8e0d06e616bc01e84a91682384c3a985d1038e421c38e87911006207c3e5885b115e0e3c2fc84030d4e1944849c6831c29200e6fb81c70ba205b41f780571b62200c35385f9116a1f5442682fd06be037c143480381be0a2a3ebc7d71005421e0e385d111b21f3c42588b105fa17e41af86a705111a1e2188d9d0b8238342d7908902e61e4470d86e121361a1c6ef8403014a421a5a0c4311b7a422483e8e0d095216bc8498df10e1205cc2dd8191002236745a08e1b1672426c84f8ddf0f2202943438403210d2ce66ce8e0d185e385421584131672154c25d509fa11241f470684311b7a12a42dd90931be205cc0c88d9d1682386c00885af02da426c6ef80a5210e100c340858d0c5618e43108e170e9e094c38e821511ae42764768828a13718fc33f82230f460c8c0ac4b419c0a367470687090dba1b9c70a842b0f2a104c5a08b390aa61eb2849c16d086236f4844907f1bee03c437e82cb052e20fc3e5885b11ae424c83e8e0d06e616bc01e84a90e320e343a78753076a384c70d86e70c4d424e844907f1bee0b2c0b686fd086236f4078829710821f3c410883f0f9622bc42481b503ea384c2d187530ba20fbc17e85f900ae0d7c3538db11573037c1464431a11241fc6fb8173008e10c470a85c1032206d40ef81f505620aec6e98e131c0a37c470c816d0ba20b2c2d186fd15721e4470d86e10cfe18e431f8e171bbe094c18f819b052a2cfe41088ef10812ca60b88007009e0a5c16381b095731bf40b8908920fe2ca46fb44319b3a10c46ef8047211241fc6fb82b1057638146f88e190f2a05c437e85a9157241f4594c1b503be07d46e98e1305961d4c38b88d70f96207c41f83ef000e0a5a55cce191be21934844907f1bee05cc706842b08262ae40c881df03ea374c70982cb0ea62ca459f874905c2134c3bb4ab9a11241fc6fb81730b0616142dd818b1c262ae40e38dd3211706bc00c8220886302948458e04885710c4290842aa11b411c0ac5089a11238342e3822d1c2a38146ce82271bbe06340528631211636f48468df1056638642d48e190f2a36f401a80a50c6230bc84990998cba425e05e909591861fbe44a87eea1270de4201839b073e4246280908f8aa612da846c03506f202940b7831f01e2085c41487cb0fce1fec05e81010806129c1cf508b8c6205bc15a82b1057637dc6f88e19063e16a43ca86fd042e20a441687cb0fa6213c46b8843066a1c5c1768294a11336741138ddf014a08b470a863102de38142d584130072421c6f8831f042e41d683a8828a10f00e41b982b1056636f470c84a9017a0e3c842c7eb2107238442f50758f9641d283fc1f102e641f4706907f002200ac0238dbd05560adc6f88e191c0a05c407886fd095204043fd87cb107e0a6418c831f043a377a840c0a5017941fe0f8907d1c1a05cc0c882b505560adc2c2859f0b8236f46f88e191c0a385407884a902e21bf43ca871b11ae1f2c41f829906320c7c10f8ddea0fb05cc02585c7032141ee45f881791c2205a83cc5ad0076060a83bc6490162088a83ac7e70179229e3e988a70b0141ce6d88e17015641c63228220a0df196441488ed11751a0e34185850d0d203e0b7805704a2067206ac8fd101d034e069801901a9284e17b82ed05f2284a836c2f105f628aa835cfd306c23fb2834c0530ba20672833c18d021e0b12832c0b10a71418e38185b70e794186055863f0449417e2f2905d8c721a9258cc31f163121ae468886a9c1f374c6f4823b1bbd18a631482531c2e0ef470746299bbe0ef46ee46278c52160c313505b8dd60a3a82cc1c3036e371a820c55d20810f3e1ec83cf09cd415e322869ea0ab191c1105053a0961a6a828c32f209f1e3c3c6859c87df17440cf43e987de133c1f4504d86f212c42e1839ea097190c3208538a093143409f50478296053401448839132180647a88828bff18042b885fea08b23d444c50438aba0e9c1fb846b088d41061d3844aa07f1e2c3d5503d9b9e378c0e38dea8d47191411246a18d461634350503b843a08840a786470c9214e243dc3bf071611a4194c85d11de21ea193c3290a6e0c9a81cc5cb0c661a5281bc5b70c3d198e33186750b39199633286770b3940d627e82f30eb140ce275853b0ac940c670b8e150d5a37a2817c4f70ac140b60b78257063a084a815c16b0301) (ReplayFast.packedGroup 6 0x42d40528215105220b43e587d30fce210c4288dbd056237c418f82951c360b1c16586d9157a374a428cd9d014a1be601a80b489731c5c4268e19066e37a46178e1b10a2012c0238e0d1b7a12a425c8e130db230bc19b8de9109a386442880471b7a012c70684a90972384c70283730056005c45a87910e2e17041b38173157606fc6e985e10c4618841da874f071a217c43087d30faa214c46e83330e321be418e859d0c7e377a55dc0470096063455d86830a9e12ea25cc047009607643a9818d09712af62f081b10c42019c034876b0ebe139a428cd9d0e2e21441158ddf02de42d470283371bd20d9c18e88d691b720a43e588c4916b1c5c2e08d9d066e37a47028367109a386445a8abd10a208ac1588ddf216a36f40b780a5006a0cec427885310aa1f2c3e987d51052236c3f68215017a15f4201871b094e12a4706839f86f20e7a55ec717066e37a47028367109a3864015804b008e38346de837309520cec42987d310be236c1c6871d076a1d3c3a98e131c361b6431348b585ce21346f888b510a2011c16048b582e21c5c19b8de91c0a0d9c1158ddf216a22d2460c06909cd1c5e59c804b06f20cdc6f48e0506ce213470c8e150f2a2b040c785a90e2e100c1cf8803094e140446082b11be21bf455e871a918330bc8474717866e37a47028367109a386470a87951582063c2d4833b10a621543e987d511b6230432e865f0afa1c5a85bc8c10faa215419d4b39866e37a47028367109a386470a87951582063c2d48d9d1c1a0dcc01c8413167236f41588df10dfa42dc1c583b521761f54460865f0d4e1adc8188e132183176c31150bb9c1a367470a884d1c320cdc6f48e0506ce1e5459c8dbd056237c442a831b066942de4268e191c0a38543ca85a9066e37a442f88610fa61f5445f88dd0cbe1c5e38b86a70d6e40c43a78e132163176c31050a990c2415646488dc9673104c01c83730f2a16a4254833b071e420c4294ac1909a386483e88511c1a011c6de84a9167122d618f908b116a0cd255fc8ed109d2af646d87d310a60cea428c3371bd238141b3884d1c3205cc0c885bb0b82384c70a86b703b21e5455e8ab715821edc37b44b9957612e455f484d9c0a21342e2833720aa08ac8588d9d216e42a419b8de905760adc1598dbd1bee37c401a836702e203c4199884f10a2214c3e587cf0fa620fc41b87ff0c5209bc17780fea1530c6485b83370b8a213482a822b216237a40b990c101561a8c1128e170b1a430c6e9816d0baa0adc1598df71be20d9c0df90bb2151430e03181aea183367419b8de91b62028415d82b71b7a37dc01a8367016a09cc85fc7e9217b23bc41b50b7909a0cdc6f48173216e0c6485f8dd3217a06bc00c80630d4636c41268e16a17f0cdc6f48173048e091470b8db101561a8a85ec3371bd205cc2c685e5044a385c055824d1b6142ee16382cb1ba642e60d581ad0032163411250b7909a41546ce83370b8a08ac8588de902e60aec15b82b31b7a37dc6f8803506ce05c40788333109e214442987cb0f9e1f4c41f88b10ffe18a414c80ff058e0b2c2ba857b05de0bcc6e985f9035a17847095055909a171419b8de902e6064415d82b7056600446de8df71be20d9c0b8821d0666213c3e59055107e374c1658628843b05cc18c821c909b42d46ef816f066e37a4702884d211620a415b87cb1bee213c1b38332909b377c18f884ca16b377c19b8de91c1e08fc85a80631b6142d66ef83371bd205cc7078241035e179470b48c58fce02d23ecc7d9118942a6854826ea16723b440f506f814a104c8378216a16338546f486a70d6e40c47098e1b215f176c3b18620a15b100c05e50ab8d8e386a854c8390336208e3e98822915b16043ec88aca14f1a9c34e50a58cfa428e31d863d0a71428640f88ed1069427e2ce802903521674014874d024e0b8a84dc83504e1422e6ce907f814a0842415c8210d0f23bc41543ef863e381219bc3ef20fe1a1c19b508983be05cc82a81910b061614845507f83be42240b9816f02e2377c6f890550322160c2c281ad0536087a82ac00f002206bc2c682208d0f077c8448173063210c46ef821f043a1614008819088630c747024337a1120fbc0ef8173066e004400c81910b0606ba19bc4311b7a42241f781df20fa383482a8e19095205cc19b82c7167217040c8800f03550cde2188dbd21120fbc0ef907d1c1a415470c84a90b5e41fc6fb909b1c0a0d8459c85c10d0e0cdc42987d311b61c743a787531c26178436e8620a13736f470c84a9007a37c40788629107e1f2c3fd8100a0ab10c46de908920fe37dc1598df11c0a03c418d82c906c20a4c41f87cb167f213c19948d98c7e08821f7c3ef1c0918a6078829287df18a470c83ef063621321f7d089167e377c3148e1920aa374c844907f1bee0b343148e190b8a05b42188dbd02e6004405581911b6206d40fa82b300ae384c6f883ef01e22362849c7d5108941560b9821d20aa0acc843c14f06552d0611086451c2d2cfe844907f1bee0d846e9816d049e0c7455cc8d71b39236659f829291af02941998211116b4274427484d856637c2314cdd3211241fc6fb82cd0c51212e84e87e690070de402585c707351ff61bc804b0b8e0e72314cdd302da10c46de908920fe37dc40181b503ea384c2d187530ba218a425384a91c1a)) (q (ReplayFast.packedGroup 6 0x447627e912aa1ef44743ac4115822a43da898c4e309c20b7a897c3f70a7144b63c58ab6a25704c4404875885bb23d447242db85b6139416e510ba2161d52894c5230a4a0caa893c4990e2612ba892c739096d448e22080d2a2430a6c18182c0a23f1d543d786a90f2d447630088e4a23713d43ccc53f0f31424624f9090908f23f4423511991f6238a445c8fd11161322847c49f211d44564749114a22f156c24385070add445644d856490f3234443c51138aae19bc888c4850859443e39c85510f4d158627984630ac144362518538956b1784311499d933a2ad2885c4c3079544260878190a20f1d243ba51058a9212042b75103898a04ba880c551096d43fe09890fd913643ee4748806a1f31d1c3a2859ca1ef042401450f58ab21e2c3d350f388821a7a878c49f0a9e12da877c14f21db155c0ac50eb893e12da874c55708de0fdc21450e78b6a19fa259c49f09654396450889ea1c7043425b409d8756139a04dc09b001e02723bdc5db0b6a1dea870c7230e6216724cec1631339437e14d8326956f0a6c1954ab5956a2ada86ec50b0c321de286dc89711f723f447d50d98aaa19bc3d450d785360c1416f4ab586922ad286ac4f70ac9434e44c8564a1a30e9c1f650cf91ea23ca442c8e91109433624c84eb095e432e44190328f331e642b29045a08a23ca864c29b05bd431e38f872b0b3943163ac90bd913e228447550bb8efe1e6285ac733103f140c3ba4181807e06022f4c079103e23b43ee45e78bd2179c27350ab8c8a1a7210ec1750bd20872404c8eb11422022853c5b50c41422e2dc83cf0c4941ce85e8814a09b2054477883704d940c60578538a05b1794365869c9c33142c2734e0f8c7e087a6f8c6dd0b6a17840f586209ba718e411b4dbd8c6609640548214968317840f590c296730184273485591922152591c0a904a2085258cc0ab04412b062ac87a6957f07fc1474abda13a204a431c89510c52aee8598812830705ac0c14ab9837a374a4a1c5dd0b3920a6354882891bf0eac01448dd86e612a41c648b38c6640b2426c179003200840d9858f055121060b585b102fd20a631686568fa7028405a47cf8d4e19f23e5c50109cd1dee3628622866f00dc137c16b0b4e060a10ec0690361066e024904c801308740c280091bbe0cdc6f4823d033600246ef826f0c66385c2f286311c2a18ac85390ab16451dce3b984d10ef509be1378e0488632384459426f8012377c19b8de9047a10c410e818b066e37a40cd81e11bee0d9c0f28e130012377c0b781b5042620a43e58835109e09bc19a86a70d621adc3c88e171c2a18e433f415182a60544014419b909a0aac0cd43ef82de0c741b188d6833737c442083ef105a1f4c421884d00120cdc707819b06321f3a1f7c009066e383c1f748b58bb618e4362869c8fd323bc3f4484d9c0a0cdc6fb80091c1e377c218884c915320a43e5884f0675213619b8de906ce00246ef816f15710fbe0048ddf02de0fbc8454845905a208c40747c98f9200320cdc0091bbe0aac7028b191be1002619b8de9001237dc0cd83671c09066e42080091bee08740da83371bd205cc42287cb103e21346e9816d04860b340cd81990baa015c839484d909a22d405588a8916b210419b8de902e6237445a8b2291bb08740f28e1310820cdc6f481730d6e236470a48a990820cdc4548de8909b210419b8de9109a02ac454c0ed1b6209244d6484d908a1f2c40f884d001237dc10e81b5066e37a431f86451c2e1bc412581e51ba605b416685d503352116420821d036a0cdc6f48173106a22a442286a704de22d61258b40908b20d442288a9843a06d419b8de9015636c4430c24904d921164278835043a06d419b8de9108a21343228e172062092c137484d90822132422c21d031621040b9863f044619fc3c88319066a3812420c18504391f362ed86cd0d391eb640f88ed106a09b2004c7ad0c8a00223d6c21d03c2374c0b681f91c260cdc6f48e170d62061415b82ab1c0a38646f885a30dfa002431f8e150de21e544a187ac8013002410e8185063205cc10f47a58f9a0032004c0090f4920fe2e0867e801300243e747d58ffe238442947cf843a07846e9816d056e0ad470c8dbd0dfa03c414c4009843a07846e983371bd205cc0048245048e36c470b80ab0c8a0614110400980120adc70c4009843a07846e988410f9e20840b681b503f2384c2e8819d00ae36c40558009108a1f54454883f0f96213c0b985a30dfa160431582210456381470a885f8f2a0ce2426c17304411c5e3238538871f0dcc2d784a9071d12e6212841d0a7108764268e19097237dc42f8717008e36f44268e19009638342548e050056004425c8df7031a0aac6f8817101e204043fd87cb107e0a6418f821d1bbd202e476883e8fb704cc3ed880a90bf1bf43d2c2ab1be11c5e38b87a490a314cc216471b8e3604043eb88de8e2f1c5c6de84b91bee38144268e1902e617040c8822b0556377c85a8df102de0c7c37e80f10532422c42188e110591eb631685cb0cae160445d88ed11491e9638b884d1c32381470a87951b7a12e46fb83371bd20aac6f881710dfa03c418d836305320cd455f883e8e2f12e415a8df68aef1e9429187ac897338144268e1902e630bc6188d9d0e2e170425c85730aea15dc2d185af1c26383483e822b1bbe) (ReplayFast.packedGroup 6 0x478e157832aa3c318e42ce51dfa17a40d24dbc163136d47768448326a3b7219c431838a910f0044443511f8efe1cfc88f51d9a10a0e2a8ebc1890099475617d85f10eb9474e44d90fb112e211c08e8131026603e403682c104160a440c982d0a3a31a9c3de51cf801e06c28e6c163130d472e0e68f84a393060c8e3c8651039471630d8772a38716fc1cd43b38766139a8e0c6910d7d46fe1bf842ea37b170c1cb51bb87f610ba8dcc4e107d946de1d38444a36b0fcc40651b38e8a1c1a8d8c535085946be2e1839ca35b0e8c83c51ab8a7613ac22e838122c946a60668028a1a7434c25751a78aae43a41fb91a5873a16fc21651a380c606ca8d0d18f0f55467e15387068c2b18542ce510b90d22244885519d8b8e0e7a8cdc2bd20c60b128ccc8791139465e2299078a32b18e434051038bb61a7a87bd0f7095d22264448796879b0f341e584a92205464e2ac9191822605628c7c533085d46360d2874d0bd502560228094a30f053c3c59186a317016404a51858efe1cfc8c2409d80c202728c4c7890a71461e3d487a70a7216f431e8680a2671c2489951858d1a1eba8c1c66f10a243628c0c74b053e1c1a28bc5170f5d441627f91048a8f13fc2a346978b3a0ff434b8444912718b42d085fb0cb2224c458517f8efe1cfc3d74325864a14e28bec58f0e7945860929160a2f702ac8384809a2e6202481a504b86fe10aa221d04b088610028a0c2f3228145e61d38446a2ef1404882517587f610a28b9c11d05e604ca8b8c0450731442e38985ef221545be2de867e91db049c476516d873e16fc2e187aaa2d71c243d551698a761c4c8198883910612aa8b3c4ad21a7180486948878aae4232439c381095a105c4398886a2cb12b430088990ac5458e089873ca0d341a41f55161853a03da8afc5c3073545761fb8444a2b71d0427884990e26150c81a88e311ca222c30083b9095541ce815907304e945662d3902aa2af14ec38991518ac6220c25748f591ea12ea308c611041943361dd888a879322441e4907f06fe1c2425d50b98e2640d283fc5ef0eb90f2643488910bde0f24261875aa0f30fcc21b506f85620794170506d85360b6a834c4e10eed4166024839aa07716e41cb4e0f831606241cf4b2990362c8e3f780be91fb1d243bb48f590060b12479c2ef22a123be02f84e68a8f151c2b748ed824a00a2474c2ef11e5239e2d5906e90f70dcc43d48e182ea2ca246bc16f11ad23560bb903a91a314ec86643ef847a0fba0c0c5b30301232e0ba8e0e919305dc85c48298b4220a2463c1771c1d22f60b68b2285ef0bdc83648b983824162314c1710c5122ae0e49068914b05bc83f489582d641e20ccc16d03310a5e0b88296852b05c414a429982e20a62149c171052506760b6819c834305b40d0421582de0852108c16f0421085e0b78216842705bc109438b86e60e2a1c6c37307190e261b9838882ff05ac0bf44af893212ba255c499095505f60b5817c801b238400647ff91c21ffa3f0c8e10fc11e9647787a490bb23bc42e481591de2052449c8ef117921ce46888728dff23a437f44c991d21322448c8e911cd1f4647a87d090e323d4438480d91fa203242cc8591195223e42c88b890cb21644324149912a052243fc89510fd1fde44a87f68fc722543f14801919220022c0c8ed0b010e9647683a48f9323b43e4488d91da231a3f9c8ed0fe51bfe46a86fe8b0322942c048679156160228dc8930a352036447851a8fa3224428d44c9911a13221d2c867074905264068148801b1f4400651558ba2067e0b6819ea06b1d0481a438f807a0e3a6dec16f1b792c660bb8b18a18705d4861506182ee41826e2c5e520ad1a8e0bb86a2872f0de41cb439d86f20e72383c4a30e0d03de25280f6832305cc0c841b182ea06c20d9c175036515be2ad856e835f05d40d741ad82ea06b20d5c175035512ee24f84ba896b127c25a440186fa10021ccc37907310e6e1bc839a888f157422343b386f60eca112c1770449087e0bb821e844705dc111422182ee0882224c55d089111162ae844488971574225444d8aba1132004c0091b890aa60bc82a8968305d45a0507782ee41da844c22721112c6e28586190eed12de28184b694cb29941ae8b1a896f154c24f8113096d454e1d484e68a331184328901a82b7056c28c8438896f1ccc25b5151823a40be27b813321fa40ba8a7c4f7114640ca89fc3f70859228e3ed88a2a24b16dc39e858f0c4144162a9849f02264492444c88911f123ae2ad910491431a2435e489f8b76188a403d0d5113e226c45088e911d6201c27e82fb00e617d489f42f185e21d043ac514d826620243ad514b88ae44f23c4c7890f0e16728a4c525228f14dc3d5486991d221a2096d0fd0259451627d8132a27f44fc099484391c2210a8a1d0bd0eb545063a0875aa1c7141487144ad893212b288ad11511cd44fe263875aa27b0e8c1e551018a06440289dc173057d44e61c083c8a2130afc88482c0a1c71ce4871507182ee41c289bc119026144d636c87aaa267126407c84ae911322844444dd79c3e372c0de8dd690eb23f443a48d98f161cbc3d3413582ee2362096c135098204b2880c49f2201233e46888cea2031cb488050e3893e1544871503d9e66077481e512b8f624362531c34914c523ce08e82d1039204ca16ec2dd11e5))) (q (q (ReplayFast.packedGroup 6 0xd9469452bf8c66085291cc5a70d62172c91c817e98eb1ac42e585fa98e3001403c4c419166098c62189a1047208bc63a8c710d4e09c441c8817188131c663a8c5b18e205fc40a883706c609b263ac247049a311c94c8c3e98e3156c2d385b118ce31c463a87630f421ef295dc55b0f7a0c3c3e152b980ae097c95a4c5f80ba00a2459c9a10a5614a4459832d06560a6c627822918be0d741ac8a5124120d245404c5fa5720d6c527834518bd4ae65618a6924120d2c5a548b3934222cc627822925764ae41a5835d16ae482462552bba57229ac529834924122a1295cc35506a60d046258c5fa41229b2459cc4f18864ae46208813213a22ca625cac506aa293a459cc5b1166312a620c16b030205f40bf80310076169c2d88c6718be304c62092bb18e14af656f834b14a54aee2589272a573157463692b90d421b5467b52b9a57209542ae86a1050209ec4cf52b98aba1a8414086d501a63242850c00521414ade2ad8367194632c43b686d90f894ad62ea819ca567157436286a0a5630dbc65852a78d4e49da93ec6670b39310e4d08c4298d7015c93e4c538aba2bfe32292a695cf1574571c6450bb61a9252dc2ff05c526860c28c530456268457383550aba296c5278ae318ea1a4c63686d30d412b8e2ae8a5b0a4e14745714ae78632156c52f855d16162b3434980c318da30fc56ec0ab0d45268662981850aba136c2ad84cd13422c2c52f8ae704362b3434980c318da30fc35280d30bb603640708c6718260fb463183c715fd2686629822b030a2b744d04ae398c610b42298a5895bb14a42958add06552b8618287c095bb31ac62d85290a3a0acc14d8c710f561e54530835b15b92686570855d15c6294c4d080e1187e030c5624ae18aba2b8c293851d18c610b45704c53830a14ac28e8c53255f0ad40ac4c5398b6312c295852909ba137c95682b1065e314c18f8a5306b60b7c56a52ad8a5614740ac52ab85760562570c45315c14aa62958529255147b627591eca5530a6c19752a78bca1a92952caf315de114c57652a39896089c6274687815208fc343826ca543157494fc6a70d414a762f290c2a53700dc0be52998aba4a5294bc55d047a09246788c8f252b02ac03180d6a5274a4c6998cff039e328a949d2931a16074c6505293839607646565291839e07546f1508580720e2c84280b6a51f00c4815528d8c7e08a458c528b8b5a4a1483d8658a50f172c9435289814a4a0a943c5a724724a12879c6390bca1b248795285806e40aa941c633048209c4343c687042949fe02b927ea50309c485f80b8a4ff174493ec24504e24286850819ca4f715c42bc8658980701e45ffc8650fc92ff6052823b04292fee5fd8bf508ae2ffa5fccbf91806118422f8bfca4f3118422d846317e52fee229845d17f549de31c867ca4c7037424a4bf988c2118c5fc413780b604dc93145518a06154439684b2a4eb1a641d68444a31315548c4527387ba16e4022839ca0d3142c834524189e64902480c4f30ad123fe22d868d11fe1ebc25f84c30ac6466421b48ff91fe240443c90e5086e12f42b15271808a16e41ee839aa4df18fc2e0822b0d0149b62f885ef15fd40be39f902ea4d7043425a5269844a08ba933d2671e123bcc0e28dc6a4cf499c0dc81d11ba9499e6fc81bb1e794996467889ca4ab0ed430f4dcf9b9e073c0e181db1b7d373e92a81d5037a373a92ad2551b81498e0208098a4c306f40bf525f8d8a429a92ec1390125496e0aa8538a4b30c2c13b8370a4af214c40b8182a2a313ac8a8525583923baa8a1c4f50be2450c2b251a38bca468a929c3e504060f9a928c5130ac5493e29e8562a49b14f42308562a4971bdc22086eea49305d40b98208a48f011c02584b4a48b16442cb869ea487154c25952418a7e158a91fc801020104c627e8130a47b19943d4523b8a46149419651198efe40be3ac91190f5d219e1ff80288faf18f4200451588ba14fc27b902f026200bc1dd83c31116145424e84170c9e219c3eb8100a47317ec91bc88f103948d61d780cd088d48ce2d3902b1576067290ec08f2439434e29d90d2a38f471c1c550c5a18a1592918c5550cf61ea2917c5fb00f248b63f188b6a4571104248522988a6489e1f9843aa44b19c43d452238a0e12241f648a18c9a22823cdc6510f061e6a910c8170fd5487e11790610471487630e848b07d1486e338823894ff486c90e835d06a629fa90eca6906aa2d2290dc359069e0d6c535521789ea485a90cc049073d436e86d8562a42f13bc27e8a4887bf150425743d187be0f4427352158bbe177427352138a7612ba525ca4b09ee302a8fbc5b723ed484608e81309b1f361c3ca8d8ea41f0d6c1ae8b4ea41b1d6485e8562a4170044110520984ee08e2903c21b0b3943de27787130a8643da343c687106d48161d3847307d9477e8ef8564a4071cdc2bb52018fb219628c1d09d0429152e2a58481230547fe14d9128a3fb1c4c3ac51fb8a1618641f25107890a03b2439c307220d13b62768872a3f302ac01451f78b6a15da8fac58110b520fe31f883ea3e71b8c2b751f186fa14e285cd0b9217a40ca8f7c37f085147b629d8562a3d7182c3c4510b8ab21ecc46c507fa21604ac83f51e994ca47360b191cd06ba26b28f3c64901620882864c4d309a2432230bc60d0c2e16728f2c14f2259) (ReplayFast.packedGroup 6 0x4c6e06c8c20a55b06d4956931b191617840d681af05fe017464181d718294c6e0da81d903b6320c60a82ff24494ab60da855d01a6018c86181ab0bc20bfc06c8c33a63e4ab46194c53909a06d4629931518364c8498d90c30bca0d8c98b824b252d4c861b18243262d4c7e0ed81d71a654c6e2958529065a4c6c65a4c1ba62a314c3c8884d0ab64a6405592c91ae2329c11587c1263e333460d876503ae32fa98fc1bf0382070c613876d18654c56629930b0f2221342ad93150f824c7494c80ab19724b2461081c9038a342c3b68cfea63b14ac2948cd9065a4c6e18e9319a6324b361a492cca6334c5c1ae8a84a62b4c2c68c4d719ae206dc0e08c169ae3306c0e68c9898a74c2c4648c7f06c64c5498b82431ae2314c63c5317a5aa2adc98953158a5614a463e832d047a4b52985d30b050209fc976530b919221340da87910ab64c2c3e1828f1923037c648530b8aba09f4069836f19214bae3168658919323242ae930b04c24c3c13f86a125d54c3e1a4835306ba0d645428ab715014c2e464930f156e4c2c989d31114da0d14534531186960d6c5a5530b84fa4c2c1ad89b8a617157413f86a126154c3e2ae92cd25aa09f413f89bb0d420d54985ca7314f21a34975c36f1b154b361a0930a95c3157413e827f13761a841aa8a7314f21a346ab831d19e123264648ae10a5614a4196884d09ba137c28e8a7f25d640e63c8855b05fe0c143e092cc996310d481c4ae18492095466c48c999621e442ad88c9261e0bfc570530f9192213429584dd09be1474975d29325d60b7a464c84d0a5614a428e88c92526056415892faa55b07640ed8c26919332c43c8855b11920db43e048c9909a06d429585290eda4ab415a82ad17020cac4644cb1818221346539293189635c49668cb11a314b3617f8ab7259a4c3255bc52b0a522ada966d2cd0662357a986cb5726170d2c5355309994a340c0db8cc2a60f4c1c0ee81d119594c1e61981d3182d3336666879519a54c162f092e8a603157436686a0a5274a4c983930519fe06e40e89300a60f4a4c0da8ca1194606fc0eb8c99209a305a982c1b5036e072c0e68cbf209a309a980c1b5252632e48268c20a5b301740d752c7835a06ac2f0805d186532c60da8cb1036e073466a8c3d244b01740d54d7d837e330a655c1b51a32350c0eb81d9037e30f46be904d19a9329e426822b044e329c66a8cab056e34646a181b503ae076461e805d035e17846be505f836a340c69481d703b230ac6a7904d80ba363e2f081ae9957363c6af4ca79abe34640df8d8f056e350a625cc4b04622b9c6298b8098971574959905f17032e046258c99039e3322625c1c3036e32b25c0cca11a1606f465c4a538a52147491249bf9932091c65748b380a201e2426c84d06be22cc2ae8a53030a482413b830b24b208bc9838c4b1ae241349638ca118ee09b441c8835106e208c3f087f30fd24ae464c92d903de32b43588b810dbe32ac21a8ca7137d2e062ae8b81138a10d40738caaa5b302842ae855b041a305c36c802d00a201e405c80c9076a100c228848d195541368268d10a58f22cc94d8815106e206c3f7803714a606144268277241208bc1859307189635c41af92d8989702ac9634a538a5214ac529832b0536312c527835b1585312e1ae835914a1294e625835d06a6294a97cc25704aa323a977c81725354136657904d25350a7626e84df05be0a7414f909e994f02843e980bb005600b401c8403182e329c04791c2a58f157494c92c704094b663e9826d18fd4b061da848c92bf2aec95c484da5f2257c4269305257b4b04681836119fd257e4af852b0a520cb495e92ec92bf4b64459855d04524bb407582810d424bba426d301109a09e4976484da5b208e4117863f26024be40bc852b0a3a0564087810725da4c14983895f040a083494c85b50bc235c44a3859d053e0a8c426822492bf0364047808101ce257c014821925aa35c66368d70a60f4acc629820698db092c6364d71991e0924688495f8aba156c2c8895f12c2259c4a386a508ae1a4c6b853058a561474981c2ad02b14c0652a835d158d4bfe2ad87c524361f0297ec35d16d54be6295852925f24bee1958a7ea57b09e495e52f9a5f20c04295852906564af297cc4dd09be0b7a976c52b0a3a4bb40ac52f7806e4a6c97ac0a125e74b9440d52f18ab61e843e152efa59e35cc6588d871b16103c355862d25154bb62ad810b02d14bae1588158a5d306bc00f859ca5cf0aec95652e58fde02d296cd2d90a5614a428e92e382b24b86158832aa5bf295496ec35515bd4b6e15982e0a5b3061495e52d78a56137426f851d02b20ad415882dea57b4af41a0835514a94b565ab92cd86aa29b2965c053256931b6130825d18fe4a6465c4c6383d2310e02e8c418bca06ba4d0c25501520852459cc4313421574459826318824b2c018817d103a223c966823918da18fc9598c670b4e1a8435286a70d9217249688c62a5a7014c0cf52d1878e17ea967c5290ab614743e187c50e5e1eaa966c263045d4b2e4598263134208bc62088b318864b2c6368c132566319c2d3817f102642cc96692cf18a6311a967c55d0ba206740278057187e02ac06b52cd8aba417c6238245187e02ac96352cb9166098c4d08238a5931574963c05901ad4b162ae86a0a5870c0c0b452c186c6)) (q (ReplayFast.packedGroup 6 0x92c121823d119232fc6678cb503b22b9c66448c9849609f494b41a191920cd426f852b0a52147453f81a106560cb4159822b0f5526fe295852925f5137e96b8335820a098c426929318960b9c26f8b81261235c42f6806d066a0bfc1828303138a06dc4df8a5b256e08e252dc55b16d629b45108b6f09ea1cfc08c914c938b2134082826325260cd418282ff09be098c97f8cd4866b2134082826309be4c2494988c9138a06dc1b1852b0a5229fc18c832b066a0abc156885319a6324c40b85b10076060a4e2c84d020a137c131930918964a4c464852b0a5214744df8c99264229fc0d0885786560abc1b687a689bf06d426f81ad0356178402e8857195a076c60b4857836a073c0e692c689bf098c94982ff09bd041642b810509bf2adc26f485790ae0414426852b0a5229cc4e284df065a08a45708a5b261e4c5a570c1b51a5232940dc81d303a24b1c6614a5b86c2296c6a149c594e604142958529044e271252dca5b259d29ce42b8105109a14ac294851d25264b8c26f4857820a2134295852910ae340c539931d09be0cac1558c4b1a2231b49894a73820a215c464884d0a52156c28e830514e61f143e086a70ce21eac68782b70572312c6508c971a2216b444a862d103a1f6432b4a73820a346442bc8c90aba14a428e88570d421b2c36a82810f52156c961930f0341215e42b8a5b85024bb242bc52b0a52215c52d92ce90af14ac294851d10ae1ea452dc229138b0cb426f48a98d1a2e0a42bc857109a06d414788c909be2adc0d082611921215e295852909be0cb411492cf1b15137e966931906a64c5a13ec5e50359068653e835b16a90416082836906da3462082c1051a060dbc6af410594b60d7c464884d020a31fc949827d1a22068468588a919b208ac68790b710510686082827d1a2221349498a5b18fe06841af88c9036a17840d7805d184222a495180a1005a0a7619d80b50fde215a13ec10519fe068442681b50bca06bc02e8c2103ba342c9808370820b06840ba8a5b119221340da855d0a56149c13e827f0d422d3457084df1a7632bc0c6829d016635e40ee8c3900ba06ac0d780930b2200a40829160853b21340da85e1035e007c00c800f035a157435081750a52149c0c7822d0c960a7226fca5b034221344648b4d0aba09fc35084df18fa30fc31992f914e5137e42688c906be296c0d0827d04fe2d3457084df045a09842ae85290a3a27143468b8306de1ea226fcc9d1152137a570c84d11922d342ae827f0d420d7c0da817b09be304c60a8c1b03a6074467592c704b24aa45704c1b99be22a64548dbc982b21342ae827f0d42304c0da85e1035a06bc954805d1836074460a8cde9837307c60ac25915c1304e0da8c131a752d362ae827f0d4209f40da822704522d3469d8caf1827074c0e88d79209a30e25a6d2b10aba156c5a68d3718ae18b42d68037030620743ec865d0806103c2488d2e969b06d42ae855b03a607445a6805d035e17846338d77006e18b42d68183103a1f6432e8403081e12446b64b4d8aba156c6098c37006e18b42d68183103a1f6432e8403081e124461844df836a320c63b81d303a2322c8268c148343296c426855d034209f413f86a118662d3411384df18352d36426855d04fe1a84619827d1192137c6294a7386be029461e821489bf157426e84df138a1a34539835b05c62d32629c35f191e333c6788c1b045a360431888bd187b20bc42a831d066930ce6198c3d191e333c1288cf0987b30f412f825318f930f663c8259196930ce1138c1b1866098463c4c3384be320c0dc8c769837333c69d81b9195d068652d884d18fe33fc65c81c71a16068412f82511a222b9c66c41a199fe213465c81c71a1615740d08d110d422b9c36282348343296c63f8cb900ae33fc4269293119214ac28e85d5034236f466c822b02b232e467f852909ba137c28e82b1057633ec17087ab05962d520d0c82d10460b340d04a5b909a157406080d304fa33fc9568c3d1971235e319825323052326426855d11924c2c61988d714b631fc98a80d3255a32e460d8cff187b071498d4c1b8f224aec68c4a5b909a23249858c1b255a14ac2948a5b187a31e40df81b714fe320c63b82ab065530f62ae80d302c6306a52dc4dd09be296a60dc55d1866235c35087910a5614a42ad87c31836362c67b832d04ae0d8c96a4c33a61623244268c871a06314c61e8c332071314e681905f1afa34a2623c063035530f6426852b0a5229fc195832d04320aac94c92c91ae130ce121823d19864a6467148d7a6162324426852b0a52314c95688d7186631e40df81b71906329c63b4c3391ae2134464930b18a64ab42958529187a2e046238c33194f0bfc15592fa988f157406c80d2987b157406980d911ae2134464930b18a64ab461e8ca70db232ac6238ccd0f2a070461b4cab909a4b9c6b84ca7909a4c2c6554c479a7e06fc6694c3d909a23249858c53255a235c6b88d15194e30f465a83ef188d30f60e08c3c9a2b0db462948d7909a23249858c53255a31fc65c88d7263e30840dd81c5194233fc15b8d191a2a1b643ca8d0ea63f4c2c4648c7f259202ac11a86d91a31235e65c835f1a162e040e381c919fe308415592c919f6313c0558cd9049e0c8446b52ad836a15749568c7f01a6018c86181ab0bc20bfc6858cff03ba) (ReplayFast.packedGroup 6 0x46427e84990e26449c87b88891102180444282fb0ca6193c47d888b11ca23dc3d785d30eaa42ec1ae833310a6213c218888d0bf60e8c34a47d5a23a1c243ea4b5d82c643124c8c35506ba2d722fac5f522820d6c4c8515182c6280a6abd0911aad45362de873c932317d44c8914182c62652864c5530a713ee60b1897e932317d44c881631f7143161aa89dc9f730d5470789dc9323058c4e845f59f7234dc864835b02c625d40b184f50bea493c22e89908beb226c44890350e1232bc2f682f30e8213d486289910bea2612888c553097543267dc8d3706b642dc0b184f52192444481a870913361edc88cc5590f4e445629b8158a22314f488a50eb8a7a1592864c4f50a7a477c38487132122264a862c2830616474a85bc16312e942be13f8986a0bf063411c50398cc21672809c28315853f760a591609f73375c0b18e0f1ec73b7c7a8c98d06a6262276fc3551dbd25ee1aa897a9dbf0d744dd4e0f829e0a6c89481589baf058c6b6407f8e2601fa6b6c98b13730d744dc47d58f6e43d20a1c2b31f6d01fe3bf84f50a7a159465a8d6d223622641c3860100fe449c0a183330faa03fa69bcd37152a373e1ae8b6c9b030d445b64d4b8b7e4862202c3a718b501fe86786010a8a13bc38984ab080a01fa441c45d0702220c2b14d379a6e352a6bec73f218934de69b89fe9af3112422683a7092927fe0b189fe9a8f154c46a4d379a6e351c27a85450aca22643008d7901f2044c893835d170935b62a284f50aca126465a87131ad935e60b187910e9e1ef46b8835513bd23d647a90ea9ae30bfc14d837105b6477415e4d6d9132433c44b8545028e1e0c4068405880a1e5a47ac50111e9351e6a38ab106ba2e326abc8030975353e1ad8b5386ba2d4a6a3cd471a97058c4cb4d479a6e47941aa816313bd34fe29e90d49a6f058c4e9c35b13a534ce89b8d2fa1fa4352694c2691391345693782be9a231a449134d0f801e00440674d0b9ff215b47f44d0388263e4216ec2dd0f2d33fe1808185040933ee67d8f6706363d8a67dc321063a3ed2645ce0f0419305e85385b5182d0436645850522be043267bcfcb1fb2104c7344cf1829a0ffc059492582f205d417047d19fba3b7c2548fca8ebb0eac03547579ee63ee418f8fec80ff12642a087d080fb01f4000807e897f1d5c25f875c911313bc444492392462494014410d821a423a675c47522f1338e0ba92e899bf05d49824cd9839e48e266ac1c324fd1ed639f91188a971ed42a5480989fa2022669c4fd23a902b629080ac98fb18fc63e4ccf86ba4c425fdd27917f533362db90ae9993010492e4cc383a64a4265fc53b22a132e62d392609497485c5254cb589d645a2657c4fd22811bfe2ab9110893713f48b943a589361bfa1bac3750749315e2e18c56995b176c92f4cab85fe43220c0c55722e905ae0b58180919708a44654c7789d614ec8b24867889611241d788668f971584231889d119e1b0a0c5c29b0316062463b4443893e1f2a056c0ad0885329e16282bd0e061cf225ac3790aa6044c25a479b86621e6a652c44d0919328e3978576993b0de41be8557090a10a264cc5571931322e2a98c8a990f321c6eb81c903aa3bda444c713111132661bc837d085d325e8088f9b0d5a404a649c69d089932460f98190990f387c7a881bb1e3d22e66e78c8711723bcc0e68dd4991f1e2c3d449738ab20df42508971829e1e2c29c496f92de114c22e897092df25cc22b896e991714149354c879b9e37ac78081bb1e65320e1bc837b23f531fe2818553096931f6114868098f30be40984c7785b6068c0d2815118db413c1954c67830a0afa62dc0cb07fe111a444c543111212ba62bc4b10739185639690f48c17182c30a4c538bb619042ce4c4b89ea455a61fc7c50f4d30f657b8af10e262be261cc00f0022035a4a9c95312aa167261bc69317b9137608284dd14c930ce0bc8177065d30c6325859c915705b4455471b8dfa1c6a28ec05d0125137628e84dd06be4af497680df19060d846434c2b8bc206b2294c6fd0531137626e851d8a5614a428e8159055a0cac9664c218b62307e01b8a5a98371f844164b4d8b762d3260ac82117e71fa405c4b4d83f6010c0c8433583de0cd258ec5f9246e40aa26ec4dd18ae0d8462d44dda57a0d7c97684dd169926fe58f929a89bb03ac07284dd137e2c725c0c079163f1f8c40d4b1d86be2c7c26d84cd07da041498783611a5e309c58e8d32963f136c26683ed020a30ac6a58d4f261e2c761e38b1c937f02841af81050aba156c4df86e70f8a1d8c5c08d4b1aae4c3c21a8b1e970300dc5c085b114b52e061b08d3e89bb03ac072835f020a149c26d84dd0ab614742668b810dc24bc43e28777137e16d45f98c1503ea41f41f384290c46305e2c68680982b0d846514b8181ca04149678b81050a1b9c4ce92e7260e328a5c0c5290a3a1eac5c04bf38aba149c26d851d099a30ac6a58ca51aae07d421a907d1a8e0f9c214840d077e2fca609c6e105112e0626e855b099a1f043e186e70eed2d366a183611abd2b9e2f281b095c30fcc3bf88fe957b214c421829494e700dc0508a5ba5e6060a4e2c0390fa526fe95986cd259d23262f081b0909b0d545c744df957a060a19ac5e100ba06c20d0c6310429041619a81050556137c4df41058342137c082884d036a)))) (q (q (q (ReplayFast.packedGroup 6 0x15a42308a45180214ec86a40f7854a03da963ce131e2a06ec7a552c38bda1af27edcfdb0f4d4af65db834d17394aee1aa8bb4a56f0d545db52b38b7e0e7a69bcd3717a54aa60a78c329a7f485c9548d3f06b628aa69fd13721f6226c69f9033179d4ac617d92dca55b0bdc50a82f315ad4aa60098bd0a54710bc62bc04918ad34fe69f8012a5330ec4035529788c615a2949c3a31202225c43a9196960b004c5824663a302198c3d551a788de469a948c5b11652060a5a4c343169149fe93286c0a4f30634117526d83824b2a3aec1a30eb949ae2f8826b0d8149860bc8177064d21ae435889ca4bf19cc1408238a4bb16e43104b5786ba2d5a92cc35116e1322e1ae8b62967314d437f461d811e187490e8285191501960328b388e531ca48c052578dce1f1a699c53f1a6548e61aa8bb2a3fb13bc8fe51a5a34a10a25c6ccb91576455258acb1504d209ac5694b15971a099458a4b61977e09a45b04b49868e2d22913c3f708de10b2907c219065d48362d98182a35b018c067445188a246b2904c4f523b947ee2a185f4a3bf19cc21651dd8a7e15928eac4f524192d561a3834316a9474e0ff8626a35303e489b519d86b621328c8c3551761460e2778541095544860859120a2a71d348a95175833643d26c6c7c71b1945ce2df83968e6f1cdc393859ca2d3208c3f54fdb8e121d52009c01322a23f6a238c50708e215ba200c649080145960a79190a2c30a6c633515786ba288246fc37b11bd44960a79124a2a30d2c0b2911ca29b086411a5141829e0562892c1130a9a056288ec35d137944561ae8b709113222419d50f78fd21f7a694cd29140943161aa89d8a1770d445b45065a0ca235230fc5b50c3d42de45580530bd12e1e3f1807896232c445c3826b15992c461328269162142be2919114a0830b142de8ca69fb70d2c7ed5037829e40a62ac8158a02714d40ac4fdb80264bf27e8c47520813eee22a80c31a213ee63518b0f1f67053429c401382be004a2c6c5830b19324e2c8837b0b2e0df46494f7784521a0a794c059019d004e0b3801296bb012c8ce451b8992146a42bc14f0ab21e2c42b4013942e004c8f28b5c9e4b052c1544ee9829e3b9a009c01322a13b9e0898e8f8aa605626abc6b11fa1334e0d581ad00ce179a625c1af00ce0b7a587c0b104492b661d58442949318fc1114a2382e605dc1174a1786ba0d6c5a848e5841a185c47249fb82f20a9484f48e5841a08142f090368027059c47280130e26058c4fd48f792aa16fc29c878f0cf9004e0b38012911316cc92b45f589de449a009c8e5002617d447b854501f219443bf888891ef0d7c47b91e9030a482247bc5f50d4e1e44201874f0d061ef492c488991121e5c5248b0f11ee224466949558b7e18f433e48e58226004a3eac63f0cf916362c6867c8beb0d7c2fa47b58c7e08922cac4d109a60b7a009c16700250fbe02c8092820b16142ca873c802704143ea85450f220d7c201807f0ca2058c3da8a2305ce0db4185836912aa40a47fe8fb30d06161c17f801304563a3c1f78f7680273ff47748f29058600ec00983190666214c40b817d039a312c4bf40138552006c00980931c52073450b8ad90e822392511c7b506be01fc32881050faa1e442018a2306e20b1451790291fb21c4c3a98a4920460bec0fa8b0e945f08b434147b586be01fc3288105242e1f543c884030e9e1c2425d8a2f05ce0db41858369224a3eb481186b10f6928be3a781050f22100c3ea84bb06be01fc3288a231fb226447078a2e92ab1c4c4fd44bb8b0e4532082c16702c6129c3ea835f080601fc3288a23020a12ec7738ff912aa0c641b48fad05fe1cec792803b0666214c40b87ff02fa060c08181cd0e22312e40489d092ab0d7c03f86511446100c3ea8163020a12ec7fc874f06162554848926d0c4e408a4aac2af12aa3eea25dc7910aa612ec33e863f0d061cec1b4822e8e77154c15b8d56820b288c1af807f0ca2058c2a987d5080623d439d8105132235c46254a2f9f720d6c5174fb985e60d745a84c4b9fb225fc17989d0820b154c24f87910d0619f4082863d0c7614e40a7899095973e147ed86b11fad1336266853894471d3c3c887d50f79255618d89dc91cb13f44aa878313b912ee2de85bf0975161e2c385950cf91f561af86a70beb059c69b85f500fe450485b88e501f2288c3a082f3023a2b2c0b187d513352b2e0b1834f1319288e0b1899b13160bfc3db90af06e123960b1877f01f2044c4c98c4b1112102c65a461186a629d22e9c453249d01fe1ad85f51a6e174c308807f02c625e203fcd370bea174c30888e500fe058c4c1d1e51305255616e875880ff044c03f894d86ba288a472c61102c625ea442c0cb2351184627a80f91a7e226c87d913705ce0bec44088850c220d7480983710f6e2d52308c14f023213d407c8d3f113643ec097806d226e0bec17388990c0214f4089829b23ca0cac1ae8ad305060a6c19381770c2225540c584af0e120afa442c88109ea03e469f88990c0214f489388850226483a442cd3f1132180427a853d01f2449c0a78119113643ec097806d226e0bec173811305360cac1ae8acb0506184614d832702ee0b6c0d2894d209e062c308488182c63b7a2e9cfb916ba174c0b189d123ca280a2e9c5f502262d7418c80f902c627ec3bf873f0a8a) (ReplayFast.packedGroup 6 0x2ca37fc4a123e117d60859036877303e48774055869601521a6c35512b50bc68df815880ab0d5402a810b02ba155c03f914113b10156178887900fe13d42af81690bea0d3402a90330ad24a5c4b18965178a113c22d8bd921d20fdc1d3923518b60e54014405586aa226c87d88990c02225c03f855f02d217d41a68557080613d41dc85ef08c61bfc48c8bb7146a2eec29d896b01f20154257496b91362244353855709ea157c0ac8537129b1d3c39f87c51fb51bfe231889b112213d438a80f922822edc51a871320fd0ee644d90fb1132180444b807f0abe05a42fa834d0d4e100c27a874f0dfe24645db8bb1146a2eec29d847f2592253407c83b900aa0fdc22d8bb4929b2264300853b08fe155c2af81590a6e1f149664919913643ec44c8601112e0d343538557080613d43a7855f22821f1407c884d0a7612bc256870906fe43d48748a4117be116c02a46ff9132155c38a80f922822edc5d8847f0dfd1c5629f88990c0213d4893884c8cd70fdc22445f580fe0bc427a834d0bea47748198be523ca4ada2fac07f0abe05a41a6866b0e2a360424285f48e2b0d346e783b5113643ec44c8601112e100c27a84850e2a03e4087884d234e14ec37f84af095a0dfc215866f14822f7c22b80548cd701fc2af8169069a19ac18c919108fe36042fac8990c02155c27a90bb0a761bfc92c866f222617d4964466b9132180403f855f02d20d342ab84f50e9e19ac5dc8bc717c2450423f853b07721bfc3e28533259a2fba335c89b21f62264300855f00fe05a417884f5090a1c5407c884d0a761bfc25784ad0e120dfc215866f0cd619cc5e58bbb148225ac90e829b226e0b9c884484d86ba2da238ac4850aae45045db86ff1776404c88946ff8a76180427a86fe869b0d542ab916516ad0bee33d87aa85e30d6c17d815d05e2155c03f84f51232213407c8155022625341a689cb1132226c30090fb12ee28cc516867b0e2a14ec227904b095921361a5884c93071ce48a3491985f60574178807f123203e4089894d1306272e8198347169d260e4a6889b21f6286c4bbc11918f10d3627a834d05f234ca4a6c40309ea2e7c5158b9d0a7640cc44b88991136180487d84af095a01541bf845b21d22e6a48cc07f0aae450448c484d80fe155c8a0884c9233299419f8b268e2b19ec2ab8715197e17d6299916a896314ec25542fb80fe157c0b48917139a0cfc4e542f186960d6c178866f0aae01fc27a82fb090a444c2158533109a40dc3d580f909621c248698b9c85f701fc4e642f18d4e01fc17d891902ba0bc4519834314810bc62ab82f1069b0d0c27a91dd1132180429f833f145245048b280f90bea28b2178c557080628ac08f874105e20d3451d91651469246603f8919129a0cfc1a189ca929b27341a689d89233157c03f8169122f042c87742fb80fe157c09482fb02d11d463398b3885f71cfc17d46ff8e264b2217dc6ff05f61d441a1833f17291d465d1834d17751bfe17d81190d4e100c4c186ff257a0cfc1a18b928dff044c17d855702b214d437f867314ca0cfc5a442fb890a1a9c2ab840309ea45948a080f9122e14fc8ee8d3305f6226417c82f30ea218049648b9c922f13d448b90fb113640cc5f283431755245e08c8c79226e0bcc5d142fb823213d44c18d3305f20bcc5ce407f82c6057c03f835d12ed0a9623e86f080ff157c0af835f054a1a9c03f816305f6276c0b182a50abe057c1af86a700fe0d6c17d891723ca273a48bc55f06be1a9c03f89db0abe0d7c353807f122e046439f89f9130627cc0898e0e922f0d6c4e742fb854a155c4a681631372058c0af82a51dbe046439f855f06be1a9c03f82fb13060d748a189c085f7058c76f914302c6246448b82a51dbe13d44fe82ff2066062c44d89ab21de43ec17d91a8930713d48ee889b1122226430088970e261d543ac82fb19690bc627a91dd1136224444c8601112e1c4c17849798aba44ba178c2f1196a1d524a6c7b70cde43649518576910303e48a0418b85360b6c0a7832b0aae062c0d282bf209e16f495142a5854a058c4e9855f054a13d43a788810f2214fc8ee87bd113218041aa835d16be35c407c912702262e12440c2a502c628141aa91e513bd0a960af816309ea1d3c2af8881054a260c3c8853f23ba1ef444c860112f235c407c8113224e25324c1c88102be0a940b1898312f10a96152816313730d6c4dc4bf99fda1e5480d42a59102053c0af816309ea1d3c2af91e523fe0a6c65582ff0f7a0cac19382db226235c41b885330f1a422407c8113057e1c2439e85bd0b8616dc21782a50a7e477444b8899113623ec8678891223d0a9608c855f054a226c87d812f00da0fac5fc8cbf13f9276e1aa89da92f30d6c4bc51bf8aae46fa8a3c5570cf6451c87651bf8a6a10ba38ac67b21da155c07c91bf18ed0ee62ab80f923de12b202ac7150932046427a9137025e31dc17d87510066222c1dc805518060e2a65ac53f09ea12648938cb5111600f42d285cf076e17ec1c5925190ba22c28a1c55722c93f7617d914290f3041c7ee48118aae19e411c85c7085d10e61fb846b236d035640880d510f2225c9288438a54714cc216847d0a6e14cc9518158a21b1674827910ca593155c96452cd8ab22b0438492c9895612bc1bf80f91d1f404c2144c018226443c29b8e8e854b)) (q (ReplayFast.packedGroup 6 0x1cc42da8772973b0dcc8ed4845908a22f25cbc5e121852e4e25084a30a5a14bc6184b398b5e2ce25b1c5b907392d5e31889a0969f102c1df838a96930f541cb4b3989522374854871c964f1aac21a84648363134c16a81b0843b19cc21541b1843a06c403384e696470f744fd495f92be40aa58fc5d5036e31aa587c22b1699290635692ea94771aac9754a358b5e060c254923f103128ce2d8803b2055274e01989d300f10a5e1658296945b06e48154a2b904e20cc502c19d000a08524fec2eb242127ee2dc862493f31b7431340ff81e203fa4f9c1bb039a3ce24efce0b07863f924edc6b10d6e409a4ecc413251527562c690a693a72c7c0b54297a166202c969857b052d273e5ff838a939b13d42f78561217a1d524e5c9cb1f521abc7d149cb8d661ac480b446d8aae0fdc23691de938f01444bbc02d00f113060fe813d01250f2e26084c5079525ae7e082cb1f6910ee43a88fb08751d6627e82f90eb125967d18fd303963c6a4b1c019035d256e32c8b23118525660e7928492af015c122819c8a2f01740f180988a273bec78481c31dd90ece2f383b2897b15646474437919a234c43a90e50ace15a428984bd086d10f629e91b4887710f421d84c30a2d255601685a1082625361e1838a922f18fc58c48ff85b6163c3a58c4a8613048c3a4830885f7155c17d430986122492473c4551a2102b629a80ac896313ac258487b8e96467a426c41d12a91e6e3668ccc8c93192458743cd89f60f321e4c4f907911d762ac91868e7304748ad471582de239a388c03310f519d62a2879a8cc71794855464f83d60a3a30ec673085d183e37286d90855062e48b818a82b719cc23e842c81ab225c06a887502b517d687f8568895b182c1064407a1fa04ba1efc2a713f5062e1a5818a870f0eb4223418b831601541c3816309ba25cc0a7878b1866155c1ef8a3f0e5e0d6c81f8a2b0cea19ec14d83050e92198c884832f034a419426c82e087bf053c896903701f2450c3c5855707be1cbc895903f0c9a101c29d896a880f13dc08c90d506b6226444d889d173a2e7c30090fb119e12b489b812f06fe0b9c03690e91736116c34686bd0bda0f0c8348b968317062c1c344058a0643c20c5c1630aae01548a080f9080e17d48ab829b0aae45048b2816300aa157c27b8405113218040c587c301f2183c30e87092426213230ec749057e1dcc3ba85bb09a6142c170906f1569062e242811909ee155c8a080f902c64594202889b21f604bc03688990c0218740c5911509ee14fc1ae806d16d22b1c256807306fe2d8c30c83e883173274142861b2492062a30ec0550c1f0d745b745f585ce0c1451f8bf109ee34ca203c163199d101681991dd17c90f7e1ad8ba0870f26e402a8303069a157c0b48ab719560bfc14d9131029e0cac297874909ce049c193926110f243bc0878029043247a21a6c35d12110c0e1ae89c683130d6c4ea414789ee47720a2c10f02b1022e7e583c31fad01561a58054810b11d420240558bea01fc1488055028a042c85790e324724674181812312ae0d340858559028e4124042808b2119051e95b84f50e2105162fa829100aa01fc27a855f02d248e429e8565112e226c87d81890efa14cc29b90af232603e495b91ab093246440a280d9011e33ac95d83f3101a051c51a92b1226d05162af923909ea14f42b288970a6e464c95b88990c0242bc07c84ad070e0dfc8d5919109321df44ab834d0f221d3c1ef8d370f8a11840a2847525760fcc47f41459fda3a14203880d028a0a721efc48b07d2183c30287888313157c03f81690bea0a442ac80550e9e1c541ef8739011215642af874f0e2a1ce408784f5247214f42b292b71136224444c8601233a193c69b87c515821c24258837f009a062430e464f8c9e0dfc02591830e121e9c3d582c505861b8436c830105a622e496e473989ea48e495b87118e9e1ce48c843df80fe13d42af80550bea48e429e85650e9e0a4438a92b712ae0d3444c860102d2156439c91910eba020c84680f90e220f7a3aec07f0bea1d3c27a82910ab2157c02a92390a7a159438a92b722da1ce48c88957069a226c448919d02d2193c69b87c508c22b043848cbf01f2253484680e1024e1d7430ed2dd0be218724abc35512b925361f485ed1299193e245864f07d11ce629e855f11061c4638487110f4d1c562ac8c010e721c463e287ab0ce22992329c60f12ed193e2f6861d0e1244d43d3461d8e7e1d522fac2910bea0a4403f80550abe05a4327811301f21e2c0a7912d0c39193e81b82908c3b25ac81988990c0225942ac84f50e9e157c69f91ab24260b9c95689630e12187461f429180fe0a441a5911485230d2c14884f523ba01fc07c81130e291456180818505790e96180820c85230d2c03f911500fe01541d2815d09ea256c44c90cf10e2225c44d829106aa2d5a148ce0f12ca0d6c51590fb1122145417382912559145639f88fb0efe1ebc08c895712b213d43ad87590b961c2438887130e162e7428a909112c50a463bf873f145604644ab8959063213d4774896b09321c4c148888a874b01fc1a589ca852314fc44884f50eaa1e5c88d85cf0c9e194c1998a6510a6061445382bd05220e924e5d0c51c1e333a4bbc6050b3925ae1ad8b9c92cb0d6c5cc496386b62e5a4add1dd0aca14f45eb491987f6) (ReplayFast.packedGroup 6 0x3e6a2cdcf4b1e62073c77845978b2e166c81e81d903ae37522cdc5971ba23cb40ed8f3c8b2f165c2cd81c1038637e22cdc5971bc607247c04597837e071c0e28dea8a27166c2cb8513037e071c780459b8b3643640e581d31e65166e7768eeb03b23bca2cbc1b7037a2c922c8c5ad251d16262c48f53049a3a922c4c247048a3b52277ce471cbe097c71644b59e6a3eac12f8eb2886f2a645488713152d084e1208633063e084a03fd01720361aa480e4027896a009c21b816700fd12d625a84ef1906259a277c34b004d01fe03f8910896b009c02a843685db1d0408e888a804f009c21b82ed126a13d488a8927121e12d449d853f12a2158c44b88fb193245fa25ac4b50f6e446a25ac97314a6247a013c027121e0bb449a893708b6165c21b84f5222a249c2c8869b0d1a362c4b9893b0a7e436c8c2402785da10dc013874f02be1f12013d115124e243c1768937086e1d3c92287c50f7a1a348f289731236005c0138025003e248c17988571a750bb688a892705da444c49d42ed896a10dc0b3892b222a249c48789330e2613bc3c8859b0e9e162439e86ff0efa0bb464c902e85db005c0138025003e0bb417c89232242246a21bc43702ca241c21b81650ba60d2c48545d382ce10de21b85d31222259a2e9c437069624d221bc34d128a24e42e9892d129624e44a2834d0ba624b421b835d129d10de487892d086e0d2c229853d0ace225c43a8fbb128d10de2cb85910d3624b42cd85890b2e1644487895d0d1a254c2af890f08a60de41bd87b3086e403c80e80e7091a3a34285841325860faa496d115121e165c2c8892f124e24dc496869b12ba1a3449d87b31b1625ca496c027002e007c012892d2256248a496c92f125a24ac1a48920925b165c2c88937121e114c183869b12ba1a3449d87b312d20dc22e9c34d128a24e4487893112de174c64c834d02c60d2c496494983b2074c6e0492d86ba251a2e9c5d3125a4a4c4a5492d92620d744a445d3926224bc949892c88a313cc22888750ba5254e1ae895292970d744a54c998d262482570c50b07d5257629e8ae0928b25141a6c34d120d25160b18c99222a257464c9115124e0d1c4a24c9d8be644f264cc90f06f20df40b18c9d1932155c32684290316113c49589370d1a10dc89386bea2570d14495512784d224824b4c0eb203924e648a8163127225a288fc4a91dc1446e26e89729223058c488495188a6241c64e892e927324e41a38950a223044c888421d890a087225ac4ff096918762ab837906fa1872441c4eb110544561a0911506aa24aa2e9c8970ba544561a9890982c62422641c1651215258628487b911d524c62458c828dff156c2a6814f0dfd243e498890f06962582889c55b12e50c9627a8324921f058c487510989e6452a83dc62d0b5a195c83d928ea07319b481c485990b220ca3fcc62d0ff123762d183c311b943fe1138c90a1fb18c45fe4771856e1dc2878d13b221122b60b685d5115943367a3827d1ff5423e0e58f3889871a34261443b88b61a3421d4a1f85d60bb450f4caf87da0fa41ca88de964b06e47c04987a3d205941a5898694cf059c53249b794ce26dc53283471649126e08e8741195e433424d49ad8a06423a460c34913591a5e27087450d2d0ece46083b2935f26c422e89aea1d307bc82650e39bc637440db8dc2929b00cc4a650d99e7a073c79650d788fe10b2869c073228942f6024839893fb43f44fe50bb8b6a1b1433f50a98c721b2c340407b825600bc03d50918b9617ec45790b304a622aa3fcc6ab0baa10d4064869510b21fe283fc16f015201443e448dd807a237214bc0f1052d41e602985d10392067a83bc1eb156914a607885289923010c648506f808a470a834c4e10ee14196016840d1299412e20689eaa09349442ff471b81e21c6a148c7910521400670b83c320053f6e0868398887710ec8f64cb799fa33e41658cb69ed734043ca8d12864b1c4c869432386460c92202c73308092e7e397857715822e7c8f5877296a7044c8474a8396a62a0a768c5550cf6468270cc50b07d9377e0bc817505b525362d2894c8af715ec0cf4a058baa18cc1298a04901f42cc84e880f0af222f26e7c1ff0c4536c66d88ef103924b1a6d8c17b03aa4b1a69fcd3f1d9536067688ec7078636d26b8ce27204a0f0c8074d3f9b620f0c7624d379ed60f0c6ef4d3387863c42688c055002533ae2da867c999b3fec7b482531e8d04b60968564844741dc31f9031044532d63978313238932ae1988b32803b007401180d0994718c44224c7990960852636c3c32109048609088ee98b7104c8424a5b8b5a296a082c10522dd2c862d8928e935b2c840b289ac9897177490a83cf073a140c3134c3f8c4618843a48e1898633f0c78781b91e8d2ffe7fe87531fe519a6334920297df155433d903e8e471674310904f0e460a8c8d94be1a4a217f25e5c13b17952f7e01892d3157640aa5e5c04103fa036c1f74bc78b5a4a123d7c7af1e2e16ac78847af8b6616b480044c390ea23ec83c84c30f5d273639f89cc9383086401449939382264a5e2c30f20da1d2414d8cab10e61de4398814f0bc231b25dbc4610acd27061ae89c0976b07ac6c7460b8ce21ec4651420786260614305820697631d2486b4bab80d206ba21dc43b112d2e8e27984630d86234c8729296973f))) (q (q (ReplayFast.packedGroup 6 0x33a4659876d0c4e178492e83e6820b261c67a8629020a16c4171800119ba0aa43378c1d00621ce40ff8ce9051240ac40e888f0dc2000466e82e30e72079c65981ff19d219bc60e81050b6200c4154902b10361f8c0298629051a01e41e3896e8e730aa44ce46e18d4e25a2337c2a905c6000466e81fd13390aa61548cf50c52041438482e30a5e147c0da8c130f55195e25084a502ea017401485310a5a024c06d80b285530414337800119ba0b8c3148cf50c5e33a414481050b620aa437087c70d061d3c32b84030e7233944048ce7077a2f841c5480980023374171862919ea0a2408285b11052218c40d88b7146617f464a83b50786202460e4829871e25341c58c95183a0ed4404c1fd01d204ec04d473999ea0b8c37086570d060aa40008cdd0c520a2408285b10b7e108433f8ce70c7233bc3578b1c8cdf33b44db879519c10a262e885cb196633bc0f386d50511195e31482e3036a0a22317c76d24ad18a6171836f80020da466e410586de0b8c4ae8cf3000233741b7849f020a33d227cc0eb0add04163b287a102090f1628f84cb0dc247ca1b7cced19e60b8c0008cdd0572325401d889510262064405880110aa261c297853119ba33cc157832f19b60ae464a8ce119ea0dac5328765093e0dbc1988cab166218a459790b901fd0dbe66e8cf3055e336c670831b06710c46298851f02b10b8e66b800119ba0b8c67481cf133a0c4c670800119ba0b8c67481cf133a0c2c67a852f0a3e0c44677836f19e60f143d589870d8e1f121e2ccf5136e1efc3ca86c719d90dbe6708cf5093e000466e82e319d2073c4ce830b14ca0c442d3817f103a223c3ec88191002204c40585310a5e128c26a84cb0e120dbc4db873d0f820cc42e182b9055e15b46729253192a336c197803f165a19bc599436f8e1233bc66e899d061633d43c887a1130e33b43e286b70cae1b4c2bc862f19ce17ec2fc83c5205d0c461718ce9039e169c670800119ba26741858a6502fe207444787d910322004409880b19ea1ac42e58cd90bf20c0418884f90e120ae41578c9519b600ec1b7866f81e226dc19880ff020218a439c880889f3338466e85310a5e127c28f8cf309f226dc1988713165e4c0c19744f989f233d42978497093e147c3d589870cde28745a18a83168a0474819914f112e0eec176466f876a127c33786df22e6339c1de8ce486df1e443d0882919d90b8e67a800119ba1db41718cb3036e2674101830b183a00c41b78cef048e49b4410881502f90dbe36689870f890b8e670800119ba07b44ce81cd183a0cd41b182ff14c904fe25184a10b6a4782000c00119ae33841b3817b045e47a2000c36f19c20d840008cb3027e33bc6318c1d0bca05d417384a30942135426b84cb05c618e42ce85b50b7a16fc6748cf30eee33941f5875307862f22171c17b046e299209fc001196614b426a868919ea0dbc4b982e31682430c67485c903a6259c67384450d5e034c06d813e92cf038c82d42e392e60dbc67a80011966259c67485e10dce4b640d7864f183a003c027803103a205f440d87e300f203ac1da8ce705c60efc672496789aa14b4344844d18f625cc1b78cf51306416c1478ce70d4e10d44b349838b96074c67a80e501d604fc3578ce692e70dbc67a800119660b9c0da81e903d633a42e5813f0d4e1abc3548ce719da135c265856d0f8a1f0c3d0877692df03ac673413f983a00c48ac881d111e169c173817b093e136426585f90bf61d4c1da83c7078633cc6738ce50dd646f462b8421192a04fc11b812b143925a62fd86eb078e339a4b3c1d3161a267414089a485930d8417384d709b2336c16f831b05922e3a4aec6e119e915ee1e18b028ae307a482642e38a5a127c28f82e2899b1eac3ca89b685c746941cc400183720004410881525363122154c0371891000616681b9093e0aa44058813000245540cf8ce90ae228b401f803119ca49cc60e40018372127c0008053145a456460e85b319d249cc67242a999c20b3426b82e709b2064c17181b90a6214bc25184a5065a0aa466d831b05260a54003857a86df0dbc67a446589961332194c38b0652119243ec40b10f9254e21a92b912a320943fb80c8929f0f1c943494b882635824a3c5830b0a1a724a2c40f1ac9250e6b083c31ad5033e24f90c8803f007c01280ce926f24dc73e9005081e403249dc3bf209524e62968444926f24dc80d840d1d1524de20584131d0924c673289311ccd24d61fb89338aae10b2498c40b1cc524be34e90ab1ba524b62ea8bde924f0ed48e1482b8c66094c965882b04291fe602b87f890fb241c1df908310fa2c9a3fcc25f01421fe2491c7c50f861d8c3d549218e96250a484c909128e0d2c490491f87860e3248dc6d72455139601e8b38836313940d84911807628d2487c03714b51bfe01f86fe921702ac79449078b562d3a260c0e50981220e29e888280470094011483f845620fa472c6392175145e02185168803324c01340ad8a5a02b2058c0b1080112b625688e491f7377c84f48878c8a3ee21e4c463079113b62a084ec8047008c44347158c621c5243dc1131305215e27992968f6f13dc89b473b82261cea3d9c78d10f51df62ab8553073d1bfe2d991c702d51a6e2d6902a8ba7174c9108bc68ba700dc20780b88b37166c2e98eff03863c522e9c1bd036e) (ReplayFast.packedGroup 6 0x326c01d8ce1045a33b40be8cf30f2a337400a8c1d189200b40e281dd196633a45a08c7b01420d8414e417d8002326c298851f255500ee0008c9b0a62147c95580150002326c297849f09aa147c2658cf3062200ec0da81df03e207d46598cdd19d2168c3a9817d16ba1ff41f6842119c21334676417d99d2174460e80530002326c67283c30bfa22bc859819f059604161588cda8077000464d804719e6307426a84d7099641f415a819119ca33742dd8ce90eee0fac3a981dd0af5005618880011936005402c81f301b6332200ac01d19ba000464d81f30a5e135c28f84cb06220aec679801519222d342c185c119d21ddc67087ab19da1d4c3ca803b162d00560008c9b06220aec679801d008605cc298852f0a5a128424f84a50a3e08b40598ce10f5633b4014879500ba00546598ced189233740008c9b0a5a135c26c851f19ca10bc20982b105c2336c1658ba88077071c96c8cb2803b000464d82b5062100565ae87fd07ae10b2000c00119ba005400e8ce90076325409d8041055a336c08281fd1796195c63d8cb3037a015c65c881321660b3c8aa417b8dbe19f201dc03b003a33a42d380150002337409e810503fa03941b4809b076a05ec65981bd0ba205f440e888f0bf61a9c147417b802a03940008cdd027a07f404d8369003a13542658657008a0f94147848702d10416082817b045d092e2e8895684670114959413f8b4e06f42e885fa803b007409f8c94803b007400a849f24e633942d9803f00023374101813b01360ed41f1818319ce206c431838b081a31220f6c13d013504fe07c8310803b05ec082801501ca08ba00ac52d09aa147c2658c1d027e08cc673824b002a16d42dc8ced084e33941f3840b077e27aa00ac13f183a00740dd8cb30bc205d41258233002a335c0008cdd03fe132c15481ed051218843b4887318550aa636e86d117250076125823319ce307400e8c7b00a213542968447002a335c0008cdd027e07fc154803102fa26944d3881b08ae2e1a125cc1d003a31ec028803104960ed41b78b8102f90dbe09f84cb09aa08cc12583e70b72041400a8cd7050214b400e8447000233740ff8c1d0a5e128c24f81bb1966178466f81af001e1a841cf86670c95092e082801519ae0a041198ce7183a007463d805109aa14b4223813f0062092c67283bf13a606ec65990770b6a1a84676887d19dd092e0008cdd027e005466b81ff0c4e1da467985b1003a31ec60e80310b7241dc6e78cb30bb606ec4af8cee803b005466b80df183a04fc00a8cd7168232cc0dd824b006205f440e87d91036218c1198ce7000233740ff852f0a5a128c250849f09aa0a3c36e86d119da33bc222864b0b5a241c51d801d0ca63394201903a849700541b78cd68467005466b800119ba0da409f801519ae1ba40008cdd03fe0a3c00a80eb19ad07b600a8cd70002337455f813f99d2000466e8c1d0062005466b85a703aa05f440d87e3103a223c09f8ce7020a05ec0f684f9046d07b609f8ce700f201440298c7b196633d407181e706d6416a09fc3c700f201440298c7b1966079c861929d0b9233bc35785fa802b307401881cd02fa205441b81ed19ce005467786b30237092c1384015983a07b46738031039a05f440a8837103a223c40d887f0fc6000466e8497002a33a42d386bb078e0f142fd85ff04ea22cc03c807d09ee17442e785cd18f6046c659888b2346238c402889705a61d6409891dd20661c6c66d4015983a07b46738031039a05f440d87e3093e176c119813f02ea0054659805300f20ed41df8b6319c908ce131810502f608ca0f6cc1d006207340be8815106e206c3f188132166098c22781ed076a10fc674856f092631ec028807509f6175c3378cb28baf098c082817b092e255c12285d90bae0664138811d1116233445082308927307413181ed087e33a42b786cf076a0aa422080e1092515be60e826303da10fc67483b50ade33ba0f6cc1d006207340be881b0fc6098c082800119ba05ec4598c7b046601e40298cb30c5233a42da86db03da178430f86208c53335c082817b189208cc8798cef0d624a1a21fc10502f613e411942a98552307466b8629087d19be367800119ba07b4313861f8eda33d22b7c031039a05f440a8837102642cc0008cdd08ce32cc0f685e108d233b43568271049a430c63d44698b6a1b6c3114467848e49b221fc031039a05f440e888f103621fc3f187ef102642cc2af800119ba14b424b849f0a3e132c673856f078a33a43b6843f076a0efc67285b9072e100c2168c490db2187c05c85c90bc2176c0028cb319de091c0ce443f8002337401881cd02fa206c3f188b300f231ec0298cb303da2e5a1e2c1cd0062169c35d83c7116617ec2ff846700f201f423485cb0b9e173427e83f30236132443b843e85533074018800119ba0f141b482a9036a07fc0f3817d19d232cc40d80530fc618a467383c712ee3122314c56d19e913e624f83b5078633942109172878b00c435383c519da16b427c8ce903aa05f440e888f19ea1b543758cef19ce172c96844f98a3e132c37386e90add0aa6154828e85c7176c09f42a98a3e132c27c856d189230740008cdd0a5a135467380df18f6111c14482a919d2488c1e38afd1592030c52b42a98eda189c1da89bf138d0a2660e800119ba135426581d50376)) (q (ReplayFast.packedGroup 6 0x1eee13f87bb06e12df64c48269132d08260c2827b04112c0e14d8b02854b19cc1524b4f88263fe24ddc349068226ea43bc1bb17bd219e1bd886690131684404462f86be21da1b5c36b0c5d247e2d2891e8ba702842e9491b81c6246a12cc6af04b106c626c81b0927f288c49f473980621ce2402c413100921fe3c6887e8caf1d1432b4b4981b2242a483c033120d25662d389588047006401140ad8a4e02b227ec0e32245126e27e849a9687160c62547478392424234bc7470d2d2ce61898b9e85db13f41764297838a0a5a12cc25919612cce0368db08fbb172c3ee48df91be0fb20d2c1a505b51ca63c6872882a7054c1fd910c92f325e48294b3186922622597c4f30ac92a761a28a9c8f631ec465a4b2b88a62cac9144b2d8e920c143bb4b2ba332159a4d5c65113552c9e3a48305216921b633392688a9315244364b258602458257ecafd057d238e14d90df05b61654471821b0bce338a58ec45d227119a63a387452071182e3d8872f0c160a6c33490f0962f0d241a58a7694d30d241af8345199e29a2586caf705c12c0e0c28c6715fb44cc15e4af789ce2b262f38baa957f049c4768151241d2a761a48a68950f19e493e4a6f86ca3f0a52dc9831339295e134826b149d294e074842a94970f1c4b749ab88c21afa436c48123bd12b6117821b09591f6e4d580730fb621b251ac3a90d4928ce5198c050d1e2df2519c6930d1a2e122c9c5930b321a7a518c5330a6a0caa516c5210a661e9a50fc24904c21afa50ec6af1f11286e29185330851286639f8fdc866b0cd42894a138b7617143bb49bf942626fc5e74a159f320f0c6f74a1382c6264a4dfc34b153926ae27d8073193922a634788a8934b117448049839c163c3c0ea8ff292e7103c498412d89ee04b24b7c0530ba248ba1bec4cf09a217aa19ac96f06fa0cd44b98f85036e3d0a4b9c1b9211d25be7858f0703ae06fc6e683351df125a61be8f0b1e0e075c6e6437d86fa38040e58dee86fb07448e5437b86f60df4222802692cf1914352495f899e41a24aed20b0321252e37985db0ded243e487899106a629da4a2c1cd1f51243e4c88a868ac713d42b148e389b2135c16f48db8b0645f2457c5bb0c4122860a7832c91270c944c9488b959a0d7452f487f85461c1a43ec87d03a2075c780487d9f02073478442218a5222ac168421f8442479c10f81530a7121de1798a1310ed12862508a1f165521de17a82e9146121ce2ac903e90931cdc3c48ac09053016422080dd01a1202635492ea900b16ac01c838a8fbb1aa444940d181560342179c2f3142a284c50c42f38fba2b5c1798af68fbb0bac5098ada8f5b0d241a58a6e8eb317041168c9108421d623b4cbf30fbd1d6611687fd20fa07d41f647398b4e0754815471b81721fac40b826e8dc343dc4bb468b80a606ec03c42538c66094c10a466f8392094c32546578e3e1c1a329c5550859192e01690b68c53140c1ce461f8a9e44fa2fec5bb03ea188a2ecc5bb03ea18822ebc1e5253913c6525921709d613c452643219f6e0c847b445cf82e6171c3fe91530b391736039914e8b0341143cb44b38b7216dc25942cf859e252c6b7457b863241822b7c5b9169113e61268270899b42fc1384497892e35d2250c2f9143e286a24bcd830ea634d2249c6ad0c5a104c32c44878142243a21fc7951af5109e296849f0a3e2d743fe83d50859092e0e1824a878b070c8b4824a873f203c3f3436f893e135426592b322e601141f642fd8b421962167c40d12890aa62d881828483078c96c419f8af22ff20b8c57f042904163ca8c2880eb236c01dc241257d0076120863320ea085200ac8650fe202fa000c001193614c428f92af00ea007400a8cd719ba041401d81bf209a32ca01dc5310a3e05640008c9b02e6005400e807519ba05c411a810505c633bc03a800119360074021819f02e6042c0b18093007631ec659828984be267a082ccdd00ea000464d819f002a335c26b84cb19d2076418882bb020a33ca0b8c01519ae000464d8b4d133a07646744075803a067c0008c9b0a62147c0c2830b03c607ec0ac8ce9196633740008c9b09ae136426582bb056233cc3bb8cdb05c21d4c1658b2a803b067c1af8001193600740c291e8803b312460e802d002a335c0cf835f0002326c26b84cb051208d400e8cdd03ae0c4415d82b119e6336c03a8ce9020b1ddc3a98163135101d600a8cd703ae000464d818f02e60aa43a782e319de01d465985e10002326c0b982e319de005466b81d705521d3c37e84a30942127c2ce90390c56199c3118b5d076a33941b985af020a1f74424807905fa013c16388c8820b05c440588e10b0201e43f1883b04da1a2c13a4075802a335c03a90b308cd01d6029801519ae075c0008c9b0fba212403a82fd02560b2c0828c948553005466b8001193605cc65682a919de32cc23382470f590b26233824703821eb2154c4a30942178481c86208513005466b8001193626740ed81c103ae33a46598cdd0b76178417f91cf0321067e6708001193614c4297831105620ad419782c919b900ee298852d0942129401d417d837e0b2c56b409381b20fba01dc05d0052024c06c80b2802b000464d803b030a00740008c9b007608b46768ce1189214bc296851f02fa33cc3d58795002a26ac0758ce7085a103c58440158002) (q (ReplayFast.packedGroup 6 0x3fec7f280390b560e2605f909514750c1e0798e7503ce157c1c48fed08e20c1a1c4c0e909290c1e072850881e739d4705830701e63fe436e86e304ee3fcc7f683c707120a0414283bb09931034204c5a521090e2670586e31fda1b747f983c70d963fec35389eb081a3f944018f0f13064a1a079c6a71c16079c2af83891fda1ba436b8ff31ff603cc219848f05020a140718ec3014205241ddcfe51006296a0a4c5a1082631b2079c62d1fe6172c2d08e0b03ce356c2a68fe510063c3c4c18591251641ec94388131036207429e8409248213cc1dd888d111e225c44d86950bf21cfc3bf835306ba132440680f3014605222a6c62d0b9616840168413078625544b68863173a230c45b86550bf617dc39f853f03ba1c2c8ea4389881e0e244f5828116690e2620786a7005a0f1c1df8ff31fca1b444018ffb1e1e18b42d6895a860f079c2af83071fda03ac24a43079cea153413b83891fe6382c0f3844f17f60f1c3278461081a0c1c4f78fe50aa6200c2df905902b2098429a8b0101be112413c91948c9f00b405b87eb102e420c8328fe510061ce47874277814a028413b8f688713382c01681e70abe16d463e90771ed23d1c052805307123fb424a848d01c610cc761825101921fd43f487d28713079c1c4846108ba10344f78fe5100609845808279166d0e2670585b520ee3d1c0298c7d1ed202940b7802d03ce02dc3f587e721061f8428483891fca200c130880f01be3b0a1c4ce0b06e60efc1c487c9071601e403b80fb0b5e098477182bb1ff915367058e7503ce3fe42a3854d01d63fb22a6cff9081e15347f986b5078e2fd22a6cff9081e00b405f87eb102e420c4838fe5100616e478790770b5a279494245478abe12547f6840f0a1327dc23189ea88e3103c2068ff920de3f92146c40f08263fb4143c3d71fc909867058f0f130606ec2da90771e8d07fe7fd88291d85040e095810283cf09840b2826102c2079c2a681ff222e026c705828d050e3e3c238899c850f059c143428d84c2079c4dd81ff051a3e3c2a6911702c2026c705847102ce11de4cf89a3068e2612238cd5d1abe07340e081d703b63c3c7a38fc31fe630ac2f085bb05aa0b5c312850915ed0a360b0854d222e026c70586a7051a1b8c36586dd045a3fb47fd8ff31cea3c3c4c1894e851b05842a6911701361a9c0a783191ff20a3423b8f6908e2382c787898303763d1c86f8c2a88ef3fe470586a7044e3c3c4c185ad0dd221dc7f689370e223f92146cff902c2153488b809b1c161a9c18c828d1ed208dc238c8031cea1c547f2428d9ff2153488b814f044e3c3c73a81590b5a164440d881d10c61f641468ff312aa3f9489290bc851b3fe437486d110ee3fb449b8a3b1ff507fe0b081ff051a059c4be428d8a9a059c23841ff851a059c14741e784c207fc0f3431590063f920ffc1ff1182299a0ffc64f11823e3c2a691170d4e06d40b3831508ee07fc2a391731fca222c1158f0f0b6600fc83948c18c9e3e3c537830114d1222e0c2822e8c9f09ec1418a6504f623020f3c26102ce079c130828d22a2263a146cf8f06962df20ffc1850471079e4dd826102ce079c0ff41f199162a2a0f3c28d03e20a3416381e7164a41b4707819b0c9d21de2dc905902b1193e32781e9174d068e16381b5009e049c0d183af1e8e01ac10081f31fe62e3478741ff94d207fa238c471062b034c4de8ec283ff333c540835914d907c6163814f06320a6c86f8fb7065608a41138ff91e1e39d485785ad006e060c409881b1016218c14a88050dfa3f940cd8ffc83cf07f40f881ff03ce382c7878ff31e8e169c2e8887684c309844454307881e10344f14277a51a3b0a130c9bb04c2058c4458a17132a09dc1b8830706ba2c4213bca17132a057c1b889a7062a09da4d3c9a706ae2c465bb8013171125fe115813484ef25fc30c850b04ee3b0c68780d30126481250bc88b0506057c1b48fc324c2285c1ae8994942f24245668bc5144a0bbc5a8426184c2058c4454a018882415a4dbcb1115e62f9c1338b6a84c326ec130888b91162c5c97e488b962e2a4a130c15f04c22654500888b062a0dc2445cf8f04ee3b0c68780931c160dc444583070382311c7a3427786e20c1c50b426182be26dc13b83691f86098468780931c16222c0e281dd1e8e2d047f94261a4c20da44db82771d8610044458a17178a09541308f691ff6089c5264bc594ee2ddc0098bc51711285e50b826104b6433250bca1714ed26de6ae8d5f0eba26da5efd0b321352f3e66a8f469753091c7a34ba793be3fca5a7cfe5169e39d25c3c68f170d27960dd8f46937b263c4de80c313c92c163a483051f8643740eb81bf03962ea24f6cb051625269e5d38013175925fe04d8e0b12fe27b403989a697970e0453a4bc986a629b25dccc631e8d2d1631f864920620892500ca0113eb34444fa49b78d0626dc7fc49bb921e05944dd49e39ff245cc7f249bb968a26ec862898e92fb026c70589e312f92eae0f58f4695132eac54a834115112eae1a5835517712ea67058f0f0a2e3d1a5a2c167121d2cee4ee835513291c5e3248716949b3f0c7878c3103a2318c70549b7967626da03ad26f0b823da493b80a500ea3fea521ca43141a004c5264b3b968a194459d4b9f83823be25c3c68d16fd278e4d1807313c52e16347868d16cd) (ReplayFast.packedGroup 6 0x14c76190f31e8d01d673a805f012a3e3c1da8e0b01fe046c22780151ff217040b9803903ce35746ad8d5f0bda1b6c93780751ed2156405280b50fd61f9c841909d021a00ec2b986350c6e3fec1c5838d0bb614f427591ed112e226444e880d0c02233c0a086bd02b203e425787090f4e1e2482984751225046e1da80151ff217040b9803906fe3fb41f4840d017e1fac3f39083213a0e2c2b985af1ffa04347b4863f24de08ac342860512821cda086c0a517fa08547a3823f0bc207948618ec2802b00e400a40ff9cea3e3c01c8f0f039a05ac4e9881b000a4b9204ace0b1cea00e402f81e70abe35746af8095023608b42e090a9021a1b8c51786810ab218ec31e80eb21461e9c248814d02aa0adc1598d791dc646b47e18fb71e8e04ac14b87fb01fd0436116827706fe0ed47f683e9021a1b740fa85af145e305c3978ffc823739d401c805f076a3fe400ac413002a201204ace0b1cea00e402f83b51e1e16cc04a8ff904ee043408d8fec83471d74463411b84ee079c2af811b1fe61ce4409881b213a1fbc3e98ec312364a347fd8f690c66048612b8214823709dc6ae8d5f016a1fac40b928f036a06ec0e88f471f8637c42f081b10ec20f42086c40d210902567878e0b0072104c40286ff10ca260c0dd87f11e8e1f4c5a08ec280bf39d402f8f8f012a046c7f2880322e201149388f0f021a3fcc01b895910361fbc3e982831d863fb406e918a8237025402f8f8f1cea04840d183bb02351136050824b00ae25421ddc0430d4e0eec7f686db0d923fcc7fd844d0fce1fbc84e883b08e23b0c02c848f0927037404b448f836a078c5d4827088e317046de824d1ed209c411581b5032111362e5804300721f4c761805901ba025c0da81e31e8e091c05a90a104e10eee01c847105061fac3f39083213a0eec7f985a5077a0e2a1ddc6c5161e3fec18acf69014a00ea08dc1a30d4e048473a8039012a017c7c78f0f060e206c40a87ef106e0a0c7f686db0d923fcc7fd81cf02350c1e78785b30072060a0d1c1211cea025402f8f8f03ce157c0d1926f1ed20c1c7f680e709290c1e0528039050613243f38ff3213a03cc01d8ffa834739d401c8f8f03ce157c78781a310361fbc3e98ec30506498c7f6428388e202fa0d1c16b12b206d40db8ff31e8e16d455a41219cea025402f81211fda068c14180e70d4e3fe42d58f8f0072079c2af848f060e3b0c3e987f10fb2124c7fd86cf0d323fcc1208bce860f010c02c924b03f6025a141c1211fda39d402f80950472039c7fc84131361068e0908fed1cea3fe420985ab00be3e3c01c809503ce157c24a80dd017e3b0c3f587f1102e1f642498ffb034603cc7f986b719aa3d1c0f6c1e3188503ce2ed80f28347060c78741219cea3fe420985ab00be3e3c01c809503ce35746af86b9071202fc7fd87eb0fce205c84187f3100a115c1de8ff30bb6068c09081ed008607ec0ae851701323d1c02780591d8602840fec245019107b67c78f0f02d606d40db92d91e8d0486227893f135e24344f88239008607ec2dd809b0c4a025c28786970241068e59e823901e707ec44f409580be3e3c73a8e0b005a03cc04a8fed03463f944018f0f039a038476192f503f9068e04a8fed1c16017c7c78e7503463fe414186a70db61b247f981ed1ff50a0e73a805f1f1e382c04a81a31ff23fb4079802d03ce157c2468433050649bc7b480a5016a1f9c84e87f300763fec2208ec300a208fc06442839cea382c0168f8f1e1e07342d9902b10361fbc3e980e11d85068e7f6802d03ce157c2d58413017e1fac3f387f121061fcc3ec894d09263fcc7fd86cf091a10cc2208ec300a2028412480c8812b03cc73a8e0b005a017c7c781e702c6057404a81a31fca200c78781cd03fa206c3f787e3017e02d422e800512ed07f694d8f0e83471a9c7c783bf081a2f0c54d805506862fdc5d281a31fe6076c82490648347186c5828afa812b058c7c78e751aba357c04a81a31fca200c8b985bf0aa641648578159029e2d14117910f0d05068e1df840d17862dcc1348bf4812b3e3c73a8ff90d72103c59e809517e903ce02f8f8f1cea382c0f3855f1aba357c07981a31fda125436d86c90d4e3fcc7fd81db25123da40f68fe522e616fc2a99059215e05640a78b4483db076c9448f690c7e0f0c2d28c75116222dc40a87e312b2271c7878ec304562c620d1ce751aba357c49d8fe5100645cc2df855320b226bc8a090af168a08ba079ce751c1600b402f8f8f03ce157c6ae8d5f1ff2151c0798fed091e068c7f288031e1e08e40e6859110361fbc3e980b51d86027c052924b1ed2351c2b741a383ce382c2a3802d06fe104c2d589eb017e277c3f88ff30fb21b3c2498ffa81e739d47fc840f135e27ac04ac239077e0c5202fce7501e60c1c02f86dd0dc609dc7f98fed20de13247f2405f860e1a9c0798e7503ce157c7fc83bb1fda03a437486d7091e3fcc7fd862d00be3c3c0f68fe5008a3f6c8af809b2316025413d828303fa068c5328fc3238a128202fc1f30086026c04b805f00b211342908535027205620f6ce7513b2074c0da81ed1f850eee7fc844f08e2142406d8ec301420eec7f986ed18c63d1c2648fe510063c3c0de85d289930ef4264450988e23fe42848ff313d60ef47f280451fb6026c13d89b08a1311c41ddc6d124e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3f788232106427441d894d1fe609247a380530382119c7fd80c51ed2043411d85790339092636d8e7508423f940b984030bc2079423490a7076a11ac1c580270ae616bc0868ffd1ed218fc870407b839a382c7c7805f08063fe473a802d017e1fac3f387f10fde210c21888230fc242743ec883b05fa3da41248fed08561ae42e3927b00f60d0c7f985a103b64b421a1ce75005a017c20180bf0fe21f643f387eb10461f843f7883b213a0bf47b482491fda1ae493d8d5d1abe0d0c7a380530382255c03c8ec3076a2b7477487fc868705cc2e383790c8a176c2ce804b03ca30ac4b188ed1242089457b908b0ece21fa03dcfed1ff23e3c7fd86f31476119c40485750b523d1c7f98ffd0bc2079415b82bb0566188c7e18ee31f6e0ed40eb88e100f50bf6318810d1fe61adc17e424988060f447fd80c51fe61adc0ed82710492090c7a342498686092476143438bca191422086a4818b1fcc36785db14023b0c02880a107a63d1c0e08245033209b41a180c487a7176c2dd8dc503ca410c31143d19482119c40485ab0b523d1c7f98fe51ffa17840f2804b07aa27ec39991ae879f3e3c537837114c907367058f8f00be100c7878031039a39d41ddc0bf25de1faa1c6c79103ea17f42ec819120fa0ed43a7872f008e3f947fe84e51dc50a3601892f30e71040e04d809700ba3d1c0e3810284af16ac62d421587aa200a0e9c6cf01e5040e09e8fc281ff1f8403b4095a4ca4932048c0330b4a22cc9168c7480eb0b5c273405f9cea017c1da80751fca02442df809504660f5c9388fed1fe6074c0818f69014a095c7c786bb01fe4a0c7fd81e904e220e441a8431213a08542b985790bf503fe0ec80fe83d308fc11d8ec31e8e078c94e41d39e1e01d47f2809524e23fcc2d38e75006e017c1eb8fed012208cc2a980450b7e0de41da8d5f03a63e3c0e786bb12b24a1c40d881d1ff61fbc44786390fa602d409f85fb1d86027c0528f470b9201640568f6902ea1a8c823910c83a7169c73a803704ee02d43f588172056074c0de8fc31e8e017426041038c7e08ac8bb868481ff1cec7e140959c1639d403a8fe5012a2d74016809101fe02d404f80a512fe3da204ace751c1600b403a8fe50122017c1da8f0f02063e3c0e680951e1e4a6c73a41e7805a06c63e990f71165040e70585bf076a39d413b8f0f005a02d43f587e7102e1f8484e87391fe6040c7618b410d163d1a081c6dd18fa3da46de8ffb0bb624bc854409180ea3f941bc805f076a39d47fc809107b60f5c0229271051a3fb47f986b50b42040c0b985c716ba1df40d886f713ee020c1dd41b18b8e43fc7b48113035702943188ee30cb200d484b41039fe63fe47f686b51cea3c3c0d58f47020608e437b8b3c820735746af81031d86036c0f490c3188e0fbc09185e6835706f409f9237178d040e01b85a10ba60e240de8bb91ff502467fc80751fca0de402f83b51cea382c016809102e6012c2e38b5d0efa06ac7c781b11d86040c7f683d51fe6076c35b85a112de0f3a081ce0b1cea017c03a8fe51ff202440818b5c835701d47f28e7500be02442e3804b0efa2d740b98e0b06f20ed40f3855f1aba357c0d58fed07aa3fcc2d081b11d86246c7fd86a9071a3da43a383cf9e8e018c1ddc11321190e3611380ab11a906c603a8fe516ba39d401680ff0fa506ae03a8fe51cea017c0488b5d1c16040e016840f017e03fe3f587ff094e1cec0898fc302063b8a048ce0b005a0ed478780911f1e07342c8809590361fbc3f18c71016902467878e0b005a0ed40f3855f01223fb41ea8ff313061ce440d87ef0fa63b0c48d8ffb0d524a1a048cf0f0b5a382c0168d5d1abe103c1c480bf1ff61fac40b902b036a260c0dd8a4d0b721b4485885db1e8e06c43b083ce80eb017c03a83b5012a03fc73a8f8f052e3fe41dd83e31fe61694227803906e6079c2af80911ed205bc05290850a7a0f4476180dd03563fec35886330b9600ec41684312106229c63a85f7071a1d0c0ec870d23a90f4605280390fa61fac3f38823213a092c01d8f4703da3fea048c3e307a6170402181730c7e49bc115868508e61b240c887b1004e02440fb88491f86463425091e887773e3c73a8fed081a00e40d180bf0ae616943f38ff3213a2c3c0868f68852f0ed400a40ff812a01d407f8ff90507170412bc22d192103fe04a807500be0ed473a828d01fe3fb41f18ff3100a218c46185ab03ce157c842880901423fec48d8ec281ff201443188c30b56421451d80a501423fec7b48ec3044e45ea04ac0751cea00e402f83b503ce157c78785b3012a3fe407f8f8f03463fb41f18ff312b2073c40d881d0fde223c3e98c751d863fec06e81ab8d9248aa0d1c039023710348ec80be81ff39d402f8075012a3fe413b8f0f0b660ed40f3855f1aba357c842840d1fda1b8c1f183e11fe603fc7b4811b1ff6068c6ae8d5f00b2095c0da81d3037a3f0c7a390c303560b542f342578c6605ac4098121a13a04820d1cffb0b6639d401c8ec309be36f208dc91b18c63b0c7a381bd101e204c0b540ff8452068c7bb40959e1e16cc01c83b52392201203ace7500be0ed404a8f8f1c1600547fc80ff0072046c03a8ff303b6169412b87eb0fa602d47618005014a01e47b487e5045645ec4478c751ff5095e0ed84310fc231d403c88b31ff6) (ReplayFast.packedGroup 6 0x30ac86387b2804f3c3c0138f69018a3fec319807b00be100c73a827701a1048602f84030e7205b440d40279e1e009c09080c51e1e3fcc02f8403026a39d404f80370e35009e78780c51ff601ec02f8403004e3da431981cd199a39d413b8c79026d073603d8ffb00be100c5a08ec31b7a20c40b6c7ef0275009e03d80c51e1e3fec02f8403251a3b0c01385711e8e015c12f8e7504ee00dc05e87eb0fce1fcc0a98fe508423fb421a80c882a7205c906402780be0314787812100f61b7431f90e70aaa4a3476181770b6a3fec6af8e0b006239d43e987eb104605b40dd82611e8e10e446585e1004e054c09a416d933a4ae45d54121818a3fec03d805f080608a473a8f6904ee18cc068c13702421f9a062cffb1ff201ec02f8403018a3fcc40488bb117e427484180d102da382c0e68f4703d23da412980a51ce907a60f990ff044e17142e3899d1ffa3f940e3838f1f860ad477141cd808607cc6ae8d5f211201747b48dbd1d86036c86183ef012e4894091850d0bcd05b60688ffb00be100c40488c30fde22ec859816d1e8e0974455416d80f6017c20190891ed239d4052802d017903460688ffa827739d409bc0372101034602f8403101222fc40b8f0f066e39d2062cff91ff601ec02f8403018a16ec0fa8e7501a2382c87f8f69014a41347a381cd04a5034603d8e751ff6017c201802d01a207d42dd862d2112089c7a38191133a41f40b685d5008e07147f28ee31f860dcc2d582b705563ff47db810d871e1bf48fa40c59ff23fec03d805f08063c3c73a8037018a03467b480a5017a1f9c84e8dbd03423b0c5a08ccc818b3c3c02f807b1ff63fe40628e0b1cea00dc10084030ae23d1c0688ec301421fe405e8fed0fd603a41f1881701362f1c618813b112a3b8a068c0db1215031678785ad1ff639d406880c51e8d03460dd928f102642cc12e92ca818b3c3c03d8b41090e3b0a03dcf8f026e3fb40868ff30d7607bc06880c500f6017c2018e7503fe3da40f480a501761f9c3f7909d1076229413881b5038607647a38fc300ba2b9c169832083ff1704021822b22f6064476181e3179d07be7878f8f021a3fcc02f840303fd043606888b5018903467c78ffb00be100c0688f691cea02940e6803a81a304dc7fd80d1021a1bd406285c100f6010c0b98fed1f1e1acc1bd805f1aba357c115883f0322155459c81f7168e3f0c5ff879f057640dc111410d818a01ec7c7805f08062c3c7b486331cea043405281cd85fa20c2068cf8f00be100c78782491e1e04dc7f68f8f1ff61acc0688ec3039a2c7c7a340d1826e3fb47c78ffb0d66017c20180d11e8e06dc1238e75006e133405f40d181a201ea0f0cc15257104de062813700f6017c73a84211fca00e47c7840303c23fec0e98ff303de3da405280bd0fd6208c0f68f4704963b0c06e912283df01ec09b81e11ff6074c7f980c50b82010c02f8e7508423f9401c8f8f045620a40c88ec303c61f4c1e28f4683c3031409b85c100f6010c02f8e7508423f9401c8f8f080600747b4822b032207dc1e7401d814a007209bc0c500be39d42108fe5007201ec201830710361fbc3e980bd1d8602945a48f6881a307bc5cb40c580f63e3c02f84031ff2031409b8ff30d6e168414b8fed1cea0d0c7fd81ed1e8e070c2e88cd503c23b0c7b4805901b224d406843438b4220241c488c300060bf63f780ba852f3fe409b8ff30b423e3c35b80c500f6017c20182971ff607b47a381c30ba207847b4882919aa3b0a14bcff900be01ec06281371cea0a5c7c78ff30d6e100c40488c30fb21fbc41e82fd1e8e070c123827085fb010c02f840303c60d0c76180a101750a5e03d8297050d04de062817300f6017c2dd8b4d03f608d409b85db03a61914215837924e62c8c2ce8721080a140c87c82b50ee904de062807b03f616ec021805f1aba357c7fd82fd0de610ac93983dd0c46189c5a1813708090bf67fc8f8f0d5a39d403d80c503f616ec021805f08060f8c17e8f470baa0d0c76180a118d602ec0df87f11f861f6415b8a410b523ff21a1c05909250bf61f1805d0bc2025c242862283a70f8c0e940c59f1e017c2018f0f018a09267f981ff9cea00dc594895883c318c411d9201145503167fc8f8f018a3fb435c8f0f0b5a01ec02f84031cea08e4215803724e602fc1c4854f0fe23fec21687d907f6196431890711ed103167fc8f8f1e1e017c2018e75047200dc0628f47039a3fcc35b81cf12b24a2c40d862d0c621fbc7fd8f69017a027c83840c5806e3e3c2d6807b00be100c0db869b1026206c40e909d0fde1f6487e80c4839b43a403d40c58fa629040ff8f6880fb00b40508769138d01ee03d81cd1c163e3c02f8403018a3fb473a802d017e1fac3f387ef08621f8484e883b04920bf47f981db078e1aec2ff827512ee079c03e82f900a63b0c7e18f4703c24a7217ec05f039a01ec7c78e0b018a39d40168403017e1fac41187e7213a092417e8f69021a15e41a18f4700a6070411d819c86871b142ed86390bae07943bd8315a0861a7a17ec07b00be07347c78e0b018a39d401684031fda02fc3f3909d04921b143f9822b22f63b0c07683d300a202847a38987038209144da81e708ae0322124ce751f1e3fec18a8ffb1fda08ac48b8ec301da19ac21a89b2818b017c20184211fca39d401980bf0fd6)) (q (ReplayFast.packedGroup 6 0x317c05d437b947a1ee451f42f782520bdc1778ba086d30d545e4433787f6152218ac2f705e50c1e61b8b6e85fb2a3c3498a6c85ab0f1c1e18fc4859b138c5644297806207541e3828b97021ce2143c3b50c490986115907c82a7054c13042838456245a03ac2d500e909de019891e829715640a5853884c33f9c70283c31fbd09762ab8e8e84b715644b842599c6e39ac2548e7284a707942dd81ab985617846c780690355093e42c825884471b3c11142498cb615cc32f42238bb6280210fc05b11dd0806029897683ff148c42841ef8a46463a0f4c525236106565b28195173107862858e1921a228d20d5c067187d06862dd90c0833306e47e041918c821a720b6c5db0d421a744a3864322f243020a9c1531fc20f1c7014153877a0efc7034149860a1dca0a1c78723ee314a09dc645220502163229057010a089209bc5db215504d615587068243200c30f87fc821b1c8440f41039576092a07fc7710ef1034601190ef044903162f186a4817f0f0c45940bd8086147205dc8ed05c102de050810c815f1fa4001c0bb000602fa048c82300bd01ee84e8a0480bf091c95a4027876a0e6a012c3c30121005e03d8017004e1b2c31c8025050608b42e08e0b0cfe02bc7f9805f036a07240c88f47001e310202fc07b002e009c3658025045a170431c867f015e3fcc1418e0b00be100c73a8277005a02f47a38053018a10847f683c7016e43dc03c40c580be100c03d8017004e009411682830d96170431c867f015e03447f940af8bb60e32012c01700f6009c02f84031e1e00940da80af1c16318c7a381bd1fe61dec1da83e307ba3fb47f280c5007e16cc1c58f6910ca1fc409d40af9e1e18e4365806d0376260c1308f470bb62d0418a40259e1e009c00b807b00be100c0128e0b015e3fb40628f691cea00dc09b87eb102e40ac0b585a71fca3fcc10083dd0ef50316013801700f6017c6ae8d5f045204d404b8e75013e155421288e51fca13247f940af804e005c03d805f080635746af842108463f9473a80971ed204dc910816a812f18e43658229118e087c3c589470cfd0096787801700f6009c365805f080601b404b8f4700a600947b48e75026e04843f58ff310461f842da85db12ee0ed40628dcf1f850096013801700f6017c6ae8d5f02ee08a4946813523ce3b0c73a8025015e05b42da85db2312239204bc017004e18e4816807a804f005c03d805f08063fe40138ff30b4239d407f80970286382c6318f47038e3f0c0818fed08561ad42e390ff056a06ac7b44103802e01ec0a18e0b18c63d1c07f8043012e06d402f8ff9004e3fcc73a840301d21b5c0a481531d863da40508251034220c43f7908100720a1c0814143812e06d407f805f00f6005c7fc80271fe639d4201802d03923d1c94e90891d863da4840884b16ad025e07f805f00f6005c7fc80271fe6168420181431c16318c0f980431e8e17440cc8fed08561ad42e390ff1ed218c442286591d8622fc06d80590862025c1da85fa8333318c7a381f301d21b5c0a48ec302a6328c7b44153844e0a2a0a4c0e92245050e7fc80271fe639d42d0802d02863d1c0a48fed0d6a292a0a4c0271fe6050c7a3805f1cea00b420181491d86028405b87eb1046096c455414980f613f400b414380be01ec00b8ff9004e3fcc73a802d01fe168420181df253a09f48448ec31ed202a43e98631029201f43f88fe5076a0f1c3ec87fd1fda196459385ef01d626a207fc0271fe6005c03d8f0f02a6260c0de8bb8817b01b42f281df035e41f40278fe513be25340198c02804f3fe400b807b00be1b442ed80271e8e39d40cc80bd0bfa078403d8017036a16ec0e68f69014a017c201802d21021f9c84e824f034102f60cc81b500be01ec00b80271e8e39d43688ff908063c3c0dd8e0b017a3da411b8631026e1f9c84e88bd1d86036c14540bd804e3d1c0cc8f0f0376382c02f807b002e39d401b8a4d036a176c368840320ae03fc76190430142188c05e85b90fd6050c7f240ff81b603fa0ccc05f00f6005c0138f471cea176c36881531e1e16ec0fa85fd039a3da40cc81e19c16074c1ee842a8333017c2018053005a06643f59080839b089c322895c83330ed43f0897682a7017c73a8ff9080600dc5948bc6828700fc0a940ff86d20a3a062c053049e0b340cc4027802e176c03d86d11aba357c0f5827d035e01a40338947187d005e03d805f08063fec06280270506382c00b8ff301fe3d1c0e48e7504ee00b40868ec3251a333460a92ca821b00b40f040ff802e3fcc03d80c5004e0a0c116805f0806077c83e80d19cea3f944ef82770811005e03d80c5004e0a0c70585c1045a3fec02f840303ea39d40c8907d04ee00b40238fe51dc60dcc00b8f6902de18cc0688f47199a175402980ff10424b2c0e28fc3056e0aac7fe8fb70b5e043207fc16f06e621743d2838f01e2050c7fe40d1804e031403d822d0b8207d40c880471dc6003c1418e0b1cea00b413b86dd00be100c5a08df120ee23247618305076a01447e180b7025603fc3f54017804e031403d822d0b8207d40c88017002239d436e82831c16017c201928d01a220fc5248ec31e8e15543c588d90f4e27e415b83b51f86071403e416d9fe6017c2018e0b130601f41e389df08423fb2068cdf10bc207ac0ba85b50dba18fc46590e719c6) (ReplayFast.packedGroup 6 0x10e22a4c5490871199691884388cc349e421c465f925e10e22ecc5d90871087610e84388cb73b4421c4207840e10e232cd25f0871195e43d84388cab33fc21c464fa43610e2325d067087115562aa84388c87199c21c422d845a10e20c3c187087106360c68438845708ac21c4227844e10e2114c2290871086e10d8438830b061421c46418cc210e2140c281087109ee13d8438847308e421c46378cf210e231ac677087118b63368438831f063c21c422f845e10e213cc2790871086610c843885f70bec21c46258cf610e20c4c1890871188e311861f02ca279c1a589968c47059c30fc9ff17ce0d2c554461d85360afa30bc5e1115d18465de8355155d138626784e309c22c3203dd0b300f50d36322854e83130d340c444ab869a12aa00fc34d003d02ee1a680ba82870d340a1460b869a19a22ffc34d150d17f61a68abe891f0d3424745f7869a43e22f3c34d124117661a690388ba70d344424207869a081a2e7c34d0e4517361a6910c87bf0d341ef45cb869a23b22e2c34d18a505461a681508b3b0d3430b4591869a1e222c0c34d21c104561a681148af30d3447d4575869a42322b9c34d208d15be1a6904e8ac30d348284555869a19922a7c34d0b3900a61a680288a9b310437845479546004c6054529876a188a0f8c7ad03e1149616683ec8a3b0f0c212451783d606aa289c6710871143e5118438846308c421c45098f164aa227dc34d02ee47e2266c6730871025604a89aa88db11b421c434d899a24241a6835d12550d360b1834c899b0d244844235846a10e2264c72f17dd001e0038438846f08dc21c44c3a61a0d741a48a84825b03e40964439887247345318a6488af0bd42e64439a39a10e21b6c4eb0a760db221cc34b14c90e8e2ac814f0f1610e414d83050e5e0cb468a903e81ab0e8c22b84f302320354480430b84c60c2c21e44ab82ee481a250c6af0d563c747a781bb1c3912764e58fb1204a1aec80e449b89363e6c7d286ab1f4d126e24d86b50d5e3eaa24dc4a11f3910f664b86b30d724082185c6b10d764062184cb33258e2ae40044303951a01545ea42f18e7e4752168c3f9085909fe3bf87988443236c15f41ef866a48944b4419788aa125434688cd0d7905164368238800f058c7b180072216059c0a241898f1248f20a2c14502bf0c0c4cc4145800e05140af8145000e01548f28f5082bf479459d414582be05144c5415f828a0d644c4414586b6065c02a8188800f059c003401fa29a23b2003c145003e262400383531319051600f81ef1331007e00f835d1385007e0a284cc800f0c340038ddf003d0516110853f096e264c275800702be435444c860109863b7c00fc30d10f2001c0a787bb176247fc86f801f0289057e0af830d04fe21e4091814f176247fc86f8905028b049c0a289c084ff0c24481415f82be25ea110c53f0442435444c860109ee07bc1868007122a0d544f0814f1c1e0a6c089832b13261e3458184fb15f908860f7815f130107be0f78a0303de01544cd41ef83de0b4402a8f51061a383c07c8113112507be110899503de3ba4110899083df08843a7890f061a21e42ab8007029e437c14d8145043608641958a310f1a07bc13f861d102223ea0f7c30d029e0a6c195878d21be086410d8557028a21e400387bd003e0c2c47d8229044e07bc15f8393235d088611080551ea10886774843d00aa08843c182f10c2110f627a91dd1132180487780f908790bc627a91dd1132433c300853f0aae1c4c8fd84ab0f2e03e41bf864d05e110f68fd8992880303f407d800c86eb13248a04371a1da19cc0f4436d8ca21604926434f8e2e0892187ca3108510c364dc898906b235b2185c00706e10bfe7bd831f1ebd0bb629e853b137d0b464fa8994800f058c187800706aa0bfc1a7898a800f001c0b389dd13c2088602a898c832f059c4e84007832e001c3c5814f23c5065e003836d21e904ce0cb813313e62e7a003c167000d065e0998dcd036e3762099cdef13e63c1a098c4210471001e0b182ff000e270c1ac89d0823b27b452f400785fe001c08e816313ad0476003835b02c6266a077cd2f0f6d001e1878dd702c60b9c18c830b029e0c341b68401023a13dc1af874100aa42e490488971136211c44890fb206a1d6c098813301f200bc876801706661e4c429884f10861ffc1108529020223a4168849d000e03bc52c819705da126c21e8374861b058c186440186b62662186c30d130201544ba42dd8e7e1dfc38982dd23f9007e00f8400854f0a9c47f44fd89ee046445190d4880f13dc08c840721a913ee86f8219156e49840c6818f11da238a26fd27f0ac913361ae89c889930ac411744c382f205cc57e44c18ffa315c15f44af863a3dca256c56108c617cc93f44a18d523e7a110c8431046088224ac45509850bde17a82f6829712940a54493805a1f4a012c1db004910e61828438817b078c05e410d8e8a0432248c7870cad123e51184ac86f30de42e7447189f61f6a235c1c912dd11a629e8b2a88731ec430544258392192a211c75916b910260dd892c8247048c5d844058bca1bd21f7c6d90a250da61a0836887c31ccc2818b2c87af155c4bc43d38ffe04021c4ce6107123eb21e8cfa31f32103473043cf90de105a1c7cd691b0a104c639438d9c22368c2098e248713104c7cc40bb924a))) (q (q (ReplayFast.packedGroup 6 0xc32240cc231902075c343447d9a8a31646148d55190a00e405281d70076306c459430d87d60f94236847c83e7001c26b84cb03e61ddc16482cb8216034a164c4d709961ddc2978531041e0cbc24f8d2719fa34f46988d1b197a0c7c0e18ae515d61c4c57441f3841e08d400382e304ae0f8c0f98c5519fa34ac69e8d1b197a34e405283730b5e1bf431988ad106600ea0f9c2c903e60b2c1868c4483e714bc298820f065e33e465b831f03e50c362978531041e0cbc1b382cb19763314663831f081a2eca165c367047606fc56342c99a02349c62c8cc11aaa35240df830c84af0b2c12b8d0118b2330461482c91aa90b2e62a8cfd197a309469c82c9814a07044154257800e095c2978531041e0cbc18f82c906ce32dc0f942c995be2e3c65b82cb03ae306212bccf9184632ec6918367059107ce56a8b8f05ea042c51441c7831e0614003831105620aec15a80bd076a05cc298852f09ae136428f8227045a000419787ab038e095c17081f31aa234d46908c6919960c7c1658b9115aa0b3c0e283e31869095e26a84cb0bc22e4c63186d1051e03ac1f341f383e6351412b8c5883e7135c26c82e103e612043ca84d304ae31442608c4489a7347466284c1863e0b2c5ca44819ace095c63741f398aa095c69541c786220aec297851f045a1eac29882b1044e0cbc0008185056a02f41da8481038e07ca240c4d509960f941f580e9062211f60c2840580ba33220e3c4d709961ddc0e3840504ae31bc6288c5518ca11c418f87531781101626b84d905c2132c3bb8d671a5634746628d630f2a0b2c3a98bae838f135c26587771a8a35646938d4d18b233042098753038e2c1a0f9c311056a34d41588d2119960b2c26b84d905c20aec26a84cb07d61ddc24b8d7503e6101456d447788e2104c6b387951a8911c662c879518dd11b6298852d094a020c06e80b30051095e0528256817b11b423d847d08fe05cc298852d0946135426b84d90a3e132c003842f0c4a17fc876818502160ad415d82b108ee0fac3bb80bd08e111de26b84d90bc21824238c2e10f8e034c6a0446d8a5a147c21441dd83ba2522226c3c70d263f12202cd35038e332a1efc4cf09a601aa1ebcfef1c1207747e043b380e61c1a1bdc6e90db608e20a3c4f713fa051a1bcc0b10fae08c21a6c2f521a50d0e29e8bb6866f13cc58e4323a20a19da18ac4db09c10c36359928885ef00cc34242dd8a860b72179c24508990b6601f920c854b05dc1a6417982f21c0c2a742898ae614e213dd2c507ad064e22c847082cf16443d4415f86962cc202dc7b902ca157c02d81670026057a0b3c16516610586058832280b7016c1a4834b14e1034e18a862f05e60bdc51f405b82c2016c266827b0dfd0316266842a80b7016c28384ff090215ac2368549099a0dc41fc842b00922d8c1ce86ed0b061a9204dc5e10809016e240855b11d611b42a484cd066e0dc429685330a6a0fe4215809b02e60ac415a8113020e1b8c3fe805b0326034c657821f018a0a94113832f05b629fa02dc481099a10ac04d837102261ff40b983370dc6041c15a82bb0a920fe429a85330a5a11b4475816712c2100c353855b01a632bc02e805b043e03141a1837b23020de2069c6e7046a4b84112409b89020dc4266842b009215241fc833708da23ac0b2816712c2100c3538239046e1b9c36a817701a6089404d82d90a9608dc0bb816505120c341a183df1b5637ec6fe8d970ff237da1a1c70b1e790c36024837b0226041c14d88df09810a2614483431de50b66296855b19a614942e58a3105b20eca144c193051211dc6d28e9f1d320f1c186447788ee37246c980090ff2372a23bc1c908ed0a260c992671d360a2478f454b8dae28c21efc1bb08ed0d0e71d8ef51dee0d0c778430d9d263a746d281c90fb9026e2a483f9066e133411b8225090205941b8842b009214b44b0854b0ab6026c664821f07260f7c18682ad14610c3618682be87bf1c048b1430d846e08941ef830c8e17392479d8f3f06863d021bdc2f30c5e0c541bd46c5999633443ca8cc0887f14bc29686c5087e3532383ce0b1c521e54712437b85ee0dea37fc18504711bde0c782388dc7043c08380288daf0a6c18b46cf820e043c27d457d8c4a10aa149d09d10160a4c14a800b0afa085a365c0530bd2119a362cd771aea14e21a6c5db069910e614d84388d731f7c3f484928d371a6c35986b9204d1a6e80d86ad20390086010801b01ad02661da809886530ef401c85a5081a0ca234bcf130786372a2f5c5eb0bb11a567cc83bd1f451a4e1e183bd1bed072e0e58dea8d174bcc815465d90fa19740ea8efa82d303840b4465d83b621f22a3c547137d09fe27a827e82771b1409d4569a1ee080224dd0950cb910f636192650ad10c2e24d830b0d6e10f2342c5a5078611aa258d0cb09611a0e0e28f2e8d032204468467f831a0b7e3a4830505bd19ee5098731057d0b7e14d82df21be08642e54679981e01545584677980212dc3e246738abe188a28ac5910aaa1eaa21cc515087113262648438895712ac21c401f803e10e20a2c1450871056e0ad843886eb0dd421c437186e210e2338d21f087119b682f8438826304c421c46698ea210e219bc337087108261048438854b0a9421c460b8c1610e22ffc5ff0871199e59284388bfb17f421c448f891e) (ReplayFast.packedGroup 6 0x125e40784818fce124a147c0a5051d093e1278dbc88fb028423d447788ee409481186ad1f5111ee01b868a88ef276c7d686a90d6e3ec2238cd89242911b61828581053e0afa21fcf87143a3e3221cc58b0b3219f40e344278fde124a211c4d12371102e43f854e880b403435b900a87c729541ad8ad68717162425a435f8e4a1cd42a7430d8c8a1f32181cf8b1fde1ac47fa42e9829e1582172c6b50d763e2a0bdc17b17d50b8e498840d12e63f22167c4f70be90b066fc8cc31b85092616082488597014c2f4907885930b2435a86af1e450b2678b86a91e310b0684a8002852b00bc0198e38852700e42d5841321310a3e01680b484c31b9c3b691d284af34a412b826102ba289a130c25714fa098407c8b15067e2d5421c8b6084c3095c694816514fa2e2c13080ef067e14f45b0818b16f50986694835f02ca0d9c3e1801684af09a41a58ab0832b065457641978efe19440cb423d8d363eb47d886ab1f45085e2e582e4842708bc5a2823883e700144e941d78b6216cc80441c782e605dc118417da23a263a0bdc0551531056e2ac87aa82730c0c5e8410ba15e421a082cef51e3a07246e440bd9bca1a0c7be40bb822643b2059c07705ea25da01ec373007a09dc83f885a8003000408580b2800302ec3c880b30096127c5ae817309ae13642658185000e02f408282610002056c1ee817b05760ac43bb813905920b8416541398a62129402e8029123204e4049415b830a02cc08282610002127c5ae8173094617fc21080bd0a62135426583ed05c6178487684d709b20ac41708256820b02cc00380bb0f22127c5ae85c70a5a135c28f84cb084e10b40ad847b02f60aec3bb87c702fa041400b417b82f602ca05ec0b3000e127c5ae852d09aa147c2658423017905f6251849f0e7a3632082c7951b0902ee05d80b3093e0aec082417b893e041205dc0b30176042e24f8b5d0a620ad487640bb816602ec24f82b1020b2d7429890ec8177127c0598b5d0a6214bc05d826305f60414210822b099a0004197817b02fa042c6988d271a3634b418f86bb177d042e08280bb04c605ec0be8007030a135c265877701a6042c160417d8456000424f80b316ba05cc25185ff0c8649cc171859d0bc2095c160417b893e02cc5ae8105099a08ac0b984a30bfe108429782fb000e02ec0258531094a135426b84d909960b840d485e100520fb448c80d91a5227a2082c17b093e02cc5ae852f05f6001c24f80b316ba14b426b851f0996109c216815b0eee11ec082417b893e02cc5ae852f05f6001c05d852d09ae147c265842721ae10b40ad877708f61f1c00b836713d102ee05980bb093e2d74298852f000e0bec0bd8cfd1a0233e4686822b00020cbc18f8bbb067206144278aeb05d20a4a0bdc49f16ba14bc17d853109aa135c2658423044e3544690842700020cbc3bb8497063e2f02082c7c71a8102ee0c280070a3e1934059849f16ba14b405d80bda1ae056c14740bb800e14bc28f87ab093e02cc5ae852d09ae132c68b8427085a056c3bb847b0f8d02ce1da80bd06220ad415d8007030a071c05d80b302f604146828f6b02fa104c626417d97ae2c2417a810b148904161da8311056a0aec05d80b302f61934298851f02fa07cc0ec81d7037e10fc36285e10482041461d41f382fa02ec0598185000e0c4415d80bd03e611dc57641f382fa0ed418882b5057602ec059817b06ce351400a847082fb0ed405e8311056a061405d80b302f6001c1da817d06ce351400a8c5882fb19345eb8af903b2075c0be8c5d1ac630b41f182ce82fb102c2098c6118ca0f8c608417b9a56005462a40bb838e0c4415882bb056a14bc28f87910f5608ac00080bb1a4e33f468d8c55063e029419c884f213a08f410840bb8a5e0c4415882bb0a3e1eac0b984a30aaa061415a80bb09ae1364170800702f61824165417b800e135c2658777059502ee29783110576147c3d5822b02e6128c2aa804709aa132c2f0830c8167071c0c2800706220ac415d82b5093e135c26c817d05c202cc000822b1aa2360c6868d3506ce02ec58d8c3d03b2075c6ba904d186902ee0e380b3000208ac6868311056a34d46a883670576360c26b84d9056205f41708185000e127c3318d7f017630f40ec86171ae902ee0e380b3000208ac6868311056a34d46a88367056205f426b84d905c2061400382bb09961ddc3048b970482323461a824d03ae2b1a059c4d709b20c4415a82b102fa0b8416381c7031e061415d8047017a0ed40b9820f017602cc6938d3d1a6a346c37e831f080a0a5417190931a7220bc10940bb9a2634146808cf91a1a1bf42d7831f05260a54626885b2126029401c838b105e103410b8d171a0e18ac0bd40b386220ac410784d709b20ad40be82e1030a0aec02383b502e6135426581f31aa20c3410784d709b20b84298852d094a0b8c2f090c3016602ec23e41f389ae0b1c003804702e6127c265836703e63494690846d0eee347c0ec8c3c88db083c26b84d905c214c429684a505c6178469190c30c6602cc05d848083e70d9c18f8293167d05f60be81f3000105f60e38185000e0c4415882b5045635446868d351a420d9c236817d199511b626a84cb185648941f5440589aa132c1f583e508da10120f9c173017a0c4402382b505760ac40c281c703e6083c26a84cb1856)) (q (ReplayFast.packedGroup 6 0x3b0486083b51ff2271c3cd87df1fee2054590403d804a35446a9803d04a6021201ec171012239bc0b18e09005a00bc760805100ce3b84023803d1fde05e40db8fe3034201e41da839b0242107c91341a1814206820dbc02d01420f0c4e381a18fbe1fa405a4179805e3b040b18e09007a39bc01985c71fc60f0c4e387df10ba4194079417182e202160428f4482e33fd40b18e091cde00cc0178ec121123d9c05ccdbd084e20c2042c1631c1200f47378033005e3b0411384971ecd015e02b825f12a5019e01980e5006605c40ef9089010a3fbc7b38e6f006a00f40178ec10142354c70480eb1fd2093c1e38ff5138e31043ef806700d21fa442e80b920ca100c1658fe282e33d147378035007a00bc76080a10066089c7b3880f1189058e0728032807b00cc01e80f181ca382201ec033007a089c7b3403d807a3fbc737802d005e3b0402881b5014202147a281c504a23f0415a8ee102e2129c15b8ff709523f8c5ae82ab08063ed4078816f02c505c601e8fef036a02147a281c51f820ad4770802f1d8239bc01682ab1f6a03c40b8857f117a0f4c416417181e205bc016805101421f2424040858b7600946a88d53035500f603681b50bda07241eb8f45006600bc76090891ece0aac7da825502de39bc016805101420ad415b8ee11fee03c401e8fe3010a129c5ae840302c702e43f587e7001a42740b84085806600bc760808501e703ac7f440859ece09546a983c7049e3fd4620827d064e33ec03382d716b22b645ad403d895200f2019c0331e8a03cc0da8084806703cc0da802f1d823e2c0198ff502c638240bc8e6f014200b405a90bf09f105e607980330606079411c416381e6078c11c40f3805e3b047c580331fea093401280f31fde0c0c56781cf0386076c0ec8f0d1e8a38247e0922505a6001c15a810b03c103ce7c5802501e63d1404281b7037e3c347e082b7000e0ad40b290af02b63fe43b687c681e700946a88d5304a608e2042c02f1d82015c7c580331fea4ae441088250fd21f8c3fb80850d663fa40738e091fd200bc7608f8b00663fd412680251cde028401689c71a1603241da8433215a1232042c02f1d8200cc7fa85d518d63e2a019c0251aa2354c0198f45010a094c04280331e8a3e2c0178ec1004a3fbc0f68e0900a2076c73780ed046a371423a846f10063f8c1e186b912ed02160198f45046200943314033810a39bc0738e09005a3e2c0e0802f1d8208e401980250d7222cc1da81850341021601985db038e00bc01280ed047208d407981fb0b7619142e78084827f16dc0bc40339fde00cc7048f8b005e3b0412590b3106a070c12280e71fd21aec13840339f1600bc760824b104a1f8c41087e9038609147378239005a02844e3851d076a3f8c8568802805f03847fc8fe91cde00bc7f1840d01b238241df842b01be08d47c5802500662de45b986b307d20c347fa40339fd239bc01780d90856058c06f823504723e2c01986b305ca3fd41868fee80673fa47f1840d1c120efc0128d511aa62fd45e983e904ca094c00185691e8900be06c8e091cde00b406f823504723e2c0e3804b00660ed409f8ff5005e3d1403184fb0b8e012c3be81070ae907865b68b5f067e29e209fc03301be059411a80d9004a191400387cd03c21f12048c0250d4100ce06f8239004a048401986a11fe900ce06f82350472200c20181211cde03647048fe91f1600cc94a8f4480671acc01681c1012100be0e086ca804b00cc7c580df005e0a1409f80331f1631047fa821d004a2ed47f78fe31fd21a9c7608435065239ba019c025027e00bc1428d8f04c61532012c21d1fc600cc70484a51ff23fbc37586d31f163fd401280e11d8104fe10e8fe30066382401780631d8204fc2528ff91fde1bac36982431f1504fe019802f00c604fa165c80316ba108c221421d806600bc142821d05963fbc25a8b9701d9087610e848b1ff2200c21242cb8bda00bc14282cb1d824a7414086f0859700cc060813f850203b2019c0e501ce00cc017805d050a363c3784033805e01741428c40805f08747a2802f1c1200cc7f1927105023fbc7c581c30ba21a9c635846680673d140178e09006603947f7802f1c123e2c23381c30b4a17440178e090d4e092c413888f0bf60ef40738fe880670b2c2528f45043a0a047c58e6f1fd20dfc353840d00723fe43668ff5012206fc7e082b7006644444df4091848e4a041388005012220e2019c2b7056a447c7fb402f805e07040e48f8b096a3fba017c21d005e04fc1da80331fc6200c17b8fef078e3fa47fc84258dd608e217bc21d10060b2e7fc86e7047100ce35382f7077e3fbc2528fe8805f00cc018802f1fc63c34770811316b904fe02986a700f21f9444784251fde04fc23582cb1e1a168c7fb82b7056625aa212c425096b1b9c7fc44259f161b2c2124285850a1bfa252c6e51ff1119e06c8ec0884b3fd43668ff887370ed41e1839b1fc5090e0128ff4843b196410e8669030a090c2128fef017649ca212c24305023e2c24286a70bda1bc406c8ec119aa310c7a2424385023e2c73784851fd23fe4704910708ce3fbc37883c7253a3d14121842488cf129435386cd172e3fd47a2824717be119a252c1c103b63d145cb8fee858338342098e1484771974160419f9bf637d42098d96833b014c11d819f0339) (ReplayFast.packedGroup 6 0x157c0c5835b07760e8c54146118c2243d42a446118c460c8c1a280550ab21c2439786110d02303232cc4c907450d161a291e50a910d161698345150519163228e1a824b14cc29a80b1065903de09280f6891306dc244803282bb05740194127824e15d2076c0ed0065194e2ce86530066039411c41b983723c52329c23322ee41ba2cac2b10b29191e69b83bd078e37722e8cf711eda0efc6f043e987d206dc32386530ba237a2329c3bd078e379a323c3e9036e3e6c6f583bf1f25191680b83c3200918ce8118e2507864032317c46308b20d6c54f458b9cee367473f83e90b150fbe75182471d5d07be1f781ee8a1b047452c8055160d11ae28681b682f705ec235458186a20b92205c5b50c06093e2c085f7081508ee2f98e21128a3c820eecf591d563e047c1824f1efd07162f08175045e08e431f85b50389072e11d81dd10fa072c6e346298bbe176c225461b860a187230bc2a10579000626a8001194916560a7832e88af15bc19641a586d2130a091c1730dc504861828ddf096e1d2414d8123029e437c5d8906d210e44c42ca8b17022e191c3c6867b034a337c596870906960d2453a8a09149e0484258845706fe0d0657081b6824301b41a5834906822c5c54e8a4f14f62ec40918117024228221a0cb1706920d2c0d68a7d06960d241a08a9d23ca29aa29dc53b22cd17ee1e983bb0e5a21ca2facdb91d920f0c76945e99f623b647468f57007a255a2eac6e30ae90c5626e852f215e0ac415a8315161a01ac382874d19c5022e0458e008ba718941e945d19f220f0c7cd45af8a06019408a45ab9cc237bc3708002803b00b400187eb0fc216ac795801d1ead16ae0e082008b47137402585c7043a05cc45785f70b0201943ba82b50ae9167e7f68f471d863e3c7f986bb19a9051e5308a07028e10d21f5c3eb036d0386070803285131564144459d900645dc5ae4423848e2f7c02f409d8096200c5ae877d0846140408984dd013a15d206fc0df0065166611c85bd02bd16462e9803288871b7c1e9443b884e110c28e843b09690b6e7468ed908fa3c9a0b2c165006506f62e881bd2465019e15882b505b6019a0a9c3e902a606da245c48b036d162e1e181b68b1343d4439851307751616312823882bf08e43ea822e8067057c019457f8f021c3c1b6457187a6005a0d2c32b034a15ba1d3c3a7036d141e28381b68ad302bc63b8a32889b3c5423d8e7e85c711347e641b99f9a06e47a540e985c603a22b0c0410579001e00392de82f7001c0bd4195800e06521f1c00707c504e6003813881a7001c069455b800e1b5a191c007064505a600381688987001c261454d800e2e1217ec00705f90c1e003830686d3001c1b4454b800e4a922a4c0071511150e00389b6886f001c21b453f800e248a26ec00709b914960038cce8a3f001c49e451d800e2bca27cc007125113860038bcc89b3001c54644d7800e2f42269c00717b913460038bd88997001c5b344c1800e28e225ac00715dd12a60038a8e894b001c5cd44a1800e2f6a24bc00717c5123600387c68903001c5f5446d800e2f92235c00717e1119e0038bd68887001c57a4435800e2952213c00715e110960038a36883f001c51f43d7800e1f021e9c0070f850eee00387c48737001c5b84387800e2d921b5c007158d0d860038b688653001c5b54317800e2db2181c00716950bde0038a2085cb001c54b42d7800e2a4a169c00715290b2e0038a808517001c5484285800e29b213fc007153109f60038a0a84e3001c18b4265800e2fb2130c00717d1080e0fd8203058a186c10181fb20c60af212ac1b5218622e2128c4d1057221fa122cbf9203d090e2858628843b127c00087fc811b02340db420d856e4b6a0f8c3e9036d016e003805a83db0fdc0f5d1b7036d07860c2820c83bf001c5b741d1846a08bc0e4c5c10cf90716236854e8387189432941bf8a66056a0dbc00703e106b638984f50a7e09fc1b08d7c834f001c3e3801680b7016c3df41a189aa0c520ccc269238105f6021823882f30b0c3b282bc82e3001c0d381a9062d058e0a78f24829b001c5628ad306622b1a090c2f5229d03ce528800715ae0d1c56140f18b221e9a074cfc51f9e104c49840af970e187a048c3fb1f6502161fb838680eb053448c4069990e12841844067864e29fa02bd1bf21d9011e55e8332807b02bc4104033800e05f200cc0070032057c0be402f806e0eea012c3b518ad00660b18e09005e3b04737802500323fbc01980eb1fd20f1c028803d1e1a00dc145402580323fbc01e8f0d006607540784019807a08dc7868033004a35446a980470b0616142db80571c1202147a281eb035a06bc00c8069044a019c0e88fc100ea0b4c3b791290c4e40fc283836b1ff1019e0238033005e00f402b8e090b723f8c2cf8e6f1e1a00dc0338ec0810b00cc0178ec11cde00f47868037008e167c2dc8fe300ae38240dd806781e60efc20689cf138d015e01e8f0d005e3b0473780a1006603a42b88fe91e8a02147fa805700ce0662042c047004a251a033c0470b723f8c737803301d23fa420685711e8a294c0178ec10d12097c21a8b751fa209847fc4047806609e401980f1005e3b046a98d51004a00cc28b8f45007a3c3473780a10376011c7fa805701e5011e01e8f0d1aa6354401280330a2e3d140dd8e6f005e)))) (q (q (q (ReplayFast.packedGroup 6 0x27400187f10fb200ac6ed8097045637ec70082811bc637e42d08a411bfa1b4c07681e1050502760158ddb012e08ac6fd8d970806103c0cf8df70b8e012c013848a812f0a046cb802b1bb605dc6e18239006e1334071809d057a0afc04b819b103637d43f789c5016a36ac04f80630dc5038e14082391b86378c3538d971ba2438c70086d90d8e37e46fe85a70846001423d409d8056376c14082390c7e365c6e180371bc61a9c6f98363013a206c40a87ef106e1f4c13a8dab036a2e5c0e5409d9b2e00dc4ac82a91bf237fc2f0813e812f370c15f82d9033637d2015c20f012e00ac0e6822f1b2e08d407181e1014a07346f18df3253a02746d58687047e37d44e287e7213a0c7410840e3841e025c11a8d97005607341178df91bc6165c6e88e010d8e048435d8df70d0e03846fa8dab073e271204bc02b04f208546fc80e3042a37e40ba8dfb04f20a04015820f046e37cc6ff87950bb618c42dd8d970a5202941498df500960f543be8096842b05d46fd828102421ad40fac0eb1bed05d613c802b045a365c6e180a5006e02d43f58817055237fc071826f1bf1038e3cd8e00805737f40158df701c60a0409086ab0d5e37ec6fc822d03e9038e0158df71bfa083c6f186b30242365c11a80a5099a00ec41887ef016a1be401c8dbb1bea044c6a5402b9bfa038c6f1820f1b2e08bc11a80a50b8200ec41887ef016a000c0158039080637d410a80271bf2122c34140e39bfa083c14080e3024236ac0ba8d97015220c43f780b5000600dc01c84031b8637d411682151bf61aa46fc41f58462083c6138c2503ea0a046cb8237014a16d405a85170fce235c6e841f5841e07d2118cdc3006e365a0facde304621acc09086d91c01060e6e18dfb0b5a073436885db20ae365c01b818310361fbc0fa8dab088237dc207800283eb365c2438dfa839b073411a830d1c01073670086390f99025e6ff8df7012e37ec2d48df30f2a0c6c6e185bb03ea07346cb8ddb081e18c424d8002863737dc6ff80971bf6365c20780372521025e6138c25012e376c1168d971b86029461041759b56376c6de8dfc813b0c6c2e3821d009605d407685d100c64a7404e84ff048614142b980bb076a1b522e8c31f046a1704076806302ea0c6c025877d0aea044c1ce869b21850c6e18f831b215e0c9e0f885d102a62284340431b85620c9c18d84c28ba3191c2e846d5861607c40e3850716ba13343128121091a127218fc28301da0174620904d04560c2a141d29d05062e5c18542e99eb63e1c7bc82e9063d1b36261832186420d3e1a786728c17044c1ce45eb887e3f9c3588fea863707c40a9831d0636191c7b045018d8e1b6430585ea88e714042398604892312441dd450b9466142c05746838d6204821a7c31d06363d920b0c0ab02c20d3a01ec683024212341f681b50d9a3e8c7a68e85203a00f402f46cd88c6116454f834b0941102680f8f4d1c3640742048f1a8d071b7434144ff8a0e13fc1ce450588d614141ce46cb8d420c2a364c6db0bc214a2362ce230d6a387a35cc4cb06622e0a34dc291036d1a4e18c86708d17061411746878d921704210859d24ed1a1623b86ef024119962ed85288387070c29986648d0709e41f64681863a130a33ec2d3043e06da33dc28102410c7e18f84c28cf3087c04c447988f20482185c30b0cef1bc40904673864e130a334c23906f616d42944371890a0dc232ec3a708ea0f9a32ac68d232d0f360368613110611741c083cd03b23e42313c501024118261d586088c471484809461f899a07fa1e5c3e50ca606da1a6c07310ae118c2f9889b10d243ec1e5834c8c330fdc23f4613808a0e622bccf810d663f32162c3a708ea112a0c7c64b10f20b140c781c9004615e20f0c27903c11646237859101d9184624581f08c1b122c090460985220f920e2c279030a0e940e286548c0b071c1d381b6881316c4204447f874e111a019c47f006511d623a803281130224019448b891600ca047c08f0065020e0418032811b02340194485890a00ca241c483006511be237803288f311e401940eb81d600ca071c0e300650396072803281bb037401940e781ce00ca043c087006509e613c80328103020401940cd819a00ca065c0cb0065036606c803281b7036c0194281850200ca171c2e303e100062968000816700b405945499a7e07c229dc78d0659144693082de833b07040ce42ff85fe3e3a285c4eb0a75016e02d83d68123155c0484295805a0a520ebc5a703ad0ed61da8510872f0ed41cb439d876a0e721ccc3b507310fb61da8626836f0fb40db43e587ca06da1f3c3e7036d11ce23981b687ab0f540db4391872206da1cac395036d11fe23f81b688eb11d40db43d987b206da044c089036d140630c81b6811f023c0db43dd8c1a06da1edc605036d0e4e1c981b6875718240db43a98c2606da1a2c3dd036d0c5e1ed81b68107020c0db430f8a0206da169c3ab036d0a461d481b6838f142c0db401f838e007a132d129061d048633982650a92099416983170c3e0484148833f181a3ba45de42658c3e048413242d38c3e0484132834b062e04841a2861e84cb0b4c02a8264868b06b4557431782420d1433c861e82430c5c0908549869229e2090cd4f0a92048418b43a39a82345c1b38d5c862f0b4c1ae8316868b15243088623068a) (ReplayFast.packedGroup 6 0xf6079814703162b341a3851c80471a547d440218bb607ec2944011801e004431c8007045e0344007821d002218dc0aa8049013a3b9c1ce4011849210aa007c061004609ec090800f047a00440c086370c160082007c0610046048411e800f000e08ac071400f8a1e008c0a286e300c208bc0108165024208f404981c30a1e100c007801b009e019404080ed0b224a5410283130079019603080210a1e0594090823d0c6e084403a80230126087c1f68529076217848ae8231093e140c0324231801e0e7416f8265055a0cd407983e30c5e41aa10fc5f70bba1882011c55702b2008c12e814f000e05120eec0810dc50316118825b03b901860b280610afa03141e94065843e019407641a7838e182206bd0071f2e1aec801406182ca001c11c858504dd00860b2827304ea04840f6850f0aae08f403a85b504220a0c11580d101f2055406b837f072a0e4420e834507b203b401084fb0ce2142c03084710b99035e0b2827304ea048411e85b504220a0c0688155045601d40f6850f0aae100c21481810a5a19240d381ab04a203b409980c101ae3b9c21d804f0b560a4e09085430316295a128c083011200a407a8264834f0a0c2ab84290c9206041398275024208f410880d1045607b4287808f034e0f7406b92950bfe0b4c102825107cd0a0e117800704ba038e50d80e305621b3213ac27504f7133437942758db20924307427382ca0c2c13980928433086426142738c4a09be26683d28123143c2ab80910ba9096e35d8d56846315e47ea4225875e0334223421d890a0a0406284cd049102760198557043a089412e84290302286c0aa852d04f6176c0f880410139089612d86390066089445a86a10d3a186406c869a844b08c40a7822484630c5c01990ed0462001c11780ed0d420334367425b872a087496280330aae10b40ff81e90a5a0fec13d85e30bb617942ea80830cfa0f7c06f8249800e08e2121c0070c9208da112c007006608c43388224846300cc06f82258c321a8210ec0330a1e164c06f8618842b012430542118aae190c168420f9dd2130a105c3d322020eea0fac3db0241024e37a8092839b143422e811c834f023c076419f8b7e067a0c7c35f02b5051e0a38a5e804f009c2458475000e03ac1178239006603fc0c787a30f3a16fc058819f09ba096c5a2419f893e4864188418f804e00cc003848b01fe06942ac91752281060e73a83631cc104c678383631e1d009e0758007026208e411785bf0c7e009c1cb80110092154c8a0822482eb001c1cb862d047103fe07582390b7e057a05dc5eb087e1aec3598ff08127127409040759ae634643598d8a8097060c261401d82420f4c3508476800f001c5ae85c700961df408991410349001e0b280bb099a18941e980bb084208b40b9804b030a05742e3877d0456063c03a80ed099a190c00e84c30126001c15583208127171c025877d02e6090c2fb80ff0756168a003c0bb099a05cc025818502ba171c3be822b031e01d400b84210c4a08b400e84c3033e05d400382fe80eb024c04180750ba9001e0b98121098629fc2a1887908b6164435c8267000d05d60c2801d017608b40c784cd024218942e3804b0efa100c26e821d02e60ac42ba8159009e020c0ba81a714fe018c030829f0bfe2d0c2cb814d0b56001e1348006833f12bc7f6418f8176133421086250c8608ac116801d0986061402585c7073a044c25b848d033e0aac1598a7f053e063a0cfc1210eae0bfc23185428177171c025877d003a061426e821d033e08d40e68485006604841ce80bb0cae12dc29b848d07da221c23b41cd846a00743248932833f00742618281044e03ac0ff81e921da0aec15882fb03070f4c1904175806603b411681e8827f2b740764135856e04d2083c5f707ad038e2ca90ee803b00740718107090a13340f492e106e1038e00e84dd0096171c10e877d21de053c07185390562106c197822701d9041e00e84dd0096171c10e81730efa053c0ae8165012205a425c85d5030a137402585c7043a05cc03080cd065a089c10d86cb1686173a071c4dd0096171c10e81730efa3ba4048839d013b020c2ea401d82ca038c01981ff045a027411585c702e615bc14883910f1a1e2c299840306fe0f4c08385c50bc20d14222801d0772142a00ecfb11c4e007474641078f1602741e980e3006607fc116822b024205cc29b85230096127409f90ef020e1644350413f82e6020c06c89190ba9038e29b804b0b8e02ec1ce409d890a187a04bc02b03e20b547e3405b84b6130a015c02b1bb6365c02d8121013a378c04b8dfb0456370c0718df903961aec2d3847b1bee03840508daa81c7365c0158ddb012e37ec1158dc3013a378c02d8121039a37f43598df71c02038c6ff85b114e603846d540e38b6a1e843b1815f0906123204bc09d1bc6016c04b8120813b07d40158ddb045237ec113805b02421aac35a8dfd030637e204bc6ad0d6e37f40e68df880b7365c0158ddb1be61a9c1408097045637ec04e824900061e543f587f11bfe10c43ec927b01c6016c6fc8597041616842fc82bb0e9e05941b8850c80b7038c6e886a7013a00ac6ed8097045637ec6cb80030fde20ec6f982490f2a37fc70087910502378c0e687631bfa091c02d827281c700ac6ed80971c020a0407186e503ca0a0c07640e39b2e)) (q (ReplayFast.packedGroup 6 0xe2e24f855d019616ba097c0f9025e01b40764261802609821c2c62706450dee7aa8f490826394a166c69301d9059e2ac8166839b003c0e640d382ba034a120c00704820fac0c284db09aa0b32120c0070482039c0d343758ad61dac8e843198a0e0f92026c6a70099082e353866480431a9c01041758d4e082a090c175024103fe35380fe827f0c6409f43718d4e12421afc6a70a510d3e35392c0868b185c261433588e60482197c45709850cb62808120824b0494261432b8cfe130a193c6a724a90c9635383ec86471844090424f849e130a190c61b09850c7635385fb09850c6e261840b02410c5e353859883df07bc09043158b12130a188c3190f69057e353815e83a31a9c0e842ff8d4e15c2000c6a70001064635381908407080c09042fb8a76130a16fc51109850b6e16f84c283931a9c0e442578d4e095a16ac6a70871084e18c821285a71874261410b8216130a168d087098504de3538136857f0dec09040f781ee130a04dc09b02410af62ad84c2855b1a9c191420984120482153c64f02410a8e33384c28543144c090429f8a12130a14dc65909850a4e25584c2803f007c261428386ea130a140c2a7098506ae35381aa84f71ca426142758d4e198a0b6c6a702d909ce2fe84c284df252c09042658d4e42c212fc6a7128d097643984c284b70c6456e42538d4e4292128c7b309850936353853e848f176409042438d4e33aa11dcc8f098508c683684c2843f12f4261421d8d4e275210dc32b098508462e684c2841b0cb426142058d4e16320ffd141098507ee81b84c283db1a9c42641e989861a9c47b41c38d4e28ba0ddc6a70b0d06d635384ba834b18542614193a4ea04820a8c1510985062e91d84c2830343d426141738d4e42aa0b1c56f0985053e18c86a2829b1e3c26141458f16130a09dc6410241049e36f8120822f1b1c09040f38d320482071c607024103463018120817b1a9c34f40b78de60482057c62d0241027636c81208123053c26140858546130a03ec29b098501ae35383d280cb1a9c1dd40578542130a026d2150a51012e6d48ead07863ac201ec18d009900ce2b68442803b0f7c106806b062a0ec48c0854e801f003c2ab80eb007a11bc24284830066012c00e83d30ae206941158375069d012e00780270cb6189415d80568067003c01380eb01ce00f423784850066120c2018585045e019445c86a1009501960908dc507a608ec025c12107a635c42a68131005e060a01ec00f004e12140198557007a196c312872f0e4e015c8dd83ed01ce03ac15c82bb091e051201ec07d030a01f4032804b046a155c0078027085e192418c8527090a14b41298057056a03e48dd80e101ce05742dd81730066120c20183ed0576199429486e30bbe19fc035803d022e0244042838b09de000c3f68855013a217c05e409d9f5e3adc12f8f36810b003c242812108de00cc2418085013a2dfc51282f5032502760078483010a1214090803303160d345044085810a0ca2048c00f090a048424185430526099c042c18b0509012e007807d0aae00cc0258159030a08ac2dd86c900cd012e007848500fa08ac07080e700ca16ec0b98557090600cc298852b0a6e053c0aa8253030a14a42c785df0cc20244035812702c6012a03ec00f01d6003c11782390c7e034407c846f0276193401380e701c201f400b8085036a02bc04e81130bda003c2428121090611bc0198b87115215345198ba3064a09a419884c30626062c53d409d801e120c013846f045e08e409d81b5015e121400b85b50c9a143c2f68033089e08142f092550bfe043404e40af9e4e0b6c2d9900e813b04845c3854d0ad228cc5d18367070a3c2c7348a731d79021600780e700fa005c070846f045e08e409d85b50066100c33486c90b9204cc2f480af013a36e46f7825f010902be79c8ea7049a021204ec09d1d72091c042409d8806097c05b8e61010b003c2428483029a0a4c1b5407d801e120c24283d280cb03ac00740258436130a008c46b011a0f9a007c00f050204842ab801100ca01f421681ff227e10ac311802502ba059407282fb010a09e404e807f08b2118c5238c0907662c2a04ec55700fa10b4215800f050205940ff80650c46009417d83d2810b155c03e842d0c4610ac02480650b72182a03ec0650022003c140812104c6100c326863700fa17b4116816501be03943358279045214a42f08ba3010a02bc7468ed91c4e3c9c7ba8f57000606ec1cf4085801e0a040b285d280fb003c03e80850a6610741148326810b18dc03285570852085487781a480fb03940074065801e01941c9842b0b6a01d607281f080cb059400782810aae0194216807500fa070c26483ba80fb01940f481ff02ca155c216842b0722003c31180f900ea30cc06f837f07f20fec293852d002207b414086e300fa2284113850b1d1a3b647938487204d01f62468107038e093c1d5867c80eb090c2154065834a003c2ab816500ca10a429a822914360cb2032c557001e0a0400881ed0c4a0e440d2814f01be03940ac837f0806084413c800704520f4c07c88a10f1a142c746901d1db2389c793805100fa0a5c0dd902519be3d5a030c28b06a20d82008c00f0022018406f808480c3003c140855700220fdc21480070cbd004600782810d41003e008855708520fdc007821d0d41) (ReplayFast.packedGroup 6 0x1abc00d40d388c2006a05ec0bd0035034635e801a81871afc00d40b78be6006a057c5ef00350276007846681371a4400d40978d82006a046c2670035022e134801a80d701ac00d406580ca006a033c6c30035018e007838680af003c538403da3ee1c7c1d58188804b003c49340238122083200ec26105ad006e00e801b0046006c292402385960d64142401b801e19ec1b4801d0776157c03e805700360a9c11c864d02ba083c0bd84f105da1dfc8ee8899219e1e5c384843705a60b0c02a82e701f203bc20f401b80ae0da403e867b073e137400d80250a1e0eec2af8185031a008c2a78163094609ec3a5813504e6068417084e7218603b4306815d0769008e0078057003a0eec2af802308f2183401e8138804719ec28783690e9a015c03e83bb0abe0ee41eb809b0045015e007805706d201f433d839f00360094287801d077607141278305070a034427983e105da159444c860100c6063416f406383962bf4213405786d201f433d80070472003c1078d4b021500f601e845105fa0154183403d8952015426940238ce6086410b401b86d219ec01e801b0102021c287818510f2008c117401b86d219ec00d803d02ba039c28783bb0abe015c1408247054208c403183d70135018e03e80250a1e0c6c031822b0ac20b6a02bc03d02ba006c150864d00da00741dd8369001e0b9c2af820f060a0bb4278817b23ba1dfc44c90cf0f2e10dc02a84fd083d00f6007815d003602bc073867b06d20094287801d077600f491283e300ae07bc138831b049e12dc2cd839d08ba149426c40578456062c141403d8cf6143c1b48081010e00f40c2822f043200a43718344807b143c0fb822f043200a402b86e30215006e0ae800f00ce00f433d8239000e05f406c80e70a1e00741dd855f06d2022c04c801b044a219c31180f30576097404683d7126e04e2046c0250a1e0e7c127408b8cf61bfa033c03d0cf608e4003815d030a00741dd80670116226c4d2408b801e0eec00e80670a7a13cc06c80e700da19ec43490fb0116130425a84a9100e046427e84d3025e31fc1e684d08117114488486890bda19da033c00f084a13641c384e10186035201ec3690cf608d410c817d04720364073806d0a1e00741dd808d0106023c0a8802900ce00f418f8879001e022c0ca84d9070e13840618ea2811714f42b3889710ea022c04b843506ae0daa04bc8f304fa0d5c17b408b85960c0c25280c307de48a2033c08306d219ec11a821902fa0364073850f08fe14842ea403d801e01b400e83bb0abe0da42a5803d09b20d741c3403d8a7a114c26084a9080e13f407c82ef01ee1292015c0cd0229008e10c8028803f0d2c1a48a08803b29a401583690cf6008c11a821904720614336839f0776157c1dc80250a1e21e400f832b00520f5c01e84790c1a0384033874d03520072033c967050e1a1201ec67b01da09bc05b80cd0d4900ae33d802306d20e7c11a850f012e039c33d802304720da41dd855f077209bc1eb850f065629a2011c00f0cf60e7c1b483bb0abe0574107850f0056039c06c8233007a018c03380970136167c04581a706c6008a045c00f0cf600ac07383bb0abe036401e806706d2057428783b9073e018c04b809b0b3e08ac107823311b60d8c09881831d7202160eb8a7280cf003c33d83690776157c0ae802b01ce00f4031822b0432083c119839f0772009428783d7049e069c033804102f201f4534406780ce0174371802900ae05e2033c58f040e0cb41d8809880c7003c1078233073e0ee426e80250a1e0244117818d030a018c083811707ae0cbc10681a70a5e026433c805d06f9018e117839f0a1e0244197820d0136019c857403d805619ec1cf8369041e1374012850f012205741dd855f063600f4587818d030a0cbc10681f50bba14bc1da8678807b29a433d850f06d2083c1dc822f043200f4826839f004a01f42f3810b00fa010410b403d83ba080a015c67b073e0da42878091077e08ac015803d01da018c071829302c6021410d4063874a082494a80630d9e06cc3118192807b00ac1df822b0cf60afc1d28a6880570efc11583690cf6143c015860d01c2009c09382bf011629a416d810f0079022e1b482190cf60e7c1dc820f0a1e022c04bc29302c60214168408b82ba0da446d808b04e20af4161810f0dc6172c0b892988117022c16980d28057003c1df822b06d2086433d839f0772083c26e80250a1e0244076802b0636027404b919b0746055c36780cd06f205841108210812f003c1dd8369041e0bb42af815d0cf6143c012802b063613c42b2889b11220efc11580ed172e02740998cad0bda0e7c1dc82e704e20b1c04b81f50526094438484bf06922b4204bc287039a236c204402b8cf603b41df822b06d20eec0ae83b9041e00ac04b815306c60fa204bc00f041e0dfc09092b31a9630e4311833503260af412a82c30e1212c41a58a5c8057003c33d80ed073e00ac09092b31a9630e419a8ca6805719ec0a9832307d20d9c01582e3012d0efe1b4809107a6148c10642e3877e0b8a1e9c67b06d20a0e14186728777059409d43b981220a8412e902905760a9a1d9c21919e10e7e05786f6873b003c30681c7034e08cc34d413b962e0e72012c025027608d21cec39307290986007826109ad0e560b282d6872705941c8c35d0651))) (q (q (ReplayFast.packedGroup 6 0x6f4045814f066500c62d387390062206c3f182c300f2014c715400b8bda36d47638d811c6607cc1464003809600240e785a7027218fc114804f0bda000c076804112b200dc40d87e300160b0c0f88c2f0162385a005c04b027208a4076863f009e17b4005900100b2036c1644059928630ba005c04b001204e411480ed0082256440c88010b4e073c23d800b006e18fc02785ed03de16fc0128281021e012425380db02023b92020c63f009e17b46308e810162162a001c04b001208ac31f8229009e05dc13580410102023c04380d9015e073c2d3864d1c623b3c762895908f603cc40c881b013e002c0538ecd20aa1fbc014891100063a4427680f50e321bf475d40418c7e09ac0258009039e169c11582290c9a013c06c816502ba38c47678c891d8a256423d80f31026206440d809f000a002c05380a31d9a42cc82a87ef1222000c7488411008201640578099076e0f04276805d0e321c7475187810df61e448aa851b023e051a02cc17701061b8a004c63f001209ac02581390456013c02c8f191c823c4410b8ef101ba02ac74c40dd81b2002202cc0e70013012c09c822b00b20024013869701c2085c0b282ad086603741e18da51b260bcc6df40dd9dde38fc1798e96801301640258139045618fc114804f001203b46548f190786036c1638f1080b3012c09c822b0c7e08a402785ed00b203b46548f1903e202c606d82c680b3012c115802708ea03840e68058815700e41e287d280b304e47898dcb1d3e391401c81db0361012e1158229009e012c77f80271dfa01646e083c308ea02c407080271dfa37041e184891e0e03cc7828e3d193e328474a84930fd6420c46e8edb0156055c92d40ab9e0e1e7422140598452012c115804f01ce3bfa025c04b0452013c72c805901ce365202cc2290096013c72c80271cae0f0c0ea89d300a20384716404b845618fc114804f0bda01640258f8707d237a42df8739021e20643c88855059a0ce2025c0ab0452016401380a101ba012c0708eac81bb08a40ea80dc8097028400285ed0452016401380e301c2012a071c22913a603760708da880b308ac114805901e63e3c115822900b2099c3c8863f04d6013c055809f0142038c16c881910aa0c4419c40ab8b4e307a02cc5a714e6013c114863f04d6038c2d3805901ce3aba02cc037045608a40bb80dd01563e841548c1f1026002c405805881e71e84133405980b2244476e8041005203d47bc86fd0d260a62071cf9101ba3ab2027c0f30236013c114863f0456038c1358e571dfa169c53980d91d59038e027822b0c7e08a407980d5089e17b41f481ef0b7e043c07680db1cbe3c0c6f6828d000a0a5a06dc0ad04b607d402d404f81e6046c071804f04923e52027c279044e036c07181051c8603946cf8297009e014c6208e50820b068c08285a714e504160d180e5044e036c07185ed1b920f1c24987eb0fc2271c10b81048347089c07181a301be3a720d1c5a701c6307c002829701be03946d940db81aa038c22785ed1d12097c2d38a73183e3b5400280db052e09ea08dc5ed06fe113c1de81f101ca046c07180f30b4a0ef40d18e5c82370ef42d280f301aa08a40d18e5f01e608ac11485a5077a046c1bf844f0bda0a44169411b9cc23c1c01b811a85a718fc164c203021d0a4614882750632071c032429185220e9c82e426b84d60b1e2df810e858731c423d40f1858600f601e83a9075603c2161c2c307d506a62df81a902e207aa161c72f12bd006e1ba801a809b013400d420b9746006a0cfc20b00350086010801a818b031400d40d781ae006a0bac175003501fe03f801a801f003c0cf40ff801e03fc00d423d847a006a15fc37100350af61af801a855b006c007834e80d301a400d40bb8176006a153c65500350a861a6801a850f003c1cc4283801e184a140c00f072d09ee362801a84eb003c1e54125801e0492139c327003509c6192801a84df003c2ce426b801e194a134c31d0035099e00d800f062d09962bf801a82bf006c007815e83a3003c0e8801a84c30bfc00d4001801e000400d41998332006a0c8c1910035072600d800f0391097e164801a84af101400d425584ae006a129c01b001e0b520cbc1970035093e0078546826f04dc00d424d8686006a123c43d0035090e156801a84670db400d4095812a006a118c4ad0035088626f801a823b003c08e421d801e290a10dca190035086624a801a835706ac00d421784ea006a0b6c16d0035084652b801a8413287c00d42079152006a102c2650035080e12f801a83eb4a8400d41ef801e0dba0f6c01b001e094a0f4c24d003507760078d4a83af003c121801a839b4a7c00d41cb939a006a058c00f0161071600d800f0439070e00792b2837749ac00d41b58036003c10241b3801e1cea0d4c1ed0035068600781e90035066e00d800f0385065600781bb0035064e00781b50035063600788f483172b2c00d418991ce006a0c1c7cb003505f633a801a82f3003c93841738a32006a0b8c01b001e4a9a0b1c00f243102b600780ac82c30f2400d415382e6006a0a8c00f033504e6358801a826b17c400d413384d6006a098c68f0035049e346801a82431adc00d41198d5a006a08bc6510035043e00787cf0035042e00784d8820f115400d40f788be006a079c6bb0035038e35a801a81ab) (ReplayFast.packedGroup 6 0x1fac2008fbf0626147a01fc03107020594094803f02d2009c15680eb086601740358ec91c22005473e8f9900a2028424981b50fce1fcc0648131047e403c0a98f6e80bb00c40b2805701f240a402e864d22921c24441872f00390176018879100ae0cec42787f30252059407c9029028207ec3c280fd007e0ab4219802702d20e042a0849900b20fd414e8e2f1b360144064835d018d0166018880d079d00fe0188381094e059401f8e0d200a39dc038806b00ca1e4402b80f9025642bc7e2829d0eda1d940528fff02b6000c323405780620e040b28c7700ab0e4416b403f800e0a0401f85830b7216fc2e190af046e056c0a9806b00fd014e254804f80621dfc2a28117038e0fcc0cb82190bda21bc47884170f2e0dfc384895f07d5010601881c708ea19740d4817280630104018834900ad01061a5803182160d74031400b8f22045c1eb8041001600c40278d431a823f0c7ec8331036a014c0488e69041e302c0c9864b03863f2c3e8840d0702055c01d8fd3214616d40758475017a062a029c7910082002c018804f07ae045c7ec8fc30662014c6a08d43030a01540eb85b5029a18f4048803b019e410202ac7910082002c02783d7022e3f640298fd7015e023c0f0405387ae07147eb81350239013e027803100161e44555815d043a0cfc17582f5175a2c4c13c818504ce0a8a027c03100160be4009815d141900c600e800b80163444018800b00930d740ef404781d6406a018c34b0017151406980310ac622648678041022e1e44005878302fa1e5c38484370aa6044c0c6400b80160a14018800b041e06b453a403194f6002e00582e50116057450784f700a5002e1a4811701a615142b1889d119e0124020879107ae001421a800b0d1203442f681e080171e441eb80d3000a045c2a28563113a233c0248435008209e4005801503c2011c0da80308093023409a8066808f2264438889710ea11d425483f30136062420c81e71c4d010602380410116013c02484f500a501260278049022e0b9c10782dd049d013e0238041009e0d1c555404f808e1e44020808b00920f5c08b80d3009e0d1c55284eb00a704c404a40478f2201241eb8117003a034c027805303be00bc173804706c1014e08b879107ae012400e80d3009e00bc1738053008e0d7414540478a8a034c2b1889b1122099438991fd1ffa1d040238fbd00aa01f4165405386ba0b92027c79101221374017849f2222154c0d980ff0342406a024c049009e1604024804f00b200bc02983510515016600e87830b021c4c119404f809200bc02780590e26077a02cc02f0092077c1b080538a8a0b9c5a9855302260c3c07b801d0ac6058444d404f8f06151408b879711f2439419480d321d647b42b184e916a6125a024c33d0083010453483051712004c53b404182ba29a42a28305060201041a58a4f043629ea020c34b141100fe0248286807705540ab81ec806f035c09c8ffe806711d40f540318b6a09ca017c369057242bc15782d0804316f40874015846a08e40038389126e005412b8e7d201a16ec08c900f0446074c5718ec9071a10cc23a80a1092601440cf87e703ca1fcc0fe837a802b08e40038b4f126e0e2411a850f002a3a2c0908119022e3a1c74685bb0bb60a940b38ae308ea0e040cf827303f233dc086836708d9005611c8007071e24dc1c4803908261bfc07080e71dae0e3424980510fd6208c3f08015204618cc0ed8078802b361c2dd801503563d5200ac1c100be08040cf9026801700140768e851c363e8c016800b002a3c6c11780030c7e405c0eb87910042401434981fb02a20602010c8891fd9005670d800704563dcc052828f0fd61f9c411909d033a00ec7a6901d0bae19140f8400b9f46406c11a823d024204dc80b400581ce002c072800504720adc00382450aee24dc04e400b81ca039c742800501b23b3c004901702f2401401c89c50fd61f9c40b909d001608ac9068f1a80173e8c742822f1ee608fc45282ab0ead00262f68003012608bc31c82b5056e44640e440059f463a140028239047a406c0038121200a405c00a85bb00410016287800501b23b3a002cfd31d0a001478d896525ed001674280a11f46001c11585c1200a3dcc4e2823f0fce1fbc84e883b00762294136901d0eae07640b882b3202e050c5604003809e012c09c80090b4e073c001847d000a3a1474680271cfa05ac40990b30496085c729400580060024025804f000a00bc013800a805f013c114822b0096002400180f3000a169c0e7847d1d06210440990b3049600ba005c229045603cc01880090b4e012c0e7800308fa085c019800b02d500ce0e78e7b1c9a040c42040318012169c02581cf000611f409c804f1ce239b40138e6b02d6204c859824b1c962bfc23a83c301ce3662005c815106e002a017c2171c9d002e1b18860800b073c2d3817f10361f8c53981391d02009c73c803f01ce02fc6d040038006039c0018027009600240e785a7027217b4070800b000a17d42b6802f07861ce4717881908f6215404f814f1d7e0ce43c8806a805f000c002822901c2009c02585ed0bea08ac07980af0012073c2d38d911b5e36dc4ac8819005e41541c0871d0f2200ca002c04b027200240e78003004e038400585a708ea2bfc0188d911b5a369c4ac803708f6206404f800510aa)) (q (ReplayFast.packedGroup 6 0x5c036808f01b2298423f82f5025a188a00bc03100160014004805902ca2ab406981f10cba006c12a8fa2801300c4005800501ee005c0158009061608d411c8007003a0fa409f801903f6095200ec01700b2002411c802b008e010c01b8559003900de01880f7002e002411c80070a1e006431182250ae90076005818514c10026018802b00b203dc00b8045001200fc00e828100a600dc02a80f3009900de018804701ee08ac01b8f9f1cb23e447ad83830702029452e80b503c61f9c03d8f30806f001401880bb008e03dc1b380370702036452e81f70189014e002803101ee01641f4808b179600da004c0051f463fb480b836700123f4a01fc005002e016402281710056143c2ae879d0f420134003803f01960334056814b0052010c0c3821107d100fe018801700b203dc02281710f42013411580070c9a00ac02380ed19e200fc040822507e2188c88880f909da2972026c031005603dc00b822f000639fc80a8f150b62014c5398eca808b18d42e08054807f00c431c80f7002e00ac0b2850f02e2156401f82bf0a9e0eb40268446807f03b42878045007e08ba022c00500063f9c1b18f9a807f010c1588574805700ac45a8031002e00ac11a830d002900ae00b803f003b143c00e81090222219c065802a803b154c00e850f0aba42bc311815903fe08942228573099e491c109403f8016001402b8017003a00fc022850f0aba0a0402d90af0c46089422480d904aa475c144405b800a015c045816500b203e40188a77235629d202bc031002e059407b804500b23e8c72c8065006203dc7d185ed0ed61d8c02b9243042a26b202bc03101ee0a047c883810826082c551403f802e011428782bd007e067c1d680cb019a1114026c6e30c4501162da85bb0471005e018800b01ee016413180170d1201142f68279033e16d40b2809711a643944d28aad00ba47da022c279002e01640268225188201141168057006203dc0728308808b00c400b8059009a089462080f700ae02dc8088e7f08263ffc00383090372011409e809880af002c002805914c2293c00b804d0aba037c22384d5067a016a026c00b00621a2407b80ad009a015c53081bf0c4603940a882bb0a92162c3d782c10142113423e8d3280af00c413180f7016e404473f816502ba039420a805704622832026c03104c603dc326816502ba039406188d321ca269452f80571419005e01880f700b2157400e80df089611241d783ad07e20ffc00b864d045a09e431181af009a039407c830909da247408a8a5c802f037c22483fd07fe112c1d683af00b2005c13c800b006214cc0d7862302ca039407c812300d2298448e8a5f031e46ac52e401781be1124299852108960e842678279001600c42f68059007e09c42598165002e2ab455389a510d60cda026c4e3099e16d4026405d8bb606440ad82790f3501661a5800480af00c407b80b700e6384a02ac0310016001407b8239045e18fc00181d704aa3e6a029c0cd0af61b3c0fd404f87fe1752024c2390a1e01ac15f8555034e0192011c3d10061003e11c822f0c7e143c2ae800f04d606a407680cb019a008c08a81dc808f00c400280f7026602dc7cd403f8c520af200ec4d51271006600e8005006200641b382b501d1006601f8018803b007472c40238ab242bc10981fa80170594005879104c1002e3c8806b000a011c3c8800b021e18ec19881b5032a0a4c01140478062001400a80eb02e62c5a005c0310082002c08b82030092409c00280310016012419880470b7616dc19040478062005408b902301aa011a024c5b50b7a0522020ca69000900fe0188e6d08263f7a01ec24d006100d60758074804b00c4069853d038e0e9c16281b70d1200f200ec0311a063e72002c15d0009005e31a872b02b5001600282f706ba09f2002c03102ca00140698054800b00740028353050900160188165003a0e5427b924f113a233c44b887509f200142ac80170122051401a802701ce11d4254812708d20a9c1d08125004a0a1423280f10682082432681e8806b059400281fb003a0e5427c8017004a071c01f84a9006a036404183b30dc500fe01884f7249e226c87d889710ea14f40938469054e03041d084c5025e09d4131803d8bda088201ac1c703f602442ac86050cba0eac1d4803d0ebe1d8c0b1851504d20e2c17d822901d900960188165000a0514048801d072a13dc927889b11221564032831505ca08ec384820d0e7e000c3aa401d872600c46888005002e14f41ad835d06aa07ec07c80ef05ce090c14f830306c2077c65f81c70e12097412888fd07561552002c035003a00d40b2806b000a009400b827f0082014a01ac031002e059401281c700d600142408117009e128423a865d0352406a00ec16500d60014012801706ba0e6c020804f0995005e00b803f02ca007425b80258062002c0bd401d8062005c0b2803f004a0da40d28181003a1c2429e81cb00920b92012c017007e059403280350aa20444012836904d100fe145835d06c100d60b2817500c207ea00bc03102ca129c1c0801701ce036400282831d8a01ac7ef8e7701421e4402b80350539005e0b2803f04c2005c02b806501f207ec814878502820164397914880b300c407e80f90702150425384990c9a18d43d08059050209641bb83f51c0602d4039806f0256) (q (ReplayFast.packedGroup 5 0x2aaa005c0070276001401f804323aa131c1674009800e007402c813b006e29ec02182f0800f113c015803500122a7c0098c06800b0574002400182ca001c075800701ce01ac0058007004e00340218001002a28543268182800f001c00c8009000e000400d804d008d001e1ae8165000200cc00b8043165e2274467800700221934029800e802300240b2801700020074013815d004a0154008827902d2001c010868a800f0594000801702ba009402a801104f21bfa000c1650002007c01480eb01be03940358e851d9e386c016805109261fac40b87e1009e3f4c017901f05523c6c0cd80070091000600580310c9a007c01480010bda019c46990e5007a003600b8023003100060188045004e03840738021045e074431c80010b82012c01c8c4f1c5a395c6ca8e55007602a41b9829500a205bc02b8e35105a420c3f0800d04ee03ec03b4039808a03840738031004e00840e88639009608bc01c8eb91d6a36a475483d70cde071c1208ea0807300c4022802701c2039c01081d100721f9c84e805700d63d7a02bc62b134100e60508493016a00e46f3404b9eba3ac472d8deb01723e9a010c63f0456012c0eb80211d62396c0428f00808b00c400f80291f460f5c022863f0096075c7cd40458e9e342468381b504a608bc00385c11f2200ec1748edd056601147d0403180d60052014c02b006a00a200fc4750011005600a8030800b007c002405585420012029c1990009002e002800b04a9013e0598004809b002c1034049926e00c2023c4510061011600584e48027004c01840438a7a00c201fc2f9000900de1b28004806b041c018403381ee00c2015c0d3006100a60058c08804b002c5084023868e001200ec08b0009006e0058b828033002c5c5401780162ab2008c00b14c1003e0058aa08013003c06f8031000a002c004816500b2004455680d3001e098c162868902ba03941268a11113a09e427b88cf14c200940dd8ab28023005c0078009074e004413a830f01be11fc311815103ba06fa008c00f01be004200bc00f01be003c00480350023003c13c800902da0b12007c03100160014004816500b2004400c8aad01a608e4117800f02be000c00b85b5011e3e6c0998a6080330014008850f0012059402c8559001e00640478083011203642ba847f01f20ffc08a802901ea01240118a2d02661c2452f88d114b900660088239045e143c07680cb019a15ec37181fa8023143c00480110ab209bc00c80ed03e2197406580cd0b76071c37186230aea00cc0c3820480331564004804301060364027847e802300c40058005001205941d38059155a14f400380111422) (ReplayFast.packedGroup 1 0xb2804106d20004001829b00c9000e000829b0002001410f864d03021c240fd80f90122051400380090016003427b824700060832006cb8906ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31593 : (runProg 6 (evenMask 217) (s31593,get4 s31593 0) p31593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h63 h64 h70 h78 h79 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7819,(R u1 Z3 1)⟩,⟨Z1034,(R Z4895 u8 8),Z1034,Z1034⟩,⟨Z1939,Z5826,Z1939,Z1939⟩,⟨Z2654,(R Z6847 u64 64),Z2654,Z2654⟩⟩,⟨⟨Z173,Z3707,Z173,Z173⟩,⟨Z1243,(R Z5248 u79 79),Z1243,Z1243⟩,⟨Z2089,Z6126,Z2089,Z2089⟩,⟨Z2783,(R Z7024 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3885,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),Z5386,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2270 107),(R Z6458 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2921 113),Z7429,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4748 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1742,(R Z5568 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3111 45),Z7647,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z7843,(R u65 Z28 65)⟩,⟨(R Z1091 u87 87),(R Z4969 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1981,Z5984,Z1981,Z1981⟩,⟨Z2676,(R Z6877 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1286 90),(R Z5296 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6304,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7083,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4200 u79 79) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u31 Z1477 31),(R (R Z5426 u22 22) u87 87),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2975,(R Z7482 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z962,(R Z4788 u8 8),Z962,Z962⟩,⟨Z1784,Z5669,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z6728 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,Z7676,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,Z5019,Z1152,Z1152⟩,⟨Z2032,(R Z6036 u70 70),Z2032,Z2032⟩,⟨(R u113 Z2718 113),(R Z6940 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5325 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2214 43),(R Z6366 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2865 u64 64),(R Z7141 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z618,(R Z4340 u22 22),Z618,Z618⟩,⟨(R u63 (R u31 Z1576 31) 63),(R Z5486 u22 22),(R u63 (R u31 Z1576 31) 63),(R u63 (R u31 Z1576 31) 63)⟩,⟨(R u45 Z2334 45),(R Z6566 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3009 43),Z7528,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z995,(R (R Z4820 u8 8) u87 87),Z995,Z995⟩,⟨Z1851,Z5750,Z1851,Z1851⟩,⟨(R u113 Z2555 113),Z6781,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3313 u127 127),(R Z7737 u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u31 Z1168 31),(R Z5206 u79 79),(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨Z2063,(R Z6078 u70 70),Z2063,Z2063⟩,⟨Z2764,(R (R Z6981 u64 64) u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z388 80),Z3854,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1410,Z5365,Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z6414 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2881,(R Z7261 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4564,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u31 Z1626 31),(R Z5540 u87 87),(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6630,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3087,Z7583,Z3087,Z3087⟩⟩,⟨⟨Z1017,(R Z4856 u8 8),Z1017,Z1017⟩,⟨Z1881,Z5775,Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z6813,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3353,(R Z7777 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3437,Z7825,(R u1 Z11 1)⟩,⟨Z1038,(R (R Z4923 u79 79) u87 87),Z1038,Z1038⟩,⟨Z1953,Z5845,Z1953,Z1953⟩,⟨Z2662,(R Z6852 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z180,Z3713,Z180,Z180⟩,⟨(R Z1249 u87 87),(R Z5264 u79 79),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2093,Z6145,Z2093,Z2093⟩,⟨Z2787,(R Z7031 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3996 u8 8) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1449,Z5395,Z1449,Z1449⟩,⟨(R u107 Z2274 107),Z6472,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2946,Z7448,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z923 90),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1753,(R Z5578 u87 87),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R Z6706 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3139 109),(R Z7655 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z7851 u64 64),(R u65 Z34 65)⟩,⟨Z1125,Z4991,Z1125,Z1125⟩,⟨(R Z1991 u70 70),(R Z5994 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2680,(R Z6883 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1306,(R Z5303 u79 79),Z1306,Z1306⟩,⟨Z2175,Z6326,Z2175,Z2175⟩,⟨Z2841,Z7095,Z2841,Z2841⟩⟩,⟨⟨Z565,(R Z4214 u79 79),Z565,Z565⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5446 u22 22),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),(R Z6536 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2982 90),(R Z7488 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z982,(R Z4796 u8 8),Z982,Z982⟩,⟨(R u107 Z1818 107),Z5685,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z6736,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u94 94),(R Z7681 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u31 Z1156 31),Z5042,(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2046,(R Z6050 u70 70),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z6949 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3823,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u31 Z1361 31),(R Z5331 u87 87),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6384,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2869,(R Z7157 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z639 u14 14),(R Z4388 u87 87),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u63 (R u31 Z1581 31) 63),(R Z5521 u87 87),(R u63 (R u31 Z1581 31) 63),(R u63 (R u31 Z1581 31) 63)⟩,⟨(R u109 Z2357 109),(R Z6578 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3035 107),(R Z7551 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z999,(R (R Z4824 u8 8) u87 87),Z999,Z999⟩,⟨Z1858,Z5758,Z1858,Z1858⟩,⟨Z2575,Z6789,Z2575,Z2575⟩,⟨Z3317,Z7750,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,(R (R Z5223 u79 79) u87 87),Z1210,Z1210⟩,⟨(R Z2075 u8 8),(R Z6086 u70 70),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2771,(R (R Z7000 u64 64) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z398,Z3861,Z398,Z398⟩,⟨Z1418,Z5370,Z1418,Z1418⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨Z2885,(R Z7292 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),Z4580,(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨(R u80 Z1668 80),(R Z5545 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6650 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3093,(R (R Z7604 u64 64) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z1021,(R Z4866 u8 8),Z1021,Z1021⟩,⟨Z1886,Z5780,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,(R Z7783 u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7833,(R u65 Z20 65)⟩,⟨(R Z1063 u22 22),(R Z4935 u79 79),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1961,(R Z5954 u70 70),Z1961,Z1961⟩,⟨Z2667,(R Z6868 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z187,Z3735,Z187,Z187⟩,⟨Z1254,(R Z5271 u79 79),Z1254,Z1254⟩,⟨Z2099,(R Z6168 u64 64),Z2099,Z2099⟩,⟨Z2797,Z7047,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z503 78),(R Z4032 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1453 90),Z5408,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2294,Z6484,Z2294,Z2294⟩,⟨Z2957,Z7468,Z2957,Z2957⟩⟩,⟨⟨Z932,(R (R Z4775 u8 8) u79 79),Z932,Z932⟩,⟨Z1768,Z5655,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6713 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,Z7667,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u94 94),Z4999,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1995 u70 70),Z6008,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6895 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),(R Z5308 u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,(R Z6348 u64 64),Z2201,Z2201⟩,⟨Z2847,Z7113,Z2847,Z2847⟩⟩,⟨⟨(R Z588 u16 16),(R Z4228 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1523,(R Z5459 u22 22),Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2987 90),Z7506,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z986,(R (R Z4805 u8 8) u22 22),Z986,Z986⟩,⟨(R u107 Z1830 107),Z5708,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3301,(R Z7686 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R Z5196 u79 79),Z1160,Z1160⟩,⟨Z2050,(R Z6058 u70 70),Z2050,Z2050⟩,⟨Z2748,(R Z6955 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z349 u87 87),Z3830,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1384,(R Z5337 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2229 107),Z6394,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2873,Z7164,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z663 109),(R Z4412 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u31 Z1586 31),(R Z5527 u87 87),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u109 Z2361 109),(R Z6586 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,Z7558,Z3056,Z3056⟩⟩,⟨⟨Z1003,(R Z4844 u8 8),Z1003,Z1003⟩,⟨Z1869,Z5763,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6796,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3321,Z7756,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z156,Z3672,Z156,Z156⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5227 u79 79) u87 87),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2080,(R Z6096 u70 70),Z2080,Z2080⟩,⟨Z2775,(R (R Z7006 u70 70) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,Z5376,Z1422,Z1422⟩,⟨(R u43 Z2246 43),Z6440,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2889,Z7405,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5549 u87 87),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3099,Z7618,Z3099,Z3099⟩⟩,⟨⟨Z1026,(R Z4876 u8 8),Z1026,Z1026⟩,⟨Z1890,Z5786,Z1890,Z1890⟩,⟨Z2646,Z6833,Z2646,Z2646⟩,⟨Z3380,(R Z7788 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7837,(R u65 Z24 65)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨Z2671,Z6872,Z2671,Z2671⟩⟩,⟨⟨Z191,Z3759,Z191,Z191⟩,⟨(R Z1279 u26 26),(R Z5275 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6296,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,Z7076,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),(R Z4044 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,(R (R Z5420 u22 22) u87 87),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z6492 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2970 u26 26),Z7476,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z957,(R (R Z4781 u8 8) u79 79),Z957,Z957⟩,⟨Z1779,Z5664,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3181 u64 64),(R Z7672 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5014,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2018 u47 47),Z6020,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2708 113),(R Z6910 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3800,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1349 90),(R Z5319 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,Z6356,Z2205,Z2205⟩,⟨Z2856,(R Z7117 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z602 80),(R Z4244 u79 79),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5482 u22 22),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2328 109),Z6558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u90 Z2991 90),(R Z7511 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z991,(R (R Z4814 u8 8) u87 87),Z991,Z991⟩,⟨Z1841,Z5713,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3307,(R Z7722 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R Z5200 u79 79),Z1164,Z1164⟩,⟨Z2055,(R (R Z6066 u70 70) u94 94),Z2055,Z2055⟩,⟨(R Z2757 u22 22),(R Z6976 u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u80 Z384 80),Z3843,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1401,Z5358,Z1401,Z1401⟩,⟨(R u107 Z2234 107),Z6404,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2877,(R Z7171 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4475,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u63 (R u31 Z1590 31) 63),(R Z5533 u87 87),(R u63 (R u31 Z1590 31) 63),(R u63 (R u31 Z1590 31) 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6594 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3075 u64 64),Z7568,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1007,(R Z4849 u8 8),Z1007,Z1007⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R Z6805 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,(R Z7765 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3684,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1239,(R (R Z5231 u79 79) u87 87),Z1239,Z1239⟩,⟨Z2085,Z6116,Z2085,Z2085⟩,⟨Z2779,(R Z7019 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨Z1432,Z5380,Z1432,Z1432⟩,⟨(R u43 Z2250 43),Z6450,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2893,(R Z7410 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5562 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6680,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3103,Z7637,Z3103,Z3103⟩⟩,⟨⟨Z1030,(R Z4881 u8 8),Z1030,Z1030⟩,⟨(R u109 Z1924 109),Z5794,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,Z6843,Z2650,Z2650⟩,⟨Z3390,(R (R Z7793 u64 64) u94 94),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7820,(R u1 Z4 1)⟩,⟨Z1035,(R Z4896 u8 8),Z1035,Z1035⟩,⟨Z1943,Z5830,Z1943,Z1943⟩,⟨Z2659,(R Z6849 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z174,Z3708,Z174,Z174⟩,⟨Z1245,(R Z5254 u79 79),Z1245,Z1245⟩,⟨Z2090,Z6132,Z2090,Z2090⟩,⟨Z2784,(R Z7025 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z3974 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5387,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2271 107),(R Z6460 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2928 113),Z7431,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4749 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1744,(R Z5570 u87 87),Z1744,Z1744⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3115 45),Z7649,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7845 u64 64),(R u65 Z29 65)⟩,⟨Z1093,(R Z4973 u87 87),Z1093,Z1093⟩,⟨Z1983,Z5986,Z1983,Z1983⟩,⟨Z2677,Z6878,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z199 1),Z3764,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1287 90),(R Z5298 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6312,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),Z7089,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4206 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1509,(R (R Z5427 u22 22) u87 87),Z1509,Z1509⟩,⟨(R u109 Z2316 109),Z6522,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2976 90),Z7483,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z970,(R Z4789 u8 8),Z970,Z970⟩,⟨(R u43 Z1789 43),Z5670,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,(R Z7677 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u31 Z1153 31),Z5031,(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨Z2038,(R Z6044 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z6942 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,Z3816,Z320,Z320⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5328 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2222 43),(R Z6368 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2866 u64 64),(R (R Z7144 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4355 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u31 Z1578 31),(R Z5495 u22 22),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u45 Z2335 45),(R Z6568 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7530 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z996,(R (R Z4821 u8 8) u87 87),Z996,Z996⟩,⟨Z1853,Z5753,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6783,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3314 u127 127),(R (R Z7740 u64 64) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1201,Z1201⟩,⟨Z2066,(R Z6080 u70 70),Z2066,Z2066⟩,⟨Z2768,(R Z6994 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z389,Z3858,Z389,Z389⟩,⟨(R Z1411 u95 95),Z5366,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2239 107),(R Z6416 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2882,(R (R Z7264 u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4566,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u31 Z1627 31),(R Z5542 u87 87),(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6634,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3089,Z7584,Z3089,Z3089⟩⟩,⟨⟨Z1018,(R Z4859 u8 8),Z1018,Z1018⟩,⟨Z1882,Z5776,Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6819,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3357,(R Z7778 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨Z1040,(R Z4927 u79 79),Z1040,Z1040⟩,⟨Z1955,Z5854,Z1955,Z1955⟩,⟨Z2663,(R (R Z6855 u64 64) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z182,Z3716,Z182,Z182⟩,⟨(R Z1250 u87 87),(R Z5268 u79 79),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2094,Z6152,Z2094,Z2094⟩,⟨Z2794,(R (R Z7033 u64 64) u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4012 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1450 90),Z5398,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),Z6476,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2947,(R Z7452 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4772 u8 8) u79 79),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1754,(R Z5579 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6708 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3141 109),(R Z7656 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z1128,Z4992,Z1128,Z1128⟩,⟨(R Z1992 u70 70),(R Z5996 u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2681,(R Z6887 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1335 90),(R Z5304 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2176,Z6328,Z2176,Z2176⟩,⟨Z2843,Z7108,Z2843,Z2843⟩⟩,⟨⟨Z579,(R Z4216 u79 79),Z579,Z579⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5451 u22 22),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),Z6542,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2983,(R Z7500 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R Z983 u87 87),(R Z4797 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1819 107),Z5696,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6738,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3209 u94 94),Z7682,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 Z1157 31),Z5044,(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z2047,(R Z6052 u70 70),Z2047,Z2047⟩,⟨Z2731,(R (R Z6950 u70 70) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z330,Z3825,Z330,Z330⟩,⟨Z1362,(R Z5334 u87 87),Z1362,Z1362⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,Z7158,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4392 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 (R u31 Z1582 31) 63),(R Z5522 u87 87),(R u63 (R u31 Z1582 31) 63),(R u63 (R u31 Z1582 31) 63)⟩,⟨(R u109 Z2358 109),(R Z6580 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3041 107),Z7552,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1000,(R Z4838 u8 8),Z1000,Z1000⟩,⟨Z1862,Z5759,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6790,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,(R Z7753 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨Z1219,(R (R Z5224 u79 79) u87 87),Z1219,Z1219⟩,⟨Z2076,(R Z6088 u70 70),Z2076,Z2076⟩,⟨Z2772,(R (R Z7002 u70 70) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z399 80),Z3863,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1419,Z5371,Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z6432,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2886,Z7399,Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4582,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,(R Z5546 u87 87),Z1669,Z1669⟩,⟨(R u80 Z2480 80),Z6654,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3095,Z7612,Z3095,Z3095⟩⟩,⟨⟨Z1022,(R Z4868 u8 8),Z1022,Z1022⟩,⟨Z1887,Z5781,Z1887,Z1887⟩,⟨Z2626,Z6824,Z2626,Z2626⟩,⟨Z3375,(R Z7784 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7834,(R u65 Z21 65)⟩,⟨(R Z1064 u22 22),Z4940,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1962,(R Z5956 u70 70),Z1962,Z1962⟩,⟨Z2668,Z6869,Z2668,Z2668⟩⟩,⟨⟨Z188,Z3737,Z188,Z188⟩,⟨(R Z1275 u26 26),(R Z5272 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2100,Z6180,Z2100,Z2100⟩,⟨(R u63 Z2807 63),Z7068,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4036 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1454 90),Z5409,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2299 45),Z6486,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2958,Z7471,Z2958,Z2958⟩⟩,⟨⟨Z936,(R (R Z4778 u8 8) u79 79),Z936,Z936⟩,⟨Z1769,Z5657,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6716 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3165,Z7668,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u70 70),Z5000,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z6898 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3795,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1342 90),(R Z5310 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z2850,Z7114,Z2850,Z2850⟩⟩,⟨⟨(R Z590 u16 16),(R Z4232 u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5461 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2988 90),Z7507,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4806 u8 8) u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,Z5709,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6744,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3303,(R Z7687 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z5197 u79 79),Z1161,Z1161⟩,⟨Z2051,(R Z6060 u70 70),Z2051,Z2051⟩,⟨Z2751,(R (R Z6958 u64 64) u70 70),Z2751,Z2751⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3831,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1388,(R Z5338 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6396,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,(R Z7166 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u109 Z664 109),(R Z4414 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 (R u31 Z1587 31) 63),(R Z5528 u87 87),(R u63 (R u31 Z1587 31) 63),(R u63 (R u31 Z1587 31) 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6588 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3067,Z7561,Z3067,Z3067⟩⟩,⟨⟨Z1004,(R Z4845 u8 8),Z1004,Z1004⟩,⟨Z1870,Z5764,Z1870,Z1870⟩,⟨(R u49 Z2587 49),Z6800,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3322,(R Z7758 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z5228 u79 79) u87 87),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2081,(R (R Z6098 u64 64) u70 70),Z2081,Z2081⟩,⟨Z2776,(R (R Z7007 u70 70) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z417 1),Z3874,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1423,Z5377,Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z6442,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2890,Z7406,Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4624,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5551 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6672 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3100,(R Z7622 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z1027,(R Z4877 u8 8),Z1027,Z1027⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R Z6839 u94 94),Z2647,Z2647⟩,⟨Z3382,(R (R Z7790 u64 64) u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7839 u64 64),(R u65 Z25 65)⟩,⟨Z1077,(R Z4954 u22 22),Z1077,Z1077⟩,⟨Z1970,Z5976,Z1970,Z1970⟩,⟨Z2672,(R Z6873 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z192,Z3760,Z192,Z192⟩,⟨(R u90 Z1281 90),(R Z5277 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6298,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2834 u127 127),Z7077,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4056 u79 79),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u31 Z1467 31),(R (R Z5421 u22 22) u87 87),(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6494,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z2971 u26 26),(R Z7478 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z958,(R (R Z4782 u8 8) u79 79),Z958,Z958⟩,⟨Z1780,Z5665,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6724 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3182 u64 64),Z7673,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,Z5015,Z1149,Z1149⟩,⟨(R Z2020 u47 47),Z6022,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2712 113),(R Z6932 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3810,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1353 90),(R Z5321 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,Z6358,Z2206,Z2206⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨Z605,(R Z4248 u79 79),Z605,Z605⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5483 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2330 45),Z6560,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2992 90),Z7525,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z992,(R (R Z4815 u8 8) u87 87),Z992,Z992⟩,⟨Z1847,Z5715,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6754,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3308,(R Z7729 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u31 Z1165 31),(R Z5201 u79 79),(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2057,(R (R Z6068 u70 70) u94 94),Z2057,Z2057⟩,⟨(R Z2758 u22 22),(R Z6977 u70 70),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z385,Z3845,Z385,Z385⟩,⟨(R Z1407 u95 95),Z5360,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2235 107),Z6406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2878,Z7190,Z2878,Z2878⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4514,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u31 Z1591 31) 63),(R Z5536 u87 87),(R u63 (R u31 Z1591 31) 63),(R u63 (R u31 Z1591 31) 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3077 u64 64),Z7572,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1008,(R Z4851 u8 8),Z1008,Z1008⟩,⟨Z1878,Z5769,Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z6808,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,(R Z7767 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z165,Z3690,Z165,Z165⟩,⟨Z1240,(R (R Z5232 u79 79) u87 87),Z1240,Z1240⟩,⟨Z2086,Z6118,Z2086,Z2086⟩,⟨Z2780,(R Z7020 u70 70),Z2780,Z2780⟩⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,⟨Z1433,Z5382,Z1433,Z1433⟩,⟨(R u43 Z2251 43),Z6452,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u49 Z2895 49),Z7424,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,(R Z4740 u8 8),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5564 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6682,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3104,(R Z7642 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z1031,(R Z4889 u8 8),Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z5798,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,Z6844,Z2651,Z2651⟩,⟨Z3412,(R (R Z7795 u64 64) u94 94),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7822 u64 64),(R u1 Z8 1)⟩,⟨Z1036,(R Z4899 u8 8),Z1036,Z1036⟩,⟨Z1949,Z5839,Z1949,Z1949⟩,⟨Z2660,(R Z6850 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z176,Z3710,Z176,Z176⟩,⟨Z1246,(R Z5258 u79 79),Z1246,Z1246⟩,⟨Z2091,(R Z6134 u94 94),Z2091,Z2091⟩,⟨Z2785,(R (R Z7026 u64 64) u70 70),Z2785,Z2785⟩⟩,⟨⟨(R u90 Z488 90),(R Z3976 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1443 90),Z5392,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2272 107),Z6466,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2930 113),Z7432,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4768 u8 8) u79 79),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1745,(R Z5573 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2507 113),(R Z6698 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7651 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7847 u64 64),(R u65 Z30 65)⟩,⟨(R Z1094 u87 87),(R Z4974 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1986,Z5990,Z1986,Z1986⟩,⟨Z2678,(R Z6880 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R Z5300 u79 79),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7091,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4208 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,(R (R Z5429 u22 22) u87 87),Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z6526,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2978,(R Z7485 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z971,(R Z4792 u8 8),Z971,Z971⟩,⟨Z1807,Z5672,Z1807,Z1807⟩,⟨(R u49 Z2525 49),Z6733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u94 94),Z7678,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,Z5034,Z1154,Z1154⟩,⟨Z2043,(R Z6046 u70 70),Z2043,Z2043⟩,⟨(R u113 Z2720 113),(R Z6943 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3817,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5329 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2223 43),Z6374,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2867,Z7152,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z633 45),(R Z4380 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 (R u31 Z1579 31) 63),(R Z5499 u22 22),(R u63 (R u31 Z1579 31) 63),(R u63 (R u31 Z1579 31) 63)⟩,⟨(R u45 Z2337 45),(R Z6574 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3028 107),(R Z7535 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z997,(R (R Z4822 u8 8) u87 87),Z997,Z997⟩,⟨Z1854,Z5755,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6787,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3315 u127 127),Z7748,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,(R (R Z5212 u22 22) u79 79),Z1206,Z1206⟩,⟨(R Z2072 u8 8),(R Z6082 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2769,(R Z6995 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z396 80),Z3859,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1412 u95 95),Z5367,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2883,Z7280,Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4568,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u31 Z1630 31),(R Z5543 u87 87),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6638,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3091,(R Z7587 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z1019,(R Z4861 u8 8),Z1019,Z1019⟩,⟨Z1884,Z5777,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z6820 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,(R (R Z7781 u64 64) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3447,(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨Z1041,(R Z4932 u79 79),Z1041,Z1041⟩,⟨Z1956,Z5857,Z1956,Z1956⟩,⟨Z2664,Z6863,Z2664,Z2664⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨(R Z1251 u87 87),(R Z5269 u79 79),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2096,Z6154,Z2096,Z2096⟩,⟨(R u63 Z2795 63),(R (R Z7035 u64 64) u70 70),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4020 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1451 90),Z5399,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z6478,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2949,(R Z7457 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4773 u8 8) u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1755,(R Z5582 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6710 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),(R Z7657 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,Z4996,Z1134,Z1134⟩,⟨(R Z1993 u70 70),Z6002,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2682 49),(R Z6889 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1336 90),(R Z5305 u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2177,Z6332,Z2177,Z2177⟩,⟨Z2844,Z7111,Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),(R Z4220 u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5455 u22 22),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z6546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2984,Z7502,Z2984,Z2984⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z4799 u8 8) u22 22) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1827 107),Z5699,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z6739 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3210 u94 94),(R Z7684 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3585,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1158,Z5048,Z1158,Z1158⟩,⟨Z2048,(R Z6054 u70 70),Z2048,Z2048⟩,⟨Z2734,(R Z6952 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨(R u31 Z1365 31),(R Z5335 u87 87),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u107 Z2227 107),Z6388,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2871,Z7161,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4400 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u31 Z1584 31),(R Z5525 u87 87),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6582 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3045 107),(R Z7556 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1001,(R Z4839 u8 8),Z1001,Z1001⟩,⟨Z1863,Z5761,Z1863,Z1863⟩,⟨(R u49 Z2577 49),(R Z6792 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3660,Z141,Z141⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5225 u79 79) u87 87),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2078,(R Z6092 u70 70),Z2078,Z2078⟩,⟨Z2773,(R (R Z7003 u70 70) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z402 u70 70),Z3866,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1420,Z5374,Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z6434,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2887,Z7401,Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4589,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1670 80),(R Z5547 u87 87),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u80 Z2481 80),Z6656,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3096,Z7613,Z3096,Z3096⟩⟩,⟨⟨Z1024,(R Z4871 u8 8),Z1024,Z1024⟩,⟨Z1888,Z5783,Z1888,Z1888⟩,⟨Z2628,Z6826,Z2628,Z2628⟩,⟨Z3376,(R (R Z7786 u64 64) u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7835,(R u65 Z22 65)⟩,⟨(R Z1065 u22 22),Z4942,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨Z2669,Z6870,Z2669,Z2669⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨(R Z1276 u26 26),(R Z5273 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2101,Z6182,Z2101,Z2101⟩,⟨Z2810,Z7070,Z2810,Z2810⟩⟩,⟨⟨(R u90 Z505 90),(R Z4040 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1457,Z5413,Z1457,Z1457⟩,⟨(R u45 Z2306 45),Z6488,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2960,Z7474,Z2960,Z2960⟩⟩,⟨⟨Z941,(R (R Z4779 u8 8) u79 79),Z941,Z941⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6719 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3176,Z7669,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5002,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2006,Z6014,Z2006,Z2006⟩,⟨(R u49 Z2699 49),(R Z6905 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3797,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1347 90),(R (R Z5313 u22 22) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,Z6352,Z2203,Z2203⟩,⟨Z2852,Z7115,Z2852,Z2852⟩⟩,⟨⟨(R Z591 u16 16),(R Z4236 u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5473 u22 22),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2989,Z7508,Z2989,Z2989⟩⟩,⟨⟨Z989,(R (R Z4808 u8 8) u22 22),Z989,Z989⟩,⟨Z1837,Z5710,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6745,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3304,(R Z7701 u94 94),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u31 Z1162 31),(R Z5198 u79 79),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2052,(R Z6062 u70 70),Z2052,Z2052⟩,⟨Z2755,(R Z6959 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3837,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R Z6400 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2875,Z7167,Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4416 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u63 (R u31 Z1588 31) 63),(R Z5530 u87 87),(R u63 (R u31 Z1588 31) 63),(R u63 (R u31 Z1588 31) 63)⟩,⟨(R u109 Z2363 109),(R Z6590 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3073 u64 64),(R Z7563 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1005,(R Z4846 u8 8),Z1005,Z1005⟩,⟨Z1875,Z5765,Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z6801,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3324,Z7760,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3680,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5229 u79 79) u87 87),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2082,(R (R Z6100 u64 64) u70 70),Z2082,Z2082⟩,⟨Z2777,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,Z5378,Z1430,Z1430⟩,⟨(R u43 Z2248 43),(R Z6446 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2891,Z7407,Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4734 u8 8) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5559 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3101,(R Z7631 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z1028,(R Z4878 u8 8),Z1028,Z1028⟩,⟨(R u45 Z1899 45),Z5792,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2648,Z6841,Z2648,Z2648⟩,⟨Z3384,(R Z7791 u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7841 u64 64),(R u65 Z26 65)⟩,⟨(R Z1089 u87 87),(R Z4962 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨Z2673,Z6874,Z2673,Z2673⟩⟩,⟨⟨Z193,Z3761,Z193,Z193⟩,⟨(R u90 Z1283 90),(R Z5286 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6300,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7078,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4190 u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u31 Z1468 31),(R (R Z5422 u22 22) u87 87),(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R u109 Z2313 109),Z6506,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2972 u26 26),Z7479,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z959,(R (R Z4784 u8 8) u22 22),Z959,Z959⟩,⟨Z1781,Z5666,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z6725 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3186,Z7674,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 Z1150 31),Z5017,(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨(R Z2021 u47 47),(R Z6028 u64 64),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2713 113),(R Z6934 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3811,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5323 u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2212 43),Z6362,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),(R Z7136 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4273,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u31 Z1574 31),(R Z5484 u22 22),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u45 Z2331 45),Z6562,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2993,Z7526,Z2993,Z2993⟩⟩,⟨⟨Z993,(R (R Z4816 u8 8) u87 87),Z993,Z993⟩,⟨Z1849,Z5747,Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z6758,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3311 u127 127),(R Z7732 u64 64),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u31 Z1166 31),(R Z5202 u79 79),(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨Z2060,(R Z6074 u70 70),Z2060,Z2060⟩,⟨(R Z2759 u22 22),(R Z6978 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z386,Z3847,Z386,Z386⟩,⟨(R Z1408 u95 95),Z5361,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2236 107),Z6410,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2879,Z7232,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4516,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R u63 (R u31 Z1592 31) 63),(R Z5537 u87 87),(R u63 (R u31 Z1592 31) 63),(R u63 (R u31 Z1592 31) 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3078 u64 64),Z7573,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1009,(R Z4854 u8 8),Z1009,Z1009⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z6811,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,(R Z7768 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3691,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1241,(R (R Z5233 u79 79) u87 87),Z1241,Z1241⟩,⟨Z2087,Z6120,Z2087,Z2087⟩,⟨Z2781,(R (R Z7021 u64 64) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,⟨(R Z1435 u26 26),Z5383,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2252 43),Z6454,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u49 Z2902 49),Z7427,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4741 u8 8),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5566 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6688 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R Z7643 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1032,(R Z4892 u8 8),Z1032,Z1032⟩,⟨(R u109 Z1930 109),Z5809,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,Z6845,Z2652,Z2652⟩,⟨Z3413,(R (R Z7796 u64 64) u94 94),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7824,(R u1 Z9 1)⟩,⟨Z1037,(R Z4921 u79 79),Z1037,Z1037⟩,⟨Z1950,Z5844,Z1950,Z1950⟩,⟨Z2661,(R Z6851 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z179,Z3712,Z179,Z179⟩,⟨(R Z1248 u87 87),(R Z5263 u79 79),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2092,(R Z6136 u94 94),Z2092,Z2092⟩,⟨Z2786,(R (R Z7030 u64 64) u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z3984 u8 8) u79 79),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1446,Z5394,Z1446,Z1446⟩,⟨(R u107 Z2273 107),Z6470,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,(R Z7433 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z921,(R (R (R Z4769 u8 8) u22 22) u79 79),Z921,Z921⟩,⟨Z1749,(R Z5577 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z6700 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3137 109),(R Z7654 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7850 u64 64),(R u65 Z32 65)⟩,⟨Z1122,(R Z4977 u87 87),Z1122,Z1122⟩,⟨Z1990,Z5992,Z1990,Z1990⟩,⟨Z2679,(R Z6882 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1293,(R Z5301 u79 79),Z1293,Z1293⟩,⟨Z2155,Z6324,Z2155,Z2155⟩,⟨Z2840,(R Z7094 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z558 107),(R Z4212 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5443 u22 22),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),(R Z6534 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2979 90),(R Z7487 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z972,(R Z4794 u8 8),Z972,Z972⟩,⟨(R u107 Z1815 107),Z5682,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z6734,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u94 94),Z7679,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,Z5037,Z1155,Z1155⟩,⟨Z2044,(R Z6048 u70 70),Z2044,Z2044⟩,⟨(R u113 Z2725 113),(R Z6947 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3818,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1360,(R Z5330 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z6378,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2868,Z7155,Z2868,Z2868⟩⟩,⟨⟨(R u45 Z634 45),(R Z4384 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u31 Z1580 31),(R Z5503 u22 22),(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u109 Z2356 109),(R Z6576 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3033 107),(R (R Z7538 u64 64) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z998,(R (R Z4823 u8 8) u87 87),Z998,Z998⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6788,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3316,Z7749,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1208,(R (R Z5220 u22 22) u79 79),Z1208,Z1208⟩,⟨(R Z2074 u8 8),(R Z6084 u70 70),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2770,(R Z6997 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z397 80),Z3860,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R u107 Z2241 107),Z6426,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2884,(R Z7289 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4572,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1636,(R Z5544 u87 87),Z1636,Z1636⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6646,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3092,(R Z7601 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z1020,(R Z4864 u8 8),Z1020,Z1020⟩,⟨Z1885,Z5779,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6822,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3372,(R Z7782 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7831 u64 64),(R u65 Z19 65)⟩,⟨Z1042,(R Z4934 u79 79),Z1042,Z1042⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨Z2666,Z6866,Z2666,Z2666⟩⟩,⟨⟨Z186,Z3733,Z186,Z186⟩,⟨(R Z1252 u87 87),(R Z5270 u79 79),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2097,Z6160,Z2097,Z2097⟩,⟨(R u63 Z2796 63),(R (R Z7036 u64 64) u70 70),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4024 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1452 90),Z5403,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),Z6480,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2952,(R (R Z7460 u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4774 u8 8) u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1756,Z5653,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6712 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),(R (R Z7659 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4997,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1994 u70 70),Z6006,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2686 49),(R Z6894 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1337 90),(R Z5307 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2178,Z6340,Z2178,Z2178⟩,⟨Z2846,Z7112,Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),(R Z4224 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5458 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2985 90),(R Z7503 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4804 u8 8) u22 22),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1828 107),Z5705,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),Z6741,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7685,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨(R u31 Z1159 31),(R (R Z5194 u79 79) u87 87),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2049,(R Z6056 u70 70),Z2049,Z2049⟩,⟨Z2742,(R Z6953 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3829,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u31 Z1371 31),(R Z5336 u87 87),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u107 Z2228 107),Z6392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2872,(R Z7162 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4408 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 (R u31 Z1585 31) 63),(R Z5526 u87 87),(R u63 (R u31 Z1585 31) 63),(R u63 (R u31 Z1585 31) 63)⟩,⟨(R u109 Z2360 109),(R Z6584 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3052,Z7557,Z3052,Z3052⟩⟩,⟨⟨Z1002,(R Z4841 u8 8),Z1002,Z1002⟩,⟨Z1866,Z5762,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6794,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,Z7755,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z150,Z3671,Z150,Z150⟩,⟨(R Z1223 u22 22),(R (R Z5226 u79 79) u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2079,(R Z6094 u70 70),Z2079,Z2079⟩,⟨Z2774,(R (R Z7005 u70 70) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1421,Z5375,Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z6438,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2888,Z7404,Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1671 80),(R Z5548 u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2482,Z6658,Z2482,Z2482⟩,⟨Z3098,(R Z7617 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z1025,(R Z4872 u8 8),Z1025,Z1025⟩,⟨Z1889,Z5784,Z1889,Z1889⟩,⟨Z2645,(R Z6828 u64 64),Z2645,Z2645⟩,⟨Z3378,(R Z7787 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7836 u64 64),(R u65 Z23 65)⟩,⟨(R Z1067 u22 22),Z4947,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1964,Z5972,Z1964,Z1964⟩,⟨Z2670,Z6871,Z2670,Z2670⟩⟩,⟨⟨Z190,Z3758,Z190,Z190⟩,⟨(R Z1278 u26 26),(R Z5274 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2102,Z6188,Z2102,Z2102⟩,⟨Z2816,Z7075,Z2816,Z2816⟩⟩,⟨⟨Z512,(R Z4042 u8 8),Z512,Z512⟩,⟨Z1464,Z5415,Z1464,Z1464⟩,⟨(R u45 Z2309 45),(R Z6490 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u26 26),Z7475,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z954,(R (R Z4780 u8 8) u79 79),Z954,Z954⟩,⟨Z1778,Z5663,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z6721 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3179 u64 64),Z7670,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5013,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2017 u47 47),Z6016,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u49 Z2700 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3799,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1348 90),(R Z5317 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,Z6354,Z2204,Z2204⟩,⟨Z2853,Z7116,Z2853,Z2853⟩⟩,⟨⟨Z593,(R Z4240 u79 79),Z593,Z593⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5477 u22 22),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2327 109),Z6556,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2990 90),Z7510,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z990,(R (R Z4811 u8 8) u22 22),Z990,Z990⟩,⟨Z1840,Z5711,Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6746,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,(R (R Z7704 u64 64) u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u31 Z1163 31),(R Z5199 u79 79),(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2054,(R Z6064 u70 70),Z2054,Z2054⟩,⟨(R Z2756 u22 22),(R Z6975 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3842,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1395,Z5353,Z1395,Z1395⟩,⟨(R u107 Z2233 107),Z6402,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2876,(R Z7169 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4473,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u31 Z1589 31),(R Z5532 u87 87),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6592 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3074 u64 64),(R Z7565 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1006,(R Z4847 u8 8),Z1006,Z1006⟩,⟨Z1876,Z5766,Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z6803,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3326,(R Z7762 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3683,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1238,(R (R Z5230 u79 79) u87 87),Z1238,Z1238⟩,⟨Z2083,Z6112,Z2083,Z2083⟩,⟨Z2778,(R Z7016 u70 70),Z2778,Z2778⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨Z1431,Z5379,Z1431,Z1431⟩,⟨(R u43 Z2249 43),(R Z6448 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2892,Z7408,Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4737 u8 8) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5561 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2494 49),Z6676,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3102,(R Z7632 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1029,(R Z4879 u8 8),Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z5793,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2649,Z6842,Z2649,Z2649⟩,⟨Z3388,(R Z7792 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7842 u64 64),(R u65 Z27 65)⟩,⟨(R Z1090 u87 87),(R Z4963 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1980,Z5980,Z1980,Z1980⟩,⟨Z2675,Z6875,Z2675,Z2675⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R u90 Z1284 90),(R Z5293 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6302,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),Z7079,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4196 u22 22) u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,(R (R Z5424 u22 22) u87 87),Z1471,Z1471⟩,⟨(R u109 Z2314 109),Z6514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,Z7480,Z2973,Z2973⟩⟩,⟨⟨Z960,(R (R Z4785 u8 8) u87 87),Z960,Z960⟩,⟨Z1782,Z5668,Z1782,Z1782⟩,⟨Z2522,(R Z6727 u70 70),Z2522,Z2522⟩,⟨Z3189,Z7675,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z5018,Z1151,Z1151⟩,⟨(R Z2022 u47 47),(R Z6032 u70 70),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u113 Z2714 113),(R Z6939 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3813,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5324 u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6364,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2864 u64 64),(R Z7138 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z615,(R Z4338 u22 22),Z615,Z615⟩,⟨(R u31 Z1575 31),(R Z5485 u22 22),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u45 Z2332 45),Z6564,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7527,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z994,(R (R Z4819 u8 8) u87 87),Z994,Z994⟩,⟨Z1850,Z5748,Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6779,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3312 u127 127),(R Z7734 u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5203 u79 79),Z1167,Z1167⟩,⟨Z2061,(R Z6076 u70 70),Z2061,Z2061⟩,⟨(R Z2760 u22 22),(R Z6979 u70 70),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u80 Z387 80),Z3848,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1409 u95 95),Z5363,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2237 107),Z6412,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2880,(R Z7256 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4556,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1625,(R Z5538 u87 87),Z1625,Z1625⟩,⟨Z2435,(R (R Z6600 u64 64) u94 94),Z2435,Z2435⟩,⟨Z3083,(R Z7577 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1016,(R Z4855 u8 8),Z1016,Z1016⟩,⟨Z1880,Z5772,Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z6812,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3352,(R Z7776 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3694,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1242,(R Z5247 u79 79),Z1242,Z1242⟩,⟨Z2088,Z6124,Z2088,Z2088⟩,⟨Z2782,(R Z7022 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3884,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),Z5385,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2269 107),Z6456,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2916,Z7428,Z2916,Z2916⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4746 u8 8),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1731,(R Z5567 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2500 49),Z6690,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7646,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1033,(R Z4894 u8 8),Z1033,Z1033⟩,⟨(R u109 Z1931 109),Z5819,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,Z6846,Z2653,Z2653⟩,⟨Z3415,Z7818,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31593 ok31593)
