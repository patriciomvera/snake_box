import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s42402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 7379535393577343860780) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 9395552268) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 918836583665713168) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 9298059835337991585850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 134150351650836) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10035389073414974177288) (lf 112163272884240) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573477) (lf 8264979098121896673304) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 138552290541646) (lf 1777875) (lf 1777875)) (node (lf 1693418338862825560) (lf 15972810790) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330573028832560988168) (lf 954870334929666092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695665) (lf 12885426204) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 14161674320) (lf 6241755165) (lf 6241755165)) (node (lf 141304291655872) (lf 129757942218856) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 1144037463741677664) (lf 12416589989) (lf 12416589989)) (node (lf 13893214411) (lf 138550008840236) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582155) (lf 3228003) (lf 24740152582155) (lf 24740152582155)) (node (lf 130853696258190) (lf 1135019264605519888) (lf 130853696258190) (lf 130853696258190)) (node (lf 53331750412305) (lf 7600959383852160712768) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1098979474886524984) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122323) (lf 810737553325326360) (lf 46732801122323) (lf 46732801122323)) (node (lf 16510288022) (lf 8265060162915189489688) (lf 16510288022) (lf 16510288022)) (node (lf 5973385289) (lf 950360685572194312) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 97868346441776) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595987) (lf 954870335466537012) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 16912449564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 7231754255613330292744) (lf 1826975) (lf 1826975)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 86863432089616) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 105565196386356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 96766553096206) (lf 7449960491) (lf 7449960491))) (node (node (lf 112159649513604) (lf 3482023) (lf 112159649513604) (lf 112159649513604)) (node (lf 11289668610479358230546) (lf 1008889885857382424) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123159329734856) (lf 9298167925027583557696) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564565) (lf 765702099425345572) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190661) (lf 107214463729692) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 9372080980121890029592) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 140751649538068) (lf 1007709) (lf 1007709)) (node (lf 141304224719069) (lf 127555295051826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960965571011592206) (lf 12483584058) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 7527109338470707314718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 97865662087176) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 10603446288) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 116560312827956) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 140748226986004) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 8264916047727113371672) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406084) (lf 9372081006510169096264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 134151425392676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893331) (lf 139651063988252) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 927840484519739420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 14161412144) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 15570108478) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123156108132504) (lf 12886237248) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729259986953) (lf 8265096195010743402526) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (lf 3473695)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 14227767331) (lf 15369347237) (lf 15369347237)) (node (lf 7969930299079227113608) (lf 102266124582956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 96766418878476) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 792728653582860428) (lf 1135009369000722448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405532684431) (lf 113262180548666) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740300103782) (lf 11007164452) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1204243) (lf 548880) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 7527136356769936703512) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777815) (lf 9298167936022699835476) (lf 1777815) (lf 1777815)) (node (lf 1693417238545760312) (lf 8707655929791062081578) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715631349897) (lf 13087637548) (lf 101715631349897) (lf 101715631349897)) (node (lf 140750441873584) (lf 954875276826345500) (lf 140750441873584) (lf 140750441873584)) (node (lf 16980386013) (lf 15839518828) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 15637880997) (lf 17047249022) (lf 15637880997) (lf 15637880997)) (node (lf 13893197963) (lf 7527109350565335220276) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1153029266142167052) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 15033171984) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 13959954512) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074117) (lf 864780748853870616) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543157) (lf 113259898847256) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 1098994316682887176) (lf 794713) (lf 794713)) (node (lf 16846250171) (lf 114361021104176) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579275) (lf 12080930868) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 7822194193255813709854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 6493893499862860808200) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 105557411463184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114897932) (lf 8265042163909842763828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 107761669537806) (lf 16846266603) (lf 16846266603))) (node (node (lf 112161729912964) (lf 3424633) (lf 112161729912964) (lf 112161729912964)) (node (lf 11289920815357025861650) (lf 6346391613663047041048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 9372081002112122585152) (lf 1728707) (lf 1728707)) (node (lf 68727329300533) (lf 8707628904894762926116) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810731505810817156) (lf 107215269134364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576050203) (lf 954849988058529820) (lf 34638576050203) (lf 34638576050203)) (node (lf 679963) (lf 134154579869812) (lf 679963) (lf 679963)) (node (lf 1153060609606975724) (lf 12348538936) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521357615247) (lf 1144016568389681187) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 9297996769550045495326) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 107761266884616) (lf 876647) (lf 876647)) (lf 3473689))) (node (node (node (lf 9739988966106397196292) (lf 3359055) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1008900880973791248) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 9298167918430513791028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 96766955749396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 7084360455804573614104) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 9298113888429124780108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974963) (lf 1153035864822644772) (lf 974963) (lf 974963))) (node (node (lf 10671546515) (lf 954849988058832926) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 1144013269854748700) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1044951123838697520) (lf 1663131) (lf 1663131)) (node (lf 1153061709118619870) (lf 2097214) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 123158188531864) (lf 1135014321366990912) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259970569) (lf 123155906297886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 10738565132) (lf 1990851) (lf 1990851)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 112161729380396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 101164465455116) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 927847081589604368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 9298113878533520130106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1062942981286101034) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 138546787147792) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 105563317338136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023647) (lf 9372081013107238862932) (lf 2023647) (lf 2023647)) (node (lf 8389615723) (lf 11409014826) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969822186296669536392) (lf 864790088797028387) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027619828400288) (lf 1135020364117164060) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1135030266232471756) (lf 2097363) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326211) (lf 17181868148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 15637815433) (lf 774702701744422928) (lf 15637815433) (lf 15637815433)) (node (lf 59928551710789) (lf 102266661453876) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 792721504877281294) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 167129056116752) (lf 17046683664) (lf 167129056116752) (lf 167129056116752)) (node (lf 123709085573325) (lf 8265069192104676802624) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679253) (lf 16375873652) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 116558433779736) (lf 12953526453) (lf 12953526453)) (node (lf 729113) (lf 936825693877698572) (lf 729113) (lf 729113)) (node (lf 1711436586065756268) (lf 134152230699056) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 1144013269854748707) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 7379508364282998194206) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 792721504474628104) (lf 141302345441489) (lf 141302345441489)) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 123151744991248) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 130851414065166) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 7822131139562495524888) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 8265096218100487585864) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 101166076067876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087049461892) (lf 116561319460892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 1144001175226662940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 14966620196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609204256988) (lf 129754720993336) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 999887088878043278) (lf 918841539252813888) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15503794375) (lf 105563719991326) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068262641749675245580) (lf 864790088797028368) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 9372080995515052818484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 9002839851673342902292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 107212584452112) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 138552156323916) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 11945787430) (lf 2023667) (lf 2023667))) (node (node (lf 1237127) (lf 1144001175226703902) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 954865381221548060) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 14161477688) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002337) (lf 130855037943876) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 99135754527523827993837576) (lf 139648580960286) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876069) (lf 1062937482385784844) (lf 1876069) (lf 1876069)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 161635054706722) (lf 1135030259721961507) (lf 161635054706722) (lf 161635054706722)) (node (lf 5167996939) (lf 116559775957036) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 114358605185036) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 16040468623) (lf 1144019866924613648) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 138550948364346) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 882802294725836848) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 12349489302) (lf 109961363914776) (lf 12349489302) (lf 12349489302)) (node (lf 2023575) (lf 139654889193596) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 129753781469226) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 918833290969448500) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 1144030862041055260) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 5239505895649074839560) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 1153055658985029712) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3326271) (lf 4630814725) (lf 4630814725)) (node (lf 127555161325704) (lf 1008889885857349648) (lf 127555161325704) (lf 127555161325704)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 140748226936846) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 3342701) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12953460909) (lf 837753097467166744) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322191048) (lf 116561118134336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 64329148440629) (lf 1098992669026058320) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526425) (lf 9298167903037351002136) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 950349691261059092) (lf 15101272265) (lf 15101272265)) (node (lf 141304224768245) (lf 1153055656837546032) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1279072873654468620) (lf 900827140340645946) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 98966650126366) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 7231862342004387381256) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 810734797835190288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960662733) (lf 113261777895476) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 10738630676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16308920467) (lf 9371657641756916432920) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 9298167929425630068808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 114360215797796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080579607) (lf 1335324) (lf 2080579607) (lf 2080579607)) (node (lf 137451504287914) (lf 11543085084) (lf 137451504287914) (lf 137451504287914)) (node (lf 2056413) (lf 130856044576806) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 7674728341350577111096) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123705863954585) (lf 1008911880586788928) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777927) (lf 112160789856286) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 6493893502061884063756) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 13490004101) (lf 3391829) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577771) (lf 12080021520) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556239) (lf 9298023806540972556346) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598572) (lf 114359142055956) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 107214866432016) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716797751741415444) (lf 7379535382582227583000) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974919) (lf 9298113889528636407886) (lf 974919) (lf 974919)) (node (lf 7986913385) (lf 13153894438) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759285257) (lf 837764093187670060) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028272) (lf 1144016568389681180) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 1098994319904112696) (lf 6241820749) (lf 6241820749)) (node (lf 141304291885280) (lf 129756331606096) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1351717) (lf 927853686511222860) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7822230229749414133804) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 6493992581253686394892) (lf 7047258149) (lf 7047258149)) (lf 3260711))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 7527109346167288709164) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 6494019602851450667020) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 927843783054671888) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 8265060181606887161914) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 17181081620) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 123158389325840) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573461) (lf 102264782405656) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827033) (lf 139651802185806) (lf 1827033) (lf 1827033)) (node (lf 1693418338862825528) (lf 16375513126) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695649) (lf 1144019866924613660) (lf 141300197695649) (lf 141300197695649)) (node (lf 8389369885) (lf 14966980688) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 130857453863016) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 16912769148) (lf 11879620745) (lf 11879620745)) (node (lf 15772262603) (lf 139649520484396) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 17181016076) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 130853696258190) (lf 13825064976) (lf 130853696258190) (lf 130853696258190)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 140749837697080) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 810731500307120152) (lf 15944596496389) (lf 15944596496389)) (node (lf 16510238870) (lf 112160387203096) (lf 16510238870) (lf 16510238870)) (node (lf 729173) (lf 14161084424) (lf 729173) (lf 729173)) (node (lf 17114816747) (lf 101166881374256) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595979) (lf 1008905279020367907) (lf 2080595979) (lf 2080595979)) (node (lf 42336097181701) (lf 17046683676) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 10994520700901422022666) (lf 94560953008144) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827885064449117683724) (lf 9298023803242437673012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8255266859) (lf 7674638246268285353998) (lf 8255266859) (lf 8255266859))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920815357093109794) (lf 10200776728) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 696403) (lf 9371954901322555981888) (lf 696403) (lf 696403)) (node (lf 7852564533) (lf 11006165028) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235077) (lf 102265520603164) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 810734797835190300) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 1310803) (lf 761883) (lf 761883)) (node (lf 141304224653533) (lf 129754318340146) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777399830) (lf 12482797626) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 7822257243650597011486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (lf 3375385))) (node (node (node (lf 891795199122014343) (lf 3391821) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 24741897609229) (lf 1144001175226662928) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 9298113875234985246772) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590572) (lf 90169885884436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864371) (lf 94568200896536) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117540287063797563540) (lf 113263388508236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 17181212708) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671562903) (lf 864780749256523806) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244511) (lf 1008905279020367900) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 14966718512) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 15838576702) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1008911880453079192) (lf 12885450816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 116558836432926) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 14228414548) (lf 12148056197) (lf 12148056197)) (node (lf 8560226109437932765320) (lf 9371783753541599313964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 7674638245168773726220) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907620) (lf 1144016568389681168) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 9298086856935755857978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648378493627318350) (lf 1062939682751217700) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1543675923) (lf 1597456) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 7600923333064909127704) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728711) (lf 9371954912317672259668) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 97867943788586) (lf 2056315) (lf 2056315))) (node (node (lf 6789122479188201341064) (lf 1135014320024813612) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140750441873568) (lf 13690830876) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832804045) (lf 15973638254) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 134156257230956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 1144052852273938467) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 7600896326860307644468) (lf 15772246155) (lf 15772246155)) (node (lf 1108016365787996358) (lf 1153035863212032012) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 1135030259721961488) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 112163071557696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 15570567272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 9298086838244058185752) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 9395920908) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 127555160834096) (lf 2072701) (lf 2072701))) (node (node (lf 12550660251) (lf 12080144436) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 8264916051025648255006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 78074452492296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 12550774955) (lf 109955994845200) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 109963242962996) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 114358739402766) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 6641539518842936737816) (lf 12550840499) (lf 12550840499)) (node (lf 1990867) (lf 112163608428616) (lf 1990867) (lf 1990867)) (node (lf 68727329169461) (lf 96768029491236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 1008893184392282140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 11006533668) (lf 1007691) (lf 1007691)) (node (lf 1153060609606975708) (lf 107764488110136) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521357582479) (lf 1144021520219095098) (lf 88521357582479) (lf 88521357582479)) (node (lf 6912860231) (lf 9371783745845017919518) (lf 6912860231) (lf 6912860231)) (node (lf 942183) (lf 114358336749576) (lf 942183) (lf 942183)) (lf 3490073))) (node (node (node (lf 9740205138888510980100) (lf 3408207) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 11543085072) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 9371954894725486215220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1153018271562596372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7600869289869380583448) (lf 31339638464533) (lf 31339638464533)) (node (lf 729159) (lf 123158993305676) (lf 729159) (lf 729159)) (node (lf 1040503) (lf 8781713118765142343716) (lf 1040503) (lf 1040503))) (node (node (lf 1237139) (lf 10940039198) (lf 1237139) (lf 1237139)) (node (lf 1432179870104240158) (lf 864793387331960860) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056347) (lf 1044957720908464176) (lf 2056347) (lf 2056347)) (node (lf 1153061709118554334) (lf 114362363281476) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 9298167906335885885470) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 87970325970956) (lf 1990819) (lf 1990819)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7822347323339725979692) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1153022669072302092) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693858444) (lf 1008911876090232848) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092016033906830) (lf 9371900854828492554298) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 828759099197292592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 138551552344080) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9298023787849274884120) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 107763548586026) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576584) (lf 864790095440904244) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 1144027563506122780) (lf 565315) (lf 565315)) (node (lf 794719) (lf 2097247) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 140751447654462) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 15637880969) (lf 810731499300257808) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 9297996781644673400884) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 828750301896310798) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381414416) (lf 1144052852273938448) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085573321) (lf 113262583201856) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679221) (lf 2097312) (lf 7852679221) (lf 7852679221))) (node (node (lf 83417800140907063963435012) (lf 10939990040) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515701) (lf 9298113859841822457880) (lf 1515701) (lf 1515701)) (node (lf 15101272277) (lf 1098994316951322636) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756252) (lf 17181311024) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279038238836817932) (lf 1144021519816441908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 7527082316872943042590) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 10738532360) (lf 123709622460577) (lf 123709622460577)) (lf 3408145))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 229392) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 9298077846437966217268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 134149948997646) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 133603213615283) (lf 8264852997332330070040) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 116561655005256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 1153022670682914852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813060) (lf 123156241842204) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816351084699) (lf 810742494416699420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 116010825220134) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 130854232637496) (lf 2089087) (lf 2089087))) (node (node (lf 999887088878010510) (lf 954868685058244672) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13490512007) (lf 9298023791147809767454) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 13490004103) (lf 3244369) (lf 13490004103) (lf 13490004103)) (node (lf 11068532859376786243596) (lf 918833285130780688) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 1153022669609173012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 13086457872) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363446580124630417428) (lf 9297969744653746339864) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 679959) (lf 139651667968076) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 12348489766) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 810742494416699427) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 1008908577555300380) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 14966784056) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 134153572876356) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 9372080983420424912926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1098966279404814348) (lf 7315726437) (lf 7315726437)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 1324114368157466630) (lf 1135030259721961539) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7181295691) (lf 9371900847131911159852) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 127552744914956) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 13422362640) (lf 16040419471) (lf 16040419471)) (node (lf 44535523155985) (lf 139650460008506) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 936845490254381104) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944596496403) (lf 774708756306296856) (lf 15944596496403) (lf 15944596496403)) (node (lf 16510288050) (lf 9298059816646293913624) (lf 16510288050) (lf 16510288050)) (node (lf 9076798002143725928598) (lf 950340894362599432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 130853293113386) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 918841538447507508) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 15033171996) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 720652915320127496) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 1153055660864077932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 127555698196616) (lf 10200743952) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928820162573) (lf 7600923348458071916596) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255283307) (lf 90169483231246) (lf 8255283307) (lf 8255283307))) (node (node (lf 112711552835723) (lf 3162479) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581233) (lf 918817891967795224) (lf 1581233) (lf 1581233)) (node (lf 114912791199944) (lf 9298113881832055013440) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566565) (lf 140751448309840) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515673) (lf 9371954879332323426328) (lf 1515673) (lf 1515673)) (node (lf 15101272217) (lf 116008409153556) (lf 15101272217) (lf 15101272217)) (node (lf 141304224768237) (lf 101167015591986) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10478164980977407000588) (lf 1008908582051905594) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182341) (lf 9297969747952281223198) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 9127116808) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 837756396002066448) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 9298086853637220974644) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 87970862841876) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3441021) (lf 10671480971) (lf 10671480971)) (node (lf 8929061900174174208146) (lf 6862963498122637312024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704738771141) (lf 9371954905720602493000) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 127554355527716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910023) (lf 1597468) (lf 1677910023) (lf 1677910023)) (node (lf 137451504287898) (lf 1144008871808172060) (lf 137451504287898) (lf 137451504287898)) (node (lf 1810587) (lf 14161362986) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 1153052358839484472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454623) (lf 1008911876090257472) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 9298077834343338311710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 13490135177) (lf 3424597) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 1135006070465789968) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 9371810782835944980538) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 127553281785876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398541) (lf 105564055535632) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740197) (lf 7527109335172172431384) (lf 101716973740197) (lf 101716973740197)) (node (lf 581655) (lf 123159127523406) (lf 581655) (lf 581655)) (node (lf 7986815033) (lf 13959299110) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330428896601853558792) (lf 878304193461829676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 918839882200645660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369941) (lf 1728574) (lf 8389369941) (lf 8389369941)) (node (lf 141304291885248) (lf 130855843250256) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 10773132750418740527108) (lf 954875284275494988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147913) (lf 8264952087519248678956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117)) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 90119) (lf 90119)) (node (lf 12148121765) (lf 13826023502) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035209) (lf 7600896322462261133356) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 93467883945996) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 1008908577555300368) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 112162668904506) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 1153035863748902932) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389090457605750792) (lf 286736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 9297996766251510611992) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777863) (lf 9372081009808703979598) (lf 1777863) (lf 1777863)) (node (lf 1693418338862694456) (lf 2097190) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88520954912905) (lf 1008913530458210348) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197630113) (lf 918844280247222300) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 15570985064) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 134155988795496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 16913031292) (lf 15637815461) (lf 15637815461)) (node (lf 13758980235) (lf 7084387492795500675124) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 936825693676224524) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 15973351566) (lf 1144027563506122768) (lf 15973351566) (lf 15973351566)) (node (lf 44535388905489) (lf 109964048269376) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 1310782) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 14966390792) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 11811668016) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676955) (lf 1008913530995081268) (lf 3959676955) (lf 3959676955)) (node (lf 55531042054213) (lf 1144052852273938460) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 1152998479547695112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380184383522) (lf 98959536390160) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947084) (lf 9371810779537410097204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 97866064740366) (lf 7181262891) (lf 7181262891))) (node (node (lf 112161729912970) (lf 3375481) (lf 112161729912970) (lf 112161729912970)) (node (lf 11289920812058490978322) (lf 1134990677302804504) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 680003) (lf 138551351017536) (lf 680003) (lf 680003)) (node (lf 7852433461) (lf 6494019616045590200356) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136316053) (lf 107214866432028) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 837756396002066460) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 1728672) (lf 680011) (lf 680011)) (node (lf 139104664527069) (lf 134152364916786) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10551960982613777399822) (lf 13087752250) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 8264979101420431556638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 1153022668803866632) (lf 876645) (lf 876645)) (lf 3408153))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 810742494416699408) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 9371900851529957670964) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 9932423188) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 9371720692151699734552) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 9298086866831360507980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 7674728330355460833316) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956091) (lf 12080021532) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 950367285326413872) (lf 1728667) (lf 1728667)) (node (lf 140204578889967) (lf 15972810814) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 123158188531870) (lf 13087801408) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120437257) (lf 9298113863140357341214) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 7674512144379207122956) (lf 1925315) (lf 1925315)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 14227767363) (lf 15369412773) (lf 15369412773)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 8707655913298387664908) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 900825483422728208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 8265096210403906191418) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1310758) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 138546786885648) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 7822284261949826400280) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023635) (lf 138552693194836) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 101166478721066) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969714099905612644488) (lf 1144008874291871788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441808032) (lf 1135019264605519900) (lf 140750441808032) (lf 140750441808032)) (node (lf 16980353237) (lf 16376291444) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 17181802604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 1144052856904466556) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 7822257255745224917044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1153051256375050252) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381414416) (lf 1144037459110920208) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396644407632368042000) (lf 9298077853035035983936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 15839002732) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 918841536568459288) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 9371873814539030609944) (lf 4362543129) (lf 4362543129)) (node (lf 729161) (lf 14161117196) (lf 729161) (lf 729161)) (node (lf 68727732084845) (lf 129754184122416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 13087703092) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 94568603549726) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 81372987424776) (lf 123709890896033) (lf 123709890896033)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 112155286536208) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 9371846808334429126708) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 127552879132686) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204107) (lf 3506553) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 6862900447727854010392) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 113263120072776) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 8707655926492527198244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250813074) (lf 112163272884252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104751532957843482) (lf 10603446300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 14161313828) (lf 614427) (lf 614427)) (node (lf 1153060609606910172) (lf 114361557975096) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191075032088930599054) (lf 900825489529700416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6912794631) (lf 7822284265248361283614) (lf 6912794631) (lf 6912794631)) (node (lf 942187) (lf 127552476479496) (lf 942187) (lf 942187)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3440975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 1144008871808172048) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 97866467393556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 3539327) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 7822230218754297856024) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 9298167931624653324364) (lf 974937) (lf 974937)) (node (lf 974951) (lf 11408850982) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 1432213955031851066) (lf 900822184887795740) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 9224371956932425629850) (lf 140751649767472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061708850118878) (lf 127556503011396) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 9371954882630858309662) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 882793497290637324) (lf 1597603) (lf 1597603)) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 113261241024556) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 9395748876) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 11879669903) (lf 12885426192) (lf 11879669903) (lf 11879669903)) (node (lf 1712209) (lf 123157785346106) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 11812470832) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 139648916504592) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 7600959361861928157208) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023623) (lf 139653010145376) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 114360618450986) (lf 8523833451) (lf 8523833451))) (node (node (lf 7969822190145161560200) (lf 864790088998453300) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 581699) (lf 1008922871206674460) (lf 581699) (lf 581699)) (node (lf 778319) (lf 2097375) (lf 778319) (lf 778319)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 101166882259080) (lf 837753097467133968) (lf 101166882259080) (lf 101166882259080)) (node (lf 59928551710733) (lf 9371783757939645825076) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 10738581518) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 167130062790672) (lf 711652306021744664) (lf 167130062790672) (lf 167130062790672)) (node (lf 123709085556937) (lf 9298086860234290741312) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 134151156957246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 9371900836136794882072) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 14161133582) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065690716) (lf 7674728336952530599984) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10478164980977407000588) (lf 864793393975787578) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 7822230222052832739358) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 1098966279136378888) (lf 141302345441441) (lf 141302345441441)) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 12550758539) (lf 138546786828304) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 7822347327737772490804) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 17181032462) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961376916589078724614) (lf 3375485) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12550824083) (lf 86871619387416) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 9298113886230101524552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 11006361636) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 123158389325852) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 918828887084204060) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 1728550) (lf 1810643) (lf 1810643)) (node (lf 69827243663423) (lf 134152767569976) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 999886538786652302) (lf 954870336271843392) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503843527) (lf 109961766567966) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 17180983304) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 10268778629) (lf 3293521) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292645) (lf 927840484519739408) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 7822284280641524072506) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 9932619796) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398543) (lf 98959536447504) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716797751741530132) (lf 9371756720948718764056) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778311) (lf 9372081008709192351820) (lf 778311) (lf 778311)) (node (lf 2089207) (lf 140749836845094) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 878300894926897196) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047669808) (lf 12482723868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 1062965522885083192) (lf 8389402717) (lf 8389402717)) (node (lf 141304358772929) (lf 17181474884) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 6862999537914772619308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 140748226920460) (lf 7852597349) (lf 7852597349)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 1597579) (lf 1597579)) (node (lf 1324114368157466630) (lf 1135030264486920288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214667) (lf 123156845821996) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 129751768203276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 11812552846) (lf 1008918473160097808) (lf 11812552846) (lf 11812552846)) (node (lf 53331750412361) (lf 9372080998813587701818) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 11946688562) (lf 1990771) (lf 1990771))) (node (node (lf 29138736029715) (lf 878296495538143256) (lf 29138736029715) (lf 29138736029715)) (node (lf 135252279705750) (lf 9371846792941266337816) (lf 135252279705750) (lf 135252279705750)) (node (lf 1777753) (lf 116007603847176) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 134151828045866) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 954862082686615587) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 1135030259721961500) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 6493884492663606050824) (lf 1827023) (lf 1827023)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 127555698294920) (lf 1134990677302771728) (lf 127555698294920) (lf 127555698294920)) (node (lf 59928551661581) (lf 7822284277342989189172) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 9529769998) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 927825091356753944) (lf 12953460909) (lf 12953460909)) (node (lf 123159329751244) (lf 9371900858127027437632) (lf 123159329751244) (lf 123159329751244)) (node (lf 8389566549) (lf 140753327358060) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108257235091) (lf 94568939094044) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526453) (lf 138548666662936) (lf 12953526453) (lf 12953526453)) (node (lf 14564270233) (lf 14161182740) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 11945885746) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654419468) (lf 1008913531397734458) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670172896167502018) (lf 9371756724247253647390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 93467615510536) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195157))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 864777994168942608) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 9371873829932193398836) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429613) (lf 936836693356052500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 138551887888456) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 129753378816036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 2080563219) (lf 138551552344092) (lf 2080563219) (lf 2080563219)) (node (lf 137451504222362) (lf 837768490630152220) (lf 137451504222362) (lf 137451504222362)) (node (lf 2056415) (lf 14966669354) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 13153894462) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454617) (lf 1008913531800387648) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 113260301500446) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 7674485122781442850828) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 900803497552822404) (lf 3490133) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 1144013269854748688) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 8265042167208377647162) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 129752305074196) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398537) (lf 107215269134352) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025331) (lf 7600896311467144855576) (lf 134702591025331) (lf 134702591025331)) (node (lf 974871) (lf 9298167932724164952142) (lf 974871) (lf 974871)) (node (lf 7852597305) (lf 15570108454) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573011789929414664) (lf 900827139401121836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222979120) (lf 927847081589604380) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241820701) (lf 13154017348) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124213952) (lf 134154378182736) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10773348927599370608674) (lf 1008918479804039244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107132035269) (lf 98967589650476) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637)) (lf 3326247))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1008922877850550356) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769540) (lf 8264979109117012951084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 130303739076749) (lf 12482723856) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 9298077849736501100602) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438291535) (lf 1153055654958497812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605734408) (lf 1335312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 9371783742546483036184) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023641) (lf 123159530176596) (lf 2023641) (lf 2023641)) (node (lf 1693418338057388088) (lf 96768432144426) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715631349909) (lf 11544059948) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115221553312) (lf 13422362652) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305037) (lf 15839420524) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 17181769832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3178809) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 17046986878) (lf 12416491657) (lf 12416491657)) (node (lf 15772278987) (lf 7379535397975390371892) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 140746884104204) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 15973302414) (lf 14227767312) (lf 15973302414) (lf 15973302414)) (node (lf 53331750395921) (lf 9298059838636526469184) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 13154648132) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 9371864807339775852568) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 1071972718918615048) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 107763951239216) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 12080021539) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 6862963501421172195358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 720654014831771656) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 102258473926672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939107644646129676) (lf 7600959377255090946100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3408249) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 1143997876691763224) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745107) (lf 139650862661696) (lf 1745107) (lf 1745107)) (node (lf 68727329300565) (lf 93469494558756) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136283269) (lf 105564055535644) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115755) (lf 927828389891653660) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 1826976) (lf 1007699) (lf 1007699)) (node (lf 9445872513900345131228) (lf 17181327410) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777367054) (lf 1135009369000722467) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 102265185058846) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 9127313416) (lf 942181) (lf 942181)) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 837764092583575568) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944442740780) (lf 93468420816916) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 13892837519) (lf 3441023) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412517) (lf 6862999526919656341528) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 116561923440716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 1253527) (lf 954849988058570782) (lf 1253527) (lf 1253527)) (node (lf 69823350956063) (lf 1135006070465789980) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 950373882396278832) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 16375513150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880453079192) (lf 1135012670153392192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933166948361) (lf 9371900839435329765406) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 792721504743063564) (lf 1925283) (lf 1925283)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 14228676692) (lf 15369281669) (lf 15369281669)) (node (lf 8560262142083443769480) (lf 109962706092076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 97865930522636) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907596) (lf 918839882200645648) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297806) (lf 116560715481146) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 11409817642) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 138549404860432) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 8265006119719660945432) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728663) (lf 139652204838996) (lf 1728663) (lf 1728663)) (node (lf 8389615731) (lf 1153022671085568042) (lf 8389615731) (lf 8389615731))) (node (node (lf 7969822190145161576596) (lf 1144021519279570988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1153027619828400288) (lf 13825064988) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16980353229) (lf 2097235) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 15637881009) (lf 83564762955792) (lf 15637881009) (lf 15637881009)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 81373390077966) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 167130062790700) (lf 16912449552) (lf 167130062790700) (lf 167130062790700)) (node (lf 114912858317001) (lf 7822347334334842257472) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566579) (lf 15973220462) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190509573) (lf 954870333587488792) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405158271937314840) (lf 8265096191712208519192) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5973286937) (lf 14966423564) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347548) (lf 130853695766576) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 1135014320561684532) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 6862999530218191224862) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474209) (lf 9002677715489687502856) (lf 141302345474209) (lf 141302345474209)) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 113254932381712) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 8265060178308352278580) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 129751902421006) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 7084261376612771282968) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 9371873840927309676616) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 97867541135396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230218758660702340) (lf 116559171977244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104749883086422042) (lf 1134993975837704220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 11006631972) (lf 1007643) (lf 1007643)) (node (lf 1139548161054703836) (lf 127555697705016) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999887088878043286) (lf 900827140743299136) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13893181639) (lf 8265006123018195828766) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 10268778631) (lf 3457359) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 837768490630152208) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 101165002326036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 139651063988259) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 8264952076524132401176) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 9371954907919625748556) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 11811553318) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302679) (lf 1134993975838007326) (lf 1302679) (lf 1302679)) (node (lf 1432213954964701214) (lf 927843783054671900) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1810525) (lf 14161428530) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 129755526299716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 138549069316126) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 936836692819181580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 161630826807302) (lf 15033983072) (lf 161630826807302) (lf 161630826807302)) (node (lf 7181279307) (lf 8265096202707324796972) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 107761535320076) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 16040468651) (lf 1135012667535654928) (lf 16040468651) (lf 16040468651)) (node (lf 44535523156041) (lf 9298167921729048674362) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 96767761170480) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 139651063988240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405107) (lf 7822320290746845429784) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 9372081019704308629600) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 127554758180906) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 878307492533633076) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 14227767324) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 1071984268823871592) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 127555698294948) (lf 918817891967762448) (lf 127555698294948) (lf 127555698294948)) (node (lf 59928820162629) (lf 7379562419573154644020) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 936836692953399310) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450157) (lf 810731499300290584) (lf 1450157) (lf 1450157)) (node (lf 1008921229322191048) (lf 8265096213702441074752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329415221) (lf 17181179966) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840616371454885892) (lf 1135014318682636312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581241) (lf 123155503644696) (lf 1581241) (lf 1581241)) (node (lf 14564368537) (lf 14966439950) (lf 14564368537) (lf 14564368537)) (node (lf 1711436585663037532) (lf 1153029268558086192) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654468628) (lf 878307492936286266) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345375905) (lf 90169080578056) (lf 141302345375905) (lf 141302345375905)) (lf 3490065))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 15772115115) (lf 139646432673808) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 8265069185507607035956) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 936826793187852302) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308986035) (lf 9297870665461944008728) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 123158724870216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 107763145932836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910035) (lf 286748) (lf 1677910035) (lf 1677910035)) (node (lf 102816283967642) (lf 954857684640038940) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810635) (lf 1826854) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 17181376568) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 106113677910169) (lf 1008911876090232867) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893165191) (lf 8265060166213724373022) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 720654015100207116) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 1008905279020367888) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197556295) (lf 105565599039546) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598604) (lf 107762072190996) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175837705) (lf 107214463729680) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716796102272647188) (lf 7084387477402337886232) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778263) (lf 116562057658446) (lf 778263) (lf 778263)) (node (lf 2023655) (lf 507942) (lf 2023655) (lf 2023655))) (node (node (lf 31337759301641) (lf 837764092583575587) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028280) (lf 1135009369000722460) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321693) (lf 1071972722139840568) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 127557308317776) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 7600869300864496861228) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 1324114368157466630) (lf 1144037461594194016) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 9371954890327439704108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 130851279847436) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3195235) (lf 15944059559947) (lf 15944059559947)) (node (lf 15973351594) (lf 13690830864) (lf 15973351594) (lf 15973351594)) (node (lf 44535523123217) (lf 7527172407557188288576) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 12349341752) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 810731499300347928) (lf 46731190509587) (lf 46731190509587)) (node (lf 135252279705750) (lf 7600977376260437671960) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510288981) (lf 950357387037261832) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 17181261866) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 954862087988478004) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1144037459110920220) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 76974940848136) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432214152) (lf 1143997876691730448) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 93468018163726) (lf 7315742763) (lf 7315742763))) (node (node (lf 94567463469188) (lf 3342703) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 954846689523630104) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 123158187999296) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389566517) (lf 140753864228980) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 98966985670684) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 139648178307096) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 14966489108) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 107764085456946) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 12482723875) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 7379535385880762466334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 96766150443016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227925))) (node (node (node (lf 10134610055) (lf 3293515) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 1008893184392282128) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1098966279941685268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 7822194189957278826520) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 139651399532616) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 130852890460196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080563207) (lf 139648916504604) (lf 2080563207) (lf 2080563207)) (node (lf 1126002723126591642) (lf 918833285130780700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826971) (lf 11811840048) (lf 1826971) (lf 1826971)) (node (lf 141304358985975) (lf 13959299134) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 105563922088088) (lf 12885426211) (lf 105563922088088) (lf 105563922088088)) (node (lf 40136939708425) (lf 9298086841542593069086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1152999579327774732) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 864793387331960848) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 109963645616186) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 130851816718356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035244958226898321416) (lf 109964249595920) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 99517816152213) (lf 7822257240352062128152) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 9371954909019137376334) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852466233) (lf 15838576678) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560988180) (lf 918841537910636588) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288670369) (lf 1008911876090232860) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389369933) (lf 14161576004) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124213952) (lf 17181573200) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10773348923200854310916) (lf 13691805772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 9371756731943835041836) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p42402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438c0bf913f91261f1e46587c6a27b1c7c3a550b1a162070a856d0ad11c13e8e2d08fa2a277168485051398b3e073c2b58768a1ff43fc3ed51378e461c842f7513589961c8435551338b3e1c943b75131898e162c272512f898e1392896c3ad09c144ae3038678a253131c27051279132225a892c6472105448e0cf81b6a24305fc88fc1b7223b42dc3e250a78332056485381c2a2373edc0bf511982b2436288bc59f0ed144562c4874aa2271f6c4719111907a0de2887c4ef0b4d44367a38ee31d060b7c0c38f56a2171a3c34a85eea213049c861c4c32185441e30486e2a20b0b2c1ab51038e261cca880c2cb06b543e62cb90f8a1ff238c44750c58b2e431287ec5a121f705bc0e750f98b4e223c47190c58fb6238486250c78b06431a87bc8990fae06da864c5250986432287ac37721e7225c44c8844a1e3223c877c8e311c143b6165831ca1d703ac0da50e982624342872c5a121c9439e12b85eea1cb05bc7d150c786ce431a871c52b0b4d43863ac88e111c6437e41e8376a1bb0f3c20750db91b2235a86cc59906c606940e150d791b621ec26b50d590fa226446e8732a1a702a40338d9a90f7232c43d50d18afa433e261851f09ae3f9c7d050cd8b2e1c3485487592197235c46c88e4a193135c0bf887990f223643e250c78b2e1c3485488d711b21f7447290c5838613f43ac50c389ae21ec46587d3036d430639985a71fb33f6446b50bf82ce063a85ec54f0e6542ee35687328fc722643f150b99fb606da85bc8d90fa142d638290b3912e226446650b186ee42be3ed90ad91c620f2855c1670dea0c72854c70d0e65429e0db90a58fb6428e47187cea143058c7d1442b835e10ac2b646818b361a0284fc3c907dd42760d481ce83ff00e40ff509b8b160eb42715099865a14c40c0509780d61fce3f988d10f2d425639290938dea1da2848c5e30bce045416d508f849e17ba846c8cd0f9722643e5508b811a02fa844c7950fcd421e30a84df0dc9421640882b0a107181c33d50818c9a023413f82588433188410c40c9812e15b2062c0c50016032283dc1f720f541fe30a86dca0fb190483c4ff98a0a141c7fc507b82260c0c80b5079810a091a83bc58509c908660f58218a0eb0e4c21e83aaa0e71ffc3f34853911a214a838d03b0fcd41be22984650ad941b61e8840ea0d709dc12c506987a6008a833c083016d40463f49011055d198e31c8662a0cb020407680aea0c714d428d50618226417e02584df02a122ae46188aaa0bb191c33c505b835e06b401147a391a61e8a82cc58f0e95415e401878b04351e163c28006a0ab203c157505383da188410c5051835a0d6a161c1ed05851e1e3c38006a09f184c33c504d918622d2825d03105690f161cc8463078941261c9860109a20eaa3dfc7bf11861e92823c53509c9411622f84510ad9205e3dd879591a2205a3a8c7950f991d263a485590ea1410e030851aa0830e641e2503fa02222ca81ec7a32023234c40848b983e640423c9c793117140ee46887f28fef22c4332478b8f161fda452c5cf0f262292244c39b00c2122431483daa07319dc81bc6490c9615b281ac373055d40ce15790318fe62344407502f8bde008c37b902d82e20c82815c80f056140a63fa880191a62002160c10d0581206e32686788f1b1e3440d50278ffe1e82812c399009a18641e050238732013430c83c2a04307b410c47ff91a21ffa80fc64d0cf540763fa881991a62062238c509064111ae238855708d51e9e44687a6a0371e9480cc8c3109d405e35282da843f07b410f5015916a1fae46187ea840717fc01a8202a027195c04c8258a023185c35282db001a0852450c78b1142173a807c7ff11a222c2340c5850a6616ea33ec67d0ba61a0210dc1ef00ae086a806c8e30fb5402e3058634a01318443a350078d4a0c043705005a00e401454f84971545401e54d8ccb09363332802c4a5093e338a10ec0530439400e11e82352003183431a4fff813215b27fec6a50c121b6a7fdc37b1192232c4204ff98b3616d42d987670ace122a42ec8c110b93fde2cd84c70a66146a7fac59b096210842464fc98b3a3f22760c1ed03d607bc7604ff3811a09dc05f4ff18ca21a6a7f7c7290e4e17ba7f6cfad03aa10460d48022843b187c10e440b8822141420546518ca2193c2b64feb8a7a06427f4c53d03253f9e4488fe591b221e27f1c57d09aa3f860da8fdf90f6232c3e94fdd8aee06d42d28fdb8fa23f6646c88909faf10542204fd58852124a7e9c59f0a361d7c2b644f789fa13dc3ac4fd18b3a0f3c21084af09193f3e38f8fcd84960d727e5c59b09663f261e784909f8f0f3c2cd84b309193f16392876a9f87166c25a85870b713f0638f874e98af14f426383ad0b16138c0a28bfb18ae31a433a84af0842119a7dfc59f0dea1c943b78fbd85360d727ddc7250d520b6a7dcc1811f6f1f6c47187c29f6b16640d28717038a3ece3ac87e3113223aa7d8c6f70bdd0d660cf834a832b195c2b6418b832a14240c5435786b215ac1ab4faf8c3a19043454fad82d2069c0ea4fab8c1218d27d4c32906ed3e9e334866f0bdd3e9633586710bdd3e8e0d581ce9f43164c28f85710b4d3e7e0e781a702913e762b984a7088137f6045808f0ad936e60f581fe9b4336e4018802b1b4136e66fe80271b713bae2fe86051dd5) (q (ReplayFast.packedGroup 6 0x46ea93bc61f043d070e2cc81c2a4eb14ac2d2c5930b4944b629a858b225949ce0b181ce8ebb165c3ae51d78b1a475a8aac59f22a9455e2cd9156a09300dc824507d83de41f2803c617200d405e0fb901691730c0445c4fc58b3e3f127eac59d1fa93eee0fb8fba842b07cc10a43bd87320ef21e1c39907851aae26586aa822f133408b45bf8b3616fa2dec59b0b7916ee2cd85ba8b73166c2dc44e9898e13a2271c4c709c5139e26384e6885b0e7421643bf87320efa1e0c399078112362ce848c8b83166c2e043db87360f6a12cc1f504b1123e2ce848e8917167424544918b3a1242249c59d09251dbe2cf876e8ecf167c3b3476b8b3e1daa16dc1f705b5074e2d081d2839b16840e641d18b4207423b6c59f0ed9497e29c925ea26b1bbc89a508183ea4202809c1f520253f0e29c8fc29f5b16847d641d58b420752938c3d10a3549be0e0854d08f949b600a814ea4d71084236516da2da1c12934c73f08d5235e2ba870d0dd6235a8ebc4c70da6475a907c12b241d499e2ce83cf0a35499617782f11da1498e41687dca4c305bc18e50d78d96435a92fc59b0b0e12d42dd525d82ce3faa92dc58324a94136332884fa09a213a92cc5832245493e365924e90cf226443350d78986160c86b525790fa237292ac199036d494e38685830e6543062c990c0a4a3059c0c850d78e6604c486b47698b3e1c943b450e38b26438a8c5c5310b06462a927c5832409169e2c985a691af14a446b524d8e2645ca925d11f02f5473e0ac91cea49307640c752478b0e12c423352458dd61c342c186bf11ad490e375870d0b06148c35e88d78e0a231c46c88d70e6549064638700a47f0cd40a29192a47b16640ac81c2a47715f40939122a4732b8c0938c18a46f12749045235823244ba856c119031d0dd68568374a4671c7438d85eea463156c2b5874e90b7232c42d513fa27e05ea917c89b22461f6642487d8a45b15f4093817b223a448a915c1e90aa5461e2cb8717230d48a638388c511c3238c2cb88e10eb1454e2cd9152a44f15dc38b9225833e0da487cd0f909de13b47d95223834e1042910c7192127167c849521f8a521c5c1b490f8839f16840e7521d8e32486a8a8c53722a1486e2d0909289ab130c26a52198b42162429d81d90b79485e2538e2a89c3138489683b30cf548560929213a3ca0df2908c1250afa483e36290c8a30b16648c2520d89fa1c1a905d0b7107d48261e483f2a35316048d450c38afa430a903c131036d481609890c28f1f001c446878ea40715dc0cc91478b32451a8a8c6d722a1480630385eea3ff05640bf44e5898e163427251fd86ce0dda8fdc1af084a15b284ac59f212947e6261811909ad1f4644888d90fa206e28fbc1671fd147d60b3851aa3e7145c0c651f1a16e1eca8eac8c91196475243ec89910f91ee642487b8a3df04940bd51ed8f8621a64718868a3d7188c34d51018e3e44020c1c03b017d05ee0c184ef02f51f363e6859508fe212443850a18b36076485051e98a9e15040db51e785d206da8f2c17f23c71f1c42051e18986148c09886c50afa135a896c4c72259477e054849b0205426e263909aa3bb164c8ad90f31f51476e2c78746a3b30b2c8e551d7876613828eac84106f9411e263858d0dae411a8b0c52522c14546263858d22a1474e2c7874c912f225c44c884506f947460f490e4a39f1c4c37591baa39b049c0db50b18b3242c28e5c33521554726263915086371c1418d88d6a15f0d8c0ac8377215e43628e3d0db107d47162c18125229a470e88e817ea38306ac8dfcfbf236146f638b91bb86d23ece2cb8fb2a11b14c484651b98a62160c26181270d7a135c8dbd17b0e0943862cb90e0a36b1c348d7518b8986049c8c551b3828e04fc01151b18b4205bc0d581d4a35f1afc8b951ad833e45328d5c58d0e9d46a605481b4a34b167c8d251a7884215b28d2c7832129468e36685eea16b14a47d086c52169468619a81e8a2b3164c2ba870d22b142360bf908d0e09467e07687cf03714676098857d0d8a430a8cdc59b0eea425218dc8d9118d0c6618c8519063546663eb889911b9465e38991958d7e1cca7d9cfb30385459e37a9166a327059c8c8c537031d459e2cf877322cd463e2ac855b06b54636261918b8d7a135a8c4c5830a621af488451878dd60d9487051858386460e857837aa24314c42be8127224146068568378a1f704640db45538ab6154c87d517f8f063aca8bec5932172456a8bdcfe5118d45e619491778d8a1c128bac6eb219945ce2c985290aea4302416c8d9105945c64638704a2df1a3c8b5516da1de2312440c8e3110213fa8b5c6ef0de617ba272c53709c9211e424884690df23044375169824e1af48644f9d9f3a15340dc51678e321da28b2c0670301458e36b858d0e954586093817ea2bf02a46f8515d8d7e1c128adc5290aee169a8acc75921e2169a8abc77722a545563b891538b1216f28a8c14509c9439e7f790e6a29f132c2b650e786b60d7416b90e6a29b04940db514b89f605f28a4c06702f943160cc870d06d2428e0db90a32189443e85188e0a13b168484e805903a542762d090fd213a069c01150e38aee438a3edc83d108a238c44c87db112e443c0e15077898e41da8a3d0e302b2226c0e187e590921f928a2ce9f1d620bb474451438ad61d2a8a0c5770a56) (ReplayFast.packedGroup 6 0x4e8e3e58180a743406c1d3534781a24d1c23f539f84ae0d729cec0d103814e6e15d8388a733436c2bd8732a66b069499a4e6b90aa1fc2349cf3709a239aa346c6930d1a17ba9cbd12f22521d1c0a193958c220f020e6c02301bb06a406e81cca72706640e1539187b6146a9c7c6df1f214e360988e82a71745ec3804ded81520e846f653898e2620ea9c3c7cf201a21a49a8d35103814e161eb80e51fe94e0e80681c4a70318247d5937f8bba1b72419c34b1066237a928c53b24a14df67ed85a6a6f7233489385a6a6f31a8c36e5377811202fa9bac8630e094dce28a840ea6e3059c0c9536f879e122a92ec07b067649729b6c891255742dc86d92aaa6d7152c2225369882a20ea1dfc047077d4d9e28c818ea6cb03440e25363879249ea95bc5710a3e128c1d092b6a6c3104c23e52b9a572135a9afc3c30c2211b29aec1d526b7036c0708022a64f4c9c3a747f78b9e1fda31ec63d10754d6632d846ea6af0b5c35553558c3241027fec30d1ffa0c529a9c86f11294d4627d847ca69f126493d534d873e10329a5c62d0e014d26286856ca68f15340e05345879e12f29a1c6470cf54c1e98387c4a6831dc490e533f8a2a124a983c0a9260d4cf61958704a677159c3a747cd82b203443e6817ea673034445751b7a36e135a99bc6830ead4cd61b4923ca667011c1e0533187b23fda997c15901a205f4996c7c725bd4cae28c81ce90f321e426b532990b60fba8a5c3f507e613448a552dd8a5e1ab4274839f07ea4b741f753278ace11ba992c04100f94c8e04e846ea6431bd43b7531f8196075298ec8650fa94c6e02c807ca63303447f1531780fa4c5600a8148a62721bc3f05311a46615b28fcc6ad23f14c3e195817f261b13f4382530b86660c82984c467008e0f0a983c581216e21840da854d08814c1602180bea607108c2f75301a3c21b148db52ff8846119a97ec6f1059e1aaa97dc54b0ead4be62a78758a5ef09541ae50758a6641d297ac8e521b64a32978c53125e14bce38685830d7a43548c552f186564912977c89d11514bb638692eb8dd61d5a974c3550ad94b9e0d581d4a5cb00f403e52e380320522970c6091f56177436d52df8fbe21b47f152dd89f61bf40c052db802601f296cc71725af1bac3ac52358d5a48d2243c651090e10b296ac3c709014b4e2128468a2b31bac8ac52d1879211f2967c041077d4b36853807ca597183c33c52c9884615b2963c089018d3fb60b88feca58b4aec43b5269a25a0eb493452c38b06049c7f0918aa58305640cc81c0a57f3f9c26952bd8aee169c0cc888f257740340e050a5a14a0702878d0f10b4d4ae67f288910b4d4ade26a8fe5256b22442d24883910623aa959c16900454ac637592af8e1a1d62956c56909254aae8f48732a5531b5c27452a78c2a0f02372c42109151b7e37285d50dbd45c629286bd0af6135c8648fe509fa45c2952c3c92547105423e52a18a9a11f294fc5f91b714a762d28fe709ad4a6e0b48116a53313a48128314a52f1e3c4435295859a008a949c77124414a463b89094a51f182c1e0520d8f8e218c298920d22c14a362c19102a51714c4093918b10f321e40be5289811a031a3c2c7850f754a1e3298258a5034a040c05285809a186410a52818f8e4a02941c719222d4a0644985aaa4ff223c2d5527d8e321d9a93dc41508f549be85b88b2a43f15dc93a521585960c62902d129225e051c1e051cf8c5a0fb221fc43f0a961cd28adc04b0781442688480b2a28311342b651098f121e92867c7ef0f4e02e2862c1192261429e01e804109c542760b8805d0a3541e60928e78a0eb16142dc506b8092139a7f6c16b00453f8e2ca926e89c3131c2704fdd864e48527dac57d24093e7e0b7909c91c7160c86248d98b264502469c599214d23462be91088fb7164c3ed48cb8b423fb2464c4c31fc5230e2c98fdc918316847cf48bf834a473a45ec1a5243d22ee2b890ce9167160c8a648af86d23ed20ffc60503fd228e2c9915a8cc717cc331489f83ea41aa44cc1ed20f121262fe9074858307c4160420383d6080a0e2c5990389085e0f682168b57164c2d542c983e20b22162c1f105890b1e0f882c6848f07bc123424383de090a122c1ef048909260f78248874f0e4c1d343a987260ea21d5c3930755136626184d883fb07ac0fe447d8b2a11f226bc4c309ad134e26184d28b53164c2d447598b2e1d620e0c5990381071e2cc81c68eb7165c3ad47578b2e1d5a240c595090111ee2ca847a88ff165423f420183d608020fdc1eb03f520ce4248832904b212441248839132220a3dbc8990f6d1f5e44c87d68f13230c3c4479b91861e6a442c8d311091e1e4698786909b234c42647bd91a61ef23f4c8d30fd1227646988b290cb230443247b591821ed227fc8cb09fd218e46588c89043232c410485f91b2217a430c8d910c5207e46c881e9077238c430482b91c620aa3c8c83b0f21223641d88be911720ec45748559076215220fc88d083d21d644688748f5b22343d6479d911a1e72414c8bd10511f0645e87c08b9f23442e7478591a21e12444c8d111751eae46887aa8b9f22742e748879146173a442c89f0b9d15464458550910722242a84861910a154242fc8870aa113fe44184fe883f217c20f479190c2107a003c791000d1e263c48006a4f31bac8ddc717034a))) (q (ReplayFast.packedGroup 6 0x54162e185c90cc9540e0418246aa030f2424e847ca9ff14ec0ee818ea9fb039c8d84f9d80763e72a7dc6470ced4c462c79310a9f3100c305804107853f7e26b8fdf235153de293849d0b4953d60888091004552562939494a9e7149c2d554f18aee43d42d354ef9c123b2c1378f2c85871a7c16154ed8082182c20183c0a9d71934309827d0cf553a613d8045018d539e2c6858f20815396007801b017d538e30886150e9151ae251946aa9c33ccc77182691c45537e30b83070dc153762c7866f0e99536e7678f0b04c6383aa5dd4bb1dc5536676c82631c3152d6a6c94b51c0a09946fd54b584ce52d2a6cce1d1dba098c78c54d784ce3de2a6ac1d503c1534e00580190295534600480150295533e19e939aa99b007400880c6a99706c42b64de3806a00e40188de2a993285c4fa84a313fd4a7628f929ca98f0d1c78f54c59ec20d1c78b54c38f72226aa60c1d7039d52fe0548106a97b12c42dc54bb9c46098c78f54b983ba455a412c6c5104952de76c8e1904d23ca2a5ac26f1d8d52ce6fe9304a01316343699009225152c63e290b7036552be0cf8fb4a56b42dc95a4825a3c204c443f882505f10e3e15d838ea95b4f348d651c38a56470aa55c6ad10470bd487b8822a95337f4a3b80bea94f25d44a080a711ed52960218150a947003c008916aa943160405681baa93f161429985bc837b301c0538a84836706cc2a181bca93b1afc582549b9476129c59154998ae61692a4bc0471f3b022406047859122218485b85771f390e560628e228347012402684e28343176400785eb02921b748974137805248f40e385490332068c0d0805109fe04dc1ca8784a92b15d42d245458fc221bc3ef859901a20f2427f854508f9524e298817ea923183c36e5487a252521c897548f9f4a1d32a46c1ab03c1522e36e861509c5522689791290226521e0258148a90b15642ad835ca90748cc9bc5481897e426c25e547f9f5a51fc0ea88cb0ad20f5c246547f8a2e05b42468429004551f6248848f0a2e51ee2b481d4a13714d484d54798bb618d2a3bc043008e138aa3ac60704711046a3281d303a205b42085473a2d61db2a07c045281d51c689b916fa22e45bc3b5546f8c5e51b644587f0a8d70e842b88fd710c24ad2a34c1ab03a1519e74e8e5905ca3a2293ad0ff24e9498e931834aa8cb069c0b481cea8c71b2c45d52b98ae24ae2a30ce6b074d4a6e0d3929aa8bf05649f8545d84960a3aa2dc67508dd4f6605293d8a8b318bc035879d1159515e44890e2a38704942bb91c32359515624284bca8a700ec06054518932513e20a847ea89b1a6467c544b8d5a4232980c52326015126291919ca86f04aca1b544784960d5aa22c71f06b5510e2b3876aa883049472c52b382da4aca58bc5230a5a2c5a995c1311cbd44e63ba932b0b7a141c2849138a7f34fe417a532b8ab615649959116a87f215c1f7543d815216040dc543b8bc619eaa1cc6bf249950de2bd90c8a65f0f2499754358af61af486ad0d509ad50ce391876ea8631fac3d2542f8cbe1cd2a16c29b0edd235e35f88d6a8531afc35e8c5ea84f509ca1594291e0d50ae12e82691c0950a61318e08a84f3b2ca10d4211d8d509612e826b1e31508e1328f2ca843097c6fd526d801249b2a0fc049283b185c10a54158a52505288dc159223648f2a0dc04b20814cbe033932ea83315042d354178cea0a4aa0ac5230a622cba312c6270c4a146aa09c6170dc150460f7825d03fd5006a008eb0a7df4fbc2d2540f8c260a1c10a540d8d8a15e48db540ba4ae42a2a04c6c514f545b6386916d0eb142ce38290b30b49501e29888630f8e1c1c27e817ea80b197c7c55403810a090aa00ce9d05ce3a229ffc0d11ca94ff615e8292a7f7094c2f753f9904a233a9fbc5390b794fd636286bf16654fce0cf85830371369e6eb8da701ee38c292ac57724a94f262bb93c9114547de03d833b23ed4a2e9458c18a7e3049446c53e78f261992807c63f0bf619948078246a7c3067c0dc528ba5162b8a99ac70d06d24a348658758a51730349f0928b16b146f63758159033246f2945c525024e076c2be8a6b175a06640ac88770d5a4a2c61085890eee44f460493e7266a1f743ef90b70f8e06d40be80a900ce30447e18c0ea7cf29ac0ed8bad25164f9c61053e1a7c22b8a9f7c8e1111d3f9e45e8ada82a73f9c8f0414d82a600340a653ed89ae21fc41282f4a7d7129c05488c2a7c32d64093857d181a30747d08891216e3f948f08bfd27a24f829f4c0e71fa14f9e8b38c22a7cb1af438253e38afa4f247d053e1a24630229efc6bd0e654b1619b939aa1d7436c3ee4879801601f243bc15903321494093857d10f2135c43b887f201a1f6487581c0a587067c8c4528b82b20664961918b251603ac96253dd824a0cac46c53db857608f29ecc0a9013e0e9c42a8006a7af011405f53d58126008a9e9c07300454f461989214a09f193482753cfa4b24f367ed90e2a797049c2be90e32793224485b9254a78f1a9437053c58f8e05f29e1c39d0ad94f0635e9172a67b1afc99e53bf8c2e1b6a9dec4d3073e11a29ddc5710b494ee634c876ca76f14640ea53b5835644029d9c6132763011410a53af8dd61c129d6c2bb046d4eae11e807300f2008a9d4c6310c6617ba9d3c6470bdd221e4438853074d4e96165872506b5) (q (ReplayFast.packedGroup 6 0x594638c874caaff55fc380564f8dd646eaa06c32b28195936125829eac970cdc18c564981260a92b23d5d5092259160728022ac8714a42b986c5257d59067ec9102ac7f07d4145563d86d24b62b1dc2052a6558e632f80ab088958de29485a71126218c3e3930ea68b10349a2840aac6b07040658492ac67141c3b4541b8c22506a95fc4a307424afc2d256318c2e1b72b17c6990ede159ca7dc48f09260f3c2605433a9f650cc33b562d8b3e1c947ff835cac57197c398520f8656483ab14c6bd0d7e3182b13c41516514a668978535253158960f9830cac47128c54d56218d8a135a9edc33727b5587e03c820b0469060629881810e0e0194316823cac3b1d3c270c53509c14eae0fa82bb04ae09549d493aaac37083418a44718a0e11c20c6d0a7031946ee0ac91baac330ddc858883f0a9e585e86d9194ac2b471c398520fa81a13f49075613a38e0de2b08c539096643727afcea50b6e3d7a989c41501a20704989847cac1f442c3b755f7abee3a7a86fc36721be581680690ef2c095836155837cac170d9c858854f21c146160d28363230955c6ab88eaca6d715049b550df865a437a907c579241d582637b83d51fed581e375836706f6461441e854f11c14f4e29c84b3079e101c207804127a558161b39603a5ae153c91e560186ca0dd61ba9134abff3a5479985b71e5155c67c685b71ef13ede1b181592ae23edc84c55fda01a43bc0e2854f25ad57ee32f8c98abf314c41968706abef3d342db8f56abeb0adc10295f1080a54ca941c771250557ceaf986bf0d7a30f2af9cc430d8a32eaaf8c333040a08d2af7cf631e320d1c7a155ed84b2174c10a55eb8736132428d55e985a205860b08116a6cf141c9b355e782ca018aaf2c50d09960b6c18f55e39e4e3cc42688e68a3e714148f955e189a23e42aefc3d300c557761b38365175d45de2919176abb72394416834aaa77130c2bc885e929f253c4a880228e13059ca9d47038e0613b43845389834a4e22aecc6f52baf059c19d8320abab037c7ea55cf86ca573aae9c6eb06ce4332ae8c719222e45bc2839008ab9f1bac2bc86bd2199573629c84b30b755036298812b2819572e38f8fcf06ba095406155c982de074aae3c57f0d7a0e84881925709a557162f081f50bce1a6c14f551384de544aa1bc6cb286d56263269588aa33097ca8142c385c60b0a94ec571253950ae1779518a8470974a115421a856508220fc397083d1e461cb8790a18f066486348d18c2a2342a5ec587297953060b194c0a9d30234a744b178a622c5a0ffc1eb03fd21260198848ab7b058cade55838a66560aa5cc53b297144e60ed9138a83f0c2ca0f51d78a6a475a89ac71706ca4b5a169c2d32269570e15f834f04820a3a8b4c58322d153fe19c816729fd570629195b4a7c704c49f150f98e1a0d9c87c559b869620c441687e311ca566aadfd113038956f60eb8fa2a0c7131c83155bb893a0f2423d4487a01a166438990d9034a13cc41d40958ada025424350ed8dea43b2adcc05d07f20f6aadbc315061a1a9436d55b5a49e153c86b55b38356168438f858f0ad956c620a9500ab5f3d447c582ed1db956b6ad689a10d7a26baad6c6c50d7e284286ac6cb21a950d628f9434ab5727fc32f8988ab530cfc1c3472f91ca436c397524787320e7492355a78a66161489455a5873217a42eb853709c644a40a286dcab4301ecad055a38ad61d32ad0c399073614f4206559fa9b23c52acec2b90711566e0d2959986d21d64acbc4fd0385565638f874ca6cb167c264839b23eb1bd48fa49f98e3e15b24f8c36926c927be4f78499094627c24f7c9f9093a27baac9c53d081156462b887d12775563e0cf8736ab1b487c7ed91acab1705bc190558984f219ea44fc08d113d561e1969492ab0b081418755838b0a138a468c4df07851cde29288d08c9f188c32785ee8e631cc42a08736ab030cc41c3557f8c5a54ca87fc5a921fe07128a3c5410a9e451aabccd632af235721e2c0470c220f12289c5110a264c2a1afc1f703ea0d7aa83c0572a0d08760f6821caafb41c4100557b83ea09642f28022aaf309746a85577801e031a44bc8971f4155d6aaa8802848b190412255739a5e35441348d62aae3069491e546b8a5a51aaab7c7ef0f3a01a2ab6c79d0fdd55ae2ed867aaad3167c2cd877eaacf157c2ae8fccaacb0bfc18f5563849e0a2aab0c7810e95171e2e382c4aabf18fc12350898c721992101c20321120b02aaec0eb00a201a2aadd0712a8955662938ca2aaaf0abc40995558f164082912c5830e264892aa9c0532a7155460428246aa9f014c10f554d8b3e166c3c0554b8c82091aaa4c5f90c3a51bc0fe55478c3a18baaa2c0572a71550e02b8216aa83015c10f553f8fce54f681d8216aa770cd40c955398c42087aa9bc66d0bdd54d604480e8aa670ccc11b527780ae49daa98c331064154be0cc8577036954b62d485ab0a7e13ac23e552b8dd622baa94c5290b554eee28f93baaa4f1f442d44d47aa4a351a82ac7ff20a954962cd85a103c9548e10f95218c5e547e44587fcaa3b01640745073a0e6091aa8dc53b0b7954661758ee0aa2f00cc1d3901b016154560158db8aa2717fca879015a02a1992a88c61d0bf251bca87c0311b7154361ff9024aa13015ca84550b856240f405955098c3e541e1589031043d) (ReplayFast.packedGroup 6 0x10fe43090db087e5b3c398572994362864b8e97290d8510fe2bf843eae6b46640dc57298d0212542bf842f0dea44cc34197330966066462c972914f15cce43684ba9437286cb8e83712e6e5cb63be8eb2a70f034420a938703714d361e3934cae5302a406881b928cf5cd4a274a1b94320ca4b8e86f522661a0c361972903322e9450d869928ce21ac34084950dea44cc34195d916524d8c58c54678a6615fc21790b7036e0464ac19077204a185436e86a528cd286e1948ba503321a04b96886b0d0212cc24a91f71476286c594572d8afe42dc0dc81b70152046451d958302ce0fdc7fb57298dea44cc34186812e5210bc34c84baae531a0424a84b3171e57642bf8a53158603440ac96dd289d2e960cc81590a62471220bc84109de105a50cc3711432168cb968a190ae614a42d38891216e168c1b88ba5033247740dc83670152469455951fd8912146a5d2ca190ae614a42d383291136211cb9491fd17495ca6b948a1998da5c7450c8ba12e665cdab9cd20b06f95cdea4f83710ef55cd63ec8870ada7066429983291f5242c441f884109fa42dc43187052da606dab99c6f522661a64b8e86812e6610bc25d57338dea44cc3418681092a12cc5578581033202a40dc87cf10d2340450dc0d1289d28661948b9d1432286c3618d17014613bcb75573186c63a92b96d7292e595cbe1b8972d8efa31c4b95c3671d6d5ca62d186c386e24692051c58103320ca4375836726ea5bac7d490e10d661b0c0ae815f107a20fc420871521de42dc431875d036e06e4383861d025a028c94b4fb58a461b147da5727a23e561ab91c12715e15c76b8e972318c15c9637583670e1a4382b91d7230dbe1afc75857239a1a5c76b8e97218d7a1b7c758571dae3a1b14636571f84965212b8ecc6d0a462e847dac1991f695c6e1b18376ae330d8c7d452a389324a8ab8bc36318615c566478c612c525bf27fdc3671ff55bd620a96f4ae0b233c423837687a705941e94ffb8dd6581c2778ffaa8535c14a148c68a4e31bdc93857138b3a0f3c26586f10a355c4613d9288ae1f429c0c8570d8dea44cab85c167067606429bac3670dd6582c1bb84ef26ea2102b84c57f285d5c1e2bf9102ae0b0b74a1486c51a115c0e36a86cf0bdd5c0629685790742134c37e83ecadfb0ca40d283632dfa5bfe27790b0adfb0d8c0d283291f5242c420b8840adf71e2c3d256f98652461ab7bc62d0d5a1c028c1d18303895bc629c84b30b715b4681296f107813fee7fd8704a38f0d8c88191c706ed58b6392962d06ba10b632b842cad3b126c7eb486d8dea5a0a433c1a506c6440c46a900d090e104cb6881c488870d9c958441990da5b7420bc86326190e8e3898363034a12942bf873511aa237446f900d1056121c433884703860714b4e834d072e105c20c837902ba057c15580ed048e110c40183a30f111cbe35e872eadeb126c23e4447ad9e111ab0ac2ab2c295ac62999076ac535ac4b148c6cade714e41e784b30811585632f961506f941a61cd906887c30f8427f56f18c220a2ab54c6bf2d515bbe1999214addb14cca3b9690add71bacb0556e9840a0adca99828b049e4ea2441c41511055b9e3d18798adcb0e8464856e380ce5b8606883c9265a426297cc32d0a621bac1b392f8ac1f1c2cb075647879e591ab6fc3330469585eb0b88c6adbb21ac43890db0fca46542a781c0adb70adc60656d9856e58eab6bc2b72be15b5615b862d2c7536962cc8da4a6270adcb1d94ed2be1369620a80d109364c4c0e084f110be1f726d1cda31b4a16dc6cd56d382321ab483b56d181963f1ab67c39f0d5a569a86ac12b21a95b3612e8ee2ad971deca4f56c98e1a1c4c63d56c78c0e18d2b62c4152a755b0e10e8053212d5b063a792fd1f495afe1659446ab6f0c5430795b6ad7b1b54367910aa22f1e0c88b56bb8da644bab01c78f0ff504de19681590a62166437583670e1a1d64b0188e711d623143e187e30e0a42640bf86bd026d580e80690ef2c0549ee20a8869107613c493d56b98bb217ac36e537f8ba24dfab5bc32d215d5ad67688f3b05ca39ba419c83322055ace2eb85e90db958fe0f9963ead6358a43628d0cad5f175c2ef8634ad5b189431a56ab86720e1ab54c6bd18c95a9e31a8236a36f148c8db56a584f219f2b51d4291d7d5a8619083190de20b6a1c8c337057a0e429aac04d26a95a7e3079588a5f31c14462900d21de4be491e569d83de07c41a8569b8092596ab4cc20506295a5e08982daad2b1bdc3788fa4ad2717642f3867aad2314cc83b92a72b055a3e7f6851a87a70f4c831543b8baa50eab46c64d04b111260f981f50511110e221853f08915a2e87792d6ad131b5c94c56338eea58cc2de53fd840a4ff2947c3fd251d5a1e089835aa31b148c8c6568585760e1ab41c69922655a063268676acff141c284831cacfb0564846567b8ba6178c36e567981a211f2b3bc15906561bac846472f8e1a1cbab3ac775212559ce2918531166159c6141867cacdf0c64190816b05b559b613b9288acd705649ce56698dea1db2397c72f2561140e281856caccf1a94b1856658c1e1844274566385720e1a9c4c59927113346291852d19a159861e9840eacbf1afcb1b565d89325262b2dc61304295966128835cacaf196c14756558d5a0afc188565387ae124a163c10d058d)))) (q (q (ReplayFast.packedGroup 6 0xf241f64c5386c6584a5b3cb29160603441b1910321d6071250cd73114691f3629996ef0f9a1ab483b811924b642dc41f971b16051f362c191c716050bf60aa83228407080c1b8877b293e2cfc0ac8ba3065a45a4687420385fa080c5c542fd85fa080c3e68867865a42bc5ba47cd85fa080c09b82cb0f9a0cb45cb86bd14a65854a238b58876b51dc060404f876a429ca3b81a3009d1f3609b86f522661a0c34084950a6614c4196895912b6294c34c8b8f082a1f3408c90770db21b4488542fd9586080e0cc820305fa219c8c48ce68387444c0e1486796460bf617e832d064a080c2c18137166259cc35e921516065c1cae388d51632121c433962685fb080c17e8199231242bc0ac8199191e2a9c37a943d22661f3c34c900d273a33da40bc49726c50fde09a881705890bf610181370b0606645988a3b2ce61af47ef9615238e48e4b5f8b02840704dc10182fd064a0cb437a8199242a0c8418c8afb02aa0afc1b1871324c6436217ec203164642bc64285850a6614c421f811909c61a04857813705fa0fdc1da85850a66286220cd10b26410bf6b998c8484071a042c28203065a0bf4ae684191d491cb637a8320883312541b18b030b061c9439642fd84061a0425d8ea5065a0d8c4368b0284071a0424a85850a66160c0cc813708320d8c17e81590a6210fc08c907709c61b643688399040657341da83f716ce1bd454389c11912583c6d24b8d882a4c742204b678b0a14cc08c8a1989c60e6437a8ff702e2267616593a506ae07d482d420385fa14c421f8681092a10641b18203026d0bf6340849508320d8c2c2858316061c9417e95cd0e5b066451d8b290152034499081b90d06519a17ed7330d01080e37a81191d3e14cc83b82fd040510fe8ff911d24b5080e2c2853305ba41dcb7686d9060e37a4a198e891d3a396405682031d5910662c181990b3242c41bb84f3107a20fc42090b721b610fc43181b9163e1cb4b674137971a04dc20c899d2e5d268e29483670dd60564b029147111e42cc7d9499d94322e3409b8c5308320dc42c3899d1d7e2bca4cecb8d026e0dc420c96cb18c631c419681592c0a1f0c8b08b66826f2e3420c837119c2110c4759127133a1df45af81370dbe5a8a09bc44311d6449c5af89a3026e2bbc47290b72e4a0c948c98b630232496a5afc5291c6526766708b8d083228641b8899d16be161c75f4b5f8a76110c47290b72e4a0c940b3818f0232496c5af4cf58af646324cecb8d08320dc4b65899d0d7a431c97c8ab6933b267409b8aec99c310646378b8d88320dc4b96841906e22e342c38ebf06e210645c696cb0dbe497c75a8cf521be34446708ab30d8a04ac0338e5f1b6a49b49724b8d971a3ad620c83712d961b7c75a4ebf8ef6546a75ac3710d7e1dec75f4cf58dbe10645a093f506ce3ad25c6c37108325b2c1948a1919d233d43759177118e3f948f08b8ca77b15ec261910311aa23749c4887d08264ef2b69c78b2a711b0e196911a883310643618c6c98b71a6462d561982324f22b09c7132c261cca361c4190d865b4a856c199038606dc0aa90aca70712c42dd46c3a7061b0a0d0c01f034150de1db95a6a70710645b2819908324e0c37a91330d3250dcaec8af123123182a1bc681092a57645788a7923e631629c1c4192706497c6255383883228646285329a652224a9bcc42304ae1962859c5430b4d2dde36f85670ab24de41db90b2883310645bb50b38c1e119a75cc70b22e538ce2ba85a69a9322343f844d98a5242ca20ccd490832286426c853b19e2161c2dd84b119322abc68081a506c65c6406893831079352620c83291432136429d8cf124be161c2dd84b1155e34040688e33098e1b7cb148d489c67167c37a81672266146c244833b1c65136620c8329143233c492f94370d021b7c58b8d0d167a337409591ff0f8a1d447f288cf2c523ae426c83e30e0550de24a84b1155e2cf466e8d0123e70564b714419abb21062411c12b22e1106620c86bf2dfa2864642925f0d7e5bf41948b0318fe0564a1b97150d0212542588a872dc6322220cd1f30dbe208c20c530d96322ca424f8a3a88330ca48f9841915862e5c0ac9436a3e757643408419143247cc92f8b8aa3e72b0c84ec159092a2e2c5c38a530962019cb708b8e974b1afc19483771082218c58f96190a8642c258fc4ef261910661948a192b822e9420c86df10462cc220bc4172161208e35f832906763a8220cc41923ee10643408533098e208c2cf86f502ce44cc241851a9047131c2c181990d7e0ca44114b158d324c82411c59f0dea059c899851b0c520f6c84e91f30646046415f8822943720843e9441986522e9451d970d0d0212542c18329174a1a0c34c841909de13ac2968a1b163e497c58a4a1b81a25b742404419892a0ca45d28419096a2c8a20cc58306522e9435f8b29163203441e484190901286650c8a1b2da75cc461856cf8afe20ec21a87349437286c5bbc37122fd286e50c8a1b2da65cc45bb4a1bae3a0ca450c81990b02286cb67507f89c641fc89756d38d7e5bf45ba56cf99320d8cb7f96d294370ca474f8a190d7e2e94b7e833b16052866b6783712e3a5b2c50d8a190afe5ca45b185290b4e223c877844316d15ca6b6783712e3a5b2c3be8a1b143206642bf972921f231bab94d72b18d55b3eb948a1b16c9) (q (ReplayFast.packedGroup 6 0x53caacbc69709252386470883c8eb74034877875b0eba153cacb579b84da37eabc7c4df2f1d5e6636686d3205d5e5ea0f969b0e9d5e5630786e2af270e741cc846e9c871c3439a4ddd9bba03dc72157919fa20a64ba656538842594ab8ed71d1949586e19e961aaf1f4b2c23752a190d2403406881c7838e071427d92a0ac4314a4b104e978a523a5abc6c51706415b0638c93212d7a1a54b60578b8c26081433d575d86825d72ba5c5292e955e26192831caf0f032ca805785865a0df2bc1d6a30d9e17bc36a96a2a78713249e1518582b20cb48c250f3a1e65832bc0c6e706415dfe1558102aefb061411e577b81a231529dfd3bf06195dbebb78ca4aef35dc4011577788de11ac21084beaeeb3e2c78e82611e615dce0b3833b063d5dc6037970aaedf12a454a576d8aea42a2bb5c4cb0dc1058616a81609fc703442508fe2ac4b07dcb12576980e23faabb3c421091d5d9633a874eac4315c4b10533b88d611b426f933aaec70564ac357619fb21cd2428c7c110a15d7e2b884d2a2bb0ca48ae575d80f63faabadc0650321235e19588d6aaff55fc18c51a78b3a469abacc4a101a24d46434900d0a9e152c9a857518772138aabfc6ad060255fa940c4a900ce4a02a25d09b225a0464a25564581be59129a3d751268d5d5e42688a8a68f12849a3575581a25d4e9a3975189f61202ba7c6992e9b1084257936eae970cac8ff5749894215cc2d2888f201a21a4ba3514f8bde3fbc8a75747882a5d160689350ae870ebc233517b8d8a47848bd8702a653127499494f6a6fb15dc9be952eae831c64990538ba716135a0c5c34103155cfe1ea851a82a7054c7d052f7a0b64bdc011573dad7e3032b9dc09d036548460ac832b24215cde007801f02915cce6fe80c6ae6302b4655572f8d5a4ebab95d0b723595ca689784e90a6a4092b92c57102561b14b1b571d893a32cab8dc61120815c562ea82daae0f099474756ff805617fc10055e9a1c257a41bb56e580920542b71d03b043d5b86b778b0291a3012c4684e97918a3a5c4665031a062085ab6ec88d0ff95b3e08c9122ac0b138c953912ea6f71bac91487070a824dea914c6eb2451151e1b1836716f10f8619681590a5a1664375960506ce3ecc46287c3247a151c383909907c21f7ab51d2fd2d133e9c3a7567399be461c63f4db5827636d2b13cfb518cd584e2949612ac2b14f40a1804ea1f743ec8975613907a211474bd0ef224e3a5ab07c1f7064557a641f90b723d1574e14c9320ab8f0d9c75254f1833242c2a33c6d72d614a0e8aa8507250550ce35696b0a8331b349ab53e586e63a529dec2cf27514e960fb81f506ad4e663c08eb2a6c71b3420c51ab8dae46aa9afc58d2d114c763899398a4c718443079128a4b7046492a51f78086052a438c8710fca07028f9d259223b44748ff51c78c2219e28c6c427091546062c1865f19c2466439a51698d5a139a8b0d3cd27e5451e2ed8678a22f31fc24e8c88a2271a0c976510f8bce19e27dcc1591f720702876c6bd249943562bd90d4a1d71b4497e50c386661cb285fc059004542ce29193e4a15b0de490581b8a13b443c89150778056080275fc3671d6f460489a4eb599025b946434e9da30e2c1274bd41925ad36d60d695e89b4b4d7c2344137ae6204da101c53f0371062e03a8141031504de10196ef026d33862c08ce08407080c64c4ce1815a06e25ccc2bf06952d9e1968b3c962f0d8ca784a19856e3a5a4f8c56b08611efe09a87bf01651c260d2959a8b8315ec35e9102882f105c1bb448790c61ab458f44318dea445a1f6c6d9076e13a2101c371040645fa1d1cb752d6e2b0a101c3a30ea6080c29d83710ef6527ca8d856f07da10c419297248863110c47587e311ca42dc1b390ad172d0e8e1d189f1040604dc21886bd0af614ec58b8119231a21ec46d910316e910c61d18203026e48fcaec8b98874727c410183710746161c1fa951a87470664101853b026e0e8c29186bd16cd0e8e101853b026e0dc491f8709162e046492d87cf0fa642dc3ec885b107e237c1d185c107eb57643bd43a3a3ee125450c80650b06339c6478cd3154e5c6c243852d07461bf421883f49433160c8818c8e93e327c450c8ba293e327c435e8523040614ec09b819916cf430c08c8b17866a42fa4f8c9f11a1e286610191d9026d27c6101923f026d26760d289f0887f0aac1bc43ed8d7a574a101c20306ce1d4c1b8877b1d6d080e101813706e20fb43bd8b3f065a0ccc75143ed887e0fb443383ed158510fe1f681371586161c92f842f213a16ec284833321d90fb61f68199087e267419690af2312323a4cec43f07da497c58b85830332161c51d8b31133a1af42588b66933b160c5818b310e261af49de8733013a23743eb93f2887f0fb409b899d033246242c3925f087e16ec24a84b119a633dc8f98aa6933b161c09b899d087e16ea4ced25f092a12c42c186f5059644cc3418199163228ec59480d107921204a23886b15c642dc3e6c0a7037110fe284850705960c8a1f6d25f085e1a041f6909d07da0cb485785310d0212c424a925f026e10fc08c958307320ee437f8c8918fe47cc54346ff8dea0b2c4ce817106450fb656186810962497c09b87cd064a48542c181990d0212542998a1916ce1ab437f86fd2b4e41dc1cf811924b61f4c42d8b191652) (ReplayFast.packedGroup 6 0x6cac44c57d024e06d2c43c7770b7d455e0ed9156ad3b127c96852dd8b0202a4b4e4177a5ba04640bd817d0dfa05dac42c58d0ad943e60cc90f8a33346649295883acf2152c96b588182c64b9a957c19906ce06e43e7900d21de4e4c27e92aeb0ff01d40c8587d8cea0a3aa61d4c30b5104161be8105064a5d6a9c3c1990152126c9c35747ae8e1f3ac3dc0f706f9581e0ac832d2c0d61e628a8408a64f163c33a9326b0ef115ca4b583382c660cac3ac1f706315ede2fb97b6b0e706ac392835cb00f18843209806913340ec3ff821b0b9222626d0c02d1b4161c62c583ad08cd61be073876f0ace15ac249851703a961b62bd86bd22e93fa61a0807b1fd144fe89f85a6b0d71b1419591b68193404c32680c904b11c7636b858d0eee41d4ad387490e96184422a871d0cf543d687a90e2b0d303ac0be5867824a1afc9875865897a44b425f586382325ac2c30c08b0181617e8138246a84b379ca12585d89960b6ac2dc13714c15096a128bba9bcf1afc3628be49b63379c0758db0b0b3406c05b54258d7a2ed28fac59f23e93b161338ec4a28f17448a35409a8122a9a83bc60320ed502635e9408a2ef1bac8bb4ddf8152377aa11d859284a508c78358599d963b741308ec6b0af1af49469257a4ae33d2932c0c50b1e37f279dcf910dfa3e1a173d2651cdd0b8e17382e305da3b3a173ced105ce3cea932d2651ea9615603880772cb3008c82d9658a40f15f49034f978056553c8388db89dcf17fc137950e9dcb3e5c77385fd1dc93e5e30285ff1f2d614e0ed81d08df714b424f885b0f8e482437d9164b0a30e0418c584f8cbe3062c26c1652f514e0e2c39382b0970e0c74a4ea18d7e3a8285cc119217161261988388b08f05bc0eb94c103a65f842838320b08b0ae4ae1559b8e2e06941b4959ab08704949e758418eea59d42ac97f886b31c4c1ac583f83563f3a8acc52922b160f6447900d034a0d8c86c815511c160ee9468119057e1ab418952c9a59217bac1cc4b12ecd60de04a876eb067076429d98332f7160d62db95c8b0675f840e748338e2620ca878c52921e244d2c18c6eb065a4382c17cf8d1dc660b61328f1eb05745ac93e53b7a76e1dbac14c32d230d609e3c78806a2230d9c3ad9110b04b02349eb53298a4e0f2499458238b0a429cb485821817602f401157bb82de607aa4cc49929325eec447581f83d2073a443c393110d4f9675293e51d3d415e82b8898accb5994274912f08c614d499955518c7e5542c0ec43707ca0e9ac0dc3fd0779606612d867a895711d4255555baab60802174cf451cc63b841748ece9e8b3d1473682e71d013d1617882e51e89605e0778de6b02b605401a80391ced605673180371dad604e01d8ff2b0231a7c162580f8c060bc401a8200aadb00b4ab6806ab01b035c3d68806b01717e410058098ffa2024c03c21f000a091ac02c69901ce51f2c01c36711a5600629c85b8a2cb14bc8b250698a7a41a4011807108115ffe08c94feaffb039cbfdc1e92b915fe60ee951aae8f21a480681992e8d2e362c096b12b4e04641cf8b8d03655fde0868132afeb015403657f3a68a1302bf8cdd507d23dd2bf7c6090db95fb62138492afd70fac54d57e98ae215cc2bb8b88aadb55b40ff57e78b02160c676552f83324294a9757e5a16e22442d450ff833243faa61d4c3020542ee85d96b08b9740ec3ca954f0b960b12bf1cfdb24b15f860c9818f00b200f4a7a546b815651aabefc5e900220b6c0a893670639063629b814303194ad62bf80a9256a4fcabeec051004e03ac03557db8be6187c1f5862eafb317dc10e97d7874e5f5642687f4afa746ccb58579ba3c204c443f87d9036553bea77979aafa302549db57cf89de13ec1f95649ac9209627dec1ab0e4a3ef489941778a5e13ec0bb83f2a39314dc8e4404f8a6a013abe6c7d911be42a232ac65504b15e267a28ee105be3d52666c4a119992386447889b1056211c1a58377057e5e220e1c70d06ce06640e1837909fa2382be5d1d903bd11fe43490ef08fd5f26298832d0e095f1e2c190b721b64964a199102af8b1f3c46a9259251a50ce08c9432af870cc41c5548b8a6e162ca4591309fb33e847ec928caf83020405954efaf8253bc1348e1caf8309bc1358e08af373b74bcd94eeaf7f1c642c487710e955d16434900d2e895ef62b984a70b515eee2ca857326d15e7e2c687190e8d4bee088814888ef13c423b885e88ff120423f84f925f5150e25097ad111e150cbcf57b982c607640e957b787d20e9abb7d76f197d5ed60988de0a4ff049c88d518582b24f727dbc363034a14a47db923d230a403407e927ea77f4efc18857b38aee169a8afc0c522bd5ec609388d2af5f06941b181c4ac6b055428b9634aca70394b294419a26e1062bd6c869201a5d52bcfc5a90b5614fcbcf57ab8aea16a2ba9c0d1201a21a43b686832ea55ea603995deaf4f0c9c8574161835a0582bafc51f2ebd4d5e378935699a314a4668514b8a5e452a7efc57d1fbd52a626394a8a61f14c498753978b1a4e5a87cc57521f1151624f8544999b12a466651c7a38e11a299fd33f0ed95e962118658ac8315d4b208e32af470c04bd0c6a50dc556660d290ef201a1c5cacc579f89de21c22a1c5430b5121c6068887108fd4d1e06884a10b52223c3b7900d10d21a0c9a3579d8952))) (q (ReplayFast.packedGroup 6 0x157428d52378a4e48da39bc6bd0e6d643e5588bf101a2340aad1c55b2b45642e0dc8101320f065c98f58ff8f1220dac7ec5772b1963b61b18c9ab1af51dc9bb51c58a620cac8e2511da23a06cabd1c58d22515c1e2c385b8acfb16242dc47af8c721eba9b6d037225541de1769076a6c3438c092936ca5eb185cbd14fb18d4a405cb3780211f614b3631f9518a3c703b472a51bb8f9e50f26cdc0ed1b3523260cf852f074202a409388c8a3230cfc8c8519fa5621af497a5191828a464275bc52d24893a8e0f68621114935062c791a6982b455c2848fa2981f1a0c0659838871f30841c78c0e982704948f14c0fa526308a1c7cc21071e30341f9c77725890e3e1c791bb31fe467a1c7d19f071e0fcc535438f864a0cb4606877703b60e3a1f9c3f3181a1ddc0ed83371d450fce5ac91bb0dd6467c75b92cd31fa1c7c9da94fd236206ac60780cb0b12166c0338c13182a0f241f99707029a05ec6a087c30ada21a49b043f38b12166c26784c720ea15b425d8bfd085e11341f986ad0e8d304e24a849f20ea2fdcc868c12a59b467cc148c0916b246ec8cf8eb70b124ed4a7e91b121ca03842da85b7181e1bac0338c1517fa127cc868dcb259a30628ddcb5923760f742a48539233e3adcb3e93b522ae63f4606567d83be1c74c7651bb8dd6467c2c49907181a1ddcc6b91bb17fa0cac092967d0d5a44f46045907b20e0d9c5d6919f305230248cf8bfd0a723adc2c4859b0e3e53f48d881ab01b6642c535590d824a15f4c35590b865a1baca5897c922ee1ab460c84c7291244b42b6842d06c1641e8cf990717f9642619686eb2bd1641e0929900b04f1914c135375905a2e628cfcae31d6f52e45ac99030332303453583670dd64dd48a896ef18123064acc8eb7115e15f48cf5375a9722d64606990306ce2ff41948fb532024dd4a198c18a5fb1b3c97e59058e2e1c22c81cbad067661d44c49832b2031bac19495e8b1ff2eb45ac8c0f03320f82c7ed829181163ee0929254b1f309041a749f182de27c4c0f58f78de20b5c18e53238cb64c8ac72d8e52f793f6e05497bd1fb606cac7ac14509cd4dc619c9370b1e7169c27790d8ae8f5d1caa958f186ca3ada2a4c549181d63be34c98a6b15f41c410e5747a0e25452608c32d315d15265ac925f1822031453580a91bd115162a284ff0a924e728d4c1992e8e46a2c76c1df06e24a2a8a4c52f22914cb6068849f079205649969164b1d7161cbfc58e98346507293fc32d24fd1cde0cc8736b1cf003cb9b9690b1cb3f6ca1e58e3880a13020cac19506c1609ec138246b1c30afc40f82f4a62f00f498b57b7805a5edabcfc6d72f3d637e24481d4a4ff0664292927eb1bb007401081b12785636e0cc924eb1b304acb1058d78b1263549fb5707824a5c1ac6ac1db1759634e0ed90e4b19b06947dc57b18afa5ec29c3c581270d5c1e0938bf8a38b06640ac91c4adc75c1cb718e88a51f115c94758c78c164ccac5dd8cd2fb55b8ec638e8f04c2196c12d98bb1d4e3a5411182251b663aac746861f00a6633c75497db2dc6229ac68c179005201b2c67c4570189547e30f951eaa431874a9058cdb18a229aa8fc62f2a3e086a3d7c62108ea035c345888d0f5d632e29b9128b19300ec9bb58c79d1e0984b838e891d2a088c1128db31d563a34c61c61f07d217f4a90d5210439172e08685ca8407412401b84d10405548e30f80572a4562eec5d8de8b1835c1c75658bd80824e52b94d729316562e654f80ad14a562ce74782631d112e26c618b88ae5362ecb94935531823a9cc5c9729317a3964c598eb0b18b40ec10e4a37946e02ac0568a2e946f28dc0538abab18702ac5535729ae5262ecc60d8b5317f1cfc7595729b1725ca4c5ec25b31765a6c18282251d3e3aac37e8eb0ae53096cb9498bb9d5a099c7475729ae52163433e58b990a262de74a8de904be3a3ac5ac25b0cf962ce2688aa7014e02ac5c4485184b60312101c8510271040e0688199014e0aac08187b10f665d1485b8202b163027414957398556029cb9c81b29ebf3d7c7b44fe9a6b6232a0e6c16303160d047f48193031e12ec037813b039962be0939170b15b06ac2d197bab1570c9c9f855278aee067c05395268ebb60e4341875c89ef23943ee871709ee43620e3c86b0fba071a470c19f11c162a630283a91cd739ac0ff58a7a1fa15ac99058a583d262040f248d38afa049c1b188d2b1474acc28d563986721cb29f7c3c9093e120296bc4152c7123a6294849d27de5404434886f111e23a42d2854125ad4fbe29486eb0a9614fc9f7516d8a461af4375916ca5fb1c6c97e542f8b0650bac50c577014e530e15594c2b13f163c33a9594b13b049c26a589b86ce480ac4cc6bd2571625e0ac819906ce3ecac1bcfa30e4a1464c1b81d0888f1f543ec886511be1cd4398854b088d5c26670854f2e11597e2c181252cbd4a5e30e9296a5d30d4c9745587865a2c7cac35895824a0c9cc4a81b30fa642dc3e3883f02f603f41be589581f603e48f1c37d23c605eaa58c8c7119a233c85b87cb108e52c2c3dc54f037152c60928327036661ec0bd5443a96205ea1f9c32d0792019c297812502f61f143e490b7103e21740d982f907de0fcc05280a70bf207fc73583aaa67f510c99f5893828e013ac48c33d2d09623e0cc943cb11b004c060588b8232) (q (ReplayFast.packedGroup 6 0x27de4a793b512820ca485a4975910206ac4ba89fb09323f3c4c091b1019662845534975914622447f291e1257e228c4488fe523c206ac24c91b1276a032c7e794a712ea530c47b48818a5227444a489d52cba22447f291e1276a265a189c56f256e06ac502839d099210bcad9831307961bac2d181ab0a521654477895d142227dc45184c30792223c44888811fca05548f0981f135e24e619a921491df1c348b996ef2b590c4e1ce84c92b6610bc2b792b7035614a45028313092a169444890db289e0f2e4778a13145a436448b893902c60f2aa27cf5921522892189c31321c924e64f68a13145a2584608893886270e6c1cc8409080e15bc29485a30b4e224c431862d0bd2175c1ce84c92b661b6c2d0870f03d2072c0c481852bd61b9c38095ad059608ac18953cda3625afc4c5c0cb13154ade95b93598b4646924bfc981328225fa991c0650201262e4c589130942628295bc72527860e7426495b30b1a4adc98fc94d13f6228c4488fe523c24afe9da899aa56f46c450285292cba223c43484990e4a032ca27868326414a7625e888303d10c6e375831b24a549bea5c993293f3166c1ce84c90b1227e291dc1990389205e293881710d25e228e6c89b0f720402387d8a528d10f2e28f84a10b52224486d8fe5111e21a4269929d0e661cc401b854b0e221c3c2fe931f2a0211f41e58886a37b0464bad517da4de22426d1c0671b45440e0d598529afb04647ed417582ea256a698c5772399220e29e8399073601ec2044175a37a28140ba8d3122fa25b40eb83391106242ca939663131134c60ba8a05237a35f48b38a290e2e067c29485a30022007449a90e3112242dc441890b2a4e262488189ff097a0304a4c80a91a61440e49a8399073a163c33a84672f2612fc04e91033112283a6beca05237a067c51287131afa27fc91d92b7144935f629483992cba35f4448523b926a493491d858b1eb14adeca090ed141d48ee871923b112145f62bb852907320e7491397b31452224485b90db22ce2894389924d27e635f47ac8735013a45f44ff51bd942e05d44ad91bd29722894c8b92b7141d46f64ad8175068a24d49918a2532661ddc95f8a0f14521bac8de990d12da26b40ed97c2a647256c1cc92c3141e560cad3931d82321ab44ce52bf8b12166c89c98dca56f5ffcc2b52a98d7a281a91dc58307320e7485b90db03724c8c39a4d7da1b642dc2bb819f0e264fcca4c8735087a35f28bec58b26b1440e29a86f98b1a0e6400880210df2138a86cca130d7a28b27acca0f0d7a2892478c3312cc5220e250890a896f055486c417582ea279450288f1096e285c4ad857d033e130c2ca84c9073614e4881893523ea28a47ac8717110644d2881c8d3305225b451486f532253e5631695a0896f256c50788f1096e285c1cc95832b4e0464356899d14493d6650b992f13fd12de0ba89e5002214d41cc858d09c6008489486d7029212dc9b28a28896f12dc8c348f182ea0e64478895b114615dc44890b7224604647ac8a0f0a6a64f27acc5771146224485b91230232436c507819f073214d484d84e70d5a4a34489943d140123c64f28175140a256c2b884c90736067c45190f121da224485b923b03723d64478993b122d3d6604e85a309920e6c250952701523e548818f5919e664ec4964f5987320e747ac945aa20752544c74f9589920e6c516993b126d3d662ac858f086228b2668d3cd247526762c192590fb2237c88146f9b20644a20baca05133a4c740ba858d073227d450b852d093a1be449a85ab112242dc4ad85772b1a448c4d6811925511be61cc853712b645f427144b7865a0ca449a9151135905d64ce9591299212dc66896af140a16541cc89f5142e283c4ff83c909864eec2b892b707424afcb21888f11263e5437c86fd135a216c4408f5907de05d41a08934ab23283c4fa895b263a267450b819f0b1e28141cc839d093a564404e84bf08d15256aec891ca63b267450289e5292a27d450b8a25141e12749dd86bd263a2242a4aca05073227d450b8a25093a1c4c2ba9495111e224487790db226a440c8ca8a290d5a26b4c7a89352d6e64c44b6499d93ca58ec4ce59338732004401095832b4e640e36b8148ac775abc264839b13ea64cc4ad819f126a58ec507857d024e6514485563b926a0cb41cc80110042560cad3814906123d2c7a783e32bed2676b5789e5140a28a489a88eb0fc658ec4ce896cac7728a4c148935037e44d4476884706ca242cb7c98f1087e26b4154963b320526764ce890ab1bb1c64c6e5945865a019c92559439e3e3ccc1308f8cb283162cad2593f89920e6c29b91f4b27b1634271593b8a7a47d2c9cc6bd13a964deac1941f2b4d64d62d181e2b26714ec8fa52418e66436c920593182de430ac97c39900220e7400e85871f8612d43bd846908ce19d405f47d1814e1f42c96c51f257d64ae0d2966ab253127447f5789911e5972171c2e32f11649e3569102b24b1c4c2c193f324b21cd401780830166409caaf511fa23e47fac91c71f2785648635e90a8a1ab149486a591f83c604dac8ed0b30d7a4c74463591b8a6e138a9e1c5a103564f0ac4cc52931316466008802129fe4f440a859178b0a5692c8ac0a71bd163d629b98f4a2fb04640cf857722f96306c608e88b22716840b795eab11f42dcc4759118ac6) (ReplayFast.packedGroup 6 0x23fc8908a1091ff0e644a8473782ea0c4c4ad830911ee23e41cc8913125647144cb873711fe0c244ad8175238a26044cb473792561cdc4ea491382ea0c4c18488f7037e077c09b48f9837e647c4ee48f782ea0c4c4ad830907960e6447b89dd143a249c5108367218e2e9435689af31ea269247bc1750626256c18489e5144a645c29d8f5926ca431c5144309862627cc47c89b90612256c0ba81bf140a007400b80e911ee287448189a501a227ba47bc8a3111e26cc4fc8913236a23da4fcc1991146223c29497492eb226b40a991af1402650450849b3945a26cc48b9759235d27ceb7783ca91f3256c4f9857707961c944dc8175140a47644fc815311f264fc55348f98aee23e24fcc8f911ed27ce1898309143a26e40ba83cb037e281400e801701d2240c06889ef23b226924f7c2dd0d7e5acc72949b992b60c4c1e58175144a24d48e293d1135926be9548a1c934308147fe498b8b165e3a4bfc11b0f110c262f483130bae25fc36e83990db6560c1848981a42a0f2a4aec52d12b925fe1898a2502ea0f2c4ad897f0732569cc8c86bd121621dc49a497f8732569c507495d893e4cba498c5890b7e59f4497c53b03bd23e637a934686270c4c0ba81bf140a007400b80e91216034471a47558a0e49f2189c3cb02ea0c4c3aa88f9212a06fc3b8895503c6249e8ec993f134a3ed450348f9925e1d541898175037e281400e8017142e28a41b389310b6e249c4fa80e911f2242c0688e5692630f2c3aa8a1712b627e40cb892f14521cac0ba8a05126227d41f089350a7623e4485967d020612ecc4f838e9263256c50b8175037e2814008801d002e3f0c48589ff018203a40688dde925f0c4c4f249279106077a3aac313079605d40df85a3326a1d543c0895b23b264fc4d68fb5141d1d563aa83cb212a28a23aac31302ea168c3a9878113ca0d9c7b4431382ea06fc502801d002e0c4c07493ff12150c4e1c285e50bbe459c34d8175037e007400b80e9054905d60ba89c506261d54493893112da0e74264892f2b6622044fe8a07276a483c4d2492f924e0c4c4aa8755126200442f480210bae28744978a070db6052c35e81271d0124be4b690e5124e0c4c50e89550eaa24c40088021002e240c0f493d1134a5acc0a4892f024a1afc4f9807d00ce36ba493c96d03561d541cc89f931a6249c4a8c5332b06569c49283092429249e51289e512b6283c608893491ff560c18495a691f3127c48548ef814e388a3aac96d07960c4c8508a16862725b40ba83130eaa56f44e24755940a23bc0ba8755066e249c4dc849d128a487c449885b0022005c15d88f900fa08f4033862d246d1d5650288ef12a20044010897f029606ac2d1839d0bd213242eb88ff27a21b843aa95b3307e572c25c895c91ff4f4447f4951894264a247fd0e5070a0e0c4778011002e01f42eb8755307e085411a475592fe56b43aa88ff13422544b2f8a1092ff43940d588ef0b460e640088021003a22040b793d12d6624940a4850709d215642c58fcd13de12e4060895d12fb0e0c190495d8bae004410a8e2b1f323a1477482f1294d24b617f830109d123be47783cb03560dc4008839d099200742eb892d125e56b4ad9871f324603041ae90e5236260fc14a928b042a53bc3a1895d154e1b1447b495d9c4602ac053894c925f220429a8924925b4f441e548ef879623bc440853527a224961cc801100420524b5984e691df0f2c47788ff12a215dc9e889a1024a58da47fc5290b565c949e8894091df0f2c3aac39d099223bcad98937123224bc29495b50ea923be48c892f0a522814496965d11223f948f08755a7a224922d5c12725710c4e4b68313079705d44e243138a52281495b831311020f2c4f489ed0aea1c34c56994113a21264b2e8891235e23f4430899725ae5cf21e5d2b706260f2c4b098ad1146224c431889121b642dc4408a2d0a5216840b18537328257ac50186e72e1245744c796bf13650f2e18988810b460f2cc569941253a43921e5c5a3256e0c4c440877d140a0f2c8e88529140a12842d5888f10d2220426785a300220074ca080c1097246c47c98e2b019611fc3aa88ef0152029c500897f235e5afc4cd48ef929656c44a648818b1a648a1e5c1ab0b460e7426488f311fe228c44788690e1e032cad889012b666504bdd431387960c4c9e1870b324622044ea93c113d12206502888112ba284445188911fca436c8f093cd135d220650293c112a246bc4d091b1154e5afc06584a1314226021e5c31327861c2cc9192b7145a43648b94313862615bc95b81ab0b4628144408591085e0f2c4be898b11de25724c5c509131623bc508498b9146224486d81ab13ee5c7c4c581d493ef1af492949afab5a494c4d7497d940a06ac95b856f1102168c2c8842f079627544f489758e1a4f02440c3130a1206ac2d18a05073a1324ad9888113a227547e7981f181a14f447e946b139d22061ce84c92b660c4c95b8a0511024c7c3758529140a0044010801d002e1264b2e888f10d246c406595b113ee46c406581ab0b465eec29e8975314223fa4bac1ab1f9e25f2440c39d099256cc2948a1314062584b2e88911fca25d2189d2b70a52168c50283131102284c501965d11223f942c8896112eb47849da89b291030c4c50286eb0ade168c0088021003a005c2c8888112ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb061608d5b1092349c264861b05ba346c68f8d5303f61f9c81d90211aa9349e6a982fb1a4e361c6bb8d7b087a35fa6bbc4c71af610bc21d8d771b0135eea8986391b15349e6c38d1f10920b7468d8d5303f61fc43c982fb05ba17fc15484c71b16361431c8d272a92544c6bf83dd085e4b3c11c4d778c16606a6a9c8491a99347e4248d1e9a43015cb0148498666354c6ac82050ac614342878555109230843a78301063d2126199820d1092132c263872b0db634826bad03d056135661368d869aa7212417d82c11ab6142c286862b1a7534866c28d710dfa3632424c22b013a34846a982fb1b0e348c69e8d8b1afe09b407b80270bfa10f469388b5116e40643cd87a7109202cc05c8005024e01a2690cd910582356ca75842f209e08ac17d84c70e7e35546918d3d1b16363407b80272aa6014c3fa87fb109a1e748248d209a4f18e421e8664899307d426584c91a4d354e2b084c70aaa4d5481183fd08d934ee0fa84cb0992193430985ee9a4f193490042fb8582356c14d8d5505f6346c16e8d4d1a6a015c134953f03f5348603594c91afd0bee56f830705f60b046ad81f50ca6348416e829b1a4d34e6b7d92769a4f35bc6c68d3d1b0a34d46aa810d24ee4074c084d2189961324311860d0bdd347e1348d4c95bf143428783208583027469082c103ee2b7c12082a91a720c04693828f274e361437e8d1e9a4f34f4192825f1a4e131c287850104562d640c892389a730274690832515be097c12082a9098e143c18a8289046e188c5ac8d3d24725d747d54d279b1a1bf46c24d21858234846b882fb1a9934860fc824105520274144825f16b2131c69e8d71066a48e268dc031005e34e2160c2c11add2b7e1608d6f1a420c0417d825f010609042638d551b16363468d90291b0a348c56f94f91afd34866a682dd04be00c469087e703f5348612f808320761ffcaa58d592a3217248104d1f8602363268ec5c9048d346e37e8d70900b16dc3bf42c185820d1c6bd478d8c82552c30e8809111a1a22160c25f01060b7469e82c10f1a20141214adf9a3a356c12f822b0066020c69180f715be35d421e92cd204e02ca56fcd5b04560814691825f098e143c2808d1b023213440bc819115bd346e6ad860d1a4618041c981f30996132468d86230bde18dc6aa80532a3224dc4014d1d9ab6097c11586010726020c0f984c70a1e14049d382051a42346c08c84d103222b7c0bc8d3b1a4e1884aba954a9a37356c12f80831b161904aa588091aa6346c68e82ff1d461a7c68f4d5384be020c8148d549a4334846bb90291aa55686286850f0639564642988b7115a5414317558daeae18baabfc4c7099a143c2808151032155be263850b0a021034207845726a9557626384cd2dc953261ee9022a98717e430f862ea74f188c9d3533b87d24ceaa53cb65024e3182a4cc053042d525607b82b0a8df1af45fc53a78996132430393a6a8d70144078806aa8b716dc260544f807a4dea0a7c185029d42fe01d84c9099a022485f54199a7a05e46914d3b9a3a05e469d45038a02140a08bc17503ea008c07484cd022e16842b683550ca9502601582eb02f255bc10044ab81e612aa3d7c0ef0f5d12ae21b84aaa7ff1884aa293d9adba1a2a764c05708ea5514703c7fb0f5a035a6ffcf2d1c12099c7834df79bee09a4136825f1d9137de6fb8dff04ba381a6fbc26104d637da9e6c6df2eea502415595f2a787187401583eb28de36e29e0c213061d332e2548ccaa76f084c14842e785ce50ac73182ed1d014eae65284a515294e5e6288c4b094a29e29c5d777098140a632095532052091a439c02701f201aa3d7c0570f5d12ae95483e5203221cc25547af81021eba9bdc11302954d961f18a00a5df0fa41d446638be6187433192ef0c5d4d5e0c2988d25c94cf6392916e89eb03f4bf5447789ea11da99dc02d2fb14ad625392b4a65f14a49bd52818a5e4a02500c03914014c7e013955c8b57147c2d552d780de579a95fc03931514ae60b39638a56f1494c4e52ad8a66608a954c5fd30394a76134950ea4fb15ccc964ddf899a377a509c605142549ee1309550a09f09f48274c1583b63052923c647225536860328da08d431a84bf74daf8aee5f9a216c7271b5d04de39581368133026421651d9a48e05d2890c1f72f314426199957ea1ff163cbc150d98b1e5a8a817c33727554046c3a902e9ffb1634b0e4f998aae58b27c9c39327b13d662c6933a8d8714c43614f398a464e2a774c59524f53a1629b93969caf14c499e4ddf8a1e57926d7c6f1283128b637b832294431614b764a1380720eaa508c1990f99281eb4a8320940b1c9c9ab4a038076422a427c5f7087a2124427866694031814a3081fe93f717fc6dc49f993f250c477349f9806210ec07780b293e72cc4ae08ac293df162cba846938d263ce24dcc499154526ce2f185d305ba1b824d7c5ff2a292606105961f2d4d254623684bf076211ba49bc78b042d249e6dc85c32a81244e0b796a091ff404477348f98aee43fa47bcfa30a3244ca39bc69930dd0f2e34c80e7267e61bc3af93b686271a640b180e730de075428a92ac81a702040699108861315f4052812f036905d61898a2512b61cdc0ba83cb06260c244f285a321f24694514473782ea0c4c4ad830903320f2c47b88f90e6e27a449b8159065a) (q (ReplayFast.packedGroup 6 0x45c39087190e4a15644ae8b132a363df4550cfbb197604c48f7495d8ec21564bfc8719167a120e38c872519321c6464584831556120c38c8c8b19fa120c38c8c8b033e14c457f919d1a120cac900812502e61a0c2b5870b1dd233e46768beb12ba142429a81d519b2032c03393ef23da05ea4aec7650d061c8438c85670ac615642cf907f19aa498c1db846f013a51dc0d981490f9e043c7d688690a36032c96a448382e61d943b08aff022e1c8438c85590b3e257429990751eaa33542e892631542120ca5e83b70029120e09287650e322f6c2c091ad0fa61f1c2418531065632d48ff913917bd120e241991102aa487a5edc69919c92a862ac895d0a6605cc38c87211eaa335493185d10ec248043b2868315fe045c385859f08e633a48438ee9002a32b489c8aa0802b14cc2b385630ab23f0c237947702920054087939095432f6c67c8aa09dd3067c2c08ee90f9e46b267cc159033e5eb443887cf0a7e46b2674c5d10ac61564a439129002a043c1d9939099ab156438c81a1124a1d9439086dd226e521c314810f3221257638c8aff240248d40b9814d024a045c8f7913912ba470c2928aa692bb067c09287610e32257466a8fc3096648e467c8be5235233a266ac19f19aa48e6292919c92bb067c297895d229346745f2495d833e04940ac895d22921f1485b9207289948d60b9814d20f1480657f8c8b0ec21c642ac8495240248d483a85b90a3a14e48e1849f19b947be36f91eea46b1c64689520199161d8438c920119fb1a6467e521f8656524a900c49515fe04940b981170e32156483a85b9029a1b7c282851d23de12540cf81250e32159c89c91c31a0212340658bef02b207043ee87df216e1f1c0d980f902f947beaf98e80a387067c8ce8aa699172bfc64591c2a38f15dca5651c38e321c948e38c990656470a8e3c7190ad605540ac81d517dd322e6458719155d322e06586990d061c6464584a11a01322e29581250e321c9490f98fd111e224c64588690f8e120427d832b02fd40f637a93b8a03b14d483f4aff8e3231b208bc71915fe045c6364f65865a2bca6bdc1d92a352dc65b8889095ff576457f871906e227c457f87190e4215648e38aff0ad643f47b2816f022e16d439087190e4a15645788d7b18225a5c83f8c609ecb045c5b24eb186e227c257fc11715fe57645dc96b715e12bfe57f8725022e1c8438c870b0ab22d745d78eb103323d943ee923d2bb22b9a57fc725022e2bfa7b2c583216e436c0db873302321ab435e96b118593ac61b88b5d175e30bc09b93c922e6078c08c86bd1f7630b25b8c53705f92bfeb8b8bb89063078c75941178e32045c57f83290e160ddc41f90db232a15fc2bd86bf0e62210443188310e421afc19487030be63d9c7b286dd2c6218e430e86151daa3d740f583931426212c42985cf115a1ba4317852d22b92bfe08b856b203a43f457f813716992bfe80e8117026e045c2c1872515fe04642b5901d21fa3ac43858b710f971afc8ca88dd11b61f2c431930e96e32b3435f899c95ff2bfc2b5901d21fa3ac408b870b16e2396481e8125026e46bc569503d8ad6407487e8aff16e2045c3928137168a50e45a54b718e421c642ac8f5495ff15ac80e90fd1d62045c38c8725029a2bfc36f903c95ff2dc4a208ad106c62bfa81ec6cb1d0204c40958ab906c62ad280ed01d0ad63ac41b8903d2f761c643908559238f471c7aa86df2c523e428e3c16f0e421c948e3503da03a05bc75881170e321c941b887210e1615643c185b5207a471eb4b8d7aa07b41fc36f89f32c5243547408125172d40767588fd386e2077a5b8cb7106c62d227aac53320fd3ac637a81170e321c9439085591d623df435f8fbb0dbe0cec1948f549efb059cb4b818706393ac608b81371d6215ac87e8725178d3ac62b590fd0e321c94390855906c63df4b4b8fbb0dbe379c7584fbb8a6e41fa7bec1671af5349ea628f408d87058c0ec81ce85fb160c3858559216e436c0db92350e65045e08b871905fa2fbc1b187250e32326217ecd270e321c9408b8f7d03321c842ac832923ba3ed43618fbb16722ccc299907f2d2e42c437a82fc9f773ed48ee87210e321c942ac8fbb1a1214dc83f96972156061c7524fbb9f6a1c646868ea50a760ca439087190ab241fc0c38f489efb1c645f746c3824a1b0a418c7611ed120be0c3907e8c4f184ca3a411782de1bd408b8322879705bc6bd411782de1bd4190856b06e205bc08b95d9303d045e37a8d7703b20c947dd800d0e4a1c84b4b82bf0ad60f2c0ba816f03aa038406d960f1a4e1c641b887230ace1c2c2b18559203a40f41208117053659a42da85b71fa620bc89b86dd0c4e0f44a44931b078608e413d8469200a58a47be482f82ea174410483db275208e403295b92b0632640cf834f105e20c43e387d7240e47bc599503d9f76003439287212d2e1c642ac829f2216471c61080bf207a509c29998e9225d471e1048289051619cc060503d84b602fca138613279a37fa80ec7230e32159c2ac8299052a0adc1109669184202fc2db94b51b2f471c33e4d7b8dea0c8a6bbc56b21f9354e15f83229a4f1c645d04d1f899a617268dc4b108424c249354849829a4e32264c33503210bee18a873f2b6d0b066aa82c105ba212468d8d1f1aa607ec3f3903b05f6414c810861f1b2d) (ReplayFast.packedGroup 6 0x317a6fbcdf71bf155ae0738174aa93163494298e92f4553262c684e8a98f4ec4a3a97149d8b63a48944e0d86d25ec2701c2351406531a6fcce0d1bf209bc7624df99bf2099470154c7846a632414e54ad88464c42a3ac019001a02faa39d5990f9d51c60c2803d0291515e8b38ba29ce70cac739511d86560494298911ca89b0aa407e80f11bb9510e34a86f322651d563aa9152a8830464b2a53cf8dea562a7b3c71f1e7b163cbb24e759e923b5479e82ed05d63d9c83d8e749e7b3d2476a82df1e7920ce0cf8832a79b0594bb453c98cea163cbbb47f78ef616fa2fdc5fb0fed4eb633a926aa74f15dc3e6990731414e46449886311223f94293975f07d21c0231ec7110c7a1cd29c7c119255547368e693ba9e13160cb934ecd8e4a0d82706cdf71d9a3c241318e0ca45f15dc9178fa0a71b05349bd830e93f309bc4fc53158a1a5f42984c58d2d754b8e1a0987ea5ab05bc9ae52ab8b064aaa967d5a722b65ac2927c67528b948f62fe8033074d48e624284ba8fe701a43f99552a46b0b740a8520180a601aa8f7c2631a9917462e8956aa3db020c1319028a387163c236519d804e5b0a8a4d6e31be23a441318e8aa21b1624ae64f7d8b1649aa55dc17528e21a6a490c053043a0fac0149096890715dcbf281b285fb3e746ea41178db244ba00aca2f1242045c17e8abb002a120c38586bf22e62cdc8e28f7c822f44342b581170e421c9437a90fd2cd20e0cb37510d822e1d8496250879b8e36f41a38dc09243045c3ba903d022e1dd44908a2f002a120c55d819f0b0605d439190870232053483a81b70fb2237cc93908dab4e50dc1d984baa10f421c08b877505fa28bc00a84830e421c6435f85591eaa1b7c59881251d0d421e17e8015157a2aea17eca2f15e2120c00a8abb022e28bc17e94a7210d1c8e3908723221651ca843d10d211a4f3c843510db0ae2bb2846d1390e421c9429892c3176a47cc19286f52cdd0bf608b8abb002a120c39087190e4a156417e908d0a62319c89c8f5517720464b4b91f321730c9418c508d945e2bc217eca2f15e2045c00a84831576067c17e899f8a122a82490ca2f1576005424187210e321564b9b908d12424b0c4cf907f0a0e1424b07508d945e5cdc0f981f70e421c642ac86f52c1e142483f86df05d1421e57792c318bd40760cf85832e6a4a327bed84317d13ba629994869d733da4a638f469ce3002498a4aff95de43b45764abd833e5122517c483002a2aec08b8abd15fe39c42ac8c8b0e1628bc28e853721ae341a57fc48315fe2af6241801515762af408b4e718e162af48d78abd0ab2322c0cf87210e3239c255ec5591916319c0cf8719157a3ae2738ce711f7651246834eb9ac524932738c7210e4a5a5c0c390aa99fb147c92742fd85fa515a5c8c00b25c5045e00a84831576045c5c88c410b061c8438c8559232e570446e87d724b204647dd8cb899f304647aa4ced8e321e0a66cccd905c52f7eaf9938e9723045c62081170906005455d819f162222cc3e987c710c6619a55dc1170e4a2aec63b4b7180ce510a55dc4830e4a2aec5b88aff19292dc63928abb002a120c2ac913919162f1c8e28b02957b2dc44514abb8e4a30c200ac725002a2dd2517c7210e4a059c19c90ab2d2e063a00acb6509060054a1c8b9a802b2f7c3ba85592ff22e4455b84830e4a2ae489c8ab52cd21bd435f87210e32167c5178f910dbe4dfc36e86150c1e14cc7aa9075092a2af446a91970afe2aeca5e8014957b5d4c34c8abc99d304648864cd9830e0ba25c8cb6517222f7c66c91391735339619b93ac99b333645c88b9a99b31c6466c86df17be120c35f87751f2133665a68bdf09061afc19585590e321c847aa811902b242343738725066e59ba5efc11717012e465b2848315ff1afc75c4aa1866e1cb23b2c32b02561b14738475f8d32150c5c844838e322e842b58765090653043b2848302c62bfc08b87210e321c942b58559039e0764660857718f2067c55090b91145120e3b2871917be045c57f848319b233140cc87210e321c942ac96690ebe1dd40b38339063a5a5c7dd94491a11336638c855917a62fac645c7752ff12f7e57f871917be045c5e98c8b0ec9335630586092251322e38c85290e4a2f240cf87210ab21bd40b38339063a5a5c7dd914897bf1d9457f87210e321c942ac8bdf0dea059c19c831d2d2e3eec38c85292f66224485b8199240e34325efc719022e2bfc3b287210ab24f8c65d96191f751d965ef8c8b0eca2bfc19587190e4a15dc09290e311b222440ac90b7235a2f225efc71919aa344c2418bde99ab322c57f8765024a120c08b87210e321c942b38c7917a6067c0ac86f503be3964b4b921f0f86403454b8323325658d465a4c8b8eca120c57f81170e421c6439285591916335463c8cc1033e14c48ce8cbb1eaa5a5c1e54cd58eca2bfc241872506560494390856b2cd21d7c87e816f07060c74b4b8e6e9917049439087190e4a15ac2ac857728ae42dc7f291ad18f20cacb108c9121c6224c3e3921f02f6055437a90fd2cd20e0c544831d00ce5a5c80e8c8097bf1dd4b3447658e322cf2241c71909061d9459e4bdb8d322caa4aec16f06451d9695c8aff022e1c642418b1312ba330439287190e4231e40cf87650ec21564294919d19763eec7be8eb292bb120c3b2876115fe))) (q (ReplayFast.packedGroup 6 0x3e7a752c3691d492cd659a8f68972b2e54597814d0dbe50a462f81251d0142ae3bb959c97cf0da47b44ad196922b445f392f117c923865cb836f86de23848559118945f1bd40b18783243628bc19a8320a233576465c85772231595e10298b091f351949ad81d28fb7029c15590ac86f3067c2bb83630fb60de4b2b81b901f603b447c56578f9e42dc806889131e544668788d0ea1570dbc2bb8aa72156228c44890b71e4a3062855c36f11c2446419c90ab033e15dc451888f112220ac85b90db03720274b2b87130e6a196cc225657a23258d68b38d0ca2330dbc47091ff12d30ce4c3a8a0f308d11fe0b3978108fd23861b78b31238e23844b48c2d82de430c630496991c20dbc4b48b3121c6223c80691c7033e339c616911917c530b661e8bcd154e64ac65784210d3258d486148e19662438c1b78969185a2f8c0b78cb91a1e223c877871706ca1d6437388e0985b438c447900d244e446465e496986de15dc6738c2d22ce2cc4871888f112220ac85b965706622a9c7928d0d18320ae44b4565786de510659891c718c14ff60b78aa092d3436c85b871312d130b668785771662438c44890b7154e3c9444790ef238e0d142d18717244e30b49fe82b918314ff6630833106e24ff49458386a7fb0cc42d183890ef219d48edc33130ea283c37587570d060c6415296d727fa0b3401d935a985b30b419891daa3ff343c9138be292d349643999441033e25a41a751db83c2598c5d44f25833e1f325cccb99062131961c18ea4966b0e147924969848225a24bed81d16690dbe5cb836f191d1b2618c96d7059a01d40378fe88d6f083470194ee8bf71a1c2fd447fa2120814b6b818506290dbe1b7897d18ca2f8c8d894fd01962a9c35b8cb9314211fc353d6bf183111fea7e8aa72362032c2d18ce70d4e46940b3817308fe33da353d4fd02ea06ac2d1871f06be0cecaec95d706321e0428686f70d4e0b54ad98fa725aa108c8ed80750bde401c304823a88ff28245068c611a1e11fc68646b7894233da2e7c075046911fe25097ab111e11fc343868511361ee444890db216e21a438685772eda1cd435b86c90bf6173c3e680a70f2e15340d9990b25a211f409697f4a1f315343e64e5b86520df2632c97d19ce5bbc65c85a31cb646943be86df18ca47741b38d112d523e4272dc5770e3e396c37a970d0d322a9c9a38cf69cb7168c3c0989f1cb5319663290f918c543fe38f82cb145a0d5c12b90fea27f02f482d513d83ca3aca4bec36f19ce25f4730d5bd17c525f65538e61067215dc2d1913d0ef256744be513d8e4a1bd4b8693470d3233da730cf671cb725f45534c55892605d24bec8a3112242dc2bb81990f9a30624b4d0b721b606e439a809d2cad0dbe5cb836f191d259ebcc81b686df25f42d1836f23a2168c0f185a3234a168cb96436f92fa168c8e8897d0b46339c0f1836f27325c348828653274a1c7ca21869902ea43fa1b7c5a312fa078c598814d12ce438c447900d12d21d4cb86836f176a05640cc8699154e4e7462a496992ce168c3c08e612fdd259e61e918517990dbe87188930f8e224485b852b0aee04941938e5b036605fc89f91ff036e0dbc013815702b625a44b3819d31fd3986c4d978f1cc125f64be8c8e9ce719b4127828e92fb44f4598974b27a243940b7814d1ce6607437a897d21296076632965f1a2139ce3a983371ce6606e9788c60b023029c9454e738b461de463181251ce55fe60928c60ae974f44598913d2e9525fe091897eae97379c63053618ef207841c54de7a1c615dc6f3812511261f1cba54de797ca379c9b0513d9662339cbfc8c8f02de163c38f9923035643949da93a506b60b5c89e838306421bdc7d390e70e9e185c3048ce4a27b1c7c2c7913d29ba1b82bfccc8f2fcf4f44bf357ef97ce461463257eb824a0cac7374f678cea3d9ca2382b904965fa6803828aafcf438c44890b718c263ec5f157e5849661cabeccf232fa3612c79957b1b07e306abccc197303d5e3e0928bb4ad57029c0d952df8d5a196cc2283108df71c9498a454583ba0ae4b55452f81a205642cc852f00ce127c1e492df0df6151298ac1ab0b421da498a8fc49f3f076429d93711f3e00f4a7f43f7821a0fda9a6d6f5269a3f5abc4c589310d5a06149828924c65a02bc1d0a71f3d5dde2c391a69cd739ac5095769803e003c0c38148aecb560cbafc45720e951be35f946eaeb707dc0f982e8aeb3378473e82671ccd5d4e7118f8d04ce3c7aba8d7e90b4d5cf6295913eae6b3b8479882691c415166029861f28b15c9e8259276ae2f1414283862aae2b3cccb0fd61f1e3d5bb606b87ad10295b962e185c50d155b367448e8f04ba3a52b62cf1f2d9a3ccab61c39b073a122c0ba56bb9e4638441368f50ad670b4482856a7811a4204b51c6550e9959be0468258acbb00e4b21c6052ab558ee7688f0d04ba3c8a6fcd04b20a530b66fc8c2cac73003c00f814b2c4955de00d9576ac631654b62562d9e62388412f8f1cac3f097c711561d9ac6357412f8d2e9bff37fcb0e961f04be3872b0fcf192c3b09b41308e04ac07131cc4255e5801e007c0a855cba9722bc2adcc1310afa3f867f091e0ab6f0cac74f4411a6b61042adac5372a9156b60b383192d420c840899366ab1740ecaa94e91adc63a42abac2bf063137e65da8c65117a) (q (ReplayFast.packedGroup 6 0x16ce2c181250f95028e5078a0b072232e42d980a30eba2f8c8508c8f11c2343c8c38a09864a60ca470d5d90b651d760518391197216ccaec8d0f154e238464783670332059c504875d0b12339c2c080a9215a283c50582a905563064125944717ca575a3aec8e1191e0d9c3758a0f141643fc6308fa9107a43bcafe80cb01a21d7467b4a099a1a431cb77962891c30d9c37581992b321c5c93c88af2672461c3e7870902aa032c67b8325287a0afc18f8ce70b2314547fa40a3872232e42d98d0711c215dc451842f111e224444d886910c21ee40518be30b22343c8788c8f31022a9c06580e7094e02a40808cf7097a3f5c03295b12dea0e7c66983c72b2516462d983911a0e23840518be302c632e44518891216e10bc2bb8aa7094e02a49d393e11832323cc1f87830b21028e65c8d071146224485b85290aee2834504819919c23064aec8d0f21e2028c64796bf18c12f96b4a81928913161c24485ba966706641b190ac9663444460795be847f5bdc11f4b2fa64233b4b3449f388425d3434886972e2617bc7d397428d4f1a0cc1c45b393e616c459885b30d4e2cbc6879829191e0cb439593b5154e3184092983f2e720e3a597c9f30b664d0435349f38b622cc42d986a713e62f8a568c1df27ed27ce19690af191e056419692912dd6343a3a3c1ab0e3e0d7c2c499230ee24c5499e866f0e8d268e073947b1f8d1a9e2d885b31a0e2cc41c889a3191e1a9c8e88be28d4f438c44987c7112242dc470832d03320564bb18ce127e21a9ca5349a39a0e2cc48718891216e23845078a0b072260a456891c71f3e343c6308c1924565b022c8c5910df516ce1c885b30b461e0c65c89f316662cbc6889829134632448e88be4965f2ccc1c8909519225adc4f88be493e716cc47083911972168ca0a842f2ea222446f38b31183227cc5978d0f30525afc6474b2f872216cc2d18783212a323c4f88ad08b6734341c885b319722cc4c1492f1191e5bbc63045b38b6616c468783911a1a2bb48e08be295db06fc0ef81368b67323c2d98d0d1a1e0e4455380a915a205bc80e90c32c512b465688be28b67323c6878aed19ce16c45f18d07091216ccc988b31029a41e463045b396622a9cc4a8c2c8b630e4465c448982de1bd42cf84b50b6643f4c5381d30aca15ac244921b0b62146a2d9c16f0dea12d42db85b3243659a42b598df32212bb61c88ad199725adc598439187222e5a4b4c6f106390e461c889692b7a2f8c5688aed19ce2a9cbde988f11212bb61c88aed2972341a0c9d7e91f8105960b2819295db2bb45688ce707220ce455396630cfa2cbc8af4aed95da0e4419c8ad119ce07746848779154e02a4ace8c6295db25a48cd8d0692d32bb44b4839095db2b44673839115da2a9c6478be32c6652e47165633991e02a468691bba8e64fca716d2271a0d2bb67168aec9f7f0ce4ace4aed95da0e44c208d0e95db2b446868aa719ce323c05493f3216e2244bde8d0687230e445cb497da01a4b021c8caed0722634c4be4aed95da0fcc4be4b958f620402576cd0d07222f8c9e8978087232bb45ca897d0eee076c5688ce7154e02a46fa839101893986acc91ba9c5b459c6874aed9a1a25f45ca8e2d191e25f40ed90fd032e2b44673870d23022a9c57680a9203a23c4b144e2da272343a5cacb95166137960cc819f17852e565ca978f191d2e564be8ad119ce343c3ba91db06622a9c0548b9498c7339c33e80c5309e38b25cad59d07292cbec278d0c92fb2e5c5988d0712fa2cbc5688ce7154e129c5ca4be1a9f612f25cacad119ce398455380a9276a0534bfc94fd307e12f40628de4965f341cbf38e6095db2a9c5688ce706e219f4c27928b22bd25f67308ad119ce2a9c9e8897d15da2cbc59997bd112242dca1e854f235d27ceb2f8c6092fb2b4473089f327a2339c5538b9512fa318c0928fda92fb46c40d58fbf303625f25cace6127a22e524f9cbe1166639849e889f315d9236608c88d8a883159c2b4835a9bcf436c85b970897c32f847308de727a231825f0cb2f17c2398468491c527a2317a8ffc5570ace1d2a8edc015212539866478d071cc251045cb4e61972e2cc46838e612c6a2b4467390e3112242dc7cf963321c6223c8778ad119ce224485b8f9f183247fc0b783312c720ae45078d0f140e1c5c8ed563386623084a14c7792b393e7e0cf8ce09cc32e5c683941515a2339c64792b5154d2b467cf981d1cc26074bd58f9f2852161c5688c150e3e1ddcbc48b490e9a627c553845d2f322ea2568d81d28525eac7cf85872c66634c9e88ad0b03b50a4bd58f9f0b0e6074395871f0eee5e243a6989f154e11741c78df5014e2e5ac0ed4292f563e7cc0e853b29fe0ce49b8803d27a2054416a8318b03b2e5c7cf93d12f023432be6c58314221afcbe657ef8ace15a47e657abaf563e7ca1481db17c62e5c1b881dd0eee627c9458aa7014e2cc49e8911d18c15eae5cb94291f3e466c0ed81dd2dde2b4468681dd2f032cc48e28c609f3f3e7c647574b82ce43fa7cfd74b2852161cbc0853b03ba2a9c2dd8a0b141e343c2588cf70dd64ce47cf8be2af0350a4ba59781172e2cc46878eb30eee3434978989118c15e660538df4af0350a40ed978116625e3eb278be2af03343cba5d4292d531dd49625429885e23846834ad195a22ed288cc33930ea) (ReplayFast.packedGroup 6 0xc6e0b385850a665dcc16b882f064105b63688fd302da2cf459f8b03308244d20b6c6d106e23f4c3bd9075065a05b468c9187193105b619685850a66166c26385b302da60a4b5b97c718de2fc441f816f06fa2ac41558c232db257d466a96ac82db16cc2c18531065a271464d8c3113825f9c18d8bc70d5a05bcb588a87023204fc0a392d526b63fa40cb9945249631fc032816cabf35b54afc56fdae325bf441f86ad216e5b3cb584fd38da23adc7e9574d97725adc6184eb78b0a14cc0b798029447218ca0394330e051b461b8987d03be61743bd90751d6e3464ba68a23144a1b42ba6c6eb14462cf451281ab0b0a14cc2cd84c718da52c4be4816f0d5a53f4a44908d2e993ade75b83710ef641d424a981d30de24cc49a86d0b0df14c419693a530de0c6c35695a707321b42c37d3a514521b42c0ed81d15e22c8c59f8329248a02a438684eb217646c443580cb01ce5bd4594581d865a14c42d98c5118de02a418d86ad29fa2e3462c4eb786e21dec0d58533297a05d475b8b3d14463464375816f0da2607463686ad29625f2275bc3710ef661bc29983710ef652f40ba8fc30b0a0684c3f8af1167e3adc58c587f83560cb429885b318de0c6c356816f303961f6557837103be53f41b881df02ea28ec48385b30da229e2c37c533297a05d49d286d09d6f0ca475b5867a50a64dac2ec37130a747040ef4f0995aa2ee42d9c32d0d7e16cc092854f25563c244638b1eb09f1b5cbdf579f8ee241d436b979f08aa569ac25c71f098e166c36b91ab208a569ac22d2b328a1610e36c9436a1f71ab487d55d18ee25742c20d0ef2f8960de0d59836b077335431a582b828e27bac11d4772eca51d40a4581d8b0a14cc263859b286e5224ba650698b0a131c2cd8fc3075a585425a92691bfa41a2c0dcfbb0d4a5dcac01c6f50646430ca4486a520f641fa902c5851af614cc37c816f01ce268cb048fad240a639c77490170da61b342f786912fda145419157d38dea1cda902c5850a661b5ca339205028e04fc2ec90090ad64b52368d1b101c2036c0d5816f0b0a131c2cd82cb2fa61b4436c9742a18f0664a1e87cf201a02a42c08367215a48ec07a8f5ea147160c0cc8367218e1c3435696b10232428abfcc13d02c15fa60658496a957511c7e782bf2912065ca5557e78b06600ca1990c6a177160c85b90db311642eabf0c1df22a95eb636b95a728ce051c2c487712f3e2b449ca57ab8286059c47c8163027a061cb50573f8b3a1bdcb9f57999fae05d48d881ab0a6e4d4c0b089ef25a9499ea3b81a30519125e20a849698ab0e6c1ce8c549d0b1c643b586f502ce14dc80484c724ce1a343668e84af1f1c642c6930926c644ba8b7c4551f191c8e391916eaf1307a438788f7053661cabc0cfa523555dde283851921f6607aba8c6ad05e9447e2c0911eae9b2814ba1ca2d032920ce2c18832832b3fbc0ca85ee863f16dc7bb410f8b0a5ac47749489021e0c7ab9cd38520b65dda62dd34718b55c8e34c8b28ac735eb43e752d1947a58e454450c58d5a43121bcca3b06f22c0a24bc49725a15c4e0a189eeae132ee48e38ad4adef303c89956eb82b262aab1cc363240542f685b90db217a50f2b1accdf16e302a45b85451835651428b4d7bd1fb663943c288910232153c1cf90db22d21cca3c2c0a90f0a5ef2848d0910ca151461af935ca5933fbc9645353827a050c9ad51e589324d4ca284e85a0b23a1287dc55b032e43ea276d0e106ee13f427691e4ab27131c9319038a6a74d4c2d4531d891a05d2835d28520d54a5684d931d225949ae81b8678a37b0e7cac9513f80ca5b5a83cc569049619d49c2913f20f13a1e36f877b2c523a1a68dd1bd01fd02ee2c4867509624e144f9926b1a3602f405d9295278158ce29d816303b20cd487e95c930ea039c0ba97e0ab635afc98a520b871e442c905843ea6d30cd4c1945958b2a4da2ac9c41308cd473e1d091ce861f156c2b59560861b0c3418753c18daa4f024cec119133954de0568a9ca9bb09bc6f454a78aca07522fdd5010d0a1a1c443441b893e0f2496893ef2dea106c2fd547b95662f9453e54638d0a1a1c4525415889e03125ccc19f0e2e0d945cc9122a81702b454f4709977230c438b8709057e0c7a9fbc1312e45234e59f8bf111a6326a973c57d178e4b9c5dc531583320d9c88b5303813a61f25ccc11917314b9e0989122a5c7058c190522b940e48c28fcc37123a111ae0be80f931110ebe235846d075e4c0a68dc5871a35445e3ed838ea2230814ac2830da3f20c32372c4b10dc9442eb55838ea1ff02ec05e92b326b941e62c3829108de11b425a90229f9b06ac7e64fd781ce6202716c2951e3d35de9ad98809a23065cbdd4d0fa816135a686c1ab303d342600a921a99ef4034bd74ced818a37a2339c6732a6d33862c7871929ba1d343a586692d7a60aa169c6cf05a5334e1a6825f037132467b483731ead323e0a092e298c31dc46304c63896249aa630cfc505323062616d8ef28ca05d4208476d8eda33b43b74c198ed21464973436183560d820b6c16d2bbd304e227845b0ad9303e34c817522150d6685b882d21b60d625f2c13128c52f8e6bb921a941f445c64a4a0d869e282e133992486b308141ac48e19af6156c36140dd81ba038c011435986b260ec92c47cb864e304a3aec42f1f39)))) (q (q (ReplayFast.packedGroup 6 0x494298810f02da64cc2c284c70b362ac44839829150e06ac2168fd302de1ab436993af2e866384463410f82da64cc2998585098e166c1b8810f24be3f0c25a91d7213644b41d681df24d22e44b9b86cd0e7e119ca3b8423256617bc1e88625080d043e08782f586520cb4578410f82da14cc1b882f503be4e0cbf089ef021e1c0c5d890a318991c0e5dc932d18b1043e299837105ea077c9c1816d22a61a04bf099330b0a131c2cd8703225244bca1b8ee92912112c22b8b911ce24c5cb9b8111262203a437b8b2b021e0884a0049ef95e20be656a8859167d0bd60b6934105ea0cb44f782f9077331bc8c38c3085f314cc2c283b90b72125417a89ef02de05b49a0842f3266133c17c86ad225e50dc82c94892e6e213e516923285f352c40928531065a4c3cbe48b1f0f8a1f2427c8fdd216e207c42e82ab03660be4b3980f71cd60fba1dcc2f513de0cb40b7816d268214cc2c298950e0644a489783b9262e213cb3948c188425cfc988484f80ce23042db8dca8e0752c4c4a81250a620cb40b6872b099e1ab439f930f2f924ebc3818b1f2ae21f143e484f91fba42dc42e81b319be03dc42783ee93df05bc0b699330a661614263859b03561c7c8d8842d2b660d7c7e984230da617bcba186f70c4a0b5428d80611fd2429c0d18239052a0d7217ac2f506522bc217ac16d26824ab40b7816d32661cac2998585098e166c0d5871f236210b4ad9835f1fa6108c35686d30bde5d0c37b82bf05aa146c0308fe9307e27bc08c8af105ea286c88552ad95e22cfcb7c8b028dff4c5c95643f58a661614a3b80c1172228821edc16711f105b60b683db30b605b41fa858502ce0634c8b949f06e21dec37a960f11f10fd637f816d07e91bfe0b7816d293e1bfc299858506e2600c3bd51a9893646a2954c03b26ad366e2b48d9aa53b1ca49bc528f8be64222255c02d095548f62fb92ee93f302044fc45cb85c2172a1b0c72506c11d563b88754a2bf00ac94f5149887a48f27d9c3012ccd3ade2be92b691d700b495447e38bf24a723dfc5372e250716023928e83871c342c183672562239486d87351d6e16640cc86eb1f6613cc42f8435038623ac3f181c501da42dc0db802f04da0204c4b810b174a61b43df41778a5a05da7f6c0212fbd3e669d298549ecb10bc8af44478afe111a784d3a525ed3ade2c192ae9b630ce4c234da7ad86591a6cdc5611f31213e136884e963717e4a9144f786d213da492c12b30d521b62c18a108dff05b487283f5b0b60f6e0b68371293e1decaec83f516ce0dc40b6949f0ef61bfc1ed83f5193242bc75b892487b70dc40b6949f0ef621b41ed46ff87ea2cf21edc16d293e0f6c1b8877b23822c6a1edc37102da527c3bd86ff06e205b4a4f877b0b0a166c26383db306e5c3434c8b1b87ea2494680938719e124961fa8bee87b7161429981a1124a0dc40b6949f0ef6497c9c190e516361bd47e9831b26fe2e44738931701d20f6c7fb8fed28ee2cae6d38db101e2366a58dc2a902da14cc9c190e524be0fd47b2858503422494340849506fa20f4420900d10d2218c3e38fd306361ab408c8b1b163e561c27c8b2b26322b5a676c5850a660a4c145808d07690fd61b8816d293e1decaec83f502da04dc784914926622f645e380a919da407435693132b4d4cc61b8816d293e0fd48a4877b026e1614299925f15aa0cb45ea8bc72f8e1f14c01815522c94526784816d293e1a042c2853306e21dec99898ef09760f74c498c2d0bb2006c0f981f50bce19dc1da914905221522998c53309113c261fa816d026e3c2456a85b32e993c260b683710b0a14cc0d08925293e05bcae490fd11f215ac85394771b6637a407b8e952ba61dea1facf0906e205b41fa949e9e135bbc78446ff8a664e0cc1581750dfd3c260b6813721ca3c221d9c5852c2a645c2cd8fbb07661bc41e9905a8767645c2c295832d623eec1d994830d4a0d6a97ccdfd0769453e196837d107e210485b8863221650ccbe4448786ce1bacb0595e906ee046442084872d61446e24f8dcaa19b1bdc99850a9835616142cd84c7059605bc9d297430e4e43aa74ece9d1681428e298819925f20d9c356986322353d961948f649fa71614299859b098e52247748a05286e06b40b5974296375f24382852d163520be23a93fe863716142cd95832d620c6c1db937f2cf606bc212914e8637161429996b11eaa27bc37886a51fda0c8a0b6c53306e205b40ec882f0ef60c6c68c8aaf17de0d9c42c8c6d028a3f4c264c16709913f4eac1839f20ea1254299806507fe4ab466e94bd0a5a34041e492a1287d21661b3832932023ea4a788119108213bcb5884eb90c65cba18dc371105e1dec83a849502da07642c2853309d6428c55881671fa6337c18d852d028a0cd4ac18191073e019495694bd1a06040c1e48c2307de5afc42c97c719353f4e7e196f119e64e1c681431b905e0dc40b681d90ef613ac8518c6f0d7e16142998cdf0a5a0c6c37386f122ba41fc9c788c6863720bc1b8816d03b21dec27590a30b0631bcb7e831b193513ae2c1858517e2298437584eb1772472435690cd06ca2f2eb778bc689d7160c2c283290d7e42a492288d511be13ac296886921de211c5ea92ed1cb63f0cb78868305522f645ee82a501965bd2417d5d902d91b462c190a9251a2f2a18fc31f1f0d) (q (ReplayFast.packedGroup 6 0x1dc40c68a29144e5a4409e80dd2f711a36a5e938307eb1dc40ec8bf087b302640b6837107b20fd425d8bf10ee224c21fac1d909761a021ecc17502da02643df83d90132059c0ba816d03b24d0451388f887b314cc2c28bf112d61dc438c900920b21b3460787670de63e9c3a643d38a660e640ba91d92f461cfca5e4317896606562f786911b4d051e0a3816d01324544948868d062e02640b6819502ce14cc2cd84c724e25fe4216929123ae1614b0a83d90e3e454439583d310b226b44d48c510bde160498a8fa504a6439c7848f990ad26184aef865905320a3a1e9ca29144e33cc2f793871a060f3c259869123190c5e04c816d032a166c2c2961507b2051c8a8872b177229844b68bd9065202a418b838f2c1a20fc85b910b0232497218bd7f90e3e3f3ca238f0930c20f4c18b8e10832b051c0b6809922a20654948868c832b0f640b6809922a21cac299858507ea065442c836718a24e5c2c080a9262a3f3c0d783b51c4e37ac2db8e24832b0f640a3816d013245445dc8bd5032a2f621fac16d07b24a4404c915118de337c6798195865212940ca43d982da1c7c04c83d9213644b425a8fc3027a220c39f906930e215a41af43d9828e05b494887c901321efc38f9151098e0fd41ec885906ce26b44d48c4b2e7231641e4849f01a248ec3f087e510de23b4c4143d9828e05b494887c901321efc38f9151098e2ee44b5896d17aa0ca4b9c83d917b91f260b6809922a21a364f78a7887eb02640b692910f7e1c7c8a884c7145231bc5138ab119be0ca4b9c8d0307b3127c0cac33b2bed051e8508098821f5ea47f44099832a0cb41fa90a3021e0f645ec809902da519c0a386d70b0a60a45e38fc10a6644a49ca837103be2984340910d015212545c68bdc87b3065419683f52146043c4b59829178e05b41ec8098821f043c0ca83f530521a3464289c10dd61d4c19685850a6605b404c86d722520e7ca33811932661cac263859b150e1f24b3991d702de4bf493892332f020e3c155914e8f93019c252930702f513862a081b4821f06541fa98290dd61d4c196816d0132519c08c86d70e5644b40879673150e121e033817b0f8a1d4485b88cf2bf2442a1fac19502da0264a33811906e21f2427083f5090d138604c816d309e2ac40ca816d0132519c08c87c9309e33cc2c084e11936448c3ea8865033e0cb492580650fa6161429986d722520e7c03392dd2ce6340c25990dd0c5a288a270d467028e161429986d72252131c2cd871f1f8206ac27047c982da0264bcf86d7225a337c0ca8531065a16142999129073e519c08c872b1562019c0bd87c50f9242dc42e910b036619d404e8f5918c6125484f8d0287b364cc1ec46ffa26a0d94aed43d9a5fa519c0a386d70a661614263859b1f82612c7d381af20b61bdc1ec968e863f0c7c755468d82da02642c285330dae44a4a338147098e166c0d5871f1f82043c270d037272a3f34270419582da0264a3381190dae0dc40ca8ad507ea2cfcb70836703321cacacc8ebf09ee1c5c8c399050f9e20b419282bf03660d34ac2825f071d0fd6bcf97ac832b05b404c984f167e519c08c8a3b032a2c8c2c093b51606427489a43d1a76a2c0a0cac16d0132613c59f893328ce04fc0a3811932661cacc21810f160663c41b282a924164d6cb6c867525fa0a9432791aa821f06acc25409982da0dc42c28099032a2b443b8810f15e22ee4637832d21450be69fd835c832b0654196810f02da64cc4d483d1021e16140b684c70b361c7c0d5856d013226a48eb99330a6605bc21692710bde195c1ae419595e2043e0b683710b0a02640ca8ad10ee20ca4087872b0a660be4092848721be60a45ec8bc70b0252ac1c780ad036642dc41f960d14c1065604c8329021e0fd429881950d1a1bfcc148c85150e02a4a58989502de4ebc4d186ad171a322237fc125065233cc5588c9b0b02067c8d6924b0f9e1f4c3ea90b710d2219441f8065015216041948533312a288c72d862d01e258449a68d02832b0fd409285310b0a0264194816d23ae043cc998533098e166c0d5871f0e061bfc1af816f24e210b40ca82bf29121ab49fc93ae8dff06ac092832923ae131c5138cf3156202a40d987d310421f1ca49815524e210b40ca82bf2ea252221fac10f02da64cc49983f52ba24ab21faca3b16460ca40b6872b307e0e3c155960d108646c4a7e87b50196477c59443d1aba20ee204cc099021e0f446258c5107ea1bfc53c93970152368a381c7710df5121e298832d17e233cc0cc911e813302641e8810f02da14cc1b883f50dfe077c8aa89ef090e437c5ec90d317a91a369a0816c81330f44092832d021e639c0b683f50d1a121cc1480992ce62a1c5b88c8481331614263859b0e3e06ac2b6872b0a6653f4c1f9005097602641c795492b3d1a360b699332ba1121e092832d19e658d455843d195e21c0c578810f31ce05b4c9985330b0a0f443b887190b72402425d92cf0d9a1a343b543d18652043c0b6872b14762c8c58c92ad307e0e3cb06883d29fa46c443497e91651043e17a83710a6605b41e897e1090e043c63790a31771043e1b8853302da0f44bf0810f13df298442c8ab0890f0dc4299816d07a25f843818acb090e2bd2381c3710a6605b4bf082f887a3043c1e88329065a28ca1e8c16d2682043c53c810f1476) (ReplayFast.packedGroup 6 0x3746378b3f065a44fc91643f58afa1c221ecc35925220f6485080dd2dde2ef21ecc3590e3e162439580990b360dc41ec877128864a0c3b4876b03be141c28686ef32461d1c0d58c610df63064c1f967d0ada0a6c1af8ecd1f4e0e3c22790071bed0f661ac872b0eb60e3c1ec82ab15610f663ad83d90d260d6406e872b071e4ed453e82ab07e91d6e1ac80dd307e5afc5de469395b2298c4b8816c87eb2bd44d8816d14f90d661fa835906ce070c0cc86eb0b2e0f64261857d0d262434488875b15121c5c27b927931e222bc42f90b7105a05740af808722464f841a6812f04be609a3adc0dd07ea0d640e186932dde29ea349c3f506b20f642be81c30eb61a4c64c87158dd61c52349c75b07ea0d641b3819907b215f40e1911724fe1d4c06e809906e263c45828c332db20adcb6b94f900f620142c3877b25c2546c0c28692900b32046438eb5094a3a6479b88051e691d6e1fa835906ce06641ec857d0386219488b471589ee22bc85b80ed27c1105e291836703321bacaf490b1082e43841bb812f023e057c35886c10e2a20f4420875b2bfa218c06692970e0d12de75187fc86b30d645f7886f06b22d9c1ac83f5096e1d4c74e87dbb052326225bd6ef0132028c1ac83f50ea603741b88af3029a049c7434359906614ec1fa870d0b061bac06e886f02ce220c192896d06b2148c35e986d10ba494c920836506e6577408c88dd0c5a296c0c8925d0f6e21f4b6c8065177e134c25b8ba686b3160c06e8099154e2ed45e18de5226a0d943ed88e506b22ea24b6c83310de03744b5d6ef1771220e04c9243014521be1fa875306e21bce0ec85530de5217629186bd1a1d210e56596ef159920ce1fa8099014661b41b28c112dc202640518c110fc11f260939908896f029c1f1810687eb12dc1fa8aae896f0fd41ec87c9108620cc37a84b7150d20ce1fa8ab0896f066435e83630b8220cc20b88d5057e0c9480684b70639210e3e48137037e0fd406e837110865f2c53c4843adde29f23f0c0dd15e10fd61fa88430fc2217443795d919325adc59e486f85560e3c432c0dd2d7e31b242ec8431a311f8642183f5033206fc1ec857d06e2217443295d903be21bc1b187e090df286488b486590ba210c1fa819907b215f41b88a2b193a05b41b18b33168256fc054853b01a233cc682877b2979217642180dd2dde31b2421c3f510860dc4aec8aec90870fd41ec88431936216606e96ef18dd210e35e857d0b82314c80e88d501da33da412c4251b490fd61fa87c917de0374c988c6c8fc32c144e3816c8fab16dc2044709824e0cb438447c987ea0f64aec8c1115aa304406e816f0dea4c2c5784709a19213f48db47038b0e1bce3bd8d7a87eb0fd41b8877b11c22fc22c8d1d50e090fd61ec8d1918222cfa0b6c32d024e15f4291921306fa13f40ab815b107e21048db90b71fca1f1c90686c103663adc0bd83e91f25037604c80dd02073ed405140dd81ba0ca404c816c81bb0fd406e80990146478443f87d90d8a148c16e94af02050fd606e80990146148c2be81310d8a0ca49f682bf2892065ca2240dd8132028c8f0887b11b621fc3ec857d026203748f49195155d0376194809902da03721ecc0990145037606e80990146148c2be86c523c25124bcd94af10f6153c05488db19e6465467883d926822f021ecc5890e062f6206ec329013203740b6c6eb2602028a06ec5870652026406e80a30a4615f409886c523c251249f694af10f6065c2a782bf11b646540b6944519360f645e3416d97de428464c40dd86520b7404c80a30a4615f409886c523c22094a2493ed295e21fc0cb82bf0fb20374a22810399364d0497340dd85ba053436f8f44813305b404c80dd0206454453c414786ce2cc2081c10307ea066406e814702da02648a88591186213dc85b943d18a1164608183f506ce06fc375875301ba051c0b6809922a230c41dc933924f222bc1928c5902aa032c2c887088d1b06341ed43f5820603740a3816d01324544618819f226a461c4728325216e50f41fa8bb31332266cc1943f5a2a20f4c5dc89a93065040e0b6809922a20374081922118dd071e08192191771040e3b88c6e81bb037442c810301ba051cb7c8a86820703740a3809902da5be408185330b0a131c2cd8bc71af60764340925f2b9a1254642868d1911040e04c816702060374b7c814702da45442c28bc7138a27040ec818d2f565a42081c0dd2df2051c04c816d0f7e0f4c5e389c102c6076447c40dd82da4a4c08180dd03320ca40a38c9b06c6105cb7e86ad0b0244b4679410382da4a4c0818cf30b0203740a396fd1935040e04c81670b0a03740cc81bf0652051c0b6872b0a66131c2cd87bf07a61f245138c9b19be0d8c08184b1082e3ea4356883f225e50dc85b9385023204f4460910b0046022c9d641038a5a0d8c0cc81bf0652340cc87849f07925ebc0e391832542040c3f090b7105a215c437967927de152c29f841d069a06e43c680f72411037606e809902da16145588a6107b31dc46bd40dd813205b42c280dd07b244341fa96f087b305b404c80dd07b21bcc9498bf08de714cc2c284c70b3635ec0ec87710d0233cc68184950d1b02a45c6873925f237a21eccfc307ea497a06ec16d013214cc1ec868d01ba25b45f8896b0ee23a1206ec16d013216146bd816303b2))) (q (ReplayFast.packedGroup 6 0x224c431888f10d214a44128a6d1566245455296bf14fa51ec8ae8aa709f25e649518cf2904b5764b7798811fae05d445188911fca42dc19d9875100a04649a98fdb23d20dbca1a91e118e1201619d98752bae141c7eb81750356058c0b0819100ea4b523f0c2b7040a505a3e4c1ab0e4a0d7ca218fd702ea62042d084c70a6e16349a987c9261215b436692c91b351f267eb8175310214dc2c69353225d1da689884e719e60e7c3c246fb81321bec38487470eb70cd49e74747810e0dc400a84310e8e028c0438715033e5124633474782c61bd4b07831302ea5eac29b978e8e2b021c64a46c9866a058c3644709810e345237dc0872bb2307cb5f8aad3102032c7eb8175010e307c50f8c6b19fe60fc68b85832b821afc685979926a633cc85e841510d65a7492e8cda8d27228c44d8847112242dc2bb8163014e4e9c1558f25036612a472d8c3102325d7463f4541814e346c0d944878c42087cb6e86888903096c12e825f1d124ecc6f444178dfa3caa1ecc0a72a6d0f26062858b29510de69ca829286ef162c8e44359830e5df20b6c00b1049051e2c5913129161bc4c0d40bb8b06465a04cc0990176051c0b685771146224485b835921e22b6c51a8a1115990d6605d816d028e28ec1a288a31136211c44890b70aee0d6415587cd1cb60664421435981322b8a0b6c147010e02645708a3915a6029c155819906ce42b421f85410e11051e043809906e2051c2bb88a321e2224485b80dd15b628d468887cc828f021c1b881e901322b8451c82ab31e2439458040bb813202ec2bb88a3112242dc0a380bb1146224485b857702da28ec1ac970d0d061a64594854315a90d6604c8ae514222b620b6c08706e207a404c90e5166e15dc4518891216e051e5718a3b025f3c945814099825e026405d857721e22c0a097c0dd013204bc1b38ad4825f04bcb5f91dd15e104be043837101ba078c04c95c715a5037604391f881a75f4c0ba86f502de583c38c81d311f2574c14d82070511026604c80d306f202ea069c09901a61c7c05d8577167e1bd4b868a3b268e5c8a069c08706e206fc0f1813716722d0445191a508621bd4582870b3079026604c80bb01a62b54451889b108e224485b888f10d215dc12d808706e224cc49a8b3f16062cbc9f091230d0600bc08c97bb2fa6156c59496c115e24fdc72d80a32f1e14d458c8817093a0f24add8481083a03b4a8540d3813260fc56a40bb810e2cda04ccb3f15aa3ac4043c3d90132051c553857d06ee05b41ac872b010e0e3c543836703321c5c27b98f1216e20b4669408787b202640a38aa70afa130c0b683770dd606642cc825b01762a1c54f871709ee49e445798f12c62217c0af80872dda0ac205dc25b07b203740b683770132051c553836724fe15f4375819906b210bc4858909120a241c51d8a870a76059c19a84f724f222bc05d90b702ba2a8c0db81b9025e034a1ecc0dd06b205b41bb8099028e2a9c1b3927f0e565afc1c783d9018a502c70a43d99216241cba58a3a81bb051c06e8a78828f05b41bb836703320d643958099028e121c34986ef262a0f6464280a3137e270c054943d0f92105c85687cf0fa62c0c80695fd10b621ec9c980f5089e13ecb808c7e8ddf15f42c08ce68d270d64243816d06ee1cac04c80a30afa56c2243c14702da0ddc06e90c718a1051e0b6837706ce0d643958099014615f498a83d90f9219d48ec814725fa5afc4e08b030a76059c19a80bb19120814b7482b72dbe03441498c7f00ca57f404e849f1729051e0b683770132028c2be83d901ba051c61843d98e2a63c20a3c16d03320ddc1ac872b01ba02641ec814705560e3c4d689a920f23f3a1ecc16d06ce06641ac872b01ba02641ec838f262a0aac2be977b2b7d0f662c4867518b2511c12580d103260aa4adf437786b24a4c55883592526121c0b6819906b21cac04c80a3193615f41b1911702da121c1ec8c9b06c60264051857d037e234c0cc869319e602a4a1e8b330f9e1f4c85b900d10b621ec41f97af27260ddcb6b80f509f601ecb808cde8d270f640b6819906b2121c64d8363037e026405188d3066a059c29d857d1452289c33a80bb321e5ebcadf87dd055242dcb2b81b8890f0d64948885887b3037463741c7a30e2eba0b6c1c702da0f645e3819f0e2e0d9489a88e5105a0d3412090b70132028c2be835914c21d1ca1e98f127c22f64154930287b303740e3896b02db05b434983d90ea61bbc2434693864a61d434946efa30e27044e29368890f03741dc89ad135228221ecd0a102db1becc14832d07b21d4c1ac872b01ba1bbc5438c7f077227044e2816f25fa05b4155838f0666281cb74416d937e02640b680a287b31becc1483d90dde2a1a1ecc09901461bec196812707b21bac1ac872b090d1d1e1ac872b071e445c21f854f0e135a2c41e46fb8dde0f6404c80a30afa148c3758b03226a461cc7888e511ce0c9415490b7105a218c8848b988ddf0f649da835887b31d4c06e87e1065a0ee404c80a30fc20f64c1f835887b30d6439580dd071e29e415589a702d9071e1ac9293038e0f62349d7b92ad660ca227c07b2dad071e0e38bf11452289c9b441c786b203740e343d995620264051857d07b20d64395844f071e0aac3498f25216e20fcbc28b3e8d2727240b68b06889f026405183d91936) (q (ReplayFast.packedGroup 6 0xdc43c1817310611b263648087013205cc1b889f123a202643ed8d188d93021c1b88783013205cc41886c901320cb4451889b108e0df415481731822028c44890db216e223c4158577010e0dc40b797bb032e06e404e86ff0e264a3439a86ad0cb65ddcae183228dff1b24043809902e60dc44f897bb23a21c542bb88a3112242dc0cb81b702320cb444d884706fa0aa460880a30f0647440b781e92ffa074c0ba95c52902038475d86ff141d1c5604c832d2cbe0ee237fc16f2f7605a42ad98931fd11b2604383710d9202640b986ff2d6e27c45f446ff810e0dc43c19095013205cc4f881e30d251b260e18099010e1b24c148d148d935afc38a41c3810e0dc43c1809902e6070c00a8eb32436078a0e1c08703860262349cc97026e2f120e1c1c3305231ac2d98d1683870dc4043809902e6070c64b8d1721be47445f541c3813205cc04383710b6630bc63581c323a22eda0b4c169034e607a343c0990d0b1ab436b85ab014517ee04c832d0a12055446c912e87eb228c44890b70aee02641968173010e0dc49f8812502aa259a052d1630d5a0fd40514099814a576404c45cf81ea5f3a2a0c6ad0d7a472405144318596444220dc33b03ca464a169c6ad061e3f3a0dec08717d1041639f95632e0503fe16994430b1e3e9c7e096bd253a5c0a052c08706e202940f2808706e24e62052c099086206f407f80a50aee43c454340ff814a15dc87880ff1146226c42380a50f72224c431888f10d215dc878816306760c6419089130a0e1bc437b800d0042044c7d6925d0196039c20d8329184e30ac25488e906e6041220dd87521e214a43758707275e0df431682a9055608dc2a08bf512f225dc6008c052cb63d44359841a8a8308242f7824f053e1a0c64493ef18fd03fe38486c90d2625ea052c0ff276a06ac07f871f06be60fc052988101963f5c0ba88a311223f9485b888f21de21a42bb85290dd615041928329063229d447a8a65100a0b5408c935302a206cc0db91e9154e0094056854d0eae135486886b12a021a143438601110d15063a9808706e2173a07fc0a52dde03fc1948a7881ff1d4c043837106761bea052d6ef3102032c7eb88a311361ee44238891216e058c05282ab014e4e9c1be8e5b036603fc25084a9064a04640328feb188d02967eb8541307e06ac38f835f3102032c0ba88a311223f9485b888f21de21a42bb85290dd61d4c0438371100a173c08c935306522fe44b98bf709aa434435886010aee3f6c0d981b723d202942a685fb0ead1506c4080cb1146226c3dc8891216e058c37f874718420aac19d84710a811d1e0b18fd70dfe4e94451889121b642dcbb686bf0e8e4e9c2508c588e8f3f5c0ba988128de4d4c40246ff9fae05d40b18fa303560adc19d9875100a0c640c28113046a01249ae41bd8862026404386ff037a5bbc38489030f1a26f2384c1632616141c647833530ea1c243a3478d855663c20dec087037a0ca463341bd8dfe096c3a9808706e2461c19d86fb0b9e06f448994751c21173e19d98750632058c7d18fd73102201416a871f02ea06149a994a528a201242e7829505321e047878f5b1dea3b4c70991ed1b891bfe0b180870dfe0cd4384987526161b242838985191e1d1e3c688248d930cd4c3a96d9089e5abc36446ff810e1d1c192832930ea2fec18c82bf0f9230bc0cf87170dfd1f2604389a5310260fc4028c6902324d4c2c1885d18bd1d1e37581630b42021c8c38747180e26f44dd8c2f2602323426385372f560cec92e970b06320c8463e80750de21bdc2969245192e5a542c693092c0a44bca4185ef049e4244bd2474782c6021c0d58fa31fae62040ba833b100a0c64c3a818505aa4d4c9ae80490b9e08ec15b862d17f645ec60b470982760b3494d44f99b7e03ac7204431813213e421895d904b61c243a38163066a61d448b83190f1a20cc98547479146226c423889310c622447f2852902c61d1c19d832114fa141c373832923c2396c3838aa7055218b4aa482368e8f021c1b88a7d06760ca437d47099146226c3dc8847112242dc2bb8163274e0aac3e684a109520df40cb832503aa032c07385410a7a333a218c08715520264384816308620cd4396443189f2029c04c8709010e0dc400a84310e8e1f24051979b18cd20ce28382cd191e2096bb88fe88f1b0cd40b1814102764b8c1ed935b1fd214540c295e68ed306ac9ae46fb8efa3d5a27cc0990df6576455884f91146224485b85770ed20cd4c3a878d0232448c60589cb0d911e360b1930b0a0e323c19a8319059a61d4bb8925d1fd2263cb5796d88ed3209427c88a31126216c4488fe5216e223c434882b0aee058c2d0833b063261d4b508ddf06420afc01081a71f5a044c28386e70dee032c073925d2e160194419819f27c2639404f8cf30ed20dbc8f08c5d189a48dca8093ef0f1a152c1a747698ed24c24a568fb09067228c449886311223f942948c35065247843828c930d5a1da2412c08706e228bc41284f91146224485b816326161bdc41985d7131e5b6422786349067058c9858507191e0cd418c82cd30ea15dc3648c0b184243b492692d521f6306a412c08706e21df419d8f5719220ca479982b717fd13e645188911fca06ac7eb98812bb205d427c983f220226345ff880523c24d4cbd844f9b102032caec8fd71146) (ReplayFast.packedGroup 6 0x154043837d18810ee674193171ba90df61be808725e233121c6c6f105ae49821bec087188a3324169c6bf024a4aac46387c5261d015602a82d306fa0e341dc8be885ef163429b81672ff2092ca238fcf140e0afc0d7945d1f82499c1458023013a1ab40fc9771023206cc50d82f68773075c19c966318390e3602a82d303390df602a82d3166d0c8ea24839085a71cac1c782d30646021ca5c8bd08647066c05194b9061e0c76375808713c227946209833064a4c02187c087198d066e0ec94b9010e27844f2819a85a70b243bb82b915aa076c1c642c9810e2c420dec1db1d6501560438055181a06f44c28ae1130636c45d541bd80aa06f45d68087181a078e8508156837b021c6068ac902b7076ca3290e5034101560ad8055033a06f45698bb717d62f140cf80bb11ba0ce43eb887d23c20e440f181c30b16297ca1e8bd683c72edc5e28beb0d7e26720e1c53702ce3eec89786f10d4a0c720decb370672075cad641a1866e244a0cec087197d066e0b185530d1901560ad80550572066c5f68beb037a2eda0cdc15b00aa0ae4ade8b3b15de06f459c4055810e330461f8b0f1986021c5e794fd196246c40658a93035627744eb89d913b60d1435f80d32b82494c1b58cb711aa237441b97992ff221a43eb87b719524b54054943d09365bd401281010336067402a878882b7056c0e181a10a8a078a0f8d2570da1078e5668acb15ae02ec46e887d23c20e442c287d724b20464b588f550d4a592a0d0c1db02ae43f40cb81a10722053436f81e328922bca0f1caf10d964caa0d0c1db2b92039c0ba94650aa6055c0b782b90a66068477488f926fe405ca3b81a32d020a4c33986f10645070e0e181c7810e2f420e1c08702de070c4f489e71992310c58998330dd60764192855307b64c040c68cba83871bcc0438af7010e2ba405d88dd10fa478458685850fae496408c96b11eaa1bc4352895c82b7056c15c98d30a8a2b5c56c8acb037b1bac38686bf24a6235487787570d0659320adc08717a2021c8508b1082af077419c81672232645c7f640d38d7e0262052c849072102662c19174810f02640698157010e4f2c051858d014a056c36b85fb2185056e04c80d302b2021c45188930f8e4264196889b108e0df40cc8577112242dc0dc80f72dd629e2052c09901a6056404388a311261f1c84c832d1136211c1be81990aee224485b81b901ee5bac2988b17313629f4b778a8a810f021c04c80d3065a42bc64a96ef0132034c04380a502b644740bfc0a71551056e0438c66814b021c0528c1c82af034c043809902e60dc40df81e3026e06640528c2102b615dc451889102ae42dc3e691a525a1056e0ab808701a602640b98371037e078c19690af234a1a4a0abc0d3010e02640b98371037e056a069c087013205cc1b8815703c606f4069415b83c65cb20abc0d33262055c1b88087013205ccbdd856b0ab61e040ad86870e95056e043837101320cb419986fa82af64c43a340dd8dee0c82069c17f01ba055c5dc817f01ba034c0abc0151146226c4238891216e15dc0528099065a05cc043837107ea055c1be86f526425f4c4f8816f2f76583c3478175032e06a469881b7037209640518119013a1f24a64928528422ff20abc09902e6021c1b8978881bb05fc04c832d01ba055c87a815b2bba2ef20adc17f01ba055c069c099238e034a0abc099065a0fd41dc40dd868a03745dc80d3813205fc451889b108e224c448881f216e15dc052832d27e25c942d981250dfe58dc72d815702b6028cb9e81b3033a1acc1548027038609a417981f1059220743c780d312dd070e0698c2081bb02640b980dc82ff021c633817f002a021c0e18be926421a640ba868f0d061bd404c80a502e6021c1b8816f2f76583c0cb944901461f247fe8c1d038e0aac55441c781320494298832d010e0df43e58fdd107a20fc42084fb10d242dca0381b70a7e335c67d83eb08f505fe38a809902e6021c1b891d117d1034e29888210f8e501c0bf817b0c5a0554032823903f2552417985071aa502960698087013205cc1b880a503c606f619683331d3d034e04c86c90a620cb406987190dea4c8434c81bd0aee0c3c0e38b172796028c1698c2b268e29ba169c71926421a640ba86951f9e10b49d28fa50f9248c20e3c1bd061e02945dc41bd810e319c3648087013214c409281bd03320564bd3911d2ec63f7404e87c30f8a0aa480690b7038206dc0768581150a493c54e41bd814a06f2069c0d3061e02640e3989b18dd071e069830f1146224c43180a50d920264298832d010e0dc45de81c705a64eba187c8a31136211c44890b70aee026405286c9065a5bac09291c70dfe396cb9e81b3032e03dc7e78a5a81a7021c04c80a517d2437c68a40a5810e0dc404c8173014a034c052878d010e0fd41b8809902e6474419683b8814b0dc4043809902e65eec2ad816f0d92029437a87372c1e05d4b6040a58d920dc4043809902e65eec2b58781014a0c3a3e4c6d326c51e360438371013205cc3a380d383d205bc37a960f010e0dc4597809902e65eec0d3856b032e4744364832d2b92034c61695d3013a00ec023804500860c8c11c90170c5a5324051920d0fa662223a3c371010e02640b991d10e2b02640438d153052325237fc8a3112242dc2bb914d01311b263648099010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1614b5882b904960d5c3528f550eee0cdc1c442a38332160c15184eb036e1f3c80690ef25824bb415c80cb069913ae0ac81990232049c1c8815b2d6229bc356925311aa237480690ef0fae4b049ce92ed287a032c6158683307230a2151c1990b0613ac0db87cf201a43bc96080cb0572092c88982a289d71cac08c812707221614b5885211ea90f6e02a80d305ee0bcc15c812502b21bac90f87c30f8a403487790b7258247a40658757069b1a0c152434b8a6616140b983f30a7d0bce637805501a60bdc1a5812502b2066419582d3223a487c68b809d0f8a42dc40f82b9036e16046778675052607e417982bf2c950d2e8e283f315660cac1a582b92fb10d2e0cc8531223a03b407b8fb885ef0154069830f033a021c62082f72422028a17bc2f72c9e0df217bc1730a661614092944729121ab4b3b40d387b6034c60e41af8d1a3d22069c4eb07b6015406996270721034e27583db00aa06bc069833901a6319c17b8d150dd6066464a871706d258f4acc88af320a3d2447287cf0b660b84416858103660d3404e8241057a1a4c14780ed0cea2a7217bcd1503320bdc1b4957532090bde5428c970b061c3435f8733077223742c587d7287a320a069cb3b16021c5c0cc83692c7a2394416834d04820d2c57780d3167242dc3468f490b660b842c082bd03664c0c59041af89d601541ed862506721a1c38f858d0e564e94bfc81670a6e0bdc4d28a770572092cbf794471f9e559c50381af28ba3f049338023224202742799771205a01bc2ed86592006046482f851508121a0c62b81b3092a58e217bc3390d0e16349d285370572092c17b96630bbe0e6c1cc817509c60614b269003053a12142044693966a3a5217bc33905720bda343c339285118961ed8b3689d706741edc05507b60fcc27545218d4a511a275c30f059213ac290868e8b6758f4473886311ca42dc0cc927923ce448c1708b1e8a4314842a2c199010e31dc7308caa8a43021c63b8369320a1bac15f9339115e32cc0658ff50a2a5dca275c087188206642759449014513ae39584eb071d13ce26392f889d7021c4f089e506760adc17b43db80aa0f6c27584f303ba16cc1c8857d0a8a30842a4946f0a425ffc68745b38b66151461045b383ba161429d859b00aa15142a483dd29fe04640b38583098e06640db87d911be494c35698cb250a3394312900a89e72bc41ed819909e6308448d891d0b061c3406986bf0e660da446e8adb0fae21f48f08391146250f40db8add02320c6a279c4f30b660e4436f814d02624fd47404663826215f442e45b38b0a14cc51e80d306d228d429fc2b904960d5c16b94891f66524414544f3967a0664a2483910b0a160c0ad84f3293a494c46e87d7287a06dc57d81191eaa5ac484d86a515f214b485c924489e70664a2483910332160c2c286bf24a6237412587d706ae06dc16b8cf889d701541ed8b3f0a8a308a1edc3db010e0c3c3bd82c9198a021c2758bdf010e056c63b44eb8b0613ac051813110b913ae0cc80870b0a527c27983b389d60ecc54644f3a93e066429f858509d60ecc279453fa93e06647e199170b0a021c1dc84eb030e273418d43b3898e14ec2cd816724e216141dc81871f7617ac1d944f3810e327c35f9199287913ae1dc852d064a49121dcc5830d7e494c0e188dd023243da0add5992f8901560ad83b907e6319c02a815b07720fcc60e8125066e0cac55496630d0e0c62225c1730a7d0ee61dc83db810e31021dcc05502b606740e38087181a0ee4c1f83da8773198c0438c0d307e0c942798173307e64cc29984c702de0c942cd80870772475c93885b309d62a3c54c88fb14fe1604298923308961ab49d7972b118d13ae1928693064a475c299816f0b36131c938853102e664cc0438c7713c232ac0cf9233287a112c27587d28b67475cc9985890cea426c89685b32e6e468a349c53302de166c263927123ae05ccc998589024a021c4f58c7b2466067c22586ad0d9a1cfc2f785b319e650f43e988630f8e4c3a2d9c3ad096a4bfa1dcc087152a04941dc808719490ee60b9808700ce0ee40bd8495093e4eac3e28cb3195642dc33a973b1ef90f6e05183db010e2af463d44f3810e0c3c54a85970b1216cc34996f106fa1c5c0438cb309e632aa349d075240a12ea2d9c53102e664cc299816f0b1204947e185b302f61d4446793af0d5a3ba4a44844b286e007c42744f38b021054279444b8b3605cc2c48ee9034e580cb5895a7061e165c2098173010e2a5463b871709e61604655912d0842112c2d99317194a446c6594663810e2f440b98663029a5faa331c66306563d5a331c087181a05cc092830f307e0cac7378b9106560494331868f810e2a52331c5330b12021c6068e9f2bee16dc63b87170cc60ed470880fb056e3c8a331d5f71cde1bac39586751eb23d4404e81b30f9e1f4c87787c714461d5c0bd83eb0cc516ce0438067194913ce0cf8125235a1f3c3e9883b0f8e13cca49437d810e31da0adc05506fa056c2d98c668d1b31947b442f99fde0be2343c173057239bc0898e6f1e460524a3880431b8603dc70845fb87020dfc75945b380aa0df40ad855385a6344a29fc391029a049c741415b82b62ee40ad82d317dd0fd60ed858528ca3ba21edc6eb32190ee61ed83b90b6e36cc98b8e5887b739e498b8dca86fb) (q (ReplayFast.packedGroup 6 0x96c0438a7105e6029c7418e23024e031461e858703c50c6e02a80a502e6034c0928e830636154a191c2bb29c10c6e5c8814d04b6527c83a9867092a3b8c98282f329c2388c1bf826f04c657dc7c68f1f05da5a94226864d13163e42179c25b1722021c9828e23014e2a52164c65f19d5034e02a80a501a61de20d9c25b010e2a4c0f480a71cb2040c6f440d38ef605cc069814d07221b7c09381b281a71dec0b9825b0b0a14ccc3382c917224c1417980d3070a0c6a179c25b02e61dec1648b91260a619c179831b8d021254299858504b63a246f4826f316655c432692630cf10bce12d98670a66166c1c285b7063653bca13943710350b2612d98670a6616142cd96b120fe59ec35186a5259652a4c2894ee836758a4740417f83be39620abce631cfa09bc6f0410397224c12069c25b069902960528c6705e606cc081817f02ae0e442c680d282af0664adc40d380aa055c12d819d02ae015406980a5020606cc179817f05920ce473a836919290b2619c825b059203147088de9072a5e6c238954907210b260cc83230b1e1c7c12d8537033a1efc16483b9072a37a21dcc0bf011a022c1ae43959c4637ec1c282ed29de1cfcb9a417f814a05fc02a434b9eae3b441c282691e450bce0818157014a2fa40f8c1670672075c0f842c99ae60f2470841f1ab7a5194b5041b3836602943bc8eb2836702940d98daf00aa034c0818157032a06641ec81b90fb2237c0f88a7715561afc92941f1814a034c02a8d1303321c348c097cd189d06ce06980a50206055c0ca8199036629dc555944906720e442c583b88367015406980a50206055c0ca8199014e06cc1c8857d03721f6446f89f72f3631a20d9c0550206055c12d858b0672070c0c2819d057608d20cec537250a63a4c65419583ae2fa20abc0a5166d040e0ce80a581a601540818157032a572c1648777297202943bb94b90b1214cca5e81b283c714ccc1141b384b628ec59480a701a2388cc6b8e54832b055c0f18195036631b40ee825b0cfa314453c865f1ec906ce0ca8c6d14f206ccb14853e8367077429d85870b7612549c1819518da29e462c870d014e034485d87b326464dc20cac1951f6a0e420cac19503ba096c062991503322a7c55780ad03e25ffca50419583ba06541c886df2c5204c433182f3155d065612d986703ba14ec2c385bb092a4e0c0ca8aaf1a02029c06894ff26e2046403281b323e204020cac1dd24be160c38697cd032a2a6a0f1c1e315e10c6e12d967b16ee4b2c1e494ee83c72cf4be68a3a82af055c3bb94b903c606f456541e383c6055a164c7772972096c51b839483c71ddca5c80a5297214cc8ab8ad482af055c164831b03c631b436f825b0cfa58a4a028c5083c70d2c0f18bee86970b24331839086370b2418d81dd0a764e0c0ba911917710c6e1c881dd0a764e0c0ba866306350b2612d82c90cfa645c18d825b018a44645ec8187815a061a164c7bf0592645c5dc89a929825ee40d3935a8593077492f991704b6619c164831ba2322fba164c5830e1a44645ea81958a5a1bac35f92410c5a33920abc1570329066e59e865f1645065657883910afa04c442e8b3c82af055c12d867d146e031459e8b23030f197c70e415784b6619c56a81db24be0fd49c08ce48207034c02a819b0636040c0ab86ef0146021c620831d033204c47f0415785920c7412d80c51bd20c7412d80c5010e388c2db8a95063a096c0628e190a6616242cd84c7010e27944f08cab0a8a4eac9c38167085a5fe48eb961524e20654659410382ae021c0818c4082af021c620831b0592021c54a85330b36096c053818722a61a046f4845702ae0f220c3c0a704b6619c299859b030e51d41e4834b0e361c7cbb282db19d1061e1e985331c4637ec2db85df0e7e5ac4710818705da38422efc7bf04b652d48e18f5903ea109480981612ef116ce76e82df1e850ece08994a48637096c18d80c5063a1dec711431b810e1dec5ef831b0a765c1c2c3951b04b6619c3df83b31dc6029c711845d017e3e34046982c8a7f466443643b38332021c5388a9702b60ecc53f431b8332021c4958ae912522c4c37586bf0b061c3499a925315ee23743eb887d23c22c340db918102320c6c58445219c3a13ae662865f1955066e069819b0591111e65283a119550c7604397308337066c0518087063a2f421edcedf1c3e098c78d434da9de509c931901e83370d34b65808703362f421a6c1d9038d0d2eaa4947507921c6c38f873905b6336217bd0370cf50a8e29985890b3651d41e487391dd1034e02a80d31a2a0c3c59f8c6f29720a8c36f839103ba04c43628ab105e7096c0538e5f1be651d4a5242a398de0774a5c853b05462ac468c886d03e233cc43687d911be1f3c2c18681092a4e0c0df8d03321e1afc9a887328547029c55841f18cbe111a0abc7392b4d034e63780551a2a034c18782a307220bcca5c81f102ae2fca0f8d4b90d8a04c40ab81f085e704c42be8b0723c2067c43f87d90376029c51f42a3861e2cfc5f894b9322e4462069c30f01a656f45f840d3b1a62b6202ac05501a60a8c5fe8c1d238a0e3a151c3db00aa034c17b82f318ce0a8c1a5834d066e42aa1a6d64f18650d2e0b98199069a0d2c1c8814d089615f472c8777070a06dc2db8a7b1cd21f3c73c80f512f90d3608c81270722) (ReplayFast.packedGroup 6 0x3e1cc638f74859310ec21c8f8d317a3dd2128c43b1715091633d864d2d8902565cd86b31e6602540628e23077e02540628e2308961cac1c7824381562e2a04aca530d663ccc17e8f7f04b60914164834507ea10147c380951c463e7401d8e55018201fc1288f1f0486200c3c592771e09025612286b31e660bf47bf83f507fe3dd42028f870bee12cc0ba83dd04b60b241a28d911b2a027407684491d6639542d6805904963c7c14782890106090c309803f1006416c45590392a8e1c7c04a8f8e87eb1acc12282c907ea388c01d80c104a23accb6892a91eea28845c58b8707422e5a1fac3f508e61acc79982fd1efe096c12282c9013a03b472a92391f1e092c78f82890106552c404888d04563ebc7c342458d663ccc6ea8245018a388c07b83bf94865c54a70826d29d63e32122cdd50de6388c529824507ba096c3598f33059236446ca82fd01e23dfc7598e55096616b4044949701823dd41258009008601140748e831dc60a2c0d5983f206e19dc95f860f2bc1091612d82c9068a0fd42398245149a292c1258f1f077e3954044949701823dd402183a114422a9a1dfc05128060214c0642458d663ccc1df825b05920d140788e550112525c91c80c11eea3e3c0228ee303fe1f9c3ff824b048a3c7a1dfd0751efe0efc17e8f75149a292c1d08aa68de737543598f33059203dc013825b068a092c78f80830486409c05746ef8dd61642368ce2d1ca91b2621d843d1efe0ffc7ba46b397360b2415b844b018a1cac2c4871f0e96388c1c7874d0c1e562478f82631dc60884a0f82231eae3a0c6ea817924a228da349c1ff1ee91a367c791ed1e091a1e14d8e548cc73e3478f863f04b608c41118f8705223c147ce861f20ae395232cca53170e019c5614625810203ac05745dfa50a3dd22a3c2951ca9151681d902a87c3542478243b984b6030a164c2c917363acc0ed8f6907722dd45c0836517450ee694997d32436112c1fa8559002a14e4afa85b887475fc47c34363845e08b41108f871baa3b8c78285f92a2a51b4a6142fd81f603d407e82fc85930b241b192c5106216245688b8125262d342a28ac32d6e2de45b698310a9e0f821b1c2c907460d8c1dc8b9a8a8b151c5b5836917050ee65ba853b169a059c5c08d911b2a294c5d1959b1d7e5be48c382bf05562d941928b592db24f0422796ac86c70b2494983a316e62d2c1b18b7e87470ee41d182c929722dcc5f38b9e87730b24a5c8b4a8747459c164c3b9074615147df82c88a8b077475943b9969a2e045ba836386c63da21d1c3a30a8a0ee2164c67d05923e322a2c545173515462608f7e8a8b112cace84bbacea0cc400a444b8cfa0d347c643a3969a0e8c5c043f5a00a12ec7bf43d387ea0f4cc768cc687eb2f445f88365178d0f4e1b3836918ed0bf672a82fd1c450ee65ba8ac3169a2e8445f8ba2869b2d641a5cb8b0cbe2e82164c2c91a250c8e813954a85930b2460e431bab4e115434042f38baa178c33c41bb8afa33d443f887b0fb2236c0dd854f27bd078e2618eb7237a1542081c53b020506ce63a86bd18f1040e0b19248814b096caca8f8d2d4e60b202ac1b3020602940b9805504b6078c5c893051c46029c53c41e384b63a0c09381e308960d3453b80a71c46031484d83b883c7021c61f834d187906ce08180d3014a01540b981251d0605342c68b9104b64c1471180a703c606cc179969b06450bce12d95950e921d34542907b0caa3ae20f1ce230b1a36446ca825b293e41d429998671dc6538413782631f1a3c7c93195892d1a113438f95b32c06077c1a9837f06960b7c7a341038206034c63380870eee31020bfc14925f65a1a0abd6e31d59040e052812501a605cc02a8103036605fc0a6839102ae078a0bfc055014a05cc09280d3020606cc12d858d02fe2e4498282f306361cec39f969b284e5a341e981e107b33a546f482691d110f4e2c6817321ca06ac1c1835b08e2522218dc25b1bfe53bcbcb871f0ca90bce02a80a501a6040c0b9812503660e041c295b68547384476882631e1905fe2c68173024a06cc12d81571cd205fc73e873f299259949428de104d2398a0bfc25b04d609b41308e63054637820abc125070a3962081c12502e61ddc081814d014605fc0ab81e39cd20bcc0f18e7c85e7096c135826d04c2398cbda82a3b04a399a0bfc17302fd055e0b9810301460534092815703c71cfc3628e8082af05cc0a6812504b639f40ab9285044a088c73b8e7b1cca630c6d6415782e605340928e7d1cc6055c1328e671fe60a5c14a803b008e39fc7178dad1cee12acc1a8e7882071ddc092817304b6619c151810305e60c6c0f194ee863705cc0ef82f79d5a537474442f38a66131c2c4859b0e761cfc93195a71dd2044482282f683c7096c0b9812530ce0a8c08197371ce22e44c9994b5052a3eb4011804b0eee096cc3394b5052a3eb4ae491b10b6e244c7ac822f063a386c6ed8e011c2e38641f18b1b1bf5040eb58873f02ad034e18d81e3014a034c225805502e6096c1798a77014e388c06283b90206426a1dcca7702e631240338dd5072b00ec96d80be85e7096c83a98671dc60d345c893051c4609bc13182f31f1a3c7cad3864d25950d3612d98671dc641d4ac182f31c465d9406242f3814e02b4137916f14e5078e18d80d3014a01540438c3f02e6))) (q (ReplayFast.packedGroup 6 0x3b8c12282511f3a39542028f870bf211141ee80c504b609fc78f80850562204c40788ab0ffe347431744459efe3e1c1228251317a3dd41f18b86880b09141df8f7f1dc63ccc128809511ce03121dfcee31e66091412880950b46111471194e100620efc1ee84051f0e17e441943bf812a09141288445317a15447ba4283831207a2122c2511baa0914305844b1c460a0c7bf80f9077e0f74112868b1f0d0a0e12882450c16184c14196710cf61924331935522c64a12331c2450c1602542d18747044a4d1429e86628d1746747824663848a02542d18eb3057607a2305c2451baa094404a8ee30c163dfc3318e230b5a1bcc1ee881f1eea18143c64663848a112c128460b9baa3b8c015824504a2112c711874707ba207c7ba86050d1a098c4248f1f0c1e181c14a8f911f0e3954bee87990fd22134c0586c52479112e14280c4877f40947ba843907ca2e12122cdd51e660efc122825108670a1c06242459baa3ccc12283bf8cc6388a122cf331baa094404a80c504b60efc1ee88f91dc63ccc2d182451f0e20948af43bf9e66375404a844b1efe0bf41df8a4a84a33e343058e2304a21c54219868b0d93088c771468b812a168c21998e31f0e182c7118f8d04de112c1ee86c907fe20847ba44338c16388c6ea8f8d0e8e0f742198e5501d6293421e8f7507fa3e1c2f980eb004e1bea219c74707ba3e342198f870be602542d194551f1e551c45388890c3a18e425e84730d151d1e04a844b8b461302219c433044a1c52219c60b1c4637547c680950896182c7118f8d07ba10cc3a38f7484a309447bf47159e66182c7118f8d0e2a3dfc17e843b14991c5638a8dd51e66182c7118f8d012a168c45b82932a1a3dd43e584c0916f1c546ea860b1c463e34799826d012a168c5aa86c909811c563058e231e66198e07b8a528c1722dc7c68095018a09dc33180c505023b8c13b8f1f04b6168c6ea860b1efe26bc3f387ff0e2a031412d82811dc626bc3f387ff207609dc78f945511b23e3a45bc8f50076025406280c1011a22dc14548f99efe0bf452948f59e663e346ea88f529d2011478f80950b46030403f80891caa03c4028927b149a201c3d680d708e6126425e8f7e91eb37547c68f331dc609ac4d787ef0f3a214c01580950b460314145808d0182011c7ba88eb1efe23d47c79455098239541ee946a91eb375413589af0fce217681d885c91d317e430f94c3114e22a481d87e9043e00046dc48e784fe3c7c12d86f307ba53b47ba941114021fa4253908491b750443f3903b0ffe2366c038f04888b3b8c799803b0cb602742d1849511b64a240618f1f2d8a01fc46c8f8f2686130433e94e307ba111246dc5a3092a196c04e825b04fe3c7c46c8f8f28aa130472a83dd07fe0214222cf7528224afc50087e70ae24eec3ff8891048e2184322844491b3638c7c385f911b20f741ff95471eea22a43f4941091b3638c7c384b9317a11cc7ba8faf1a925042469c82f1ca920962fc802b0fde1fc43ce888b28d62092122cee31e66181c469825b0489234e0e28f750c0a168c26083dd005654543f387ef20761e74a358e5528aa233e42e8f8e916f3e3401d97111e3e650c31f88b707ba08ac7c385f310d522de2d1886f0de63dfa437c03b1f1a54347ba85fd2e223c7cca184c107ba10144378f871caa547c78246f38de6220e2538cca90f726e454f486f9f1a3e1c2f980450112030c13d8f1f0c7e21ae78288658c3e18bc445980890bb554c782485981e20ac238ad5511ca9182e77188591eea011c2ff8dd5005626bc3f787f10f3a1e4c445871510ba182c7c397db1e0921766ea933307ba190a38ac4a72cda1c5433248599dc637541f28437140102be05784a7016d213e01386252dce51aa40fcee31c463754013861107ba212440f80f91efe1a341fe85f91f0d212677182632b123c7a40fce230b5a009c05787a50f36190e9008f0488673b8c1378dd5004e0f7404a85a308663dfc1fe8f8722be1fbc3d386251caa5154a888f8e88673b8c13785ff1baa009c07c843b01721e943f58db886933c7c04183491caa51547c7954b100622acaa343498bee020c40284330ae600cc6c78d9320ca1e943d090190ffe0ea412394032776190c447883b06923da23ebd4eb2e291f2e1ee86c90bfa452413687cb10a6207c40280ed116e3dfc0418e550fae3c7a410d14910a622dc2fe80950b46201494780811041210e7c786871e3d20ce3f187ef0fe21e9c4459065104b551c410ce5528aa3e3a40fc03301f610e49d080b88d6703bc359481b8c8241cc0ff4809a8aa395478288990fce07fa402c03330b20e9a3edc2951e651f5e202829b1f0e4a3c7c747cb806609b421e9149203602e23e1c22508151ede14d8f8e8d1b16b404a85a30d1a3e1c8af87e70fde1ffc3d386251caa515414a8f8f2a963c7a346c5ad012a168c30395891e3e1a3405787b38f4a1faca8a468d81d612f472a84850d191e3607c84392a2d1d1e771843d04de280239bc08124ee015c703473387c60e9a38dc1ff1dc5154671180331e6602542d18ee329c207fc3f787a70aa203ec16480b88e2b18fc78f46ff81ee009c1f485f70df7516478246f3ac462a7a359c3e30d651b4614c8e548d6710e42fb95168b5b020c04086d08897168c2608f7f01f210ec54f43f58c224cca1dfc3eb07ca) (q (ReplayFast.packedGroup 6 0x3dd4019842f06463c7c04180b70f4a1e843c587ff048e17248108f04864702bc22283231f1e08ac7c38245012a117471184551eea00cc799829b1caa419469c8f048647091422280af012a117471184551eea00cc21783231e3e09f411382c88647020c19180b6888b091404a845d08aa3dd4a7084450d123e3c122809508ba538471184551eea00cc799842f20ca02dc72a80830cc51a26122809508ba538471184551eea00cc217871b0fce1fbc81d87a7016e0014a9c8f048d0f1e9c05a466385363c7a321c82f0b87632472a42459f1a170c7c385f31e6609140578095085e182c711826d0c863e3c782861f05fa3c7c14d8e550ca303b4a8446439f1a025405782450b86182c7118f3304da3e1c217928f116240ec8298f048c173e347c3860b0be610bc782861f05fa3c7c113827b0591182e12d8a033285170e1228433845602ba1dfc0fb0062433c3f142fd8c7e4f9cc0442459f1a3ccc1228f7f012a3b8c13585ff085e3c141288f8f05fa395414d8f1f0c7e199445888b50ffe1facaaf800313f50bf607a9507056240fca82425184d617fc84488b1116a40ec3f59539000227ea122cf8d1dc6091471180311e6609ac2ff8095085e27ec3f387ef0fe21ffc3d38793259a41948448842848b025421784571eea3b8c01c8f8d1e6609ac2ff8f0513f61f9c3f8903b0ffe1e4c8448f8f048a3c7caaf80052a7d091614d95431ca902be79980951baa091412880af077e3dfc07e82fd1c4610cc7c383eb0d15154601380812fba5b9c05844339baa0254799824504a202bc1df8f7f05fa388c013961f01fa10bc782805308663e3c14d8e55010202c449b87a4886703f4aa9903b101e0ad41148c9085fb03f417e43bf84b6184c0f98095085e115422e8f751c46587c01680f70c9a0efc7c7829b1caa014404080b10f4a1e8480c87ab2f6e3e1c31180d708e62aea1dfc64d012a117471180f708aa3dd40168459085e1bfc7c3912b1e0a014caa987f50ff61e8c3ce80b100d201fcb46871f0e96507c741817904523d5a057c09504a23ccc6ea80af077e388c013842f1efe03f405c87a50f161e843ff84331e3e540c2e4954f1e0910ce1288095048a3ccc6ea80af077e388c013842f1efe03f405c87a50f161e8421987ab04fa0a6c8278e550e560144040838f14d2213c24e80d68867233c6ea43bf9baa02bc7bf80fd012a0bf621784631eea0f940168f0500a601ac3cb8799207621341d385c3043d02be04a842f08aa11747ba8e23005a03dc05c87a50f421e2c3ff8f0500a6554c7c780af1e3e540c2e4821e84a337547998095085e3e341288e23004e09b407b80b90f4a1e2c4678e2304da009c04a842f01ee02e43d487930f421e943c587ff259a3c7ca828f052a821a1a057c29b015d09467c682451baa3ccc128825b3286023417e8f7f0866194c12c8f05077e62ec7c344339baa0bf47bf8f8f08663e1c2f9843987d6551c42e88a6886703f41148f052aa6101681d880f19220ad217ec08d1baa025421784571eea0bf47c7865304b23c1499d8f87077f1834114921527610bf67ba85fd1baa025421782fd1f0e0d26bf897b72eae551a17ec639005a17f41c98095085e183411493b11eae0b7478281ed2aa618843fa87fd114a22743de884d111a19841d383ab0d121cac35a83e7099e15ec7c88d0f25ea05e4bfb8f4684a33ccc6ea82511efe03f452942519f1a09146ea8095085e115c7ba85fd04a20bf47c397f12b225eda17ec22905933ccc64883891819094604a84571eea17f41228dd5085e09ec78f863f04a23e1c82697b684a302546ea82511f1e115c7ba845b059209141148f3319220e2452442c98c4609143068dd5005a17f40f98f33012a10bc6c88d9501e23acc72a84851e0a014c16483dd1f860e9c42a879f00da05cc0f081c90ca22aea164c2450c464002128c4571eea17f4217908910ba22c2122cdd51e6602542178ee3005609141288e2329c203dc05c87a7102a5252128cf331dc600ac217845d08c63dfc7ba80fd0c0a0f941d388550f3e190a122c2451f1902be72a8051015d09167718f3304d6375401589fb0fce40eca4c8f04815f085c7824095848a0bf411182fd04a2112c71185ad1dc60d247bf82c9012a02bc7c383bf04c63c7c14a8e5501de1acc7ba861126863e3c7e48475149d0efe04a8b58815f0d247bf82c907ba3b8c17e8251048a112c71185ad0c0e53b4ac48f751e3e098c1df409586923dfc16483dd1dc6094412282fd0896388c01885ad012a096c05787a50fd60efc7ba94ed1f0e17e4a8743bf8c0a10e440242c984a2091417e844b1c460b245c5434994a60bf41288ee3069219f412280950b4613041ff8f750896388c1df826301563c7cac4860f23ae3e446738eb309a23a0c01e8185045a4e321dfcb590693091404a85a305fa094426083ff1eea112c71185ad04b609e478f880910363e3a17ecf3311f20efc7c3824505fa0944309950d1eea17dc3a383dd06924d0c7c7861d0c5e3c14453903b20a50d263a383dd048a0bf4a868f7504a210cc71183bf1f0e17dc24a8f33012a168c12d827d06910efe17e822b04890bf6799824504a23b8c1df8f7f080a388ca7082fd1eea53b4c5e8f8707ba1f8c3f8888b29863c1217ecee300620bf421c80b9088b1e943f5871a880b3ccc1df8f7f05fa) (ReplayFast.packedGroup 6 0x10bc782827d1efe048478f83bf1c46098c05c87a50f1652621dfc053005610bc2318f750c0a0f941d388550f3e01ac07986d084fb3b8c05a8095085e115422e8f751c4618140908f1f04c61ecc05c40b5812a00040528f8d016a3e1c13e8e231e0a187c78282991caa0a5c78f863f04ce415a13ec3bf1dc609f478283e131763dfa1f0c42f08ae4cec7ba43bf9e0a187c14b8f1f04ca18fc82b86d0864717cc217901522bd02d600080a5016a3c12090c001052e029205bc3dd20321e6c8a488731eea0ff47bf40b59f1a089477182971e3e099414c8e5511321f9c4d780b4815f54543f3903b293102960008095085e3e3c05280af0446375405b8f871e0a048471185ad004e4cecaa98f750fea11543d18f7f01f202c20a7c02701d6198a090c61d1baa10bc2318f752fe217dcac697b6816f000411280af814a000404a8ee3016e02bc7c38f050242395414a8f1f04c6388c22e846306fe3dfc7ba885307c622b4a6141219dc602bc7c38f050bf207ac0528f8f0002025421780572a8a1fd43d1884d06fe388c2d68031064602c4aad80ef05ba3dfc75984551eea0e4c5098787099e04240908e83007a053a1bfc5f9085e11742318f7f1eea00e439943239f0e02542178dd501d615441f597f108aa3dfa057c0b71dc602bc0528f8f012a10bc78283231e3e098c711845d08c63dfc7ba8349077e37521a4c6050072014c1f297d72a710c8e04a8001014a3b8c0578f050c0e3e3c217864d052a44ac72a83231c4616b4018866301d602d2191c0950002029414a8e5503ea3e3c6c88d9508ba114c8408f7f2d865d9cad9933d0e3e11d47b4906f06a62e4c5a383671d662df41bf831881af014407980d6816f3b8c0528095085e02dc7c385f906923c7c1918e23017250c4a874323885e117423183231efd0d2677180b71f0e17e40528f8f0002025414a8e551e0a55143fa87e903fe543c7ba84631c4502de77180a50002025405b8348877f632415343499e3e3e3c1188dd51e0a47b4aa98e230fea118c3f48692816f00041188ee300020a5472a8f8f1baa00ac05b8e230c4a1e943c595451e0902de00080a5052a3954028809508ba118c7bf8f7501e60f94ab640af814a3e3c0008095085e096c14282791c463c7c2d6864130be02e2052c0011f1a02bc05280b71e3e099436442459e763d5a05bc2231f1a3b8c13798131c4502960578f8f1f1a000404a842f1baa02941228f1f04ce388c1128f870be602dc1128f8708ae10e47bf42d187d65482122cdd51f1a18e40008095085e3c141a48f870be602dc1688e23004e091472a80eb0102198a1a4c225000102966ea80af1f1e3e3431c8001012a10bc77185ff04de09947118f1f1e0a02947c380b705a3115c14a88d31efd02967c786211f1a02bc1328f1f04de388c01585ff0c7202541228e552ab655143fa80a51eea115c4178f7e814b213416e8f8d04de388c2ff81eb0c7210bc1c984ab142622147bf84cf0d721a7422d8f91014a441a13fc08d045e3d5c17593051d05091614a8000816f37541a48f74815f3e3400080af1f0e02dc122827d84463752122cf8f012a10bc94788b12076087478240b79f1e0254217928f11621ffc81d80b711b23c7a05cc03120cd02de04a842f251e22d43f58ee322be3754458903b00023c1477395451c46395413b98c8815f000411280011f1a02bc05ac2311ba902be77185ff1f1e5d1c7824001812a10bc79980af048a02dc7bf827d017209fc7c380b5044e3c140008f7508c6388cb0f80fb0536395420292768003187c2fb83e3000102d679980b71efe09fc7c3827d048a025421782d11c4603ec1df8f1f010635d405a43bf85360f8472a42d1885e118c7ba85f707c63c14164c61f000318bc45388a92076213410f8001074d09fe21980b984fa02dc7bf8245012a3b8c05c8f8704fe5384b62829b08c63c1472a8f7507c62c6a13fcee31e6602e47c380b71efe091404a842f077d02e6771824504fa191c04a86070c4602e412d94e12d8a491c14d8465210207d438f8abb0e963f447d540b99e660254122827d016e3dfc217827f1e3e0b24711803101f602e43d287a10fd61ffc6dc85c52a310b26311842f08c63dd450083dd2d8d09fe13e80b71efe09140578f33012a10bc13f8e23006203ec05c87a50fd61e2c14d8e55124e3c1213ec0b71efe09140578f331f1e5b0c13e825b05923c141688f1f2e2a190432142d1807e3c14113822b1f0e596c0f9904f088a388c07d82d11caa11d439b42d180b2024c011968d035a0b44a224445a42a4202164c25b29c26324152427d816e3dfc7998f8f048a025421782c908663e1c13e8f1f0c8211142318f7507c617dc435427d8592091413e8b58888b1904711950301f6020c3438806859302dc7bf82451e6602542178ee305923e1c1dfc3bf1c46118c191d3651ee90b2677180b71efe3ccc7c78245015e025421782c91c46118c13f8f7511b63c7a164c03101f635d405c427f84fe08cc16440b7848a02bc7998095085e115422e8f751c4600cc22280b72c3e08ac7c38f0506463e3c14d8e55010203b42e4927686470914782809508ba388c22a8f7500663ccc21783231caa02040768663aa8a1726b7d80b0864702bc2228245007e02dc12d965b012a1174799961f01265bbcb4640b7848a025422e8e2308aa)))) (q (q (ReplayFast.packedGroup 6 0x112a305c6d10c151e860438b868f3321ec55447939c7e098c71d45df8bbe367a3aec02d2479151e2a389528ccf0bac7a646298c52103a328c0a3172d18eea3a81b08c173ddc6e583e91ed5177e6de82631b6d12ae7008e1b1b3e4cec70b44a39e2e098c76d436389460d8c25545c384be38622a3c08713b113e61cd839d2639128e2518dda895739040778f288947382407a8e1887c3004c43c436381f603b472542699a9a35841348d2c86870b046b043239bc2385c2688e2085fb0f846df8e0901f23ca20c8c50f03210ad66ad91ef1a590ab676d8e1b04c63c5a141ced51e22098c70a427fb16637a2090c26f1c45029605284ab1b7d02de3d58db28167002400980be815f3e3478280af01663ccc05b81211c4609b41568f8704fe13e414142ad855a09fe7c68f331c4609b4000808711fe3b8a090cf331e0a3e340908f8704fe395415a88091f0e3c147718239046e00ec1a188e907ba4c6a15acf051e663e1c13f8e5504b609acc648ee31baa08f4c61833d0bbd09fe00080872e4e1e84078825b14063752090cf8d1e6609fc72a88091dc61edc6ea8233071102de0598f330002021c7c68f1f328618fc05b8e2320aa546205bc0b332863c7c7998001010e3c147c681211f0e187c2f980b70f420bf46ea875d1ca904860598121051602bc156c2290711048605999431e6600040438f0502423e1c05b87a10b863752090c0b332863c7c7998f051f1a18fc0008087055e09fc409880f102239543f5878b0ffe2274c648089048e375400289af043e3b8ca828045085e031a059c2bb015f3c147c680af1f0e187c0598f330242388c1368001010e555a141c6511caa000404382b51ba904860578f8701663c1409082830c163dfc39988091f1a17cc30f8f1f328618fc17e84a310c90a0e09080af01660a0c11b4121815e3e1c0598f051baa08e440480b79e66000404399430f3102ce7c680af1f0e000405b8e230166088c1168ee31eae3b9c3f8879304de17cc39987a90dfa02a4a8986670c7645ca059c0b71c463e346ea80b30002021c0908f1f04ea3034128c0a70f510486000808704ce5b6a059c0b71c4602bc7c38001010e3e34771826f1dce30343f882910f2602cc72a829b1f1e4a3c05487a8816f02bc00080871f1a02dc111803b1fe63b8c78f82652db502de7c385f31e0a02dc140804526ee3954090861f2a3e18bc78f88a7052e40ecaa28f8e82433754bf883eb319e3dfa05bcf871e0a3b8c11d80b71e3e0a5c7c786390a8e20bc9ff8b1b1efe11cc1ee84be816f3754132863f0f660d8c1918e55292e5fc2057c001010e3e340578f3304a2388c1368c0d052608ac6ea80f7016e204c15640b78002021c0578f331e0a3e341288e2304da3034149822b1baa04847c7862300a608a405b900284a302bc78282510456375402988091e660004043994320620aba128cf8d1e0a3ccc13f8e550002021c771826b181a0a2c3db8dd51f3a10bc14d82511f1d1ede1358001010e0ad609087b684ff0004043805704fe3b8c1158dd501e240c415a427f8002021c13585ff055e204c40887eb0f162274a8a81ff2a8237547ba9505085e53b2057c001010e3e341128ee3015e388c13796da81673b9c3f7879d0f4e09bc01589f901663dfa057cf0504fe38b47828f8d044a3b8c2ff82311baa0994057427f844a3b8c1188dd500563e342ff8e550f663c7c14b82771f1e09fcaad47b384ca1eca27cc22707110efe1df84f8903f18e4243481b9c9e098471f4815a096554a404c08d04f64f5a402c0671b6512ae2558f28817302e474a47e39e2a535c70c40b3810203acbee80b307ba1f2e21784c08f6722643f389ae8f5737a40758e348f531a3c52947a5874e1e8ea9e884a8c17182c43747a1a06649da3ccd03304391e3612d80be8ecf36cc6f480f91d511d1e0438ac28e6f058c0ea4733997e021c5cd428385063aca0e8c1e903a11c6e6de8dcf04ce367a38ad4191ae11bfe7868f5104ca3b4237dcedf04ca3c6a368c6d11eda0fac6e446d187c60f946e6468d8d1a3e02364cdb71b9e09946de46b98d723b3c1708e628d730b7c1758e6c8cc7198c7bc46b38a0e61e2349ce4f1bb609bc71d46438c863bfa346cedb04ca3c5a345ce3b04ca38fa344cf791db209bc70c46879dae099478946639e2a099476c46439d86099477646258022030227cc4f91c1112ae0798e4087c312ac1f045c98b42628a2d6d2b303a91546bea83aa895703f407b8e18814b02946e580f51b5502e605c8e34829f02040a74445808a0134237405f81d2017c82144398a1a158c3b344338d7a0e42160c2c11a5910167818ef909a239921f0cd9f01f6372a1dfc3bf1b3e03b46d543bf81e203dc6ed405f80be03a21bfcd8d1afe134469e427d8ffe601a090d0332aa502e60788db2816b09ac7c040b183123ab2052c0fd01e2392a04ac62127b2554a035c1792fed000600080b5014a08947c382231baa025421781211c4616b40138f0500a602e422a8f7f01f20fac05896e700d502e604a842f0002029411180b91ba904861118dd5085e118c05cc2251eea3e1cbdb8f05318a212a052cee3016a02940008095085e09f46ea81211e3e0dfc711803104c602e43d287eb1b7217e41188f8686ff3c1477182991caa08c47c3861f06fe5f5410d427d9dc6029400080b5012a) (q (ReplayFast.packedGroup 6 0xe4444788910a9e152c38592ab098e21a4c728119164e162c84d91a7163a5a74596436b8d762cf2096c4a111361ee444890b7111e21a42bb8087014e1f3424181010eb21534096836b2d3a11f441b879b2fe91aee8da851c8a6b0a14451451d87a22bcc57a88a3111e43bc976889121b64564491891f076e0d140df808706d653f441c8aeb0d76494a1dbcb03147625a44b7819f31ca05bc2c68577076e1be44998b231146224485b8f25224606e45718119013a0ae489793091ce61b342f7833701b90ede0cf98e502de15dc2d185070a3a14d4b0785a7112242dc79281b9013a24d45918ae32792136c1db833701ba48cc79e496f92d225bc4ae819f31ca05bc1e8857728722c94451858b112242dc8918119066e068418c82d90642141c83f496f92ba50e451e496992ba054c1c84967826248ba4aec3d115e122ce8718891216e471c4598c9886f340941bc43d1b2620f42485c55b22850f462d183d10f023acc1e885a303d10b3e16789688d771aec3579462920b082c18a42b38aee1c4c871889121b61cd485b888f105614ac48b8119120a1ab48b0819f0b26021c4858311057e0d3c1338083324a557c21a87ff00d6203c1598d5e92a3129ca5f490b8a5615dc0cf8713256a5904871891722c21ab444788910232029c04f83111056436c15f8735201e0d3a1e8d93107a123de19883108bf717ecbe848338aee067c9f99259251a1c4c39a809d02324b7a3c2c8f7106661ca1e8c5a3131a1e141e8895d066225ba3c2c5a307a2438c44890b7111e43bc4c6895d0f0a15dc0b793b5066261d406e82bb1132259c37386831216302464d89c5014e1d5c2a7870b036a622486c811926be028a485cf2518461c5c3ab47858b460f444c6895d06621e144b78a6a8f0b4ed4543819f1216438c44890b712ba15dc7cf8785036e254454f498d8b461de4a67406b8b0601aa473c57511cd1ec624d87b090470cac411463b811618ea312c01d0c49262e27c947e919f021c46749858be6551a1ddc6d3077521ce1c8887293074544ada43f588c60fd223fc33b08fd12be25789f292fb61d450343afaf260eba4bdc57323c925e62c28f5492ef014ca044973a11a61924b8c5830f9925beb4c9585022607dc0b796d7261600f4283872926f6075437c922a92bb1ab436b895c92cf0c64166816f01ba61d4152829f2c921ca42e9898092a304641f6833102de61d406e89668e53039c0ba935a88ef1ca49cf43d1967e25c4451888f112221a487783d10aee1bac4b78a3b033e1c5ca93875715c61a0c19882b92cc60a9449a816f01ba24cc97e8fa51476168406580e703922ca423b847d2dea104c591858f12a2133416693c12621254696a90ff12a125be51d896f293525c651d833127a22c0c0cf98e5164625bca93942915c525be25484a116324fa4594496da84e5a34a77496b854a4a1c14e4967a46643624aec5ab07210eee1dd94c8821f058cbae813b02824d6c0874759911e224487790b730f61d624a9cb4f024e2b5a49bc955010e2772493c7d1150124560eb8914850b0a14448491da02619549a4832092371d1c5884917afc638ca262c529120a1ab426281b2922b058c8c849118d322e3a486c51f2ab10d860fb81f506c226d2483c1f527aa232a482c57521811e163c2836e8e471c8c81e81748f0b067c69844c5828a14dcc7a9131073e1e14639417780ce05da1cbc397098a01aa2d2c65f015a160c2d2889110c2436c9b5942e91ff05141f643778d5a1af41bb48f982320514c2b839086ef0ddc1c847d18b061f445af48f5a1da0e42473d76116bd236eb718ebc87db162c1f648d996be493425480671126216c3e3817691a71a64073933e919f0aac52948bf9c1a0e42035c713033e20ea014c02900d513b6193812b09d91ec606892a10f6202acbbf48b780aa2e02458c3291ff522b60438b4c9157021c5c5453f8a8214fa454c32906ce5c148bb48a78e223312452cbd3010e2d3a44cc16f26151eae3d592ec8ddf1b14377465d8af6197202ec533214e017403e46978d2e18aa02ec05b00ba3fda27ec531065a1704c8e88dd09fa4e8a446d0a118ed221ea30820090f31cac3bd4873979a021c5a4486f94fe021c523486b94ba021c520486596d22b1c0a6876490bb2c441958c40909f2d7445f8b4290932e8c5a68b752c9e2b0a421c5d328f120fe55386c514e10a1686d828490670a6ca344825a8e63c92208d465082120865b28b8b1586483c5cb4731810e2e8a388c08717411bb638686eb2c2e457232ec57f19cd134e29186bd0af6343a094c32d2c1a21043e38863107e436c7f285310d7a15ec8b890b3050a2c7c398962b09a604a437686e90e22459432e8886902303d407d8d988f6f03e46ec47b3814e049c0dd47aba1960a162bd93de815f17cc16840018f664b146ea8001010e02bc3db87ab1caa0a144088f7f2ede03e42058e2308c6525a408c7b3015e20443db42859baa1ecc3db87ab1caa4b140008087015e08bc4108f7f2ede03e47598e2303d207940e5828501124c147f54821815e20469628001010e112c71180a72db51eae3d580ae8f673ccc9628dd5015e1ecc3db80f701fa388c7bf8eb308ba079407384bc8f6f4b1434780008f673ccc9628dd50002021c72a80f115291eae07980eb1efe112c71146d182b214ac95e444b88ba) (ReplayFast.packedGroup 6 0x4b04c349888825b04b4087839127a22b2ca1285aa825b0e4428f810f0aee169c4488fe521b6125c67a812d1791125e0878953024e170456641418722050424c93e3092d12e62c796888933043c0a98a58892f050453c435f86be2ffa241c1530883043c5dc4141a7a205021b7c33f242908fe1058075047e04020d9c0e503650d8601f803d06290c360fb81f306190c4e7d0889103320c4c67e8c3506bf436c2bb99208627054c619430f821e2ebc5f28bc8828305045434285a3162b6a0dbc10f15ae471c5dd414182820e448b390ed155d05060a08a86828f043c5e341418282489c5584141821e298209ec10f2e1104b66688ad6821f04b40878537027a07c40278285036e021c1b08141110260fc60688a3112242dcb5581192f1d043e027812d0626021c2d1812d03e2013c0db8361050a1c3c05185770a3e169c0a388911fca223c43489e5027a032c659830f021e3292187d50127de125c2098683195656cc2869132828f61cc3c1829b1f890506027828503e24d6209ec1f10f5104060a08904809f013c0f8830e809f051c096804f0a7a0a140d585a10202126438f9603082604f42c685772f7a129c054889110c211041cf8d7d09c504f6096804f028e12642c69615050a220438f816303e2021ca28813d213632aa080c147025a013c142875303e2021c47d81010b1a585444097f911f635da0a3c12d050a3f5c0a3836f06be0a143a981f10b46021c25e8781307e303406280a7242e32aa1b7c75303e2021c08089d31f4222447f2848286bf10bc1b78fa111223f9424182850b1e648c38f804f035604b40f8835f021f021c8f0810f1881120e28f875303e204b42bb80870202279c0fb81f30e1a435c2418992828f1d4c0f8808711f6051a027c285025a3f5c02781f1010e5c7424c85770b52224485b888f10d20a14096983f310230340658cb3194a43e4a8044998ea607c404389e10201013e142812d1fae0a14096816302ea013c38f8499050a013c38f81ab0ea607c409685a10aee021c0a3960308262a3454894f7111e21a4bc39880809f1d4c0f8808711f6013a24cc00f003e51421bed2330e9d0a160db81f106f906ce1eb92d6828f051c0f88087154e29c441f90e8828f15349da810183e204b4043804f020233245af8891216e06cc29b8285188a46bc8f4854b0232051c6794285836607c40438101036e31ec2d1877d093106ce0f88087020233240db8c7b025a32f4ae09899188a04640b1833505960b3c9df4101809e168c0f8877d025a058c2d08087036614dc14281ab31023f5c065817526a6131465a88a30942223c448889b10d221843dc85350972329c84d8cad01524a8c96e8101078e0e7c0329063081a1a8427344b9898e125ca8084b9195914d60968fd702ea14dc0b18db5191e1da2262c12d31023f5c0ba9353019606ac29b81f10b42021c5af91b5111e21a424c8c3b098a30dc84d854b1871131626384972a0230e425cc4130b16522c393856c893304b47eb817503e2058c6da87690f7e043c2d180872e3a12e47bf4285809e07c40db812d010e31e4b6491b5098a30920d9c1f1025a021c0d98fd702ea0a1424c8cbb114622447f291e1021e310a24cc285025a3f5c0ba81f1010e46d429a810f18790a160f88087198a07c40968fd73102032c043971d0aee24342d3888f10d2126438682848933021c657836f254a328a142c577050a169a0d9c1f1036e021c63c81b32d9245ca027c1f1010e2a64096854f0a6e07c40b180870a9a62047eb80cb02ea2a4454b88a3236a4d4c294888f14e221a46da876930562a3c24c84970b4a2a34606971f009d153e0f880870a9e2a6229ac70d0a69153e0f88087152e25d4553454d83e206dc437454b8aee45a2241c335061906de0cf81f1025a058c2d08577010e120c62089e113ca2a54c7288a312ce50e46558891014633143df858b216e131c29b81b70232426c98484e3194a0e7cbb8970b00ca4ca46599223118114763c18000890707c4096808713ca1c221e8c18d185907c609681f1025a058c0eb833903a65194c3a872903ae058c0a0833926ce0c821ddd4650ef25f0c489412d87a2168c096808703d20eec8e390e518ed0f46043812d16210eee096808707a23102096d3fd08fa04b40d5871f06b60b5c16a835d07760cdc0b780dd274a46c40d594fd05761ca4070847702ea17bc817820f20063394972824f9f560b9a096c12d077611f41e891c721c622445438483057a0cdc0b780dd1fca16840d083191bbe006401081a71f5a044c16c80e7049e63641c84483a1c6224485b81252d56471c60443bb825a11f4871889b0f7205bc04384830a3a06ac38f90e523624e941ad835d01960b5416b94fd1f9e11dc07082950e5205d419b80dd205e17bc666900300ca4b9408083bb30211476241812d08fa05bc1e885a1066e037415d83190342377c00c8021034e3eb4a3282d90226039c127839121c622447f28eb7073e16ac3568127216e14ac2bb80871862067c792988927d64a2c04e932718a1093e190850730ea16349848ff10bde0a7c127891c89070f4453c447d8b460ede3bc92c486d70cdcace412d876e06ac8df8b3f076e46c406581ab06d60d140df895d14763f3ca7e86eb11462b8c0968b2886d714741db81ab2362032c1b58a3f16822f9445191af0d7e))) (q (ReplayFast.packedGroup 6 0x5040a381990336639451d419b805e04bc0a0814706621c4c5af88e7111e22440cd882b216e436c4198adc828f0cc4389819900ee15dc2c9852b22c2056487189172c824af444788910232048c356808110560e5c86d88f725321cd415f8559069e424c0f782672abe200c403897f0f4e033cbe0843505664e241c28d428283228c0a088911bce0cc408785a303c20c4a0a0c02f190904be198810f0b464d8204fc54b150500be09781b9036e04bc0a38199028200bc11f809f028206dc00a812f028e00bc03b858b0aee1bd49a3876f061e0ce4b0c81c2861f1a6457e423f802a15dc1e641b7836e04bc0dcc147114605046198891216e01dc2c598fb160a0ce492d81c2836f04bc0db91b5193506de0978141186104be0db92b9028206dc0978147005e00542bb8c6d238e1bd4990934717b506de097835f028d04bea1c8141005e051c91281b700ee005494a85770dea4d1c99081b90a4e267c09741b98d32311a0dbd43918dd051e0a080770b16043c0a38bc9175e228cb2f86bf11222b3418792aa828f05040a380770b1615dc0db88a3112242dc1879122828f051c11f8076828f050401780770b16043c94a9439176223645654141828e32640a380770372051419f96250282043c5f7835fa44e34620dcc1471932051c01785a3021e07842bb83311146224485b8f2502c3598c6104147805e01dc0dc853702c2051c95c85a30ef2066419f87d12b3a3022189d663181100be0178a86861f046419c81c2805f01dc01785370a5215dc18792272f6604bc44890b70b162acc487833902825b3c0e1414182ce0ce4ca088ff02810c3e0878bef00ee00bc11fc53702c314a4097402f950e00bc0b091c718da06e608785a303670784c484161805e2cf20a0c2cf027b037420c402f827a14a4bd9888f201a224486d90b71056067c2178077099e1c4c9f9812f2872493448b88e7005e1abc0a092c10236282c1a782bf058a20743d397c104da17ecb3f4141805e1c4c44890db216e223c415819f14160fdc1a7413d893204f4294842f249a245c356811902820afc47b4141833e15dc4518891216e06e486d888f10561c4c50688e6823f066408f412fac82431448b412d84da3ca208fcb03116630c204fd17d21c501de04f9167025a05041c8851f0aee169c44788911fca478411f849718de2bc44d695990672059c618871f00ee04bc5fe40778a3e15dc2d388911fca478444795991862125c5788167135a029c9be811902c2047c03b8c4a823f147c2bb85a711223f948f0888f2b3230c424b8af1014e4df408c8161023e1bac4d689ab134e42dc0cc83090626316423881b32e160c3603a8f08847f04b42418390825f092c15c9447290a25f40c9412da7a20e4428f85770b4e224485b812f025a4952109c293051e084c847412d8aee0e4428f812d067e169c449886306be08fc1878c08847f04b41c8851f0aee05042d3812f06be027c8b38c9b02ce0cfc06e92fd0dd6270c4df89c5023e046444890b703320c247f2830d1126218c05382bb24ba442411f930b063231fc801961b0a2a0b34189806f0bde008c64486912ba90d7e09785770722147c096833f0282169c448889310c642dc04f92271e4a459c611830f857211fcb31412f825e15dc1c8851f0282169c04f810f061e22ec5e3857711223f9428f84d5073e1ab485b810f06bd0c3e08c812f025a0cfc0b380dd2d325b6492e8faa825f05041c8851f0aee169c44890b7025d04b609685a3021e0784be1412d8282027c1c8851f0aee169c44890b71fca04b40938685092e3adc1cf830f021e15dc5e3835f833e06d49f5809d264e2f62187c1410722147c2bb85a7112242dc0968497025f043c2bb8bc71e4a2eb2096c3310b46043c0f096630722147c0a0809f0ee615dc2d38891216e04b40978fe715c904b60878ad4813f0e44087809f05ba04c49f194251175027e1878c6d0aee050404f830f083a04b439286f522664d1c34c8c58825b0e4428f857702820c3c2d38891216e1074436812d0b461de41c8851f0aee169c44883392b3a0d7a20ec30f088101de7f593cd00ee3c22189c4a9111e21a480697552e8a03449ce841d239a057c9c880070d821ac4a31430f825a0dbc04fc141021e15dc04f830f18662eec9138c71002a1bd462d9320861f23d4187809f028215dc1898015079b1bd499093470d3230aa189c09f11ea0c3c1898390861f027c1c8851f0aee169c44890db021e0c3ca12928c813f0f3404f8c98879b027c0a083910a3e15dc2d38891216e3c9409692b9025a0cfc610959d0b461de204fc391028204b419f846b013e168c1e6841fab3a4ae43bc43cd8a3e15dc2d38891216e21b4604409f8a3e15dc2d38891216e21b40cc830921b6223c434882b201a130c2c98fd9122e1c4c1cb92b527124fcc35686c70d6a046408f863d013e0c4415f834f03de091c40188070f12228420f815f079a3f8a235c46b0933043c5f7446b821e23d45e34285824e1f743ef90b70f8e11aa096c3910a3e05040968fa1092e0a149e88af30b46043c0f09720850b04b40a083910a3e168c7d08497050a2bcc57f8ae6850b04b41c881411f420a142d1810f03c223c2142c51f092e224485b8577093222447f290b710da43b41424499960a3c94610449791261f1c44890b7111e40340cc812702b2) (q (ReplayFast.packedGroup 6 0xae411f915125fa0e442be8be9142e32540cc9599115e25f410987cf019602740da811905f209ec14e42f9820a0c5211fc3c703c2006409881ad06be047a0e1c11f22ce34520d6c337023e56740d18076826300641e381e11736047c19b959d02620e440d1c53722a216340b380dd30ea0c64b5083210042044c16c81150a22139498484e324ba1ce42f79603084600349534131823e459c2b88440813f290452388bd14ad00661e381e10346027c08f8fcf035a065c2ad833702ce1c7c00c97ef0496567415c817322ce04c429b81c328ba3f041da86ad2bae593414e86e70d06345417c823f03290be61cc8175090a119a11fc0cb013a14dc19b9875304201bcbb893db023218b417c870109de07043ee87e5216e23b411f42f9918a231c87790b7047f13849754131823e3f3c0cb855b066e511c12596bf05720e447b3819312fa240c4d2813113f9027e08f8fcf0ab6559c15c809e8387059c17c409f80ee14dc0b383c70a52228c04f8893073257ac43198cb09c61b9c356934b06b1068e5cd8337023e0f1c0f081670572511c7e7855b035a459c0d195670e3e567437581c30a6e08fc279945d05f325f439f8399319508fe08f8fcf035a092c19b987505720f1c0f087bf2c9a0a74341895b2c8a066a0e1c529023e3f3c2ad833702ce511c12596bf05720e447b381931f4225f44498941129a218c362927d0e023e544a541a3849661d452b8b5112c225f4238819324ce593414e86832c8a150c5c9409f80ee5fe429b811f0b1a0cdc0b398f70e3e00649d283890606070c24a873f0da6068c04f90110bb6094c17c828b051e618411f84df2ee10c0e03b97f90a6e163419b816731ee1c7c00c93a50712070c39f86d30346027c80885db04a60be4147809d2ee204640cb88c28347068ca3b829283875fe42c6816731ee1c7c00c81c31f82475cb0a866b20210af659b81f1158508de08f8fcf06d61ddca4641318a461b140988fde82e3220c0b84211ac9e2cf20b8ccd7029b1294675412fb0ea081418c93bd2a65047e0b8812f029a05c40978205057a047a0b8c12f057a61240b8812f057a56043bc993103c105c623492c482d7168c3ba80d2825f04bc19b82bd02d610741a7412f825e2e820b5c12f02e205ac1088379173908460978171042105ae0b58171025e0af419b823718d2325c9fe8b39065614c45ce8aab03c22fac749911d01ee03b4c664237802a4c840b8812f27fa00bc52a86830ebe2d3a0b5c171025e57640b58211805e2e820b8c3cd076d05ae02a8b9c825f0fd410282bd02d604bc08fc211023e610c1028533098e166c15e8337070e07741fb8303046e5ab40b8807d2be10c0e896830306310fde263909b046a08dc03e81712d590fd619b82bd02d604bc2c285330632598c0ee94891f661a9411b8cd50db904be0b5812f029b081415e83370632598ca9996df03ba0fd2097d2c5025e0e440b585a3066e1dd436f83c703ba076c18c82bf01a6053443283f70eca213a1fbcab92b362ad2097d6ef057a05ac19b838703ba466c2d1824b053e1a0c06986df0722219438687ab0721047e2c28533023e002c097411f8b0a166c676811f2d010eee039966082cb01bc0b2416b857a0cdc0b583bb071264c43bc43bb876e05ac15e83bb2b010fd6a2789a082d70edc0b583cd005e57640a343cd802a0af41e68fcd077757640f0430f87220464269416b857a0cdc235816b07ea1de41dd984903ae0c3c5cd43f5a7fa05ae1db846b066e57640f083f511e20fdc21d801515420c64990816b202e1a0c34c847b16c60cac750447b8a862dbca1c8b6088d70dac125846b30e61de2235c36b066e598c0f08469abb21de2220cba3169a22f45ba43d78882145c1eb88ca88833f5424985690b5910ee5a58b4f168650e45a24195832a2cda06fc0df01ca46ca21ac15b117d107eb2a928c883b1dd41c443f7948e2954528943911e229121facab9158a2b04a1c88f1156d0f3619b8386878f0cdcb31419b83362e6a1cbc8f901a50e162b984d88707303c3b74379805e01521afd16700a90846108800b0a661614c15812e869f168c0694313ad620e42187c30f15722de446b8b5c861f50e45b242b3894e2e2a11fc5690ab611a4143846683871c7c79e858d319613947e083f500960de20dcc52509ad06de3758e5680330074009800b0032027a0cdcb8f169a150c52941618e4a43941c1921a828f319c59b855317350506a449051290d04be1da9680823f6184ac9409fa74a5962017c10f013e2fbc017811f0aee22f404f92b91a3100be017809f167a05649ee8c6c805f047c04f802f021e168c19881e11146224485b8cf11f3e058208fcc99013f047c04f802f033e043c09798e514c104be0878bd8823f043c5e3809f813e04bc017943918a2027c0978b5f112242dc9f9888f10d21c4c4739439244a15dc21a843b18de4e2400a84f126421a0c34c847b18b1027e03b811f0a6e04bc01784c716be223c4348c85028200548fa9321078e1a0c9a78699013d0506017812f023e321403b8537028246d461841418a962a2a08fc11f025f04bc01792b9028248940cc8ab131ca33ca0a0c12f257205040978077028a14dc2648065067e168c3bc8b5f1122226c6f387b92b3a0e2453382a912a10506097833f033200bc2d18927083e300a097c02f025e) (ReplayFast.packedGroup 6 0xd3c0a5893712ca27b44ea922702a626dcb7789968297005c061807780ee285a00bc0c301820d3c0088021003a005c4b0894f127625542b88529117a3e844a28893005e218c4a482cd2dde2502061c95b050a05d40a584b1061a030c48042858146021c0ba814b09621894259839913fe27944fa80a907421ddc71440c38eee030a0a5c0c109f25b0c14d82990642052c4b280871275052e1ac96c3018213e414d82990642004401089d506b6148c0a582848643004400e801902fe1ddc05f9714850b13e40658949061a077c19092c10332049c0ac82851cb90d6ea5c89e486b3021c4ad40c181820d641ad810f142d0d6e017895486b3030400c817f02ea00442f28021003a175c00b85890eee076c60a85bf2af612c433d88da8183256c1ac893706c20c340088021010e2754060814b06b60c821b0c17500220e7401085ed0e523f1a1adc127010e004400b89cf00fa019c6d640c1810e05d418683990022007429d81d92706443406089d11bda273a1acc34f0022008400e8017021e25844a78571021e14a44a48fa121e2224c4a28863059a4ed44a0434f8e322c540ba433782ea17a42f6839b0bae303c37240c38b1210bc00885e5003a175c00c867b01861d34aca865505760a3a190c92b010e2462186c8f3010e23f2181c6792f2508de0bf8291046e53ba147cdff051e05fa16cc95b010e279216bd6e31d5a3a3c2408e9485230a44a5a817e859b1bac8bc42b381ba439a107c6e72d0505fe5ac817f041e0acc069817f16b2021c60680152cea0b32159cb59010e30348b38b59041e05fc02a420f96b2021c107417f96b20acc1668c09071e05fc0438c0d2586615c08c94ff15c50b365ac8087181a00bc60e42b396b2021c9e88c0c847f6014c7785b711a5083e0178c0c831b0954c22417f847e29ac0c6817f17590636107858502c607640c682b319163034043893d18590ace10781d90b0a058c0c6838f0e5656942d182b3181a0b348c880d2859b24f420842b383b2152429683dd0b0a058c0c6838f0e5614cc1b880870e062d6c5aa96050afe05143768b52841f083c159854902fe6352159c17f175a2b8c10781db1312261c03385330b0a5e0c6d9420f856630320bfc2b3181a14cc2c2817f0eea59d48ed84bb0b7259a4c3a8721207a303c36c897282ff0acc606838f0e56168c5ac817f29fe0514069417f856630340bf838f16b22b948e28bff2dde302cbe2900d2582032c96282bb3122083c14e85b7011a0d8a0bfcb5902fe0e3c0ad8c0882ff0acc606838f0e5614cc2c283372dde05fc672831919aa0b5c36e94888567021c5ac424f907a211443491272a5908fe1c88c0d010e2d5a0f8c2611e2e3c7437e8f0c83c30fe4200851a83af043c4a341ad93c2068e04389588303264c043893e82c3127c65241438dee575a04fc58d02ce0cec0a1402f866e00bc04f8077030205842d1968503c2068c962409f805e459c5d1816116ea06042d1823f030200bc8b381610032059c0eb809f057603742b78571035a0e420ebc181005e075c44795991699075e0b385291f42169ca94979d072215bc25082b3170e256c4ac8537095e2e3a0d6c983060506060d681d7030200bc0b780dd30ea07c42d081610032256c5ba8a530e2e0c6415d83210dd60824286888f21de1d5c34182a5053e59240e480db202619542e9960326222084166898125a9083e00c82bb12d506b60b081a1a8ca62440d04181835a00be0b0802f030105862d1820f049e0aec19b816105b1093eaec820fa7a20aec186833708fa1c7c1a785a3070e52340f0835b02de0e3416a80dd049e46c49d294fd08ee1ca40ba820f0bdd093e2d18337070e0784a468b650e3e0d6c16a833702de03741c68387274a53f411a8ce508ee05d4a3893a9049d0c361a7847d066e0d6400c898307222d947d088911fca1c7c18c847105aa588408c970b2ee2256c186435985760d3c00c8b59066e059c06e8019046a380c672807b2d8e53ba0c0c18117410d3e19b810f0b4608fc03b847d05760ce40b3858d0032260c06e83038a6e0ce411a8ce500f660ea0a1c53702850be619c81d707164f3c3bc42d983c20e1a0bfd285057215640bf4213a9de422ca114181830205bc550821282c305849e7417fa31e3ecc273906b02fd0ae69428ec483030cdc0c085a3047f0784b424237852e0a5462a42138e5611f20e1c779000106060b38aa10e56168c3bc8339273504867c681211dc5050e0a1970e82e3162cc6541318e4243aa097c1710de62aa208fc11f020a060208fc58f0cea58fc0c041058036003c06084488033047c19b90ab066e006408f83c722ce04c415c959d1736285c02a8319059a5b5c102816f06421bc406e987512fa04bc08282f904264aa491890fe830348cca474131823e0cdc00c83c703ae07c429482b9046e060415e81c30dd62dd44ad87170412223c44990ef10c61d5c34181312dae442409782a506c24c6a098c3c7023e07c410488930f8e218c0eb82370a522d941959725072216340984209af3a5ef4a948b87171612849f48b8e8387047c0d6c1f128ad060600c81f114a504be97e9875025e19acb7441318dd60cdc18c987505724ebc38381810d5a18b40aa8ce52d420374104802105b23e941be4019878e078400c8131035a070c3758167066e0374c3a811f2b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac3e790ef0b2a20ec67d84130dd6039c99b94fa827704ec0b18d1517d206bc1b496ef192906be399801902fe2e6c06d8ceb015a385406d8733003203120cac01902fe0aecb8a4163a2ce1cca06dc1bb0e6604ec06d833f07121ccc06d817302c6065409d91511a0e2e6c2be8aa9003205fc3b98d15035e209464a41af81b604ec50a838c82c704ec06d8733037656a206dc73301b6058c64a40db97362cdc0dd813b0e6600640bf8a15035e459c68a836917d20cc40b792fd01ba0a2c06d83912b1e1ab41ba86b70619036e36b91ab24620c340ea83ed01c2036c18141af9736067c39991671a2a1c5c0d7832525b223949ba831883770aec399418b8e66058e9e8813b8e660d7c5cd4103b07e05fa05fd6bf02fd02ee05980bf066e02341ae40558276073402a80bb17d200bc5e840bb821e28541be873280ab073409d80bb02c601543ba888c80ab22342d1801902fe1ddcade8c99150e0154053833f122a040c1c881190375058e2d181cd02762f440ee87750346008419f96848177168c0e6813b01762f443bb877517de0e5ca7f40bb83b209343ba877113c2229c05d8021185a07640c540bb93c207640b180bb11ba21f48f08cb90b0a0f42126c5a32c6601520e6c13b17022d34017838f173504ee043813b2bb22e8a0c7cb8f2d3a2e1a09dc441010e2d340438a5301371d4c1b8877b0ea60dc43c085890a7616ec043809b22762dd204dc163010e25641b296f9226a00844768847087e05fc1a081cd191e063c0b2813b0046104412684250352036c04d44418ea6021c1b88b4d03b21e0212ecd5b1ac209746a6443b9dee371c7ae8f6131863d8a20bd68d2d4507c620b977503e210ce7a886fd1f01105ebba84171e45108eb718e8a84fb40ec13e4323abc60c8c1368e7d1ede13447c5441d9ef23b641358f2888333ab4744826b1d290ace329824a80230044159418d8022063206fc01101bd0f5e00883d688230044c104401802212e209ec01102790fe6008841887ef004448343f5802210421e6c0110b910f1e00885ac81ff004407f43b580221f2218bc011062d0e8600890a8873b00447f4439b802219ca1ccc01119c10e3e0089118871b0044ba5438b80224d720e6c01103990e06008933c86fb00446d8437980223c221bac01121b10dae00896e886c300449e9435b8022193a1acc01126210d3e00894f4866f004482d432180224ea2186c01124650c0e00891b285d3004487342e3802245aa16cc011226d0b360088fee851700447d3428580223e92125c0110bdd008e00880228487068c5cd42378af61cba0fbc5d9221d02d676d80b51e55075e125817e83470b7402a4187ae3a32fa0c0c60f2f4105c63c18fc4823f162ca4884e8820b57ec64240c7b172029c12140c381861e6424d84a119d5030e67d887b094e338a060c5070a2a103422a840e803703040d1801b1326030c494832b128e043ca2f8962818703040d1801b03ae068c06089630186279c00d8993128e054c45189d3112242dc08286ad2bb2031a082d25b09c9031e0d180c1003627ac4a388a31126218c29493af064a61d2061c0c10346264c00d95d9236a27aa00fc5750a521bb200dc171018217ac0f9801f001e17640fb81810186052417486dd2526006a061d5d90037030406381050186047c00d4175856e05fa08fc0c10302021c15493a512860ca41ba410581820412061c0c1018604164f5808712bd030e06080c3018f01544a340c383ea07dc1ab808706ca250a00dc0c3018217ac0fa81f30bb207dc0c085470296047c08282e90e7e1b840b5800f00365d94063410582d607cc0fa814b0bce1764bb495e50d021174082867a823f05ac0f981f5029605d4bb495e50a66161408f4175818206040f981f72d720ba2061c0c10186060208fc5e70bb216ec22e86768187030c0fb81f32d720b8a061c17102d607cc0fa814b0b3607dc2c4817501860b8c39e81872bca14cc08f83c8830f07cc0fb86b882eb03040c081f303ea58ec0bf858903ee047c17141718182151a063c105018d047e00881f303ea052c2f585e10bb21cfc08f416b83ea07cc224942702fd052e145942302fd030e0c080c1857607d40f9801902fe509ca1185d90bce030c33f8463004217aca4880c08187030c0fa81f706ae2702061c021003205fc0fa81f303ee030c0a5816b1d9e0994af78eb907021cfc171416b829600840fa81f706ae07cc1a38e7507023da20a5c02103ea07cc0fb8f0b1d8e0b7c78683811d71030e00c817f03ea07cca11969303ea00640bf81f3284e508c231802103ee3ae439f80c1aeb65cdc0b895e4804300845b292c5010e310400e8c670eee05aa00ec01d005e310203bc01103ea4f52010cc41003b021c5b24017885e02ac32f867d018a3872008c2d9005e004416c8021142d004616c8011005e00640bf85e50bae19fca668017143a25540c389fc802f005c1cc9937046d004600c8011003a02fc00b85e50bae162c1814021a4de005e1ac8017144a008421999390043030406189ff00ee005c0ba80110bca00842f6839b0bae161c8ec84b11fea19e400c87290ef61fdc49794bc818701dc19b80c100ee17a42eb80170db617944e8867700321dd4ad58f9a818310bc2f485d7002e1b6c2f2867713ca0064ad58f8a80ef0b6403b895a802f005c04380c30182) (q (ReplayFast.packedGroup 6 0x96c96542c584b63ff215dd44702fd0adeb6b817e8527096cb2d428d84b65a6a144c25b28750a1e12d9692850b096c944428184b657b213dc25b2af509e612d937684ef096ca0f427584b6404a12cc25b1171094e142817e849b19b40bf42438cd605fa11bc28702fd081e103817e842b096c10a421184f605fa102c28102fd02f605e817e83c709d40bf41dd84f205fa0edc27702fd0756129817e839b08140bf41bd84b609620dbc29302fd06ce146817e833f19c40bf417d851205fa0a3c25b0cf1034e043818b018a1c34069891b21aa00840a3815fadde2dd20a3c18b0e1a43540108525035d034e06280870b0e14ec43c85b91af612545a683671ebd001e09d809b0132062c5c0800701a6051c06288a71702161c3bd8d7b17a20cd40dd88e32b32566c08c88d5083d051e06288a712362e049618c7705961bac85c91b8800f02640c58b810afa04ec04d8587085e058c06281471236049c3758925004206cc652806702fa31dc003815f17a212540cf8675036e1ab4b6a8f38836f48c43a485b721f9067e0cf8067024e15f40bf8f252b1e492c3e986fd10b61f1c8a5417d97021bac2be89252dde00820bdcf3d02fd057e06286eb170215f4492802125fa049c2178597035a31dc003819f0e2e2f440af816f02f60c940be87d91e4a62240bf809d0fc106ce0628b8112361bac2be892500424bf42c381ad24be12d40ef93b502de31dc199817d0fb23c940bf867506d505f638b819f0afa165c43f81e301ba0a2a0afc19f0afa1f143a890b71fca078c792815d8cea05fa0a3c0990136062c09d8163028e026445b4147970210bc06281ad05ba051c1c68007833206fc375857d13c6277c261859718ee0f4c38b927926725664a95963d02be05743e780cd11ca0c24416885f0f1e001c40e87910b9a19141628350813702640c5813b02c603142cb809b114e05f45c08cab0afa02a40d986eb0a4606dc29d8147033206f463b871724f24ce4acc952b2c7a13ec65988570f9e032c47281b52a76046420984c91f8e019465293ab088e0fba0dec18b195624e40db4147828e2f420dbcb81123606dc0ddd6ef18ed06de054857d0986067cb278717119262245e88ca50f9e1654659816f134506ce0b180990276026c45388b702fb062c062817d036622a401041b3818a05f41b380871716062c2cb852303662dd438b81a509ee566493c952b2c6254ec41e885709f6032c5c78413087e3f1c0bf8b87040a0adca9984a5239d06ce0d98939123506ce06290df02fb021c0c58105169a246c292817d035e4ed45ba41af865a0d9438b96012452233c0cec62d032b5b640bf417d810e0414410409b8132062c09d8163018a06740be8087169a2e2c0ca891b03b2026c470419583421c3486a8021010e573c0d7417d8e5604ec04c816317022f4465580d3032a1dec470891b258605f20d0c72b0329067604c819d0cba03140d0818a835f5afc5ba41a1810e2e2c1b3872b0886573c2918ba5046e45b44728b7500420d341928fe508610676395809902c603145c08cab01a602a40ca91bb02f9065600b817e83172e5c0438cb882fb5afc63b416381321ea20a3c055243104165a681cd243103163988cc6813304ec04c80c503b6634c0d040c597460fcc0628ba1020a0774a7f923f061d04165d183f3018a0cc490a8848818b2d345d0870d14a600640bf8021002e2e2c0628ac302b243545cb8ac30a6206dc375832b2896233432c93a2818b161c00c853b03ba53fc19c816724be04642698b97033a339406e983a813304ec0d18099018a4f4401040c5804200640628aaf29721ddc2c4871d1476028c0938e8329a64c1420b8194818b008400c817f014e04140a381630316388ca3a80c51f860e546ea817d0e3a028c8fb857d1d063c9409387cf2b322cfa0c5c777042234620b1d4b903ba3a9468c4147803205fc053814700aa058a0a3c1470eee2fbc0ed9890828f00640bf80a71c4603147e183951baa051c0becb3d00ce33720a3c01902fe029c71194750e3a028c8fb8e83024e06f456a410587e6326204cc01902fe068c010813b0e56026408293d1150e326c053801702c6321402a85870a7d041608296ef150d041600c817f0b061cac0a3817d1796066443687cf0fb2403487788df1c865bbc0828b03258259ac97680cb0d4e32220bec14702fa4f44581417d83b600640bf80a71bd2031492f83951b66019c63f92f322063e8c1c893770a1260aa0a3d3d11935026600c817f0b061cac0d180210276051c04c818b002e05f459f8bf119e63c943e7900d2582032cc8784b10842123428b8515261505f600c817f014e067c2c191bb15aa2f64792901d0fa61ab442d87c7258614c41c8912d2d62569c5ea8119073e019c0be924b09f61bf41f8418b94762ac421a8a608133051c0d180210276062c5588a6106d21cac04c8397233e1ab4189418b803205fc39580a7002e058c02a91bb203a0ddc67941638032388cc7580c4828f04ec0ed8345034104ee39980ad076e036e09d816f0e661bd4a9880ad01b6051a09dc0db015a051c39981b301b71ccc95c8d15015a344c399801902fe036c64a8aa917360be405391bb17d1036e399836f0042576412140ad81b61ccc00c80c5031604ec39980db19d62e6c2c0801902fe02b40b18d150b2e325438b819f1f3e) (ReplayFast.packedGroup 6 0x1bdcbc6862a874310c48374395872a40dc1f798190e7641ba1cac74308ca62d21c6c71f01750e2e7a882671c210dee17f969686cb0d94017c02f02750d9e2ff8e8d1d5e556c71a40638a0a142403143658eea02662d1809886c7497c42843278d16393a18dc7931bb50c5e428878d08ca022c6fe82e98e760fba170d8b50c9647fc307981885ab21446968715146d0af622096c685670accb6242bb88ba2142159d943281e5c5214ec4b7043d01762c2805c831b07d40c6404f805a013a014c2e1005105960fa816482030d0408041b39bee06ca0bed42702f90a36b12801a84b74e9417442538e320ed20dbd4ef036d08266508067161507761b18395014907566ad8d6104c2361a0ddc1f50bb6178c32683ae834701140d141af851e0dc40a541a3807e0bf20d0c2ff051905de6fe837082bf35346c3826b1ac1056e6ad8d8704ca3532076c0ed02b6375c07d8e3082b703d4c0b40d381a6372c0bb815f1b51034e069815a833b373c6df826b1b6d065608a83108327014c84b955282ef05dca268dca832335a46b5856c831f14040c84177a89a20420b2c6230565058e0c281e882bf03d40778d9c81a703cc069415b9bba03f43db415388aa13020a1c459228103b674d8def01da38da0a0c08714a5041609d84a71529040e171913281c7021c5ba40db805607ea069d44d1bba03ac70540c5837a06ac1e3409f860a0542030c6130891013e2fb83e928b1005e00b8ad5003a2cfc48d91390579005e51d804f167a007459f806101b6246c00c87750dea4254b348b030d060694561801712e22c8c3e78fc3201a21a49dc8b29261a5d52030c04f167a2b0c48d81990fa20062027c01d167e1d1c8b38b10803b1d4c003c007005e0262003c01d000e31045c080611622068c027918517a1018600e800718822e040d1801d000e31045c085a3009e14a45e897b302a6224465c90b724b6106a00fc01d116e001e00e8b81018a001c0278bd1244e06ea003c01d170203140d6813b02c6001c00f8bd100c24ed4a33813f0dae14ccbd1804b1a8e05bc2c284c707ea0e2c394839d0ad6242c91885b71316026c32390cd0d35026e15282a701920772030c5850dd6165c662877b0e1a35ec588806118ee5f148778d8f25da01ac341809b0d5a5ac4ad3804b027e1ca41eb8e5508f232ca04dc5310b06407492080a70339018683a85850a6605bc1d091b10db225cc08b910501c6569c025813f07ed007e09d801d000e16140b18b81018a06fc00f8cc50ef6056ca4f8c7703be14fc05f401f837e16142998b8128ce454436b81191622077cb278c771f820c6c9318cab259e46a48868cb2803b1ea4030801f01360ca400e409b80c2168c062809f003e0184062808722b20cb45d08ac322a22e5c2b890f102bd007e03080c50b46007c04d809f810e0d941b38b75169a05bc49c8d0c81374cbcb09862d06f60aac0ca401f80c203142d18087003a1e04375801f0a525be485a8ba116ea2e5c38f858d01363a5c38286ad0e95026e04396f916ea007c5d08367169a0824879810280c3021c062813b013601845d085850a66131c2cd877b013e35ec5a6844306ce2e944768b65108e47240a2843f0db2059c92e96ad0329027ea4f86eb010e01845d085850a662b0c0ef832d230e2dd48d8809f0e4e034c05f81d7057625e416a9489029252447d994770521034e298832d0b0a14cc2dc8495010e0aac0d0960d171621042c88fc310b61f1c0bb8b86813f06ac1f6835d05561f6a030c08701a62dd438f81ad0b0a14cc2168141020a45440a1809f2ff20d9c010832900c23f048979129080218441298b8b22b61ec418b8b8e80c3027cbfc871f06f2050c8a8842d0a661ab43698ffb04960ba415482ab03aa090cad1829d067601bcbb8816500c2400c82f87d48283021c0698b75085a1c7c0d686eb0b0a14cc263859b15865bbc86f8b4d035605bc8d881412c060d7406586ad0da6104c32b97c904962314b04927110d2063a069c0872df22d948a88ac30a6206ba04dc13b0136021c0698ba1172e03140c98b75064e2b0c082959904b6215c155838d07e2065415b8b870c5a019493c85cf2a550e360438b75018a5be40104327810e2dd41b287170a4a06bc276802084b7021c75f8b748327021c0698ba1172e03140c9825b010e0414062832700421b144584327835a0e3212dc193010e2b0c12d93b52c0e2d3212dc08715862e5c01083270a4a1bba0c9c58705520aac0ae81d703260aea0d0c25b034102ee12d80ba889f096cb37401784b6005a224c25b20b907de12d81f68823096c4b642b984b60ae2109c25b042505fe208817e803300640bf444784b64b1a1cac25b0729110612d91468307096c0c1443584b65392059c25b016510c612d863a884b096ca0a441f84b64492179c25b05e5105e12d898287e7096c98243c984b60f221f8c44f02fd0e6e1cd817e87df096c93543ed9f9a05fa0c9c19302fd0f4ebf2817e87a3096cb9943b784b655da1cbc25b2d4d0e3e12d85d08713096c932437d84b652ca1bbc25b326d0dc612d93d686df096ca63436b84b663221b4c25b28e9032612d80c886bf096c8954351a76e05fa1a6c25b1b2d0cfe12d8a028673096c9b6433184b6420a195c25b26850c4e12d98ce861f096c942430984b64ec2181c25b0ca90be612d941c8597))) (q (ReplayFast.packedGroup 6 0x3bf42728f8500a60e7c17f88091e82085c3fa8819298a0b0a1cfc2ef1dfa13947c28053064a00b41cf82dd1cf6134424c81392a7a1eea24cc2ef0622214424c80a289cb0b7413b83011cf63d04014c1790b961eec4138029010e0cba271c04504f10bbe022940f08f2085418785d509c6088c6e684e504f23932101c2ef040513967b68efd00a600b41c98ff31dfa3c5c0428f810c7e07b4aa187f510021e1c1248109068a0b6c69344e388f2503c7c08f2b04c2202478b44e183ca1062253c4a702751366aec8006813f00ec044809e888b0a6c0e9410f8276043c5c0428184ea0c3c222846f011a0a020bdc5dd0baa0c340bd44d78a0e4dca26ac02b1c96556c77d44d39cee399473d98c31cf90a1622b80470509133609085b705ed1326ad981de898b084ca3b81b6828f19340a34099ad520262234c4691e65130e01c980a86cf3ab4744981506cd12ee2198f8a89733cc41368e20894b510413a434f869e386a240c097001615b42528037097e120225bcead1d2a09b46f444afa6aa497c81144a588a211548229603006e369224cc58b12590b2e326873f0595125e12b8006890b1cec1a644838ad6157c2b2855b06a60322240c08d25a511fe7c58ee104d63cc2149c03f052511f63b191fc82ef00440bb447b885e4cea23cc0450c1a085223bc015264111ae25f8d41098111a6711826d1f19066e09d87a90336021c659854317a106360d596b3031a0d72233cf8904d63b7a22cc1bf00a906ce04980890365110e04b8ffe887f3c741318e20886f07cc0fa814a88631174c5a434b89d6021c1a5416182c232ca216d2c3002d106e3b8965087eb0c741fa44119c9e10dc724440d808a111a181c71f060509fe0f3827e881338e40778df487ef15ac06443f5949202ac5bd43f183ca09fa1c8ce4d1c7a36acc618e4884af07d412b810287173e347c38f751e0a630c6ea438787163c321bfc6fb1f110c2e0f282f6860b07a417b42d59f024cec7b7424d852e0a4211bc20d0029063e208825d074105fe35c96b482a33c9c6df8f2b26763bba08ac5330b0a5224352907b12f1027e02c8022809301bc0114011881a131c266809f0092027c263803720460044180837e8023027c68f8221098e00dc81181f30aca143c1bf86170021012602482ff02a1027e11095a0806f05fc110817f013e00dc11382292ade0d0a01bc037009a18640bf811505aa1cac26393550996142c28086e30452089cab7840f096a063c0c580210d9634cc69480f70f51063e39587831ad9027e01b804d02fe131c266809e82ff0b543958037098e4d542858501061605fc1128223081e12d428e417f806e0134263935503e615842668555049a05fc11b818f047a0ffc039846d011a008a0c7c03702fe131ca7c8305031d05fe126830b05aa1cac01b804d098e4d5430c81f309960734371817f2afe0e420bfc561099a15541ff807302fe11b2126c30b05aa1cac01b84c726aa18640f984cb070e073412686e3064208f403d839187e257cc42e8d78870f00dc16a872b209e08da185c03700320c3c1858387046e01340f984cd068602340118073031d0e1e01b84c726aa088c1b28fc300010c2e00c8305806e0c3c286850f2ac90b5616a8387006e131ca7c83050c32132c370830b031d0e1e16a8037098e4d540f98561099a14041c883f5070e05748e183bb02fd0e1e2858501081e0c1401b804d098e4d542b084cd0aaa088c039807b046e01dc404846d0e7e5c1c1c343f585aa00dc263861909961b6a1c8c2d5098e00dc30c84cb0db6131c01b935507fe115418285630a1e474c1c8830b1fd600dc2639355096a0d941fa4391898e00dc30c976a860b131c26594de85ab2b7c1148037009a186456f8115098e4d54285850105aa0c3c1a0822707ee103a16ac03715be131c9aa856302f600dc0268619022a229a11bc4c71ab607541e2823685830d943c14037872200dc17f83052b4101c66968d591ac100de160839108360c1c28780371fd601c416a42c18722106c183850f006e3fac280850b081200646a281e90b6e364201bc0370446358201bc39108360c04218842d1ab60b040f990bf03de08ac69e8d7f1b0a35bc69a8d55006e0e4c08680851a4249da160c2c1072110b61c882a9085a0d0a218c39108360c1c0c7442d80e253a220dc37f081b131c32843918996131ca09955d0722131c11383f106fe16c21f8c021065235c21c8c5010a16103430684cb098e1b84aae850f07e23fac263837f0e2a0e421f8c5010a1608a4206407180e20fc425a8561099a142c2aa8501083611bc216840d007e088c11b807b00e6089c6ad8077070f0fd42b2850f29aa0e1a216c225046e356c3188d3a883701c41f8845d08360894200418f831e1c5400b441b87e21174038850b0a02103411184019012075212fcd5b046f34b412f8d6080e315842aa807108de057400c83f1096a106a038c42f07ba07cc266817f080201c411b441b8f06364211bc2111ab608dc6c38d7f0bfa106c45a9019074e00b4691441b8c7e1992200c01907e20fde25a83f583d235121f8c50b0a021024115840687230e445868087157d0fb6263976a869f3c5c12f8f2a867b399c1318e6283633c542e18f28822b006419e8214822304540888310832b0cdc048834f032a06c21e3d7291be90ed68b38006875f) (q (ReplayFast.packedGroup 6 0x640fd805900ee3bfc08481131e86414c3fa80311032171a128cedd2076086477f42378462052a0a4c01901aa373c7a881fb1ef23b7431685f90c3a00c43f8888b0c5e10cc0a48f8a80633b740fe820100620dac70e41fb80b23b7416e85b305d6006c73e803d022601dc04f829082930f741f188d11edd04ae7a88edd03fe4a7c0fd8f6f1f0256bc1758403046d035676e802b0256052406a8eff1ea218847cb86050c063dbc7c5820903f60b742d982eb20c239f2104cedd036b1f9c81d821882933de47c085f92785035606a822f1e5904ae06a8f2d1ef2006409582951dba006477f802b1e320a44044806904a208bc7a84069aaa61fec3ce864100a601b4034849f012904ae76e8f791f0217e41688efe824f04ac7a840d59dfe035400c82a9036e3b747bc80fd0056064c1f28f6f01af011c13c40d59ef203f409340199dba393c06a80d71e5a05246e780191ef211d40da88591026203c3f588892dca54520dacf2d1ef2393c23a80f10d062a8cbb388508033393c06b8f2d0292373c0788edd005600640b981b51dfd04ae17582088033393c06b8f2d0292373c0788edd0056014406a814b011a005c00c82851ede181477f95390326556c3fa83dd109a0fcc7b78e7d02562a9c50995830f9509460bc820987e639f200cc49500323ab40eed57103d1076e8af81ff1f0207147b7414981aa035c0a5808d1e5a393c34181491ef203d423a8aa32ece514a0a4c0d50076035c7278edd1dfe015ca9c87f50fd2084c24a81ff1ede115c1ff95710981035e06a8e4f01ae076c78c907d10061e2c0ee411d84623e0206bc0d71b9e035401d8e4f023a3de477f882f0c823fcc78c411d81ae373c06a8e4f1dba2144189822d085e3dbc7a880390c0a3bfcaa2955b0fea0b7417585b3109a39f41d984cf1425035e06a8e4f1dba00ac09180d706d221442178209023a0c4c7c08f6f2f6e0524425411d9dfe55143fa87e9109a071408e8f6f1cfa181450980430402133c91a42099c9e1a0c7bc976701e611d45488087149d035e0ed8f19010a41f440188070fd61eb48af8f8103fe3dbc0e28f7908ea035a08ec22f038a3d4477f8f6f05d6590a06ace4f1c3a082408e8dcf0246014407580811dfe55143fd879d0f5a4c7c06a8173037e077c756411d836e08c408e8f6f1f0238741288dcf07d20d2cbee4251823a3dbc1c98edd1f0217e470e803101020a440db81eb0d063bfc02b95452ab61fd416e87870212048c1168f512b5e0bac2d98e7d202e00f41a9970d06aa0ebc7c6825b06f201bc93686d30ef504767c081b704a204741168dce823b04741a5c797029340ec0ee411d9c3a03ac4848edd00a217e498f81491cfa3bfc018808103d65514aad87f5023a1e1a0a4cedd1c3a4c7c0b980eb00a200c448485f9010207ac0258eff2a8a556c3fa82dd02921e1a128cedd1f0217e470e803104a2373c77f80eb1dba3d442fc803112ee556c8ce8e7d2b5e0f7446842519ea23b741ff8eff2ab60bacad7823791a239f2104ce4f1ef2387407780811ef2393c7648efe83bb551477f41c7810e2e3a0a4c109029106d602987f2835f40949aa84d720c50016a8582b1000a5b4c409415380ca3e0430f804f043a08f47b787fd204a0c3c44583dd060e18bc2fa8f8a827f0f741f483c11edd049e77f85452aa5048e1b28f8c823709443d48127017606bc0918153023612c42db8489010e32cc5e880d11bd238d40599534823706bc2c382a9010e16ec34780a7035a31dc662901d0d5a046c35f80a3004260acad383ad2d62150409f81df0e5207720a9c127035e048c0a99706835f021c1fa8851316a14820a9c12701760aa42cf815310a210d421885870e46174c22781af03aa052c11b8dfc82a723bc34741278552162420d8771024659f415d816b0e324454092c60f0e45048e04385330a7616c405d81230e321dc488a86ad010e31dcac78016824702ec043853b0a6616c40438c77085a331208dc0870d7a3312067c7250b121dc488a841b0c1e0e02066c4b91f1502eeaec80cd019e06fc0ef9283019e06fc0ef80cd010e02ec2c383f510a237a205dc0cf019a021c392859f0176140429985b1033206fc08d80a703be37a41be8e59024e005a08dc087002e462454b40bb8f52033c0668725274a06fc0ef80a701760d2c42898b51be102ee05381bf03be021c9c1925f1bd202cc05d9535007638d46d980d10411033ec2980cf019a021c392859f0f0a21ac56788a5014e1ecc4398de90a660f22067d291019b07a43c281c7002e1ea405380cf03d2021c39280cd024604640938125196e30fc2c691ab0dae046a091c0cd03321ea4043872502461f3c806966b162a32c2091d6ab0f5103360ac81990f52029c2bb852b019a06d4a9788c30fa603cc9e240cd8f52029c04383450ea604940918991132a0332091c7a9014e033c3928127023207a404385b10d0a16348d5811ba08e13a4b32976f02a637ba067c1e922fd0336295808726fa1b44901811b024603340678787106a0db2278d07b06a60d540a144ad954e22ec25644ed83ca0f6212ed57904ba0df2275c08d011655e412e906e89cf351cb0144e59a9a35fc69a8d8b2cba3552268c1e52d99126640d8e40873f00b41778efd00a613947c28601073e05cc0bc8e7b07e62144a69842f099e154410b439f85de) (ReplayFast.packedGroup 6 0x41ead3878081f7177c079831a81eb000c321933b0d0d036e1ea86968163001c04fd1670162027c0be805902961c64275859f031e4a4426840b1813e052c02c87190b1e4d0490d873f004205f412e82e705ae0cec0f4409f8e32167c00d80592ba64a4c84993212bb21a54bfd827f03ce630439f828b099628141d0405b85c61db202cc15d02ea052a027c30d05b21df2024c057103d01066da8048806b38041338eec804f162420d400382263ab40018034800b011401340038082013c0028f2d1ef203ec70e80f51c9e03f46e78ead086e3e7404480031f12001c02c86992a39016621780031f1200ec0448d871b1207240e586c326360f7429c8fc30ec60f340f083fb1ede3e042fb82c91dfd013e756803582463e340f4845903c9009e14d814a800b048c00280031f12009c6e782230499009e0028e1d00063e2407582991c9d00160028dcf004e013c02c8225006901660028dcf004e013c77f8f5100a6000c7c482971e3207b46c38d891dba08ec01586230532393c04280f32a863de43fa87fb038a1fa47b79077072618147c5878f0402182408482dd05d616cc80b801b1cfa5214166837c809f3bfc7a88053040a3b7410b87f50fd2036c0ff82dd2b5e0bac2d98f6f1cfa137c1d94027845e00146e782211dba3bfc7c08027006b21440028dcf1dfe000c7c4842f0532393c16a80f308ae3de2013d8af22bd00167c68175000a3ab40018f891b0e3624116823108663e2c01d9875063211c43528027181e1cb4aec86150a2e016c203807c804f1e043bd85af00331ce46fe8182800b0194756809d1dfe0aa40018f89092a0a642db81071c9e08c43da82231f02225476e8b1b29e604ea001c005006a3de400c8eff00063cb4013804f1b9e554c40a87fb0ffa21d44458f6306e63d441148f8102a60fac27a89212a8e10bc20583ad0bea12b2027ceff0006009c7968019044e3d447b183731bf1009e7968005006a3de400c80fb01ea068c70e82791c9d000e02c80271b9e00d47bc8019044a3e041f5804f1c9e20bc76485c500065162027c0351ef2009c6e78019044a3e041f58059009e467470e404f800a006402c80271b9e08947c0804f1ede013413c4059804e373c00280351ef2006407c80f31c3a138c727403182f201a2013c2230031001601a8f790032027c70e800501f63cb40f180591e32190404182471006555477f40059dfe00640028dcf04463cb415888130f16414a002c09f1c3a00d47bc8019004e3bfc0188f2d032600141ee83e5085e40947b740318032078c0188f18813f00641028f2d04223c6404f8dcf044e07347a88eff004209f440780b0813f00641028f2d04223c6401a8f7901fa0ac4407827d1dfd00d604f8dcf006a3cb408980f71c3a03c47278019008a09e401a8f2d013e373c3418019022603dc70e8211053d044e09187a881630ca4157409f80323bfc1138035013e414c81d880f1e5a3d4481a8f62813f00641158f81044e3d4404f86fd1f15027e00c803f044e0be401ec301063100d600c80350446373a01acead003200d477f81e3044a3e0401e8f6f050a013430c8e1d016204fc04f40b1803200d40f1803d1ede0a1470e81231dfe10bc14a8e4f01d61a3c0a7409f852a46740758e4e807b00641128f811dfe11ec00c803502460894110849503e61a0c2198f8d2ae23e2ca2d84bd0f02185c14a83cf2fda0b8cb174035892a006478c8ead0246088411182251ea2373c7c08eff00a600c4aa987fb0f3a00d401e8f6f07d263442198e7d04ee3e2a01ec019009a18641879041027e634473e814503b900d600c8f190446373c77f95530fea200401882250442190421782d5061e115c70e808304920064af78301097500c600c82052052020c70e40198062006476e8035029606dc77f8621007a373c19f98771ede07fc3f3903b204100f677f8ead003200d40d981b7029600c476e8d871b1200acaa9809f0fea00f41f987e91ede39f4c0786051f16080416e82e51e8602cc05881c901ab21441b48c1306aa405a058c1b72a6a048c27084b110a1027e01a81b700623b74aa9907103b501663108efe80831254ab840359dba00d46e7802b0062006414a8eff0522554c04487f50fd2076c01e8f6f0c0a08040938edd006a373c00c8eff2aa61fd43f48031052a0a440ed803d0ff61e7478c86410c423dbc1c9884d0fd2014c01581eb045e3e042fc980b05aa0fa43ae8579110a01b43748924807b115c0238446806b047400c822d1ea207ec0188edd006a0a5477f82910432022401d83b90fea115c3f484c31edd00d676e85f9003208b47a881fb03fa1f9c14a8eff04fa3c62018c0d51b9e00c41168eff003203546e78031036e08cc76e8f81007602c498d83dd042623a2018c01901aa373c7a881fb1dba00c473e8035007a0104c07812b04023e2c3028f6f29f2137426d8231098901061048efe807b00f476e80311cfa00d400c80d51b9e3d440fd80591ef23e042fc861d301600843f687f1062a1f04445862f07ba0f8c7b780410c2a0f0c9928077099e05cc0848134807b3b740188e7d006a0a3400c80d51b9e3d440fd8f79052200ec04f8109046e3e042fc861d301600843f687f1062a1f04445862f07ba0f8c98d8f6f02e618541e184cf026900c67a880d51b9e05247c082510fce08dc06a8dcf007a)))) (q (q (ReplayFast.packedGroup 6 0x14caa987fb0ffa1e7444598d1130a3d341148f7681af02e412380a50112078c06b83710839035e06b82470172029404480fd06e2067206bc247014a02e406b81a284af013c12b82c085fb36fc1308dbc84af163c3a741958dfa3c8a0b8c1950429053e2c48743000103de10980c8818f53aca7040b9848e02e40a7824705fa031c18380b906260efc07b81712c3a62dc12b873b0616050a12bc24701720bf407b81e082e31934049829b02e206f207bc4950b6e57fc07b8de882e3001c12b866f02e10c1e12382fd060e12dc2db83bf051e024c06380990582163c181874e860f091c0a780b88473079425b40c7848e0efc11c828f0536000c05c830700a6031c0038e1f0ea6207a11cc23902fa193431398188473091c05c8313047262d2189cd6101ee34b211cc24705fa184c05c8495077e53acb0e98190fae1d0c81b82391c125ca4aff830b8392047a11cc24701ee37a40e485b7023d02e66df8d9f0556029c0f440b5828202d4428845d00060674130830a816b03c40a0885108ba000c13580b50932202471d40b582820aac05a80b910a211740448371021e0aba05cc1410b6e02e418a81e3096a103411c40b582820004189808910a211747e1800303c609ac1b880b4862700040788e491c9a0fa40f18fc310a103d611c8851085e112c18980f5052e3fcc021838b065208ec1a082dd04720a541b385b703990ca623b800681eb1a3407a86c8863b074418bc7190e9d0c566d98eab07d23a9a16acdbf05aa3caa185c8091b7907662f981d90cc10c1e6dd8eef01ee3802182c1cd096d0beeab9856c83b31cac0ec42d781e6391a05ac19d016a0fa476b42d587d23c9a169cdd11ee20fa47c142d19b763be41f48efc859b1a0425742cb9f7a08ca164c53903c50416082820485730a6c14c817c8567094401082d310ce07a20e7c8ad039d071e0e381fe85632e2c043820480bb0174003411b8a72101a017c02f0235041e0178106809f00bc02740bb805e02ea157c02f09c10a7e01784ec851b00bc1f84101805e0402140c02f09cd09fe01784d084fb00bc264419b805e066a0b0c02f02c109b6017956084bb00bc182425b805e0c2a0b1c02f02c5007e017801e82e300bc0b84105805e0412129c02f2a49094601788a6849b00bc42e4247805e1ea211fc02f063908f6017876c846f00bc4984233805e1c3a109c02f1a8d0846017954c841700bcab441e5805e0792104c02f13c1077e01781de83cf00bc0f34205805e32aa0ffc02f196507760178cc483b300bc3bf41d1805e1e020e7c02f17a105ee017817b1a8e41120c5d71720d905ee2638037204505a635186a906210506305840b03c504962ab85670e99009ebdf80270ee2049202ec02f00ba2e040a0802f02d201746624141839e062c071c01705a605ea02ec1cf0316005c37a80e303a2073c0ec808703c60504033849f09fa2e5c02e8805038a372a0ecc087039e08fc5c741d182d21c420c5c16f0a760764470818b314d073e0b493cf005e1e0c4f883351a1106b6017873703a105a69a0810f268205a409d418b8b3e074c0ee81ce82d348740b4802f037e062c02a80172e4a05eec98802082d300bc043921d2682038c1a281bf03c606b40568055002e0cb40b78b2f0d06430cbe981692f7605245c783cb2a52205c16d889b1716211c0bd8253246105ee01781ad0e7e05ecb0687a883fb00bc0d640e3805e47040718c7683f700bc63b40e3a382038a0f4c02f1701078e3d081e2817f00bc05d80be83c700bc65241e1805e14720eec56508f9076e017877a839b00bc0f441cb82b2128493a939c838b16dc6ea41b38ee259f20d1cf291b7e0f9479341939b9210f46cf418f807600fc0db410f805e043a0c3c55b035603220bac1b7089e052a0adc02f03be3a220a9c02f2279053e79980f71c4505260178187010e2e1c5c7849d0275051678980691df104fe01793988133026409ad4e102fa0b2c0db4099805e04d404c828f0e7e1e0a08fc02f03ca62da04cc02f026a02643a08782813300bc09a8783005e04d404c811f04160c1c30b816b0e7e1e0407f827508de11b41e183fd07fe08f209ac02f0132082c6a386172e2a11a40a3858f0e7a00046c880c9005e05ac0c68255008220c208fc02f0dae1e0cb8a904f08d10266017861704ee05ac18782f9007e026408f858b0572141c00087830e7e1e0436696f70501047e17c803f000209dc18780990dbe163c30b873f08de0a0437086a528810266159828f0e7e0bcc08f979480b300bc0f981f500b100be04c802e825b15b439e83ee82575d7c1bb411d823a3de2091c26d000504760968e1881633ccc8f18e2280b70ed402cc0b100b20474095878100b60406c9883f080b7047409581230e761cfc3378669016201642c7845d08c604d43c082a90a2610d402d84cb06fa37f418b966505f6060c0808325045e07a42058ea92ede062c44b813a826b0974b3282fb23425b32095c007025602c402c8435073104aea5d8058823b016409394bb023a049c091845d1261047609380b1023a59f42838898823b049c091811d00b1049e3b880068247048c05880590b1e049c3c087190e9e1b54367851302b60a446fe812b0f01016e607805a825710d43c68c0f07065e94a514127804e001a091d82f00b1047622e94ba82275e4429c86290d35) (q (ReplayFast.packedGroup 6 0x372c6db8dc30c0a556c17682eb05be374c6d684f11b8100a60048dc91b9a17dc0028d9f052a36ac0408033048e02ac05b8dbb00521fd442683a707ba37540028009028237346dd80290ff61eb414a8dab00ae16dc25f847301b206fc0f240479b3e00240028003032636ec6ea8047028237341238297052a00a46e880b71b561fd402486390b6e22743a981d8808f001413782251b6d00a614a92771b55002600280090006091c0238029009e1c6c14b8295016e027c0e28062809f00a402380050012013c05a80691c32388c2db8de8816b013c0148047000a091c0048003015f0a5c14a80b7013e018c2db8e22809f091c07c80eb009e00a40238005048e0a5405b80630b6e3952027c24701f2002400182670052011c74887e30b6e5d4a014c047000a002400180b505221c6c187822105ba00d41c3804f04ee0c04bac80291e16099c707406980060a4401a8225048e01a407c82991c3602bc70f40b5808e001412380090006000414b8295018202d40758e1f01bf380406bc0490ea6074205ac047000a002405a86928183011c00280090006367c1378db7016b0c3c110803d009d027e0348d9f1ba236ec3d78daa80d303cc07c8dda80c7372c05d8e4a808f018c002885108ae011c0048ff3048e1b2433180f304f20c9a031c85108ae118400281f3044a18641098069013e02d41b185b520da05dc1868062816b027c034885108ae1864002830f044a07cc02784d703c207443678c0f0479027e034830f2046027c02786d70581027e811806910a2115c0238213000a0b342da8ff3079209e40038761054d01a642880011f8604ac81140638b6e076c83682d8809f000400482c1009b1d24026861929ce0c72025ce1f04de3b7a004c007001218440fb82f308820fe2004c00500c60024263804f0c22053c003859f0e3201a414c876b0ede1cfc3b885070a3244bc025809f00360c3c030828d206e03840d3839c813f1c6400282990ed61dc41239151020207340f9809e80d3001c1238009009e02dc03491510dae5efc0e6406980d2001a04fc76701be6192034c24700c6013c308830f013e177c18d832b303202ec3258be10ee252ea031c611000a07d43268147052e001c030c7230ee20b8c11e4009809e1844002800920460f0c1de800b08aa117c22880610c9a0a5c24b81bc80c3078cacf805b0bbe0fac1a68843055900c677682631c0100967318ec700623b0a004c04f0c2200141ee806108aa0ff4c5a838f050e6064ac4971b28364d54156814f061a192c15a85df0012002c01280630ada01a46fd824701d60c6c74481c91d8603a410e805309661fec0f3879d02e601b2034c0052b1201a46f080052b120ab42ef98b51c0208743fa94bb0fd21cfcc07843e8167091c5f080b70b6e52ea034c2ad0bbe62d419e826300d23c74052c73f297501a6131980f0fce40ec10e8eec80c734bc6ae82631aa10186052806108be184400e80b908a2140c02782470ece094c05a904503ea19340594061814a0ec4228845f009e18440028061048e1d9c0318299052a07241ed959f0bbe077c07c81731c0a37ec700802b00d1018e1238767003a02e4031814701f6567a031c55f0aca016c0fa80c9066e613413e40618c22029422f801d01720ec40278005042a0894060806300c21dbc0ed40bb81e603ac70c4063800a089411081f3003a1cfc088806303160dd2031c669000a02ec03183ba8177001401180910352091c05b81e50a7206cc08940638532018a05cc5630aba15ac17440b582f60ad482240b38a16132c190840e814b013c3088005065662d4c0c958926aa192c9b7959f0186023e29c81b3000d0076c008000800b02e4002801d009f011c2318611078a0edc1dc808b011e62d41c7830d0501007605c8247003a0294044814106e20014303804f000202cc15581e9000e043c05d908104fd02ce6b18d611d2a0e540e481e4809f02e400e8141016621440028607048e0294044859b005e068c6b08e9503c63f0cb798395039203a2017c247055607a40178006803b001415d80b8800b084c002801d080202e2002c0b9003a01140028247000610dc4288371101209e4217845708b637f417e8499016a03c430680d7096a18c40278f3281af000c05c800508ae0bf4123849901e23c9c2fe83931e0e18fc0f7801d085e02d423c82291dde1834028843701ae05a41ad82a081af183413b82ff1e623c8434f82170fea221430d8634816b02e405a8150803b091c001819d0296035c13580f11c760a6c23386391d86014c00e848681af02e4002814b050a3b2c046819d048e000c77780d703c6019c16a885107e6116c734823502be05d407e81652dfe178c34e86a50fce113c7908795068a0b1a0bad5833236073420c41658c120ccc370415f9cd23b2c23f84e92bc60bc40518e691d9600ac0a580032dfe1f9c3f6903b0f8204e4bfb95e31e42182435281652aa63cba07ec6091d960b7417293c71e41035e1ee80031d9617fc0ce802b017200140a582851e4e02340af843710a210941f980f5085e426c25a86330c620e9c1578f330582095c42995b30fde05d44d98200800b091c00180b9014a022406b837104f20674023800501fa3c9c79788eb1096562c77740d781ae0f7405c8247014a02240018f291b96107413083f31e2a39e414d8f7b1df6) (ReplayFast.packedGroup 6 0x1044012ce49069238f200ec2d71e99006e0008009003600a400e8dd11ee218140158851085e11747808f7b00a60f943d2401d8052006c0008009000a007401280091b9200e43028d251a4600040028851045e119402d8dc31b760d7c324837d1b5a0bac0da8200803b006c0008009000a00c40a0801d005608bc428842f008e00cc1758f6b1df61814029957d2a7100ce015804705d605e40a2802b0c0a0f94443401d8052002401881410c0e006c0008033006a010c1f281e310a210bc232805b069200741058d551cca02e41be40439c9639e404483f2806b091c0798d831b0239e41f988510116119402d833880673dac73b8043048e03cc13c8e48806300a4000844b000900a600d80010012001400186c906fe099478982a70056000c13285ff0112190c02998c32a721a343fa822f0fd21bfc10082eb07e6399a00dcedf054e002476b801b005200140008db70062198c32180532a721fec3ce822f0dfe022401983dd1dc6108c2db84c100b60782019d8d107e6398a018c00311d6212c81d95530c8500a60048ed70036000c2fe8db70d1a0fa4a908ec28037002476b8db70002001400d80258896050200dc01b08963b6200dc02d003638ec044822f1da20fcc012401b81e6091a000c01b005200c40198001006a38ea023cf4d1e963d4c1a48ef28003013c00080470c9a00c400d8029001200cc6d08005048e012407c80eb052e18140318e3d1a6a34dc7238e5104760864303835f06621fd40a7844d0fd241dc1008e5305be04b42418e44809f011c018801b005200240028247009203ac055822f1c7a4cec7264047803600a40188033006a0c6a018c01b000200a400480331b42001414a82b907b60a0c12380ab008e098c0188f132676554c30284a30fea08bc3f4884d054641dc1008a13087e0b7416f84cf29b602940c040478156029c0508ec11b423b5c7638ec30726190402986212676554c25187f50ff608bc3de8801109a1e1c3ce82a3049204241a283471d9e011c1ee8067009e22141d586b129760af439f8ee0809f18041d28ee1202e41ec16e81390679011e1d398d10c02398c83d8ee08037001400d8ddb052a38140048e17006637ec30281eb072600a46d08e0100a6011c70d83e90c3e0a6470f9553095619043fa87fb0fd22134442879d04021d7403686e92819011e01480331bf638040298001000a006c6ed82951c0a002470b86051a5a34bc6d086070572387c3108641043e1fd43f4880104020b74123822f1c2241dc17582df1c423784707907b068a5214238970d049201fc02394d9014a62d41f781c30d4206ac258805e808f0d2424d80948037002470b80331bf6181400080291b42001406582470176011c0f183e91c36181c1178e011c22006caad8e1f052e012e195805b0891006e3038d2d1a5e0b7417682eb05be006c7108de11c1e1a9402582a70c8e188c125404b89e25622023c005005201440048e17006637ec30280011b420f740238607045e380470887a3074e0ea421784cf0512107c70f955b05ba0bb43708e20808f00a470d80470096212a023c001000a00a400480331b42385c6fd82471c36011c710860f0176032cbdb842f2d3e6064195864b0165011e302804704021f9c025d03b043a3802023ce0124ee1fd442686c50eb900060198029000a0004148824701d60a5434940018066001402380010522000c14b82951c02012c06b8692808f00cc1488003000a02bc1234033800a0aa40fc80330cb6011c139880d10fa00a4700805303da002470b802d0726184c11282211c363844255821d07d2187c2fb842f0fea1fecc0c884d0f3a18dc3ae806d31a222142bc86b10371011e00280290066013c1128009000a015c1688009000a091c03380a1014e02ac11080811eda011c7268f4f1e2e0a6416986412aa61fd44008249068a349c0d082591cf6080c7c240818012091c002822101420fa410e80491c923d2c3fa8f13053220041698f5d0c8209241a283471e7e0964034c6fd1ee5015e11082470156028402b8ef91c7a3bf47798299052a5edc7808eed1dee212c32087ff04920d141a386fd1de209647814057848e02840298057008e39347a78f1705323e0c32095530fea1fec400879d0492634469381a11cf5015e02982470156028410e933b0fea1fec0248e491e9620043ce8f13053263447b88f5d1cee19040d08249068e3cfa027c029006b03ac12340338052002401a8005000600cc02b8001009e0a5c14a80691c3e037c6ed4069852a091c02380eb318638f202bc009006a00cc0018029000a091c14a80af008e03ac0558e49267638f2027ce170093091c07582951c91011e12380eb052a393201ac225000900ce00282250012000c02380350052630c01940479c2e099c78940339e2e099c70d40299b3e00a46de80830bbe1c6c0048dc9000a091c05582251b9a36ec30f80331b560a646e8864120421fd4400884d04920d1402390868067001401485df044a37346dd861f001237242fb82211b86367c12380ab1b7a020c0f7871b072600cc10d80570fea20644268787075601246e09087058604346e982771b59012626780091b9206846d69049200e374a023c1a104b236b48248dd2805300246e48d9f006634946918005008e0a543268dab00520cc414b8dd11b76091c0778225045e))) (q (q (ReplayFast.packedGroup 6 0x4601a8039005a002442880490022567c259828d29765f4c39d873f04d9004601c8049050e21441e780350b3a002400880290c260884259832b303240dcbf680e701ca05c40f2873f078d012601c8851006a010e00d8290806b00e42ce800903ea0a5c14a83d7008615842b38025094a0f4401a874f008e01247e5825a809300b400483d10e9e011c344945b05ed011e18082f8806b010c2b380390ac2129421384290ad20a5414b94eb2d3e56242f88611008e1244004859d07a207d4000822d009200040fa83d7006a0b1403d815b26f645147468e351d5e378caad4049808211aa023c0430ace0a5c28a876f000d011638c8006808707d414a8297007253ec020c5a3004e007a01cc59d001201642109791008212c401e8297052a594c24985150a160f540228ff307ae010c023938b00720132023c0590cde0c341ac83370135010e02c825b0cde0c340218358808b12c42ce800900160c0c6a0876f008607443a6404380b20a2c24181870d560794c5f40418842010401ec01b00b500b624a802d03c6091c254849f007a071c00f869903663fe43aa4041852e0a54247403d805a078c12384a9015900e681186d7061d00b6016849500b2001c000800900f201ec111805b052e3fcc0dd802700c219bc12e403580f201ec06281de80670f3c0048fc9091a0cac20f86990ace1844307811b04d900a61e7859d0052088c11281af0a124372016c02d0063091c08284a7115500b624a808e804b0b84092401d9e56048c70d4009805a16342c7801d26aa002424a85890ab2091c428802503c600a4234828f006208ac06986b3285a0742018c247004a078c428849526aa00a4182807b081500b62c6858f003a4d5400484950b121d0c1238851004a078c3eb802984461f0a012c4a9029900762c4858f0ab60074012874310a20794a5d94e1052a06b2012c58f004a214409040258b12163c428825b08b2097200ec01d083200742c7874310a2538200ec0090b1e00743a1824710a252ec14a8408803b16242c7855b10a2096c939825c801316242c785570012027400e8025005a00a40db402d803616342c793550012009404e858908d200043a0809d047e2e241918163096d009600e8009013a16242c785570e861d1400080250456089c1224025a9c20094a5d401d803a002404e811d00361a22004c58f10a2002200ec7431efd00262c4858d0b1e00b400e81e51bea37bc3a1825b26aa088c1128008803b00742c4810e805b163c0168469018e5c52016c5890b1e1d0c08e8305098200ae03d8000803b163c1238851055638242c788510b12155c01587430e8a38ac25e801d2976088411282448057163c42885890aae006c34480298522009625e801d852a0a5ca7d401b84460002004c5890b1e156425e97f303a21a64283876e800b01d4020400382fa06dc06482750c9a1212000c01b0002001402280031fe609e4153400380120014000801b044a0504001861308ba0caa001c0050012006c1128299052e08840018391003a36f46e18dbb1b9a18fc04292770fea20041248345210e096437e8dd2803b001400d8001001208940a08221042600c400e86a9063100760028001003600941848221007a00240028001003608941108003005a0a5c014801d005500c60bb845b10a100760048001003600141128003044200b4014802503e6303c00e800500360004004822502820a6414b80030722021431f8221005a0094184815700a201140f9834506ae0e3412482ff0386200c26985b70f360e8cc68401d80120014000801b044a0884001802506120a641c880512aea00240028001003608941108003005a0074425885520761e7c10e82d11de2634417f8e64805b00b47a7401d803a00a61cf8f6c803b000c00e8068804b0014000829700360024112829900060e4421d82210baa185c10682ef005600b40128028805b3d2cc618ef280573c4cc618eec804b021401240298036000410682ef0c2e1fd410e86fd1e050096001863f05de20044268249068a0d1c00e836f1e7d0076c61875d1de20dec202401b803a0014000801b052e0094364824705320c9c079866302ae214402d81e10b6e60ba012c6070095007600080090039006e00080090036007607a81408037000400d808d00120014117801d1b9236dc6e88dc31b7600e430282951b56556c17583f31b590076002822f003600040048295003a112c0128edf1ee239447758f010056014410b80312af900961178295003a112c001808d048202741548639004a3b5c6a88d4b1a9e35341388e3b1da23b0c1c9802d0bfa202c02886212aa61fd43fc87fb053a0fcc3de88290f3a1a74731817931a20f7c1f38029065e1ba404384ff021604ca014c08d07e60b74a15802902fd00961178295003a112c00185ff005602341f9802500a200c4272955b045e00c422580032dfe1fbc3ce808d07e6355c7328ef331a20f741178851084a116c18c92e91086227a018c08d07e60b74173817f0d4a00c41758d3f1a7a00a2018c6a51ae235cc014c36901aa0d4c16d40258056392471e8e471c5e1814aa982eb2af90076123808d07e60074001864d0c0e6064217802901e638ec0128e50805360547b58ed91df63dec7258e790c0a199caad401d8cb600740148ed91dca3dec26a82eb1cf100a60798e3b1ca2) (ReplayFast.packedGroup 6 0x23541cd882b31f20d42008c1cf048e08149c381e88017001c0098247000a00040ee86f5001608140f480a9162a5a0c2ac801503f6407435685410d7a1bf40ef80a300223aaa005c0070dea12c42108b150d32005424585172615001600980070dea00140fd800b2d0607fa005c007002600140fd970d0d06073c12384d9002e0564297800b040a105424d81e9033221c2005c2c909b2161c00581df0b75001600981e9039e06941a280070026091c26c801702b214c4104800103ba166496180a323e60acc0ef85330b0a5f1409881191a86403408b806b03824e741fc8413019600140ff4013800209440e7813709b2077a006d875027900061238001000e4a4c0048152800300041048007004e073c0008017001a223c80680070e3207a496080d1162a07fa006c13b21c607a2002c3d52b2d00060098087039e000412380070e321dc409d80090a52005c0ac832d1f6e4a045ba81e303ae0d740cb800d0d5a0064b86974f0009006609d8529000e091c15880312e920e141078b8e801b00040eb80070e320d740cb9485048e07f43a7800d033e090c15881032e922442009d221000d00462c2853319aa57349c192ce801f0664c6d920709de4292006c0010b1e057418b400b896a078a004c2c1000e1c6402a81bf2e822c54002c6830335000e17a824c80030034001800f036e000400882272d76063c10a821304560074038828f001610dc0048127060a01bc37e80cd0e7209dc0238443000a09ec94d82388023000c006800f036e185c00180090021003e0078003001a052c0008227001608440008003001a052c11581d50016002400c81f08017003400180090e9a1c7c00583973285002e001800d08d1000e123800d006e006c00f864d037a024c058800b003e006c32681bd012e09d4001800d006e002439d801301ee084ca75850d1a76036c240401384d20bea005c01f003600dc000800d0012166c005873b019209a41138ade8017000400d801f0c9a06f4011800b0026003401b967d004a01f425a80c6804b0024000801b003e19340de80230b7a06240c2859b000600dc00682450c1e1cf4064834307d9008e29c853b07c1007e01b800d2e2a1cfc39d800d006e007c0d8817d0002089c149825f2c3a00240118111206e15b4bc58421004a00d403d8148804b00dc006817d0002089c0018025069d008e39f800d006e05f4000822700060d3c0118025ac5a00bc0ca4023801a00dc00f81b102fa000401f816b0012009401180350062105c03d816c804b003401b800100de00d200fc037001a05f40008227007e0a4c12f961d02d6002400f802500521cfc0158111004601bc01a800d005900ae81b81432f1500a601b800d2e29009601b800d0049007e01b800d003e009639d9714803f00dc006825f2c3a00940a181a9003e047a012c037001a05f430980010526097cb0e800906565e2c81b80910541006e006803700121c7c01286130426006c12a825f23f610acc0c401b80020094149800d006e05ac002803329d600ac0068001004a0a4c01f871f006e05ac0028033031a077c6a2801b0426089c0048455089a026407f802925d21d2c188810729a100ae006803702d600aa019c00d006e00d400fc1272e29006e0008025052600fc38f800d006e091c00f803303c601ec03981cd006a006c0764033803e00dc123800d015a12a40d8801f07ba0094000803f05261c7c006803702d60024a758033082e05b40024033848e4c6c0c681e701d9007e01985a300020094149800d006e05ac07f801e806700941098613001a00dc00494eb3032097c81b81ab024e08da012c037001a05ac015800d006e0094a5b817d0c9a05ac01e94e1006619bc0e882e3059500ce09780c301ce00ca012c037001a05f4004803b007212f401e80e7004900f601b800d053d00e638f8009006e00340be864d0076606430780390e9500ee01b800d04d205ac22695b3053e00ae06780068007003401b816b0002181c115826902fa19340019819089a00ac12a95b3053e000400684b1019e54748f582a48057000401b800d045605f4ab98269001200aa001c037001a0004115813500061c7c01b800d000208ac004874b00760a7c0df83d900aa073201dc0030e3e0024093874a800700dc0068001045655cc13480090006538201bc001067e000401d8247001a0024428805900b611742318453042600dc3c68045071100de115850b006e42fc24681e3007a0aac0b08d80807b15942b18d651ace0f8c0c840398b6e0f6201ac1cd316d00b62db98b68057032439d94e080530954b5980228037193404980772d6606f2008c0450e9d0036008800d0036016c428400d801a0044021400d802200f400d8011001a00b40148851097a567a014c127002200b4a5d844b1efd00460fa804100220a540168009004a07947548009052a004401281e50c9a0a5c0fa800d097a19bc030813e804b168411981ad07ee143ca534011803600b40078689001a133425f802b04b9003e046818300010036008802d0072003400780790001003e42884c1001e006cacf400f852e0a54a3e81e51d51003601c8011001a003c005802d004a0c7c1188000804b1674004862d06c2049c012800700ba1c6434c80cf0872532a008c039006a0044428802d0036567c2608127007200d4428801b2975)) (q (ReplayFast.packedGroup 3 0x9444118021000a091c04389570252001c00083d316ea13f403282b68013001c3b8800902e600048e0811507950026c988000800b0004104810f000e07a401381dd01c6000408781bf0007015447040018006000400982470582001c84a81fb000a40f40ff4005839e0694001813b0002004c0ee8575000e150c0e58683002e0024b344003800a001c00595d90005002e0098007000a0c940e78247001607fc0688011001e19440f481990002077405f8131308607ec00697c502aa4aea007c00703d2073c1238199041200040ee86bd001e21dc0108017017e059c8e581fb059e037400682bf0e264074946809d014e) (ReplayFast.packedGroup 2 0x18247000206fc0048055039a05bc0e980cb000e629c2228683000a07f409d97d3185a0a640e393e5094225ec192824f0562583405e820702f900260038003000200240e68be280130004003875b1a11000e00081bf0012000c00b400980120014196800700023d5c1998d088013002400386510ee2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42402 : (runProg 6 (evenMask 217) (s42402,get4 s42402 0) p42402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h84 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z907 u20 20),Z4644,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1878,Z5455,Z1878,Z1878⟩,⟨(R u49 Z2530 49),(R (R (R Z6950 u30 30) u83 83) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z4851 u72 72),Z1133,Z1133⟩,⟨Z2021,Z5723,Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R (R Z7263 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4020 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1342,Z5007,Z1342,Z1342⟩,⟨(R u107 Z2226 107),(R (R Z5848 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7536 u30 30) u83 83) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4348,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1669,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1669,Z1669⟩,⟨(R u45 Z2338 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7787 u30 30) u94 94),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1026 84),Z4708,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1918 109),(R (R Z5504 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z250,Z3769,Z250,Z250⟩,⟨(R u87 (R Z1197 u83 83) 87),(R Z4881 u72 72),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨Z2058,Z5754,Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R Z7360 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z469,Z4070,Z469,Z469⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u95 95),Z5031,(R (R u91 (R Z1411 u83 83) 91) u95 95),(R (R u91 (R Z1411 u83 83) 91) u95 95)⟩,⟨(R u43 Z2244 43),Z5990,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),(R (R Z7634 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4448,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6724,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R Z4751 u72 72) u78 78),Z1042,Z1042⟩,⟨Z1965,(R (R Z5613 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R (R Z7109 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3830,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1275 u27 27),(R Z4916 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R (R Z2101 u72 72) u120 120),Z5781,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z2960 60),(R Z7398 u83 83),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z499,(R Z4140 u78 78),Z499,Z499⟩,⟨(R u84 Z1453 84),Z5056,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2300 45),(R Z6230 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3196,(R (R Z7700 u30 30) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4538 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,Z5260,Z1780,Z1780⟩,⟨Z2486,(R (R Z6830 u30 30) u94 94),Z2486,Z2486⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1099,Z1099⟩,⟨Z1987,(R (R Z5639 u56 56) u120 120),Z1987,Z1987⟩,⟨(R Z2755 u56 56),(R (R Z7187 u16 16) u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z3880,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z4961,Z1310,Z1310⟩,⟨Z2202,Z5816,Z2202,Z2202⟩,⟨(R Z2996 u124 124),(R (R Z7459 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1518 u95 95),(R Z5120 u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2322 109),(R (R Z6458 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,(R (R (R Z7771 u30 30) u94 94) u95 95),Z3239,Z3239⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4574 u56 56) u120 120),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1847,Z5298,Z1847,Z1847⟩,⟨(R u113 Z2514 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z922 84),(R (R Z4677 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1885,(R (R Z5460 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2550 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u94 94),(R Z4857 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2041,(R (R Z5734 u56 56) u120 120),Z2041,Z2041⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z406,(R (R (R Z4035 u56 56) u72 72) u120 120),Z406,Z406⟩,⟨Z1349,Z5013,Z1349,Z1349⟩,⟨(R u107 Z2230 107),Z5855,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7574,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z608,(R (R Z4356 u56 56) u120 120),Z608,Z608⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5166 u78 78),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2358 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,(R (R Z7791 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),(R (R Z4720 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1931 109),Z5600,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z7021 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨Z1201,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1201,Z1201⟩,⟨Z2067,Z5763,Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,⟨(R u60 Z1426 60),(R (R Z5038 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6022,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3151 109),(R (R Z7654 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4454 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z5216,Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),Z6736,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1068 u23 23),(R (R Z4758 u72 72) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3860,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1280 u27 27),Z4922,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5788,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2964,Z7419,Z2964,Z2964⟩⟩,⟨⟨(R Z506 u78 78),(R Z4152 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1480,(R Z5067 u78 78),Z1480,Z1480⟩,⟨(R u45 Z2308 45),(R Z6286 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3206 u94 94),(R (R (R Z7733 u30 30) u94 94) u95 95),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z752,Z4549,Z752,Z752⟩,⟨(R u43 Z1789 43),Z5266,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),(R (R Z6849 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3436⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3680,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1107,(R Z4808 u72 72),Z1107,Z1107⟩,⟨Z1991,Z5645,Z1991,Z1991⟩,⟨Z2768,(R (R Z7229 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z348 u72 72),Z3884,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨Z2206,Z5826,Z2206,Z2206⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7478 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4231,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1588,(R Z5126 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u95 95),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4584,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1853,(R (R Z5303 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨Z1889,(R (R Z5484 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2554 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3759,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),(R Z4861 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2047,Z5741,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R Z7328 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4043 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u94 94),(R (R Z5017 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2236 107),Z5862,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z615,Z4429,Z615,Z615⟩,⟨(R Z1677 u94 94),(R Z5176 u78 78),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2381 u78 78),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3327,(R (R (R Z7796 u30 30) u64 64) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1034 84),(R Z4736 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1949,(R (R Z5604 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u84 Z2664 84),(R Z7056 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z269,Z3810,Z269,Z269⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z4900 u56 56) u72 72) u120 120),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2077,Z5769,Z2077,Z2077⟩,⟨(R u60 Z2949 60),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,⟨(R u91 Z1440 91),(R (R Z5043 u56 56) u120 120),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6077,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7658 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4465,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5238,Z1770,Z1770⟩,⟨Z2478,(R Z6767 u16 16),Z2478,Z2478⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R (R Z4763 u72 72) u78 78),Z1076,Z1076⟩,⟨Z1975,(R (R Z5628 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨Z1286,Z4931,Z1286,Z1286⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨Z2982,(R (R Z7444 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z510 u78 78),(R Z4168 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,(R Z5072 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3210 u94 94),(R (R Z7737 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z774 u95 95),Z4560,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1818 107),(R (R Z5273 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨Z176,Z3688,Z176,Z176⟩,⟨(R Z1116 u30 30),(R Z4828 u72 72),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1995,Z5652,Z1995,Z1995⟩,⟨Z2778,Z7255,Z2778,Z2778⟩⟩,⟨⟨Z359,(R Z3976 u72 72),Z359,Z359⟩,⟨Z1327,(R (R Z4987 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u43 Z2216 43),(R (R Z5833 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7513 u30 30) u83 83) u94 94),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4249,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1625,(R Z5142 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R (R Z6534 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3293,(R (R Z7779 u30 30) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1861,(R (R Z5309 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2522,(R Z6928 u16 16),Z2522,Z2522⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4701,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1899 45),(R (R Z5495 u56 56) u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2558 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),(R Z4867 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2051,(R (R Z5748 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7336 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u95 95),(R (R Z5025 u56 56) u120 120),(R (R u91 (R Z1407 u83 83) 91) u95 95),(R (R u91 (R Z1407 u83 83) 91) u95 95)⟩,⟨(R u107 Z2240 107),(R (R Z5871 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),(R (R Z7601 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4438,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6713,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3352,(R Z7842 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3612,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R Z4746 u72 72),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1956,Z5609,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z273,Z3817,Z273,Z273⟩,⟨(R u87 Z1229 87),(R Z4910 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2097 u72 72),(R (R Z5775 u56 56) u120 120),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2956,(R Z7386 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z485,Z4120,Z485,Z485⟩,⟨(R u91 Z1445 91),Z5049,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2273 107),Z6174,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3185,(R Z7687 u64 64),Z3185,Z3185⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4520,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1775,(R (R Z5243 u56 56) u120 120),Z1775,Z1775⟩,⟨Z2482,Z6786,Z2482,Z2482⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1093,(R Z4771 u72 72),Z1093,Z1093⟩,⟨Z1983,(R (R Z5634 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2731,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z326 u23 23),Z3875,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u91 Z1296 91),Z4936,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2179,Z5809,Z2179,Z2179⟩,⟨Z2992,(R (R Z7455 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R (R Z5098 u56 56) u78 78) u120 120),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2316 109),(R Z6390 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),Z7748,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z810,Z4570,Z810,Z810⟩,⟨(R u107 Z1830 107),(R (R Z5288 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),Z6889,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3708,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1125,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1125,Z1125⟩,⟨Z2012,Z5715,Z2012,Z2012⟩,⟨(R Z2782 u120 120),(R (R Z7259 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,(R Z4008 u72 72),Z366,Z366⟩,⟨(R Z1333 u30 30),Z5003,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2222 43),Z5841,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 Z3054 60),(R (R (R Z7532 u30 30) u83 83) u94 94),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z579,Z4327,Z579,Z579⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5147 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),Z6562,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7783 u30 30) u94 94),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z883,Z4624,Z883,Z883⟩,⟨Z1867,Z5437,Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6934,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,Z4648,Z908,Z908⟩,⟨Z1879,Z5456,Z1879,Z1879⟩,⟨(R u49 Z2531 49),Z6959,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,(R Z4852 u72 72),Z1134,Z1134⟩,⟨Z2028,Z5727,Z2028,Z2028⟩,⟨Z2787,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),(R Z4032 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1343,(R (R Z5008 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u107 Z2227 107),(R (R Z5849 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7537 u30 30) u83 83) u94 94),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1670,(R Z5156 u78 78),Z1670,Z1670⟩,⟨(R u45 Z2339 45),(R (R Z6580 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7788 u30 30) u94 94),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1027 84),(R (R Z4714 u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1924 109),(R (R Z5505 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R (R Z4885 u56 56) u72 72) u120 120),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2060,Z5755,Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z470,Z4071,Z470,Z470⟩,⟨(R (R u91 (R Z1412 u83 83) 91) u95 95),(R (R Z5032 u56 56) u120 120),(R (R u91 (R Z1412 u83 83) 91) u95 95),(R (R u91 (R Z1412 u83 83) 91) u95 95)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5994 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3145 109),(R (R Z7643 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4449,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1744,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1744,Z1744⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1063 u23 23),(R (R Z4753 u72 72) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1966,Z5615,Z1966,Z1966⟩,⟨(R u49 Z2699 49),Z7112,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1276 u27 27),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5782,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2961 60),(R (R (R Z7402 u30 30) u83 83) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z500,(R Z4146 u78 78),Z500,Z500⟩,⟨(R u84 Z1456 84),(R Z5060 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2301 45),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3198,(R (R Z7701 u30 30) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4539 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,Z5262,Z1781,Z1781⟩,⟨(R u49 Z2490 49),(R (R Z6839 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3432⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3672,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1101,(R Z4783 u72 72),Z1101,Z1101⟩,⟨Z1988,Z5641,Z1988,Z1988⟩,⟨(R Z2756 u56 56),(R (R Z7193 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨Z1311,(R (R Z4962 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2203,(R (R Z5819 u56 56) u120 120),Z2203,Z2203⟩,⟨Z2997,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z545 107),Z4214,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1575,(R Z5122 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R (R Z6460 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R (R (R Z7772 u30 30) u94 94) u95 95),Z3242,Z3242⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4575 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1849,(R (R Z5299 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z6910,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),(R (R Z4678 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨(R u113 Z2551 113),Z6976,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1143 u94 94),(R Z4858 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2043,Z5736,Z2043,Z2043⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7303 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨(R u107 Z2232 107),Z5856,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R (R Z7579 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z612,Z4364,Z612,Z612⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2360 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,(R (R Z7792 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1031 84),Z4729,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1936 109),Z5601,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2626 u83 83),(R Z7026 u64 64),(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z263,Z3795,Z263,Z263⟩,⟨Z1215,(R Z4896 u72 72),Z1215,Z1215⟩,⟨(R Z2072 u56 56),(R (R Z5764 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨(R u60 Z1429 60),Z5040,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2249 43),(R (R Z6065 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R (R Z7655 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4455 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z5217,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6739 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1070 87),(R (R Z4759 u72 72) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1970,(R (R Z5621 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u91 Z1281 91),Z4924,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5792 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2965,(R (R Z7425 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),(R Z4156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1489 u30 30),(R Z5068 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z6313 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3207 u94 94),(R (R Z7734 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨(R u43 Z1801 43),Z5267,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2496 49),(R (R Z6850 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3682,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1108,Z1108⟩,⟨Z1992,Z5646,Z1992,Z1992⟩,⟨Z2769,(R Z7237 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1321,Z4984,Z1321,Z1321⟩,⟨(R u43 Z2212 43),(R (R Z5828 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7483,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4238 u56 56) u120 120),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5138 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2327 109),Z6476,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3261 u95 95),(R (R Z7776 u30 30) u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4586,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z5305,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨Z1890,Z5488,Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R Z7000 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u94 94),(R Z4863 u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2048,Z5742,Z2048,Z2048⟩,⟨Z2830,(R Z7333 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5019,Z1357,Z1357⟩,⟨(R u107 Z2237 107),(R (R Z5864 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),(R (R Z7598 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z616,Z4430,Z616,Z616⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,(R (R Z7807 u64 64) u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1035 84),(R Z4738 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨(R u84 Z2670 84),(R Z7058 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z270,Z3811,Z270,Z270⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4903 u72 72),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2080,(R (R Z5770 u56 56) u120 120),Z2080,Z2080⟩,⟨(R u60 Z2950 60),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z480,(R (R Z4106 u56 56) u120 120),Z480,Z480⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5045,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u107 Z2269 107),Z6094,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7659 u30 30) u64 64) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4468,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1771,Z5239,Z1771,Z1771⟩,⟨Z2479,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2479,Z2479⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),Z1077,Z1077⟩,⟨Z1979,Z5630,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨Z1287,Z4932,Z1287,Z1287⟩,⟨Z2176,(R (R Z5803 u56 56) u120 120),Z2176,Z2176⟩,⟨Z2989,(R Z7452 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z511 u78 78),(R Z4170 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1509,(R Z5089 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2313 109),(R Z6362 u83 83),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z7738 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z775 u95 95),Z4566,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1819 107),Z5275,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3691,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1121 u30 30),(R Z4830 u72 72),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1996,Z5709,Z1996,Z1996⟩,⟨Z2779,(R Z7256 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z360,(R (R Z3980 u72 72) u78 78),Z360,Z360⟩,⟨(R Z1328 u30 30),Z4989,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2218 43),(R (R Z5834 u56 56) u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7522 u30 30) u83 83) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,Z4317,Z565,Z565⟩,⟨Z1630,(R Z5143 u78 78),Z1630,Z1630⟩,⟨(R u45 Z2331 45),(R (R Z6536 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R (R Z7780 u30 30) u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,Z5312,Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R Z6930 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4703,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1904 45),Z5498,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2575,(R (R Z7004 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R u87 Z1190 87),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2053,(R (R Z5749 u56 56) u120 120),Z2053,Z2053⟩,⟨(R Z2834 u120 120),(R Z7337 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u95 95),Z5027,(R (R u91 (R Z1408 u83 83) 91) u95 95),(R (R u91 (R Z1408 u83 83) 91) u95 95)⟩,⟨(R u107 Z2241 107),Z5962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),(R (R Z7602 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4440,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R Z7851 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R (R (R Z4747 u56 56) u72 72) u120 120),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1959,Z5610,Z1959,Z1959⟩,⟨(R u49 Z2686 49),(R (R Z7073 u30 30) u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z283,Z3818,Z283,Z283⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z4913 u78 78),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R (R Z2098 u72 72) u120 120),Z5777,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u60 Z2957 60),(R (R Z7387 u16 16) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),Z488,Z488⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5050,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2275 107),(R Z6178 u83 83),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3186,(R (R Z7688 u30 30) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z696 u30 30),Z4534,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1777,Z5245,Z1777,Z1777⟩,⟨Z2483,(R (R (R Z6797 u30 30) u83 83) u94 94),Z2483,Z2483⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z4773 u72 72),Z1095,Z1095⟩,⟨Z1984,Z5636,Z1984,Z1984⟩,⟨Z2734,(R (R Z7180 u16 16) u95 95),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z340 87),Z3876,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1305,Z4955,Z1305,Z1305⟩,⟨Z2195,Z5810,Z2195,Z2195⟩,⟨(R Z2993 u124 124),(R (R Z7456 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5101 u78 78),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2317 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R Z7767 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z813,Z4571,Z813,Z813⟩,⟨Z1833,Z5290,Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3710,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1127,(R Z4836 u72 72),Z1127,Z1127⟩,⟨Z2017,Z5716,Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R (R Z7260 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z369,(R Z4010 u72 72),Z369,Z369⟩,⟨Z1335,Z5004,Z1335,Z1335⟩,⟨(R u43 Z2223 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3061 60),(R (R (R Z7533 u30 30) u83 83) u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4328,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5149 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),(R (R (R Z6570 u30 30) u94 94) u95 95),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (R Z7784 u30 30) u94 94),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4628,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨(R u49 Z2527 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z920 84),(R (R Z4660 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1882,Z5457,Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,(R Z4854 u72 72),Z1137,Z1137⟩,⟨Z2032,(R (R Z5728 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2801,(R Z7282 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4033 u56 56) u72 72) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1347,Z5010,Z1347,Z1347⟩,⟨(R u107 Z2228 107),Z5852,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7538 u30 30) u64 64) u83 83) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z602,Z4352,Z602,Z602⟩,⟨Z1671,(R Z5157 u78 78),Z1671,Z1671⟩,⟨(R u109 Z2356 109),(R (R Z6582 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R (R Z7789 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R u84 Z1028 84),(R (R Z4716 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1925 109),Z5598,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R Z7010 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u95 95),(R Z4888 u72 72),(R (R u87 (R Z1199 u83 83) 87) u95 95),(R (R u87 (R Z1199 u83 83) 87) u95 95)⟩,⟨Z2062,(R (R Z5757 u56 56) u120 120),Z2062,Z2062⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨Z1413,Z5034,Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4452,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1745,(R Z5192 u78 78),Z1745,Z1745⟩,⟨(R Z2457 u16 16),(R Z6730 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1064 u23 23),(R (R Z4755 u72 72) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1967,Z5616,Z1967,Z1967⟩,⟨(R u49 Z2700 49),(R (R Z7119 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3858,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1278 u27 27),(R Z4919 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5784 u56 56) u120 120),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2962 60),Z7411,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z501,(R Z4148 u78 78),Z501,Z501⟩,⟨Z1466,(R Z5062 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3201,(R (R Z7703 u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4540 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,Z5263,Z1782,Z1782⟩,⟨(R u49 Z2491 49),(R Z6847 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3433⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1102,(R Z4800 u72 72),Z1102,Z1102⟩,⟨Z1989,Z5642,Z1989,Z1989⟩,⟨(R Z2757 u56 56),(R (R (R Z7206 u30 30) u83 83) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u87 Z345 87),Z3882,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1315,Z4965,Z1315,Z1315⟩,⟨Z2204,Z5821,Z2204,Z2204⟩,⟨(R Z2998 u124 124),Z7468,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1576,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6466,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3248,(R (R (R Z7773 u30 30) u94 94) u95 95),Z3248,Z3248⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4576 u56 56) u120 120),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1850,Z5301,Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z6911,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),(R (R Z4679 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1887,(R (R Z5469 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2552 113),Z6978,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,(R Z4859 u72 72),Z1144,Z1144⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨Z2827,(R (R (R (R Z7311 u16 16) u30 30) u83 83) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R Z4041 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u94 94),Z5015,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z5858 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),(R (R Z7588 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z613,Z4366,Z613,Z613⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5170 u78 78),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 Z2361 109),(R (R Z6594 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1032 84),Z4732,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1939,Z5602,Z1939,Z1939⟩,⟨Z2628,(R Z7033 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4897 u72 72),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R Z2075 u56 56),Z5766,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2946,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,⟨(R u60 Z1432 60),Z5041,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6066 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3163,(R (R Z7656 u30 30) u94 94),Z3163,Z3163⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4456 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,(R (R Z5218 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2476,(R (R Z6755 u30 30) u94 94),Z2476,Z2476⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1071 87),(R (R Z4760 u72 72) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1972,Z5624,Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z302,Z3863,Z302,Z302⟩,⟨(R u91 Z1283 91),Z4926,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5798 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,Z7430,Z2978,Z2978⟩⟩,⟨⟨(R Z508 u78 78),(R Z4160 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1490 u30 30),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3208 u94 94),(R (R Z7735 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z772,Z4554,Z772,Z772⟩,⟨(R u43 Z1804 43),Z5271,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2499 49),(R (R Z6851 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3683,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1111,(R Z4812 u72 72),Z1111,Z1111⟩,⟨Z1993,(R (R Z5648 u56 56) u120 120),Z1993,Z1993⟩,⟨Z2770,(R (R Z7239 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z356,Z3886,Z356,Z356⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u43 Z2213 43),Z5830,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7492 u30 30) u83 83) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4240 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5139 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2328 109),(R Z6490 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3262 u95 95),(R (R Z7777 u30 30) u94 94),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z5306,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R Z6925 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4694 u56 56) u120 120),Z934,Z934⟩,⟨(R u45 Z1892 45),(R (R Z5490 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2049,(R (R Z5743 u56 56) u120 120),Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1359 u94 94),Z5022,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7599 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z617,Z4431,Z617,Z617⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3339,Z7818,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R Z4740 u72 72),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7059 u16 16) u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z271,Z3813,Z271,Z271⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R Z4904 u78 78),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2086,Z5772,Z2086,Z2086⟩,⟨Z2952,(R (R Z7375 u16 16) u95 95),Z2952,Z2952⟩⟩,⟨⟨Z483,(R (R Z4108 u56 56) u120 120),Z483,Z483⟩,⟨(R u91 Z1442 91),Z5046,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2270 107),(R (R Z6134 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7667,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4514,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1772,Z5241,Z1772,Z1772⟩,⟨Z2480,(R Z6777 u16 16),Z2480,Z2480⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1082 87),(R (R Z4766 u72 72) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,Z5632,Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3873,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1292 91),(R (R Z4933 u56 56) u120 120),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2177,Z5805,Z2177,Z2177⟩,⟨Z2990,(R (R (R Z7453 u30 30) u94 94) u95 95),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4172 u78 78),Z512,Z512⟩,⟨Z1510,(R Z5094 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2314 109),(R (R (R Z6366 u30 30) u83 83) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3226,(R (R Z7739 u30 30) u94 94),Z3226,Z3226⟩⟩,⟨⟨(R Z776 u95 95),Z4568,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1827 107),(R (R Z5281 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3694,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1122,(R Z4831 u72 72),Z1122,Z1122⟩,⟨Z2006,Z5711,Z2006,Z2006⟩,⟨Z2780,(R (R (R Z7257 u30 30) u94 94) u95 95),Z2780,Z2780⟩⟩,⟨⟨Z363,(R Z3997 u72 72),Z363,Z363⟩,⟨(R Z1330 u30 30),Z4990,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2219 43),Z5837,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7530 u64 64) u83 83),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z567,Z4320,Z567,Z567⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5144 u56 56) u78 78) u120 120),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2332 45),Z6554,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3300,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5432,Z1863,Z1863⟩,⟨(R u49 Z2524 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z4704,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u45 Z1905 45),(R (R Z5499 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2576 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u95 95),(R Z4878 u72 72),(R (R u87 (R Z1195 u83 83) 87) u95 95),(R (R u87 (R Z1195 u83 83) 87) u95 95)⟩,⟨Z2054,Z5752,Z2054,Z2054⟩,⟨Z2893,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z462,Z4064,Z462,Z462⟩,⟨(R (R u91 Z1409 91) u95 95),Z5028,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨Z2242,(R Z5974 u83 83),Z2242,Z2242⟩,⟨(R u109 Z3139 109),(R (R Z7603 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4445,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6719,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R Z4749 u72 72),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨Z1962,Z5611,Z1962,Z1962⟩,⟨(R u49 Z2687 49),(R (R (R Z7086 u30 30) u83 83) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u84 Z1238 84),(R Z4914 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5778,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u60 Z2958 60),(R (R Z7394 u16 16) u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z489,(R Z4130 u78 78),Z489,Z489⟩,⟨(R u84 Z1450 84),(R (R Z5052 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2277 107),(R (R Z6198 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3189,(R (R (R Z7697 u30 30) u94 94) u95 95),Z3189,Z3189⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4536,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1778,Z5246,Z1778,Z1778⟩,⟨Z2484,(R (R Z6809 u30 30) u94 94),Z2484,Z2484⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,(R Z4774 u72 72),Z1096,Z1096⟩,⟨Z1985,Z5637,Z1985,Z1985⟩,⟨Z2752,(R Z7182 u16 16),Z2752,Z2752⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨Z1307,Z4958,Z1307,Z1307⟩,⟨Z2198,(R (R Z5812 u56 56) u120 120),Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R (R Z7457 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4184 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5116 u78 78),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7769 u30 30) u94 94) u95 95),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z822,Z4572,Z822,Z822⟩,⟨Z1837,(R (R Z5294 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6895,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3713,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1128,(R Z4837 u72 72),Z1128,Z1128⟩,⟨Z2018,Z5720,Z2018,Z2018⟩,⟨(R Z2784 u120 120),(R (R Z7261 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z372,(R Z4012 u72 72),Z372,Z372⟩,⟨Z1337,Z5005,Z1337,Z1337⟩,⟨(R u43 Z2224 43),Z5845,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3067 60),(R (R (R Z7534 u30 30) u83 83) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4336,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5150 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z6573 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3313 u124 124),(R (R Z7785 u30 30) u94 94),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4632,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1875,(R (R Z5439 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2528 49),Z6939,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z921 84),Z4676,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1884,Z5459,Z1884,Z1884⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1140,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1140,Z1140⟩,⟨Z2038,Z5730,Z2038,Z2038⟩,⟨Z2804,(R Z7292 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1348,Z5011,Z1348,Z1348⟩,⟨(R u107 Z2229 107),(R (R Z5853 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7569 u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4354 u56 56) u120 120),Z603,Z603⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),(R (R Z4718 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1930 109),Z5599,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R (R Z7015 u64 64) u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R (R u87 (R Z1200 u83 83) 87) u95 95),(R (R (R Z4890 u56 56) u72 72) u120 120),(R (R u87 (R Z1200 u83 83) 87) u95 95),(R (R u87 (R Z1200 u83 83) 87) u95 95)⟩,⟨Z2064,Z5759,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨Z1425,Z5035,Z1425,Z1425⟩,⟨(R u43 Z2247 43),Z6018,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),(R (R Z7653 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4453 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5211,Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u23 23),(R (R Z4757 u72 72) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1968,Z5618,Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3859,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,(R Z4920 u78 78),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5785 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2963,(R (R Z7414 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z505,(R Z4150 u78 78),Z505,Z505⟩,⟨Z1477,(R Z5066 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3205,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3205,Z3205⟩⟩,⟨⟨(R Z749 u16 16),Z4545,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R (R Z5264 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2492 49),(R (R (R Z6848 u30 30) u94 94) u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3434⟩⟩,⟨⟨⟨Z159,Z3677,Z159,Z159⟩,⟨Z1105,(R Z4802 u72 72),Z1105,Z1105⟩,⟨Z1990,(R (R Z5643 u56 56) u120 120),Z1990,Z1990⟩,⟨(R Z2760 u56 56),(R (R Z7218 u30 30) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u87 Z346 87),Z3883,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨Z2205,(R (R Z5824 u56 56) u120 120),Z2205,Z2205⟩,⟨Z2999,Z7475,Z2999,Z2999⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4229,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1582,(R Z5125 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6470,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R (R Z7774 u30 30) u94 94) u95 95),Z3258,Z3258⟩⟩,⟨⟨(R Z828 u72 72),Z4582,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1852,Z5302,Z1852,Z1852⟩,⟨(R u113 Z2517 113),(R Z6920 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z925 84),(R (R Z4680 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1888,(R (R Z5477 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),(R Z4860 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2046,(R (R Z5739 u56 56) u120 120),Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4042 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),Z5016,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3111 45),(R Z7596 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z614,Z4368,Z614,Z614⟩,⟨(R Z1676 u95 95),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u109 Z2363 109),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1033 84),(R (R Z4733 u72 72) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7044 u30 30) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨Z2076,Z5768,Z2076,Z2076⟩,⟨(R u60 Z2947 60),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,⟨(R (R Z1434 u20 20) u27 27),Z5042,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2251 43),(R (R Z6068 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3179 u64 64),(R (R Z7657 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4464,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,Z5236,Z1769,Z1769⟩,⟨Z2477,Z6762,Z2477,Z2477⟩,Z3390⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨(R u87 Z1072 87),(R (R Z4761 u72 72) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1973,Z5627,Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,⟨(R u91 Z1284 91),Z4927,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2155,Z5801,Z2155,Z2155⟩,⟨Z2979,(R (R Z7435 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z509,(R Z4166 u78 78),Z509,Z509⟩,⟨(R Z1491 u30 30),(R Z5071 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6315 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3209 u94 94),(R (R Z7736 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z773 u95 95),Z4556,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1815 107),Z5272,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R (R Z6852 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3684,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1114,(R Z4827 u72 72),Z1114,Z1114⟩,⟨Z1994,(R (R Z5649 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2777,(R (R Z7248 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z357,Z3970,Z357,Z357⟩,⟨Z1323,Z4986,Z1323,Z1323⟩,⟨(R u43 Z2214 43),Z5831,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7503 u30 30) u83 83) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4247,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5141 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨Z2329,(R (R Z6498 u30 30) u94 94),Z2329,Z2329⟩,⟨(R Z3263 u95 95),(R (R Z7778 u30 30) u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,(R (R Z5308 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R Z6926 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z4696 u56 56) u120 120),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1898 45),Z5494,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2557 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1178 87),(R Z4866 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2050,Z5745,Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R Z7335 u16 16) u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z455,(R Z4048 u72 72),Z455,Z455⟩,⟨(R u91 Z1390 91),Z5023,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),Z5868,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R (R Z7600 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6678,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R Z4743 u72 72),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1955,Z5608,Z1955,Z1955⟩,⟨Z2681,(R Z7062 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z272,Z3816,Z272,Z272⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z4908 u78 78),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R Z2096 u120 120),Z5774,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2953,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2953,Z2953⟩⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,⟨(R u91 (R u84 Z1444 84) 91),(R (R Z5047 u56 56) u120 120),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u107 Z2272 107),(R (R Z6136 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7672 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4516,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1774,Z5242,Z1774,Z1774⟩,⟨Z2481,(R (R Z6784 u30 30) u94 94),Z2481,Z2481⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1083 87),(R (R Z4767 u72 72) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1982,Z5633,Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R Z7146 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3874,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1293 91),Z4935,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2178,(R (R Z5807 u56 56) u120 120),Z2178,Z2178⟩,⟨Z2991,(R (R Z7454 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5096 u78 78),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2315 109),(R (R (R Z6368 u30 30) u83 83) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7740 u30 30) u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z809,Z4569,Z809,Z809⟩,⟨(R u107 Z1828 107),Z5287,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R Z6885 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨Z182,Z3707,Z182,Z182⟩,⟨Z1124,(R Z4833 u72 72),Z1124,Z1124⟩,⟨Z2008,(R (R Z5713 u56 56) u120 120),Z2008,Z2008⟩,⟨(R Z2781 u120 120),(R (R Z7258 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z365,(R Z4000 u72 72),Z365,Z365⟩,⟨(R Z1332 u30 30),Z5002,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2221 43),(R (R Z5839 u56 56) u120 120),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R (R Z7531 u30 30) u83 83) u94 94) u95 95),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z573,Z4325,Z573,Z573⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5146 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),Z6558,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,(R (R Z7782 u30 30) u94 94),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,Z5436,Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z6933,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4706,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1913,Z5502,Z1913,Z1913⟩,⟨(R u49 Z2579 49),(R (R Z7006 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z3767,Z249,Z249⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u95 95),(R (R (R Z4879 u56 56) u72 72) u120 120),(R (R u87 (R Z1196 u83 83) 87) u95 95),(R (R u87 (R Z1196 u83 83) 87) u95 95)⟩,⟨Z2056,Z5753,Z2056,Z2056⟩,⟨(R u49 Z2902 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4069,Z466,Z466⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5029,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u43 Z2243 43),Z5986,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4446,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R Z5186 u78 78),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6722 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1041 84),(R Z4750 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1964,Z5612,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3825,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1254,(R Z4915 u78 78),Z1254,Z1254⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u60 Z2959 60),(R (R Z7397 u16 16) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,(R Z4138 u78 78),Z495,Z495⟩,⟨Z1451,(R (R Z5053 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R (R Z6200 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,(R (R Z7698 u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z724,(R (R Z4537 u56 56) u120 120),Z724,Z724⟩,⟨Z1779,Z5259,Z1779,Z1779⟩,⟨Z2485,(R (R Z6820 u30 30) u94 94),Z2485,Z2485⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,(R Z4779 u72 72),Z1098,Z1098⟩,⟨Z1986,Z5638,Z1986,Z1986⟩,⟨Z2754,(R Z7186 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z342 87),Z3879,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,Z4960,Z1309,Z1309⟩,⟨Z2201,(R (R Z5813 u56 56) u120 120),Z2201,Z2201⟩,⟨(R Z2995 u124 124),(R (R Z7458 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4186 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1517 u94 94),(R Z5119 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z6457 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3238,(R (R (R Z7770 u30 30) u94 94) u95 95),Z3238,Z3238⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4573 u56 56) u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1841,Z5296,Z1841,Z1841⟩,⟨(R u113 Z2513 113),(R Z6900 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨Z194,Z3715,Z194,Z194⟩,⟨Z1131,(R Z4849 u72 72),Z1131,Z1131⟩,⟨Z2020,(R (R Z5721 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2785,(R (R Z7262 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z374 u16 16),(R Z4016 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨(R u43 Z2225 43),Z5846,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3068 60),(R (R (R Z7535 u30 30) u83 83) u94 94),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4340,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1668,(R Z5152 u78 78),Z1668,Z1668⟩,⟨(R u45 Z2337 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u120 120),(R (R (R Z7786 u30 30) u64 64) u94 94),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4636 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1876,Z5442,Z1876,Z1876⟩,⟨(R u49 Z2529 49),Z6942,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42402 ok42402)
