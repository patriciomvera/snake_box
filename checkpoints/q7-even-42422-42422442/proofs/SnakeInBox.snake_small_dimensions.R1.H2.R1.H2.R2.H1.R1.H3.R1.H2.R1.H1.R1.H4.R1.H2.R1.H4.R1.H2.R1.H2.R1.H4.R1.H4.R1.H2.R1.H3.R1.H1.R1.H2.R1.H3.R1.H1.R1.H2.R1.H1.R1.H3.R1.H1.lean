import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176579) (lf 57349) (lf 57349)) (node (lf 1053944578930204834) (lf 954865387127128108) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092016033906830) (lf 140753461166092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974963) (lf 8560172060188781084734) (lf 974963) (lf 974963))) (node (node (lf 1138699) (lf 1008916277358231624) (lf 1138699) (lf 1138699)) (node (lf 132504104607913) (lf 1080963973643862070) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564270233) (lf 129753781469226) (lf 14564270233) (lf 14564270233)) (lf 3260709)) (node (node (lf 12282175639) (lf 954873082366459928) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 2097375) (lf 34638710399027) (lf 34638710399027)) (node (lf 7315693637) (lf 8560081973902582349860) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 1080980469405581342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441873584) (lf 8781713103371979554824) (lf 140750441873584) (lf 140750441873584)) (node (lf 1957999) (lf 1153051258388316202) (lf 1957999) (lf 1957999)) (lf 94568939110444))) (node (node (node (lf 1597587) (lf 116558434271256) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1080958476622889004) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573265) (lf 7231916388498450808846) (lf 123709085573265) (lf 123709085573265)) (node (lf 208914994790492) (lf 1153051262549065832) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 43433863667727) (lf 123154966970464) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187349) (lf 102262635069498) (lf 16443187349) (lf 16443187349)) (node (lf 1663131) (lf 12348522552) (lf 1663131) (lf 1663131)) (lf 3424567)) (node (node (lf 10330573028832560971784) (lf 6346436652957855711262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 93467615510536) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1153025969217847332) (lf 7047274535) (lf 7047274535)) (lf 3359103)) (node (node (lf 1035920284480454790) (lf 92364077383720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 15838576652) (lf 13893181639) (lf 13893181639)) (node (lf 62129856946281) (lf 8560172052492199690288) (lf 62129856946281) (lf 62129856946281)) (lf 109962102112302))) (node (node (node (lf 1105927) (lf 819747500822282280) (lf 1105927) (lf 1105927)) (node (lf 129754184655018) (lf 1008911876090232878) (lf 129754184655018) (lf 129754184655018)) (node (lf 9003002018649834406084) (lf 1153052356020912142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3252619)) (node (node (lf 114910844559503) (lf 756688305382555672) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107859607) (lf 1080969471202000960) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556802136) (lf 130854635290686) (lf 193520556802136) (lf 193520556802136)) (lf 3424585)) (node (node (lf 10671579283) (lf 864777994169073694) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388457) (lf 828753594928267302) (lf 132506789388457) (lf 132506789388457)) (lf 14228676752)) (node (node (lf 57727649128485) (lf 837761897721184296) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 792726996127137804) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107217) (lf 8781505960878864318514) (lf 132507192107217) (lf 132507192107217)) (lf 1008913531129298998))) (node (node (node (lf 9740205152082650513412) (lf 100065222426678) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 123159530176558) (lf 1450033) (lf 1450033)) (node (lf 2023623) (lf 17181212708) (lf 2023623) (lf 2023623)) (lf 3326223)) (node (node (lf 1220755) (lf 7084369463003828371480) (lf 1220755) (lf 1220755)) (node (lf 66524279136281) (lf 123159530176588) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 17181818990) (lf 1925351) (lf 1925351)) (lf 3490145)) (node (node (lf 105014031999119) (lf 7379562407478526738462) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356260921) (lf 8560117987306438590472) (lf 35738356260921) (lf 35738356260921)) (node (lf 15772246187) (lf 792726996932493354) (lf 15772246187) (lf 15772246187)) (lf 107212987285534)) (node (node (lf 128104984289445) (lf 116559507816488) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 104457765879820) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014928) (lf 1062953972912341052) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 107215269593152)))) (node (node (node (node (lf 155659) (lf 14228676728) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 7600923344060025405484) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 96766553096206) (lf 62127843434573) (lf 62127843434573)) (node (lf 135805928259766) (lf 1153049060707205182) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11476787339) (lf 14228258892) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 8855446061760190873654) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 614427) (lf 11811651632) (lf 614427) (lf 614427)) (lf 3309863)) (node (node (lf 12282224791) (lf 1008889885857775640) (lf 12282224791) (lf 12282224791)) (node (lf 11584834534455804051482) (lf 114354779979836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6778560549) (lf 828752495416639524) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 95119098552453) (lf 1080950780041494558) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9529573388) (lf 1630403) (lf 1630403)) (node (lf 62129856700463) (lf 8560118009296671146032) (lf 62129856700463) (lf 62129856700463)) (lf 878307491996762156))) (node (node (node (lf 2483101701) (lf 756691608480841758) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 927841584031383598) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178546321) (lf 1153022669206519822) (lf 132505178546321) (lf 132505178546321)) (node (lf 25636552766) (lf 1153055660864077932) (lf 25636552766) (lf 25636552766))) (node (node (lf 87420906365063) (lf 6715326495137909162008) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152768077972) (lf 1080980471284629562) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510321741) (lf 129754720993336) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 7084306415907579953182) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592315) (lf 114358336749576) (lf 4362592315) (lf 4362592315)) (node (lf 16040911015) (lf 8707800041680603316260) (lf 16040911015) (lf 16040911015)) (lf 3473791)) (node (node (lf 26940786663461) (lf 92367030173736) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 765702099425329164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856913457) (lf 8781587024572645507120) (lf 62129856913457) (lf 62129856913457)) (lf 113262784528430))) (node (node (node (lf 9597689991) (lf 116559508013096) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 927851479636181038) (lf 61026184060971) (lf 61026184060971)) (node (lf 729159) (lf 17181081620) (lf 729159) (lf 729159)) (lf 3547567)) (node (node (lf 936845489248256136) (lf 774702701878804504) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642742935) (lf 1080980471687282752) (lf 105015642742935) (lf 105015642742935)) (node (lf 9445746397716005191888) (lf 129755526299716) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359055)) (node (node (lf 12550627467) (lf 1080950779504082974) (lf 12550627467) (lf 12550627467)) (node (lf 4228243487) (lf 747672308961034248) (lf 4228243487) (lf 4228243487)) (node (lf 8855486620552901755048) (lf 882796790993616934) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878288798956634136)) (node (node (lf 31339370061833) (lf 8265006128515753967656) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 936842186350477324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363505) (lf 1044936275599523896) (lf 141303419363505) (lf 141303419363505)) (lf 107214866579514))) (node (node (node (lf 110512261111943) (lf 864793392700719162) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695688745) (lf 131949449314350) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 11140562982) (lf 1777753) (lf 1777753)) (lf 3424537)) (node (node (lf 117108257235077) (lf 8264961083723387158552) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279021593) (lf 1080980472626806862) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3228003)) (node (node (lf 999903581552427150) (lf 8265006123018195828766) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806208975238779568176) (lf 1044909887320457224) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584194605) (lf 8707664936990316838954) (lf 7584194605) (lf 7584194605)) (lf 927848736225869854)) (node (node (lf 128105521225897) (lf 864785690750468140) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947140) (lf 129749620326412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679219) (lf 1044942872669356092) (lf 7852679219) (lf 7852679219)) (lf 1008916280780783688)))) (node (node (node (node (lf 1204357) (lf 123158389522528) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 864785694508711980) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 129751902421006) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 1153051260133146692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 42334217674763) (lf 116562058149966) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550856883) (lf 8265006138411358617658) (lf 12550856883) (lf 12550856883)) (node (lf 1810635) (lf 127555160834096) (lf 1810635) (lf 1810635)) (lf 3309867)) (node (node (lf 31337759301641) (lf 8855364980474223640600) (lf 31337759301641) (lf 31337759301641)) (node (lf 855786745484361882) (lf 74770817318920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 855774093315112996) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 7379472340983537303592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 140747017928716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507192058063) (lf 882802288551755824) (lf 132507192058063) (lf 132507192058063)) (lf 116559775817772))) (node (node (node (lf 2483200005) (lf 864777999537930270) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 864793387331960878) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080987069898670224) (lf 1071934784022216718) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 141303419248833)) (node (node (lf 113810124955783) (lf 8264852997332330070040) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796967) (lf 1080966173204283450) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843421) (lf 13153894460) (lf 1843421) (lf 1843421)) (lf 3506497)) (node (node (lf 1269787) (lf 8264898036627138740254) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 17180983304) (lf 35738356146207) (lf 35738356146207)) (node (lf 66527500755017) (lf 8781713118765142343716) (lf 66527500755017) (lf 66527500755017)) (lf 107212988088350)) (node (node (lf 31339370061863) (lf 954863187835404328) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 855774093314916364) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722499121) (lf 8781695110963702595632) (lf 62129722499121) (lf 62129722499121)) (lf 123158389325870))) (node (node (node (lf 10134610055) (lf 94567664042028) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 109959216431150) (lf 61026184060943) (lf 61026184060943)) (node (lf 974931) (lf 96768029491236) (lf 974931) (lf 974931)) (lf 3293449)) (node (node (lf 10134659219) (lf 954857689203441688) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1080969471739166784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564909264) (lf 130855843250256) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424599)) (node (node (lf 1802394) (lf 954863187164315678) (lf 1802394) (lf 1802394)) (node (lf 105015911309471) (lf 7231889363602151653384) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449976939) (lf 140748628918310) (lf 7449976939) (lf 7449976939)) (lf 927848735823216664)) (node (node (lf 97318121824421) (lf 116559507456040) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 96761050169356) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856689) (lf 7674701319752812838968) (lf 132507057856689) (lf 132507057856689)) (lf 1008908577555300387))) (node (node (node (lf 110511187435657) (lf 102264246042682) (lf 110511187435657) (lf 110511187435657)) (node (lf 11216124826914795126824) (lf 864791189114060854) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120901705) (lf 129753513033766) (lf 8120901705) (lf 8120901705)) (lf 3408159)) (node (node (lf 1745045) (lf 8264979098121896673304) (lf 1745045) (lf 1745045)) (node (lf 106115288719529) (lf 1080987063925211232) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990819) (lf 6789167521225479897124) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 352291) (lf 8265042151815214858270) (lf 352291) (lf 352291)) (node (lf 106115691389105) (lf 8560145008904202862600) (lf 106115691389105) (lf 106115691389105)) (node (lf 132507057873069) (lf 936842186350624810) (lf 132507057873069) (lf 132507057873069)) (lf 1080971123556745246)) (node (node (lf 8560081976655523119240) (lf 116559775645740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322785372643846045710) (lf 1071961172301299724) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007157) (lf 1062963868517138492) (lf 2007157) (lf 2007157)) (lf 14228676684)))) (node (node (node (node (lf 1335431) (lf 819738704729260056) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 954876382243569708) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573321) (lf 8707601871202370748430) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 8781713142954398154832) (lf 16846315707) (lf 16846315707))) (node (node (lf 1207006484530044938) (lf 123159530569824) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12416606357) (lf 8855337977568157040698) (lf 12416606357) (lf 12416606357)) (node (lf 1826971) (lf 104465550524466) (lf 1826971) (lf 1826971)) (lf 3211569)) (node (node (lf 10330573011789929414664) (lf 116558434074648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 6493893499862860808200) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547845) (lf 140748494700580) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 100616656707719) (lf 8855211866882985787432) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 11811553292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436268750) (lf 140749300006960) (lf 131957436268750) (lf 131957436268750)) (lf 94568939716652))) (node (node (node (lf 13221568645) (lf 1080950781652107294) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 900825483422728238) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 8707908115977032499214) (lf 1728707) (lf 1728707)) (lf 141303352131776)) (node (node (lf 927828394321764486) (lf 756688303369289752) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104730989123407757334) (lf 900825486644019264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826975) (lf 15972810812) (lf 1826975) (lf 1826975)) (lf 3260741)) (node (node (lf 1302683) (lf 7084324430306089467934) (lf 1302683) (lf 1302683)) (node (lf 34638576148511) (lf 738665109706276872) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129453998121) (lf 6789194543922755797030) (lf 62129453998121) (lf 62129453998121)) (lf 107214867136570)) (node (node (lf 57728185999399) (lf 837761894768394280) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 1071946878649925644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13577312605488510795824) (lf 1153052358302613552) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 864791194952532022))) (node (node (node (lf 13356032135) (lf 9664299054) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 8053686318) (lf 34637770743823) (lf 34637770743823)) (node (lf 12618104419557378146326) (lf 114360215797796) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3244301)) (node (node (lf 151734014066692) (lf 116558433468440) (lf 151734014066692) (lf 151734014066692)) (node (lf 35737953558553) (lf 116561655300168) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 130857453863016) (lf 1925349) (lf 1925349)) (lf 3375457)) (node (node (lf 1288063580369010710) (lf 954865386187603998) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935583390) (lf 7674638242969750470664) (lf 105565935583390) (lf 105565935583390)) (node (lf 15906726059) (lf 1153035864956862502) (lf 15906726059) (lf 15906726059)) (lf 1080947480969109528)) (node (node (lf 128104984289447) (lf 954876381975134248) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 140749299908620) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419314385) (lf 1153025970560024632) (lf 141303419314385) (lf 141303419314385)) (lf 107215269232704))) (node (node (node (lf 7379382255801213173892) (lf 105562780926016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 11408998442) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 3691192343) (lf 954868684319883288) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 9932791828) (lf 12416524441) (lf 12416524441)) (node (lf 7315726437) (lf 1153014974101405732) (lf 7315726437) (lf 7315726437)) (lf 3457393)) (node (node (lf 1400995) (lf 86869472280606) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 1153035862943596552) (lf 106115624272048) (lf 106115624272048)) (node (lf 1080994218402152620) (lf 8707718980185845383210) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107213658374184)) (node (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 1062977062656868364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 134706416615636) (lf 140753058463804) (lf 134706416615636) (lf 134706416615636)) (lf 116562058567758))))) (node (node (node (node (node (lf 90117) (lf 123159530987616) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 8264979109117012951084) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 140753863868428) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 8560226103384309628990) (lf 974951) (lf 974951))) (node (node (lf 1006739467) (lf 1080973871396290632) (lf 1006739467) (lf 1006739467)) (node (lf 132503030800529) (lf 8265069186607118663734) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008925627771322520) (lf 130853293113386) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309861)) (node (node (lf 10671546515) (lf 8855337958876459368472) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 122606552842276) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 3375481)) (node (node (lf 10773348921001831055364) (lf 116558836727838) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 1153051256106614792) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 7674647272159237783600) (lf 7584211051) (lf 7584211051)) (lf 107213926809644))) (node (node (node (lf 7158066364012550996100) (lf 1008889889079164952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 837769590141796398) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595473) (lf 8707655914397899292686) (lf 132505178595473) (lf 132505178595473)) (node (lf 208914994659388) (lf 1153052362060709992) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 9961593105863866925062) (lf 131951059992688) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443023509) (lf 954876383183093818) (lf 16443023509) (lf 16443023509)) (node (lf 2056347) (lf 104465953177656) (lf 2056347) (lf 2056347)) (lf 3506487)) (node (node (lf 84122774184073) (lf 756691601904173086) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 96766150443016) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927719) (lf 7674728330355460833316) (lf 7449927719) (lf 7449927719)) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 927833887449923624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 15972810764) (lf 13490512007) (lf 13490512007)) (node (lf 62129856946257) (lf 8707746005082144538672) (lf 62129856946257) (lf 62129856946257)) (lf 109964249595950))) (node (node (node (lf 1006706695) (lf 837761899331797032) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303844) (lf 1080969471201902638) (lf 129753983303844) (lf 129753983303844)) (node (lf 8117540287063797563540) (lf 1153055654555844622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3260675)) (node (node (lf 114910844559497) (lf 954855490180153368) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669479) (lf 105561169952832) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556802128) (lf 134153170223166) (lf 193520556802128) (lf 193520556802128)) (lf 3457353)) (node (node (lf 10671579275) (lf 900806791724908574) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 1153011673687425032) (lf 34638307647519) (lf 34638307647519)) (node (lf 132506789159081) (lf 8560118003799113007142) (lf 132506789159081) (lf 132506789159081)) (lf 123158389719136)) (node (node (lf 31338833158153) (lf 864783492532666408) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 828755793682972684) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107185) (lf 1153035865762168882) (lf 132507192107185) (lf 132507192107185)) (lf 107214598504502))) (node (node (node (lf 84122371432583) (lf 116560447537206) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622125) (lf 131955623329838) (lf 35737416622125) (lf 35737416622125)) (node (lf 1630359) (lf 93469628776486) (lf 1630359) (lf 1630359)) (lf 3178773)) (node (node (lf 10268876933) (lf 819738700165857304) (lf 10268876933) (lf 10268876933)) (node (lf 35737953443865) (lf 131955623329868) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 17181868148) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 864777994974527518) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356260913) (lf 1153022668803866632) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941613) (lf 7674638261661448142890) (lf 1941613) (lf 1941613)) (lf 878307491057238046)) (node (node (lf 101716168319113) (lf 8855446054063609479208) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 107756703416332) (lf 59928820162573) (lf 59928820162573)) (node (lf 8892402629997261095088) (lf 1071961172301299772) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 109964249628744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987063388209187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 954868685662060588) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 9529950222) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528440393785) (lf 1153051259730493502) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11476885643) (lf 123154966773836) (lf 11476885643) (lf 11476885643)) (node (lf 1080969475564863632) (lf 1008906380142968886) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558296054108602394) (lf 104465416306736) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3326247)) (node (node (lf 12282159239) (lf 1080947480969445400) (lf 12282159239) (lf 12282159239)) (node (lf 11584834534455803985946) (lf 129757338239036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733)) (lf 3473785)) (node (node (lf 11342749829) (lf 6715389554328785485864) (lf 11342749829) (lf 11342749829)) (node (lf 1663171) (lf 738668406630367244) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 8707691961886615994416) (lf 7449731119) (lf 7449731119)) (lf 107213927055404))) (node (node (node (lf 4630585349) (lf 86871082647582) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 116560446799918) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 882783596854083598) (lf 132506252353681) (lf 132506252353681)) (node (lf 25636487230) (lf 1153055660998295662) (lf 25636487230) (lf 25636487230))) (node (node (lf 113809185431687) (lf 6862900447727854010392) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152365310100) (lf 116560715776058) (lf 134152365310100) (lf 134152365310100)) (node (lf 794717) (lf 134152767569976) (lf 794717) (lf 794717)) (lf 3375425)) (node (node (lf 972878684850667668) (lf 7379454321087469649950) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356211759) (lf 129751499767816) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577781927) (lf 8781587017975575740452) (lf 16577781927) (lf 16577781927)) (lf 3506559)) (node (node (lf 31338833174565) (lf 6863008542915004121128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 792723697592205324) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 9002947953457562779696) (lf 62129856716849) (lf 62129856716849)) (lf 14228414510))) (node (node (node (lf 10134560903) (lf 1008898685172187176) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 116561654906926) (lf 26941189316623) (lf 26941189316623)) (node (lf 974937) (lf 7674638249566820237332) (lf 974937) (lf 974937)) (lf 3178761)) (node (node (lf 114361021636750) (lf 6715389545532692463640) (lf 114361021636750) (lf 114361021636750)) (node (lf 135802505322663) (lf 116561118429248) (lf 135802505322663) (lf 135802505322663)) (node (lf 1013431976714764496) (lf 17181474884) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457359)) (node (node (lf 1261716) (lf 86869472034846) (lf 1261716) (lf 1261716)) (node (lf 106115691405495) (lf 8560036922513145774088) (lf 106115691405495) (lf 106115691405495)) (node (lf 1049465172316979368) (lf 936839987327369254) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 774708756306296856)) (node (node (lf 57728186064937) (lf 864783495485456424) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 1044928579017981964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507191877809) (lf 1062950674377441336) (lf 132507191877809) (lf 132507191877809)) (lf 927848738104918074))) (node (node (node (lf 84122371432581) (lf 102264245682234) (lf 84122371432581) (lf 84122371432581)) (node (lf 62126769446959) (lf 7084387493895012302902) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288969) (lf 104464745218086) (lf 6510288969) (lf 6510288969)) (lf 3490073)) (node (node (lf 14295441557) (lf 819738703118647320) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 1080987070099226720) (lf 12953526455) (lf 12953526455)) (node (lf 1925315) (lf 8707610890496253411364) (lf 1925315) (lf 1925315)) (lf 3309929)) (node (node (lf 8191210140077751713934) (lf 8855301933377975222302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 1071931485487333384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693645) (lf 828755793951522858) (lf 7315693645) (lf 7315693645)) (lf 116559172583454)) (node (node (lf 128105521160329) (lf 900814488306303020) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 130849266171916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 1071964470836232252) (lf 16577896691) (lf 16577896691)) (lf 109964249989192)))) (node (node (node (node (lf 1335429) (lf 131954482544752) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 954873083708637228) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418185) (lf 130851414065166) (lf 62127843418185) (lf 62127843418185)) (node (lf 13872496543863466033208) (lf 8707908152260916215888) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1206988890263601156) (lf 1008919575893114958) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12282388627) (lf 8855301948771138011194) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 129754184122416) (lf 2056413) (lf 2056413)) (lf 3391789)) (node (node (lf 31337759285257) (lf 927825094175735832) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 882780298318807048) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 936838887815741476) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 1368103) (lf 774711499985092648) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 11006148620) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080995317913796814) (lf 936845484885508144) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 116561320181804))) (node (node (node (lf 4630814725) (lf 900806796556959774) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 116560715268142) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080987069898621072) (lf 8781505941087655018510) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17248944352)) (node (node (lf 711647915559436422) (lf 8855148807692109463576) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 900825483691229248) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 13959299132) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 2080595987) (lf 8855193846986918133790) (lf 2080595987) (lf 2080595987)) (node (lf 4362592303) (lf 6125057697579801018376) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738633) (lf 1153051257985663012) (lf 66527500738633) (lf 66527500738633)) (lf 13087408174)) (node (node (lf 26940786663433) (lf 8264961092519480180776) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 936838887815544844) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 1153049059767681072) (lf 62129454063665) (lf 62129454063665)) (lf 131954482479150))) (node (node (node (lf 11208351879) (lf 864785696119324716) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 113254932774958) (lf 34637770743847) (lf 34637770743847)) (node (lf 974919) (lf 101166076067876) (lf 974919) (lf 974919)) (lf 3326217)) (node (node (lf 12013707411) (lf 774702706844860440) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 116561654939720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 134154378182736) (lf 876647) (lf 876647)) (lf 3359067)) (node (node (lf 14765211796) (lf 8855256897381701435422) (lf 14765211796) (lf 14765211796)) (node (lf 864796144299327646) (lf 6789194527430081380360) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315742763) (lf 8781505954281794551846) (lf 7315742763) (lf 7315742763)) (lf 116559172534296)) (node (node (lf 92919941079177) (lf 1008898681950797864) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 936845484885409804) (lf 15772278987) (lf 15772278987)) (node (lf 141303419347153) (lf 8560145035292481929272) (lf 141303419347153) (lf 141303419347153)) (lf 1008913531397734458))) (node (node (node (lf 110512261177481) (lf 900825488254632000) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124835161333661736) (lf 7600923349557583544374) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973286937) (lf 130853024677926) (lf 5973286937) (lf 5973286937)) (lf 3440927)) (node (node (lf 14295408773) (lf 8855274908481676066840) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719513) (lf 122606552645644) (lf 106115288719513) (lf 106115288719513)) (node (lf 1597603) (lf 765702100633337892) (lf 1597603) (lf 1597603)) (lf 3342703)) (node (node (lf 417827) (lf 8855337962174994251806) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 8781505937789120135176) (lf 141300197744825) (lf 141300197744825)) (node (lf 132507057823917) (lf 1062942977796046890) (lf 132507057823917) (lf 132507057823917)) (lf 107212987891742)) (node (node (lf 8560118009301034123400) (lf 1008900880973807660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322920481182758551566) (lf 1062957271447273484) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131109) (lf 140751447654460) (lf 8121131109) (lf 8121131109)) (lf 123158389325900)))) (node (node (node (node (lf 1597575) (lf 837753103238774808) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 1008922876307046444) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595529) (lf 8781388847497343172622) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250171) (lf 1153051260938453072) (lf 16846250171) (lf 16846250171))) (node (node (lf 1207006484530044932) (lf 131955623592048) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12013838485) (lf 900822188109135930) (lf 12013838485) (lf 12013838485)) (node (lf 2056403) (lf 114361155321906) (lf 2056403) (lf 2056403)) (lf 3244337)) (node (node (lf 10330573028832560988180) (lf 8855446045267516456984) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575931) (lf 639585917903945736) (lf 4362575931) (lf 4362575931)) (node (lf 16443547813) (lf 8560145024297365651492) (lf 16443547813) (lf 16443547813)) (lf 3441021)) (node (node (lf 127005875314855) (lf 774711502937882664) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 491532) (lf 1630279) (lf 1630279)) (node (lf 131957436235982) (lf 8707718983484380266544) (lf 131957436235982) (lf 131957436235982)) (lf 107214597963822))) (node (node (node (lf 11074183301) (lf 86871083253790) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 105558217064494) (lf 130304007577765) (lf 130304007577765)) (node (lf 1990867) (lf 1153049057485979662) (lf 1990867) (lf 1990867)) (lf 141303352131776)) (node (node (lf 927828394254614662) (lf 6715371531134182948888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957927) (lf 927847081589702720) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 2097212) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 1269907) (lf 954857689606094878) (lf 1269907) (lf 1269907)) (node (lf 4228341815) (lf 7010501413119470108680) (lf 4228341815) (lf 4228341815)) (node (lf 66527500509225) (lf 8560081975002093977638) (lf 66527500509225) (lf 66527500509225)) (lf 107215269789760)) (node (node (lf 57727112241161) (lf 954865386858692648) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 140748494503948) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577312605488242360368) (lf 1062947375842558002) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 900819991971561526))) (node (node (node (lf 7305658333200028598407) (lf 14228258862) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1008919572671741998) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777863) (lf 127554355527716) (lf 1777863) (lf 1777863)) (lf 3293453)) (node (node (lf 10268876947) (lf 1080947480969199640) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 1008916275747618888) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 17181769832) (lf 1990885) (lf 1990885)) (lf 3408225)) (node (node (lf 1288063580369010702) (lf 8264979101420431556638) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105565935550622) (lf 8560081958509419560968) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040943819) (lf 8707908129171172032550) (lf 16040943819) (lf 16040943819)) (lf 1080947480969371672)) (node (node (lf 101716168335497) (lf 927833890268758056) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 101159096745996) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419314353) (lf 8707800052675719594040) (lf 141303419314353) (lf 141303419314353)) (lf 927848738507571264))) (node (node (node (lf 7379454317793297612932) (lf 109960827076680) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 864791192066850870) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368537) (lf 104465013653546) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 3691241495) (lf 8265006119719660945432) (lf 3691241495) (lf 3691241495)) (node (lf 106115288604825) (lf 679996) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047258181) (lf 792723698397610020) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 1466531) (lf 954876381304045598) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 8707908112678497615880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131957302050988) (lf 8781505956480817807402) (lf 131957302050988) (lf 131957302050988)) (lf 116561320149032)) (node (node (lf 102815948431499) (lf 819749695282135084) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 140753058463756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 140753326932028) (lf 2023543) (lf 2023543)) (lf 1008919579315667022))))) (node (node (node (node (node (lf 90119) (lf 131955623747696) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 7379562415175108132908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523156041) (lf 90169483231246) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 8707908142365311565886) (lf 974903) (lf 974903))) (node (node (lf 2885787659) (lf 109960827437128) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607889) (lf 1008922876978135094) (lf 132504104607889) (lf 132504104607889)) (node (lf 761883) (lf 17181261866) (lf 761883) (lf 761883)) (lf 3162407)) (node (node (lf 12282159251) (lf 900803496411463704) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 1062972118612672548) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 1153018272636338212) (lf 7852564549) (lf 7852564549)) (lf 3408249)) (node (node (lf 10773348923200854310916) (lf 8855446048566051340318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 1153052355618258952) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 828759092486406192) (lf 7584211023) (lf 7584211023)) (lf 837764099630121004))) (node (node (node (lf 872488965) (lf 1080947483117223960) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 864791188308672558) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353737) (lf 1153018271159943182) (lf 132506252353737) (lf 132506252353737)) (node (lf 208914457788476) (lf 1153055660595642472) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 87420906365067) (lf 6198817661073102192664) (lf 87420906365067) (lf 87420906365067)) (node (lf 101167016476820) (lf 927843785873408058) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956932425629850) (lf 114361557975096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359035)) (node (node (lf 101715094446217) (lf 6715371534432717832222) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244527) (lf 101164197019656) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040927463) (lf 8707745998485074772004) (lf 16040927463) (lf 16040927463)) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 116559507210280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 2097164) (lf 15503843527) (lf 15503843527)) (node (lf 62129856946225) (lf 8560226095687728234544) (lf 62129856946225) (lf 62129856946225)) (lf 13086851118))) (node (node (node (lf 2617319431) (lf 900812294115098664) (lf 2617319431) (lf 2617319431)) (node (lf 129754184655012) (lf 105561169854510) (lf 129754184655012) (lf 129754184655012)) (node (lf 9003002018649834406036) (lf 114359142055956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3482023)) (node (node (lf 96766755192968) (lf 8855193843688383250456) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015642841255) (lf 927847084408291392) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556769360) (lf 17181425726) (lf 193520556769360) (lf 193520556769360)) (lf 3391821)) (node (node (lf 12550660251) (lf 116558836121630) (lf 12550660251) (lf 12550660251)) (node (lf 4228309039) (lf 6494001586253917896712) (lf 4228309039) (lf 4228309039)) (node (lf 1080992019110461640) (lf 1153022670817132582) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 131954482741360)) (node (node (lf 57728185999397) (lf 7600923341861002149928) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 93462515236876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363561) (lf 1153051258925187122) (lf 141303419363561) (lf 141303419363561)) (lf 878307492936286266))) (node (node (node (lf 92918464454791) (lf 1008906381753581622) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688749) (lf 1080987063388209198) (lf 62125695688749) (lf 62125695688749)) (node (lf 2023575) (lf 96768163708966) (lf 2023575) (lf 2023575)) (lf 3277077)) (node (node (lf 1253525) (lf 7600878297068635340824) (lf 1253525) (lf 1253525)) (node (lf 66524816023593) (lf 14228062284) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 6494001601647080685604) (lf 1892547) (lf 1892547)) (lf 3539297)) (node (node (lf 999903581552459926) (lf 7600923336363444011038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356228145) (lf 882780298319200264) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315742797) (lf 8707655929791062081578) (lf 7315742797) (lf 7315742797)) (lf 900827138461597726)) (node (node (lf 128104447385737) (lf 1008898683561574440) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 114354578489356) (lf 51132458639373) (lf 51132458639373)) (node (lf 9445818464106941382832) (lf 140750239547452) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 927851487487967304)))) (node (node (node (node (lf 1106053) (lf 1080987066810892384) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 8265006130714777223212) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434569) (lf 104463134605326) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528440295481) (lf 1153035866970128452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13624500363) (lf 131951059927116) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1080963974181027894) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 107763951239216) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 1253401) (lf 83570937397272) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 140751649882174) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645)) (lf 3506553)) (node (node (lf 15369314469) (lf 6862963506918730334248) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 78069352218636) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 1153022671488221232) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116559775629347))) (node (node (node (lf 2483134469) (lf 819742003264143390) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 1008906378532012078) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670280) (lf 1044913185855340558) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 210014640652350)) (node (node (lf 113810124972175) (lf 7084261376612771282968) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152767963284) (lf 8855446063959214129210) (lf 134152767963284) (lf 134152767963284)) (node (lf 761933) (lf 17181376568) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 972878684850667656) (lf 7600815249972386922526) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356211743) (lf 130851011411976) (lf 35738356211743) (lf 35738356211743)) (node (lf 15503777959) (lf 8707908128071660404772) (lf 15503777959) (lf 15503777959)) (lf 3539327)) (node (node (lf 22542605918217) (lf 7084369471799921393704) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 828752495148040204) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722695761) (lf 1153035865627951152) (lf 62129722695761) (lf 62129722695761)) (lf 14228676654))) (node (node (node (lf 11208302727) (lf 1080956279210246184) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1008916274136809518) (lf 61026184060967) (lf 61026184060967)) (node (lf 729111) (lf 91270471270436) (lf 729111) (lf 729111)) (lf 3211529)) (node (node (lf 936845489248256136) (lf 6862963498122637312024) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7010591510958326464662) (lf 8855446067257749012544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564942040) (lf 127557308317776) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490127)) (node (node (lf 14765211796) (lf 6863008537417445982238) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405471) (lf 8707610875103090622472) (lf 106115691405471) (lf 106115691405471)) (node (lf 1080992019110232232) (lf 1044926379994873894) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 107212584632344)) (node (node (lf 57727649128457) (lf 954873083440201768) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 1062942977795899404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 141303419347177) (lf 1071957873766400056) (lf 141303419347177) (lf 141303419347177)) (lf 116560715268131))) (node (node (node (lf 92918464454789) (lf 116560715972666) (lf 92918464454789) (lf 92918464454789)) (node (lf 62126769446953) (lf 954865387798216758) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 114360350015526) (lf 8120967257) (lf 8120967257)) (lf 3522841)) (node (node (lf 1220741) (lf 7084387477402337886232) (lf 1220741) (lf 1220741)) (node (lf 12416639145) (lf 123159530373216) (lf 12416639145) (lf 12416639145)) (node (lf 1925283) (lf 1153012775078117412) (lf 1925283) (lf 1925283)) (lf 3342697)) (node (node (lf 303139) (lf 864777997927317534) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 140746615652360) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315497005) (lf 8707691958588081111082) (lf 7315497005) (lf 7315497005)) (lf 116561320067102)) (node (node (lf 6789194545579406164104) (lf 94563100639276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806735) (lf 17180360716) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 140750642249788) (lf 16443662515) (lf 16443662515)) (lf 113262784528460)))) (node (node (node (node (lf 1597573) (lf 711652313672171544) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8855337969871575646252) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 17181032462) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543862660726840) (lf 8781695128555888640080) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1207006482449645572) (lf 1080977169931173966) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 102816619585683) (lf 864793391090106426) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810587) (lf 130853695766576) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 48932092846089) (lf 1008922874964869144) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 1062924286097981448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 1044925280483246116) (lf 15906676933) (lf 15906676933)) (lf 3375485)) (node (node (lf 30239724216359) (lf 954857690277183528) (lf 30239724216359) (lf 30239724216359)) (node (lf 954873085387358340) (lf 11140382732) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957436268774) (lf 1044931877553012784) (lf 131957436268774) (lf 131957436268774)) (lf 1008913530458210348))) (node (node (node (lf 10000343173) (lf 116558836924446) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 1008908577555300398) (lf 97318390292645) (lf 97318390292645)) (node (lf 942163) (lf 8707745986390446866446) (lf 942163) (lf 942163)) (lf 17248944320)) (node (node (lf 927820697673220230) (lf 711652312061558808) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680295) (lf 954873085050814528) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843423) (lf 15570108476) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 2080595979) (lf 756691606870229022) (lf 2080595979) (lf 2080595979)) (node (lf 4362592287) (lf 6493992579054663139336) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642313) (lf 1153052357497307172) (lf 66528037642313) (lf 66528037642313)) (lf 107214598701110)) (node (node (lf 57727649128487) (lf 819747499211669544) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1044925280483049484) (lf 57729796874249) (lf 57729796874249)) (node (lf 13577312605488510992464) (lf 8781713125362212110384) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087211566))) (node (node (node (lf 13355835527) (lf 927836090902626348) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 14227701806) (lf 25841409253391) (lf 25841409253391)) (node (lf 581655) (lf 11006345252) (lf 581655) (lf 581655)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 819738698689396760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1008922878186094664) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 17181573200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 1802388) (lf 819742001653530654) (lf 1802388) (lf 1802388)) (node (lf 105565935583414) (lf 792708305234821128) (lf 105565935583414) (lf 105565935583414)) (node (lf 7449960491) (lf 1153025969352065062) (lf 7449960491) (lf 7449960491)) (lf 116561320017944)) (node (node (lf 128104447402149) (lf 1080956277062467624) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 1062946276330831884) (lf 13893197963) (lf 13893197963)) (node (lf 141303419347121) (lf 8707718987882426777656) (lf 141303419347121) (lf 141303419347121)) (lf 1080971125435793466))) (node (node (node (lf 110512261243017) (lf 105562780565568) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 954868686333149238) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120901657) (lf 17181229094) (lf 8120901657) (lf 8120901657)) (lf 3473695)) (node (node (lf 1237015) (lf 837753101628162072) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 14965768204) (lf 12953526441) (lf 12953526441)) (node (lf 8929278100447367282850) (lf 7010528450110397169700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375473)) (node (node (lf 1351843) (lf 900806794946347038) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 1153025967338799112) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957302051044) (lf 1071950177185005610) (lf 131957302051044) (lf 131957302051044)) (lf 774711505823563816)) (node (node (lf 8560118009301034107016) (lf 1080958476085477420) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322920481182758518798) (lf 1062963868517138444) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1675405039932162148) (lf 1062977062656868412) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 131954482479180)))) (node (node (node (node (lf 1335435) (lf 864774701003046936) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 1080980470345105452) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858284177) (lf 747675607495917582) (lf 114912858284177) (lf 114912858284177)) (node (lf 138004951548090) (lf 1153052360450097232) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1171471) (lf 14228258936) (lf 1171471) (lf 1171471)) (node (lf 12416491669) (lf 116560715415610) (lf 12416491669) (lf 12416491669)) (node (lf 1728667) (lf 129754318340146) (lf 1728667) (lf 1728667)) (lf 3162419)) (node (node (lf 84628054252196339615170568) (lf 1008889887468552216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094124077) (lf 1152999579059339272) (lf 4094124077) (lf 4094124077)) (node (lf 15369543845) (lf 8707718976887310499876) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 819747502366670982) (lf 837761893560336424) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 13959299084) (lf 5302198343) (lf 5302198343)) (node (lf 131407344877774) (lf 1153025970023153712) (lf 131407344877774) (lf 131407344877774)) (lf 107214866432046))) (node (node (node (lf 13221666949) (lf 774711504548495400) (lf 13221666949) (lf 13221666949)) (node (lf 96768634470564) (lf 927847081589604398) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728659) (lf 8781713106670514438158) (lf 1728659) (lf 1728659)) (lf 141303352131776)) (node (node (lf 97316511015049) (lf 6862945483724127797272) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015777091751) (lf 116561118068800) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401323098192) (lf 114361960628286) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293511)) (node (node (lf 1269899) (lf 819741997224280094) (lf 1269899) (lf 1269899)) (node (lf 34638576082975) (lf 8560027915313891016712) (lf 34638576082975) (lf 34638576082975)) (node (lf 108807456308923179341512744) (lf 1153018272770555942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 13087408204)) (node (node (lf 31339370061861) (lf 8264979106917989695528) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013061) (lf 91263491948556) (lf 119311039013061) (lf 119311039013061)) (node (lf 13577312604388730732592) (lf 140749434224690) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 927848737836482614))) (node (node (node (lf 1122313) (lf 9664659502) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1080977167783411758) (lf 61026049777679) (lf 61026049777679)) (node (lf 2023641) (lf 129753378816036) (lf 2023641) (lf 2023641)) (lf 3162383)) (node (node (lf 10268876947) (lf 83570937151512) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 1080973869785677896) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 130857722298476) (lf 1876163) (lf 1876163)) (lf 3440993)) (node (node (lf 1288063580368977934) (lf 8855274911780210950174) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105015844192414) (lf 1153018270757289992) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040943787) (lf 1153049059096592422) (lf 16040943787) (lf 16040943787)) (lf 1080971123154092056)) (node (node (lf 128105521160359) (lf 1008922876038610984) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 1062950674377408524) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789224625) (lf 8707908139066776682552) (lf 132506789224625) (lf 132506789224625)) (lf 116561320345664))) (node (node (node (lf 7379454317793767399558) (lf 927851484065415240) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030833297) (lf 116560446980150) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272265) (lf 114360618450986) (lf 15101272265) (lf 15101272265)) (lf 3195173)) (node (node (lf 10671562903) (lf 8855301930079440338968) (lf 10671562903) (lf 10671562903)) (node (lf 864792845495894168) (lf 13959323728) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7047258149) (lf 7010555471708161441828) (lf 7047258149) (lf 7047258149)) (lf 3506545)) (node (node (lf 1351717) (lf 927828392710619166) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 8781695088973470040072) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307833233580) (lf 1153035865225297962) (lf 130307833233580) (lf 130307833233580)) (lf 1008898681950502947)) (node (node (lf 129205167038635) (lf 954863188103839788) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 1071986461069115404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 991351) (lf 140753461166140) (lf 991351) (lf 991351)) (lf 113262784872526))))) (node (node (node (node (node (lf 286727) (lf 131955624009840) (lf 286727) (lf 286727)) (node (lf 1053944578863022218) (lf 864785691555921964) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412365) (lf 91268994875406) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 8781695118660283990078) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885804043) (lf 113259361976396) (lf 2885804043) (lf 2885804043)) (node (lf 864788446778294416) (lf 1080980471016194102) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679963) (lf 101166881374256) (lf 679963) (lf 679963)) (lf 3227943)) (node (node (lf 10671546503) (lf 116558433714200) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 140749837066296) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852564517) (lf 1153019372147982372) (lf 7852564517) (lf 7852564517)) (lf 3424633)) (node (node (lf 11611218085) (lf 1008893186003435550) (lf 11611218085) (lf 11611218085)) (node (lf 1614019) (lf 1153055654153191432) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 7010591507102250238000) (lf 7584210991) (lf 7584210991)) (lf 864785697394393132))) (node (node (node (lf 1409359877) (lf 83572548370456) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 900819985864507438) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085524113) (lf 828740400788733966) (lf 123709085524113) (lf 123709085524113)) (node (lf 25636552814) (lf 1153052362329145452) (lf 25636552814) (lf 25636552814))) (node (node (lf 113809185431691) (lf 711652307095502872) (lf 113809185431691) (lf 113809185431691)) (node (lf 134152768077988) (lf 1008922877246570554) (lf 134152768077988) (lf 134152768077988)) (node (lf 1810525) (lf 127555697705016) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 828746454143238280) (lf 6862945487022662680606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244511) (lf 9127297032) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257831) (lf 8781532974780047196196) (lf 15638257831) (lf 15638257831)) (lf 3441023)) (node (node (lf 1384489) (lf 1008898681950552104) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 747687700647411724) (lf 13893165191) (lf 13893165191)) (node (lf 62129856913489) (lf 8707800048277673082928) (lf 62129856913489) (lf 62129856913489)) (lf 113260637044782))) (node (node (node (lf 2617368583) (lf 92368641032232) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 109956263641134) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 127553281785876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3514795)) (node (node (lf 114358941237384) (lf 756688308335345688) (lf 114358941237384) (lf 114358941237384)) (node (lf 100617327796375) (lf 1008922877649223744) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345441489) (lf 114362363281476) (lf 141302345441489) (lf 141302345441489)) (lf 3490125)) (node (node (lf 12550627475) (lf 1008893184392413214) (lf 12550627475) (lf 12550627475)) (node (lf 4228309023) (lf 6789149491433807593480) (lf 4228309023) (lf 4228309023)) (node (lf 1080992019110461608) (lf 855775192826740774) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 13087408248)) (node (node (lf 57727112224777) (lf 954868685393625128) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 855777391849848844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419363537) (lf 936849882932019256) (lf 141303419363537) (lf 141303419363537)) (lf 900827140340645946))) (node (node (node (lf 110510650499207) (lf 100065222787126) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622121) (lf 123153356161070) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002143725928598) (lf 101166210285606) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375385)) (node (node (lf 14295441557) (lf 954863186761662488) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 1080987063388209228) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 747687702123823140) (lf 1892515) (lf 1892515)) (lf 3162467)) (node (node (lf 999903581552459918) (lf 954868684722536478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222010417) (lf 936823494652952584) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584194637) (lf 1153018273038991402) (lf 7584194637) (lf 7584194637)) (lf 107212987531294)) (node (node (lf 101716705222793) (lf 1080956277599633448) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551661581) (lf 127550328635404) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 936856480001851452) (lf 7986913395) (lf 7986913395)) (lf 1008916278633300040)))) (node (node (node (node (lf 1138821) (lf 1080987068958376032) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 8855301941074556616748) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 114358739402766) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077753) (lf 8707908145663846449220) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 909820593553129611) (lf 9664659532) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 954868686601584698) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810643) (lf 114361021104176) (lf 1810643) (lf 1810643)) (lf 3244331)) (node (node (lf 13745439023113) (lf 954876380901392408) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 738665108095467528) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 1153022670682914852) (lf 15638241477) (lf 15638241477)) (lf 3539321)) (node (node (lf 15369347237) (lf 7084324435803647606824) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 1062927584632881164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192090831) (lf 855780690384879664) (lf 132507192090831) (lf 132507192090831)) (lf 116559776604204))) (node (node (node (lf 4630618117) (lf 837756401773658142) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 100063611633710) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322158224) (lf 1062927584633257998) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 210014640652350)) (node (node (lf 113810124955787) (lf 954849992621932568) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 1008908579166224442) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 12751192124) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 972878684850651272) (lf 954855490582806558) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 134149546344456) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841)) (lf 89620802043934)) (node (node (lf 57727112241189) (lf 819747496258879528) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 90163980304396) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722695729) (lf 8707908134668730171440) (lf 62129722695729) (lf 62129722695729)) (lf 123156241842222))) (node (node (node (lf 13355786375) (lf 92368641392680) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 1080973869248479278) (lf 61027123601455) (lf 61027123601455)) (node (lf 680007) (lf 93469494558756) (lf 680007) (lf 680007)) (lf 3227913)) (node (node (lf 114361021636744) (lf 7084324427007554584600) (lf 114361021636744) (lf 114361021636744)) (node (lf 9076653869361651925158) (lf 1008911877701107776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942032) (lf 129756331606096) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359063)) (node (node (lf 14765211796) (lf 7084369466302363254814) (lf 14765211796) (lf 14765211796)) (node (lf 106115691372703) (lf 1153012773199069192) (lf 106115691372703) (lf 106115691372703)) (node (lf 1080992018976014504) (lf 1071947978161750054) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 819744752580083736)) (node (node (lf 57728185999369) (lf 927833887450169384) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 140748897206284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057856721) (lf 140749836877880) (lf 132507057856721) (lf 132507057856721)) (lf 116561320296506))) (node (node (node (lf 92919001391241) (lf 1008908580776837178) (lf 92919001391241) (lf 92919001391241)) (node (lf 91882494649641645491191848) (lf 8264979114614571089974) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510288921) (lf 127554489745446) (lf 6510288921) (lf 6510288921)) (lf 3359007)) (node (node (lf 14295408773) (lf 954865385784950808) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 131955623395440) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 6494019616045590200356) (lf 1990851) (lf 1990851)) (lf 3244397)) (node (node (lf 319523) (lf 954873082769113118) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 7231979435594699227144) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 110016382146554406048989228) (lf 855777391849996330) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1008913529518686238)) (node (node (lf 8560118009301034123428) (lf 927836086473179180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 1062953972912341004) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224480056519836713138) (lf 1044949469739221052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 14228414540)))) (node (node (node (node (lf 1138823) (lf 756688309945958424) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 900814491527741484) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 738668408241160206) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496542763149099064) (lf 1153049061915164752) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 9887797121270128132100) (lf 113259362320462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929061901273685835922) (lf 954873084648161338) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056415) (lf 17181311024) (lf 2056415) (lf 2056415)) (lf 3178801)) (node (node (lf 10330428896601853558792) (lf 1080980469002928152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 140746615259144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 1062939679261163556) (lf 15906676901) (lf 15906676901)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 8264916056523206393896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 11408850956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796814) (lf 1062946276330930224) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080971124496269356))) (node (node (node (lf 11074084997) (lf 1008893187614048286) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 102262634922030) (lf 130304007577771) (lf 130304007577771)) (node (lf 1745107) (lf 1153029266276384782) (lf 1745107) (lf 1745107)) (lf 17248813248)) (node (node (lf 927828394321764490) (lf 6346436649659320827928) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 8265042170506912530496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 15838576700) (lf 1827023) (lf 1827023)) (lf 3227973)) (node (node (lf 3959676955) (lf 6862963501421172195358) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148527) (lf 6789140484234552836104) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642281) (lf 7010528451209908797478) (lf 66528037642281) (lf 66528037642281)) (lf 102264245534755)) (node (node (lf 31338833174537) (lf 7379535391378320605224) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1062939679260966924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577312605488510992432) (lf 1153051258790969392) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 878304194132918326))) (node (node (node (lf 11208417415) (lf 109960827043886) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 123151745384494) (lf 61026049810471) (lf 61026049810471)) (node (lf 974871) (lf 107763145932836) (lf 974871) (lf 974871)) (lf 3195149)) (node (node (lf 1220629) (lf 864774695634190360) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1080980472224153672) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 129757942218856) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 1302559) (lf 7084387480700872769566) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 7231916385199915925512) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040960235) (lf 8707745999584586399782) (lf 16040960235) (lf 16040960235)) (lf 1008913529116033048)) (node (node (lf 97318121824393) (lf 92367030419496) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576127045770) (lf 1071953475719790604) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057660081) (lf 8781505964177399201848) (lf 132507057660081) (lf 132507057660081)) (lf 107214866939962))) (node (node (node (lf 6198790635083801870468) (lf 116561118625856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 8265006136212335362102) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 96768432144426) (lf 15101272277) (lf 15101272277)) (lf 3490079)) (node (node (lf 2080579607) (lf 864774696439644184) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 129757338238988) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 8707628904894762926116) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 1368227) (lf 116558836367390) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 8707745983091911983112) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080994218402152620) (lf 140748897353770) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878296496611885096)) (node (node (lf 1400875) (lf 94566053429292) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 140751447654412) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 1071984262045827132) (lf 16443547861) (lf 16443547861)) (lf 13087211596)))) (node (node (node (node (lf 1597579) (lf 83572548010008) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 116559776251948) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 765690006005432334) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852630077) (lf 8781713156148537688168) (lf 7852630077) (lf 7852630077))) (node (node (lf 25840603750407) (lf 1080987065535823968) (lf 25840603750407) (lf 25840603750407)) (node (lf 16443187365) (lf 1008908577555447866) (lf 16443187365) (lf 16443187365)) (node (lf 2056395) (lf 17181327410) (lf 2056395) (lf 2056395)) (lf 3359031)) (node (node (lf 10330573028832560988168) (lf 1080947481506611224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 91268592222216) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 8781505953182282924068) (lf 7449944167) (lf 7449944167)) (lf 3539325)) (node (node (lf 1035927981128999074) (lf 864783491727212584) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217785703672605851654) (lf 15570108428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 7674728336952530599984) (lf 1974385) (lf 1974385)) (lf 107215269134382))) (node (node (node (lf 13221798021) (lf 92368640786472) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 116561117970478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134704470204565) (lf 1153051256509267982) (lf 134704470204565) (lf 134704470204565)) (lf 3162371)) (node (node (lf 114908697059465) (lf 7084306412609045069848) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 1008911876090331200) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401323098192) (lf 129755123646526) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375433)) (node (node (lf 1532059) (lf 837756396002197534) (lf 1532059) (lf 1532059)) (node (lf 4228341807) (lf 8707601867903835865096) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404873) (lf 7010564480006927826982) (lf 132506789404873) (lf 132506789404873)) (lf 14228414608)) (node (node (lf 26940786647049) (lf 8855274917277769089064) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1062940778772611084) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303419363565) (lf 8707718984583891894322) (lf 141303419363565) (lf 141303419363565)) (lf 116561320263734))) (node (node (node (lf 40134926082057) (lf 837769595913191478) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943849737030778894) (lf 113257751363630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777815) (lf 130852890460196) (lf 1777815) (lf 1777815)) (lf 3293455)) (node (node (lf 117108257235091) (lf 6863008534118911098904) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 116562057609292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 17181802604) (lf 1876131) (lf 1876131)) (lf 3473761)) (node (node (lf 10551816850382935736334) (lf 837756400163045406) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 828737102253850632) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 1153051258119880742) (lf 16846250155) (lf 16846250155)) (lf 107212585238552)) (node (node (lf 97318121808009) (lf 1080980470076669992) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 140749836845068) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419117745) (lf 1153051259327840312) (lf 141303419117745) (lf 141303419117745)) (lf 1008913531800387648))) (node (node (node (lf 7379454317793767399556) (lf 116561655496776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 1008906378532192310) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101272217) (lf 127554758180906) (lf 15101272217) (lf 15101272217)) (lf 3227941)) (node (node (lf 10268893319) (lf 864774699392434200) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 2097235) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 7674638258362913259556) (lf 7852630117) (lf 7852630117)) (lf 3178869)) (node (node (lf 10773348923201055662114) (lf 1008922875367522334) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140750441922736) (lf 1153049057083326472) (lf 140750441922736) (lf 140750441922736)) (node (lf 131957302001836) (lf 8707908131370195288106) (lf 131957302001836) (lf 131957302001836)) (lf 1008913530189774888)) (node (node (lf 837764100167843978) (lf 7084387488397454164012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125265038) (lf 140753326931980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 7674728344649111994430) (lf 8121147447) (lf 8121147447)) (lf 123159530176547))))))
set_option maxRecDepth 524288 in
private def p20431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab2232c47508c905ae25c8109028a05aa3bac43709663c82390c4ab1e2d1c16390862888cb046c74e8612859f1c6438242cd859a1194167466f8cde262c76d89211d8a263409b899b0eea22dc783c0f70bfa3b2e1a08e399c7205624cac0e713293b16337898b132f0d2c09f8291132205424cac10108f604aa4c8c493092a0c524c7c4b91d8920f618d836a8cdf19bc41e8477132920f678f866f096a132c4c8883c8eef11fc765466f9e3e263c4cd899708da12ac26086d90dba1c8c384866f0e4219a43ba88b705ce1ddc49080f71d6e046c4c680d7133304fc0a747779316042425c8f2f1c611dd64c587750eee0bbc0728999024e04f409d8ef710793b2e08082ef1e0d266678f8eca932717f41948ec09323266c72e842b132215344cc89930af614d42b38cd69e5f266c1908f2d8bfa18a2795c5fd0c25392e0388e4a9e3712d43188f149def01ac03180229cdf10dc737498b93163cbc4908f1b132e12c4795814f02623bda78dcf2f1242266c23684ab09821b64391866f1e3e3cb44c58131027e3c6a797c1391e3e3cb2353c7190d4d1a7e391869e9e5b053c795c0f113293ca62588f2782720542764c4b31d913c9608d8f230ccd3a26744869e9dcf3b3c38146cf8e461b3c22c4ebf865a3afc7734ed59daa0dba736c4371cd93c8e39187211d8d3c86073847b08893afe337831b1d7d3c7e25989948d6b04fc76546b38d6a1aca78ec7290d971bec3654f1b931a0ce47174ef7868e3bda78cc2f7024d3c5e3148ed109813c5621584ce9e2711c4788c5350c293c3e1a48ede9e1b0d2c1bc4edb82723b6a25ec46b082e12f2785c42307fd3c2607681909e0f03940954e35897238d2752c4b9069e3a9402481689d4b12e41a78edb1d4a05040114ef79dee38ba71ac34d1c693c1676180f71e071b940ac86798d6a19e2780c0bf02593bfe76884bc8d431c243504efd8dba3bee38486689df312c47754ef786263b1a756cead02b13bd638c87170c493bce35586b10e461b8c33786e102b23bc624284c09d533aa43904e3d81f20ce471e4edd826e12fc36c872301ee0cf476e4e3d88de04dc71e81589ddf0fdc2cb4eed815a0fea775c43708893ba664a8c7704ae3192773c0fb1d6d3b9665183671915110621b84409dc71b8c3704e3d9c7a046a03fc0f71d6d01f603e800d00fd3b86135836e8c470c6c3114edf8b0e18aa76ec66f02b13b6e25c834f0212059276cc4c10db21c8c33787211d65396e0838e5a8287050c05281629daf12c40a74ed58dc21b8c3584ed39d8e3b4636c8ecf8e461c82766c605065e18a2765c0e5029d3b26073814e9d8f18141a386289d8b0d440848e349d8711bc2604ec18c521c8475fc7230d560daa071c4ab0c463ad438b844b0e321b6c26040db81c6036c0114ebd896a12c42664ebb87420f3275cc7190e2d3ade193813702b13ad631186290e2e1c643924eb39c8a0562723ce470e2d3ac614882d08cef1b8c33b4eaf8dc21b8c3864ead86d63aae3378ea98e461aaa753c4b50afd3a960a18164830300cc0c04ea385ce11d408f4ea18b0a18aa342c0610d0a1c44325452d8a5a14ac2334e9f8aba165274ec70d0cd71b8c3354e9b8a16151a74cc50d0a8d3a06740867c8117022c2524e978ab2080274ac55504b6021c0fc41d98a4e07647424e93810e09540fc4e918112080a0c2c16d03093a3e1d1802282ff05b4283817e9d1b020c0494e8b8b3e15d221fc03d087d05262ab8576828f05240a380228caf1c4c32b4e898e461c0a31fc63f00151a76388869c8cdb047c324c6490cd90e661c3839880b301642334e878a4a1522742c05303413a0e32b8e818e261a62343c7110d09190632086869cff1a5c1384e7583a205d473e819109ae136473a4e7d801a003c0d084e1040539ee2ac82029cf304fc18a4e77870e00fc28e83968d1b1c443464e758342005c1014e7388be0b4a738ce4d02a5196e36b865a9cdf11e4736c4b3088939ae32c86b78e021ada734c175007e14740c846ef8dde19fe380867e9ccf158404682048dd3190437484d49ccb1574101457f895e11dc265457b8af613642bf4e6182e2011c12a819681731c8c33740b7816e005c05c487d90fa39842098405112921f67308883081221f2731c2e505b60b9c45d4e2585be0ba4470497392e63892730c887111a103443d4e2b808a14840cb4a17933614e450b49739c521684715492b811a1292385c5ed0a1a17e2361c0890ab2081a323c27d0195153e2a7892b12ea14dc4b946458e161c3432286470d8619ac1dc84550239397e38586fb0d85397625a847d084e132a72dc0a91ca9153e2a789350a6a24ca2a7c5390a7626222a6c54f09ae153272cc4b5086e11dc2334e57836a06a459e4e558272058a720c4b71c81394e2ae85969ca3157c1014e4f8632186630d861909e90f3e0a1802287930f3c22d83c8887f0e1c21f85190731393609d813d0045392e240812c9c93050c0474e478e321b6a366c6470d99391622b86289c8712d420c8e4187420ffa71fcb4516a606e45ad459b8aba081a2ccc59b09c2166271ec66f0e46199a71dc13702b638e631483138cee1b8c395412f83fe080c09f855f0ac21292093c12f08be049a188c31309460c4271bc50d0a8938d60a281649c6711d417086129c6304e40b24e2f81f60562716c16d0301) (ReplayFast.packedGroup 6 0x1c2623b870887a70f4c2c783f8919f17f4313410589c617e206ac10501a9214e0448e64821f043c42947898be23cf2383c2e11e3d1bf61d083fa823f03e4170811e8a6717f43904393873a0fc2087c10f080614cc1c946cd89623972085c10b0e0d0eb633b815c8727043c2018393141a0eb41418a070822281403980ce875b28340878eab141d043e08783ad0856283c2138a05142214d42108a09073a281c1e885671e5e19a61f785b50c1b1b3437e45d981e217e21d6c8cf141a284474286d91d9e27a44678a11141a11bc0878e850dba3bec334811b02321b6450580f115f2312431e85d90852311c502860d075919a606b8a0b096619a449c878782720532149c1030045093e0b1814506a9044e22f85ee821f093c50588cf021e0e4c3c3878901ae044c594806500da12cc73840d5852603524fcc519072d27a622b80f901ee3c5c4fc47198c8a1852367c4b10995043e08785339d4e282a0f5c3391c71043e127810f14220e4c0d38ca5165207ac0f181e700e6333462c8c8f140a14cc018853504e738b4740827287370f441f8410f821e093e50580f11889043e505805d119e28342378393021e3294334893915fa284450684ab097e335436c863d0d920a0c1cd8c8f019a281404e80ad141227a41ce86cf07ea17fc127824d13f232f415e8c6c8cd3035c5058a0d096626644ff86690952281a360c4fd1c5919a674a88ce8a831c6422343cd8a8207d21d6c3ad0d9d0e6e14186d90d9211e42a18669079a2824503839b07a20fc404e80c88cc71b443608e93071a17c4223463f8c7e198a74ac6f113d13a4e29a86169d231b6426246c18d821b4429a83b708a61852742c475098939f61e883ee9caf0a441664e3b86421c82715c03d072d38962c383450c591c8e2c283ee8e3339dc1564713806a00e422147118216013e02784668e1312bc2644707820a008a095c47b02551c060848ea48c8b11cc322412f82f204ba37ac1371e0d1bce30286f48de311bc76e46ed868238ea25bc4b71e15060628481808dcf05e474b46d782de3a4a172c2e51c491b560d98e568da706ec715428f82f239f20fcc173051d065e0b7819682e305c40fc438f87060e3a1c8c3830721060e0b681828c9f1c04327467d8e2619f222cc70908b11b4638487068c871c6432146c58e321b12349c7190d25122e391848a8d4b1c8c35246a98d521bca35ec6a90dd91aee35486ba873f1b5c1cf465f8dae197a328c6d70ca11996378866489ab1c4426a463f8e2218fa32ec7110cb9135637384d489171b4c24546438daa122a22cc6d108b10e7e35e839e8017190c0054e758bfa399e09b8eca9cb704e407e81649c6717fc7194e5589023ce2728c1711d2938c60bc8e908dcb05dc74246c38972396a2f7c4b91ca9166e0bc86c289a305e4728443d82f2166a21dc43b0bdd035621e80d4832305d40c841a382ee068a0d2c177034907fe0bc81fe899f12d426744cd896a1332265c4b50995132625a84c8834305dc0d0419f82ee067a0cec1770339111e21b8446888710dc22143d787160f5a1cac38707290e5e1c3839687f712dc1fd4401896a13421d4c3890751081e0bc8206840305e4100420582f20812101c17904050ff625b83fc87f312dc1fc43ff896e0ffa1a8c4b708010a5e0bd829682d312e40b441638972058a0b2c4b902c9059e25c816682d70d440b541d982ee0762371c1791ccd0ee611a8e7487270ee41c9457f89623c521dcc3b910a612d4215857f14150ee61dc84b1096a133423b8a0a8773214c33784b11cba28142a68a11141e14dc1dc84c7199a104c50343b98cde283c46784b50996100c72e8421140e2814504847300be14e41dc46e1897238c2336c13706420562334c3a1083a0f32222c66d0dc90e8e0a1802287272834467866f142212ac78484ab05d211bc7a183a309820e4c3708a0f0dc614dc38686168747282c21b844487273d0c25582e908de1e1c3c484c10dc21b7450586e30e1210dc25980f10e1a19a422184450c2e184c1c9852f08ae047c02e885308520f341d18e709e2f24e425c81091c620d4478b89fe9e8711e45054f4180ba0472222c4b30be203c422246bf896605421dcc39d07a216141dc86bf07dd04ae095812d01be3bda0a1c4b902851b1e37186c69e13281476186e10dba1b8c384870d0cd23c2279fc0a50152008a784c47505d2017c29d8f08932b0bbc4ca415981ee0562754cea906dd3cf606b8eea86db1aac1b64f3b8a6e17f430a46c18e121b0208bcefd022d3c26784811e9e7303f403881289e6f185438187058e461c1279aceaf0c293cce19d8f318c0a18a276cced9089a112c71c4f15896a3c52797c58913d13bb625c83a1083a3bb2790c2df1e3f17fc30a46bf8d921afa78bc629067e27a2784c4570c29285629b853b14293b160ba82a69d5710545034e9d854e3c24154498b866a17f417280f708ea262c3824e6582f2399273dc0f7023538fe1a18e2e8df7153466d46c98e461b222ddc5fd0b7504860bc8e7a822f048422681168deb0d1438b45bb8b0e16ec3168ecf0de91be637d86f8933733141b18cba81bb03f425c8163025a04ac05280dc931b34ec0e78e3e81bb037477b498b8e461aac381866706de18540e6811e8e2f065415c46958df61a52167c2cf0e2d248619380f706d63aac75b48b79d72)) (q (ReplayFast.packedGroup 6 0x78474e5021846e15e280fc18704ea07d280ec2e71f51406e16681990336051c30c8314a033061c1535017814e0f541fd5015895e110a68dc4b11a35215642a80a110a13d4623a8f510e0d404e28a8398a01f003400780ba9e1317242cc4b038a4e07442888f0895ef162c5624af583fe0804007900e95e72c0c57a8af3045a2bda808c0e100451b4e0bd8179063105be0b786d2a01f13640c84183960a060a806c2bd06b53ff60168ffca017005c10150098a4e0af40cf5007826e0562802c51103ca2c2e01b819096072c0c117822b1615400e148835aa0030184582c6510d052c0e581823116090fbe1e883ee9fff00b40418ffd9fe206127fdc05303393fe619a83471449268e2c3858513453fde021806083d718140f54ff5875610b224cc499091a05427f9c4ab1e3d253619a832f065225327f8c6830cb6024a7f7c1d7009a3fb629481a084b3096404381709fd715540b8451f8a3e14f27f4c04704ba3f827f3c33b068224927f2c27b0c653f8e4ce834112453f8629181969fbf0bd40fa4fdd8b8e16627edc08908793f66072814a9ddf167c2cc4e838a521b92735c08900a602ea68dc47f09992cee59d81c503862dc249bc33f069224da59dcd1b039e2cea04ac02f071e39ac04a46ef8a2e08e42be456f8ab208dc71845038a063a0c377856e8aaf155c29485c11ddd3a0e0168e2c812f09c474180969faf021412381709fab162c3154fd3873a102c1f84fd18aae15d2091c04b02463efa7e7c46b081612fa7e6c46b09893f2e235840b0b16131449cc9390db13c0e22484551e0612fa1f7c40f0b0a03a4313844b08a612fc62283ee81d31ca439586cb1dc60fbc22484be80d711ec03580e90251365e259814c99f72f4467d822f1b2d3f261228200878700e428783c3072d3f1e2ac8517047215e2672ccdd192a16bc66c4b4585ee0df259ac0e708852cce37c86de94430eac2a241c1944207040da81cd1665288659a81c7035e2d1250bca171442366259acce516692886682822b17b1285e50b8d1904422fb250bc21f044a2eea50ac66f142a285c5104fbf806a01ea67ccfbf19f22f3c1158d769f7f3efc10c821317753efe7df8d189f8b0ab47e1c0d3052d33ce5d2822b18c12f167e18cf3178a085c5d74cf3843a33ca7e1cbe91a2e08546b94d9b9b3608641158cf69b372f341098bb69b1f363c6cd8d7904322fba6cdc21b04622f1a6c7cde11ade08745f04cfd99fa363c68e82271a21363e10f82231bc133f667e8d9b045a363a7e0c1af036a33f27dfcbed042a35da7decb9704262e4a7ddcd1317ca08846c94cf3845e33ca7dcc30719093d7e7af86149f6f15741004ce58376339279ac46d0a6e3cd42604fb5895e11dc2664f6f8bfa3dba7d9c825082a207a7d8c4a9097d02c62548415097d02be05880af00453ebe0bb817503e1165e26c85969eaf12cc2204ed381f617fc23683471eae18fe76984c0890f009c0ac815d090e04d4099804308b203641c2863e8f131b4477d87889f5b12ac25f4fab8cca03627d4c47502353e9e09f81508f1311d4719878902353b2e1e8858507d63b2c3134fa58926125418b4f8f88c6041c1fd83d5004505561258c7281df12cc0778154879f3e3c1e74fa38a1607c279fce4d0d7d0f3e79f81699f1e05a40b38107079d3e8603680650045052e0a5849502a93e7e09c814a9f3b02b40654f9b828a059a7ccc45f08c60f2a7cbc3a701560fea7bac0731ee93e5630287209f270cdc46e4f918852033a7c7c1030dc13e3629e8f8b80c2194437543f387a20fca149c10705251c8e20983d1073a1c8a7c4c421099d3e1e23889009f0b11f421384009f0714d466d4f818ace18927bfc47d084a10027bec1ff1ac13dee2b686249ef308f42cd82449eeb150c21483c89ac33dd47bd8f791ac208ac5e04f7b8416088410f8bc49ef3084c10a8bd09eeb3dd467d8bab043233ba7bacf75175208946794f778426085c6cb4f75841e08345d74f739ee63dd41a4833f12993dd649e834114453dce1a2833b068e24fa7b3c46d1ecd3dc601e83989edf18144754f6d9dce18527b5c6a10e4e3cca7b4c0fb01f222d27b3c47512293d9648c846f15d91c1638284be9ec70d1c1a48a2a9ec3184c7afceaf097d3d7618a84d106213d6e00782029eb3107c2674f57890a38e27aac275048907f60fe84f49ea738cc7a8cee71e653d3e1d98cca8993116c2644f439e860f12382c7050db13d3675c86709e97003c03c4f498112008a7a3c06900453d161a489f083e701740c981f29e8700e41cc4f3d8716129279cc2f503e53cbe2b0808d04053ac622f845d06963ac278fc13706823b6278ec2cd054e3c5e1dc83109e2b3b3c7874f0b9cd60e3a507c137141d3c260c8800d03413c1e2fe83d1073a28362c28a0c9dbb0ea423341eb81f607aa765c6c70e553aae77184c094170be4093410f9416043c752c0e70966055274bc3a107f13a5638e8e939dc6130a742c39d1cf93a0605580229c5f01bc09340db81fa050c36180da989314741cc4c47999a31b40d78c588e170a9438582ac988b1b2c36f4afd81fa04b257cc339026e38ba508c04d03dd283e1a08158941b0fbc78e8626941312c40a84a07884a12c423e84ca83d704dc0f54a05809201e24f4c5fd13d127fe365867488af115c30949e98b0a189a49ccecf0c4d) (q (ReplayFast.packedGroup 6 0x3d8c4bd4e819d02421c84690849d034214740908781e220d2842c0f112a13a062fe846d095203c407080ed05d641f41908f2d0e0a1c942018411080e3ae44ac876b0eda25bc4bd8f9f074224ec32390171d013d067a080ce9e7303c44bf419b83363b4c79c5083880e3ec27b1c3a1202e3d8c0114f398336052c79c811ea0f30e7c08e81bb05713ce68418f3901e2226279cc5ff01ae0b8423a80fb050a03c41a38ec70e4e1b4477d86a1073e047415c852f037601740c98f3913b907ce29781f28d4704dc351866b2109066e08f814b20f2066c843508d850a41c2845c0ab0199421e07885fd08da1c841a488d89ec702ac03380cc8c33243c1e6c647062b029c740419ba10e11b40cd80f10bfa3d8c390419ba0be11b406b813f01ee1b7477d811900ba39ec17482d5069603c414883150bfa1c841a489a505020a441888179059a066c3d6861903160f32843d05f01ee1b6476785fd0c5239d41a480f1146541e60a59079210703c448a50798296047c078907911320a148388a84a0f341e40789083154e421c1758a84a10f0a141c080f1095a03dc09b908705d23cb4392872b1d7219dc7cf89dd02be286c0c3809d048a42262e980caa10f04dc07b847501ae3cb4393872b1df6421633b811d02be017404e80c4a1070d041a48a34a0c712cc737ce6f20c5420628985f89c670b842ff86d10d4238cc15bc2b70be20a34154507f8966129283ec28506f141ee7cf87151d9e40ca83cc6f510dd41de2598446a0eb12a4260507386ba0de2508ca1103e915c619f870489eb15c427a4e7388ba39ca7fccff9030e2846508807881ab04ec06a507185d63c32835c8d11f3e23ba005cfab00153e7e18e8f7a82a704fc148899102a5365e1ae837e900f0bd41bc40db81b6395208fc11f100e365c0788ac89b2f04e46cb8ac894870c842994807948641ac7cf846d095203c40768805100e2b5c208889b097e0f3c36c906f864241b67678f2c9487290c835caeb20d303c425987869487052c52184a9027203c40768805100e226c1e78a63069a2aa40a884911dda2ba479983d1080e162c0744a439db603c4543411f823e2b344b585fd08da290c3904f55868e1c12521c3491485047e7ec811e9e3301c40728f189ccf14547b847898742405a08fc11f11661e244a9898505d618cc2fe84750e422a26190837c8f13261445984ad01f20b8423a84c10dba260436884b301e238cc1cf87890be211e42a082f50a9d047e7aa891b023e0bac07b86330bfa399c556834b06f9202e1fe8351074210ca08fc91b15120b842ff80f708ea202c1a38ec71e4a1c9c3958efb0cee121c08f5067863a32da7aac46d095a130436c8ecf029603c4796834914c53c5e0c38f548a831504775437b85d60d2c148837b059a3c5c152454188f21502832c04d0349418e73b8446a0c305d415248838822220a82fc4a91d8541761a0870485e30bc413f8f0ca0b739ec82ccefd1d85415e07b8e66a0ab36ec1ca48458a6a14dc422505386362482306c58907e618342dc43f38b120fca828c00d001e02ca827c5f10c2e28ca75dc47d08323aea826c9ff07e1412e2f88617137540860c380f90bfe1b4435090211c660adc06b85f1051a0aaa792c0f91e4940e62f8861714d93d9619a8f2c9d530ca47548ed89b7f12c423b90389acb340c7b28d6480eb039403a4dbb81da052a6bcc13d02a135ce176818703d935a66b48d791b7e0c146f04d699b7635cc1808d689b770c1c1818dba897b0e2421c846681ff12a425e405b81fe016a0a6c493094605325bacb751c12071c690504989460542717c50f0731370e6be8dc3060a37ca449c4150812224a17cc0eb05f1282e09b848a85f30be4717407580ea282a823c4b3027e03c40a75045883a1bf2506c5fd141919a648b8901121e159c29a841307a20e74334504388fa10642654e5f8be2185e2589042876f3bac80a85f1071a185c72f83b6a08711dc0788eea820f1084265845b08be0fec250816281a3041c0688022a04303e42ff84750da23bec350839f023a0ae4297805d0326061c0f84503845e140a7c0c4ad1f013c462358f10a03f15648104ff985ea407a7ebc3491ff13dde1078fd69c4b181471246ef8ab21bba7b2c20b1eed1c1e7b38f64873f11d4383411f88ea047a1c2c385073d3e262588f889f0f11d47c35041811207fa758c2eb1d6106060b68180a07f08dc373501b81fa38d280ac47720293b661948f2c8bdb0cd476c418d897a105c36f86f90b79062e148818d0316406a156c2ad054a17b42fc503d828a058a77bc0fd025a050c77b503b870e12cc81cc0f108853f4e1e88fd29dcb09e41204c8786363e021b1cee506c20d8c643503784f209123cbc4ad0c411e2e3c585670ada1e5a3c5c7f50ad21e2a81ac7251d72188259ac4b3166940ce1a08f2ca06311dc2578440a05f0e2c275838909ca1084813502d870e0e2427284dd08fa109c1e283c700e6151a815cd9b178940a61c38b349c2b18742524e139c2636942d28e14a04f16541fc4d3b8b2a0d42674c1df032116ee13285ba8dab10a481341c1838234ec36a8ce9037e2d2a759c3411d653f260be8bc5045a366a3f6cfc9047d1f963f6840708221f923f6c7ed08161f8a59ac47b1669409e1c3838900e212041e35025885201da69dc1c116b634040d68d3aa047) (ReplayFast.packedGroup 6 0x15641038017001e007c73884b3154e1ab6173905286d703dc4c5892106d63ab450186ad090a376a6eec69f05ce0b3c31b8cad05da1df24c5d053063e280a3bec98b0efa046a548c56d06d63bd435646af81ee035c0788fa90cce02e48038aa68d3f0b3c357869e862f0c6480183168d5f411c56342ab81e2418c155469f859e1bd4548432d865a199c77d80b90d3e1abc0ae82b904960dba6edc56d1de9375677d8fa8890f0cc41968a2c82370b9c07b84750bfa0cd4314906d0e4e1cac33386771d46121c08d4d8b84fa090269dc40901420fca4ffc4090142057c4ff83f289170f44364848b089e39f2624c8fb064e23c23cbc5670f2d1c6626b8718988713942778609097930fe27784eb071638522a2c4dd09ca1512551c4e5071213ac1c58d3a952f0f2c2e783c683df137c273817702ea15140f742cf9fb20b3a508c049016527e617a82750701276601f8c48939b3c9406b8e32918b3f1415348558bfa21547964069942201a40fa48558a6e3db2381c5f10a8312cc078854080af06740cf80570a591a8e36680ef0cd703c423b8ef913f24052305c3c10e260e5a2ddc08d040d0c4e0ba8179047907b60fa81ed0a4e38da167c14b188630dc18982ce88cb30fc462431389623e9c23280d70cd6182c2dd88550ace32a44108a9713b20c4c79645bb8c1619ac23285670b3e1b342a685bb053a0bac81b86a306e60ddc81c46a39bf61a8c71045bb8d9a167c2a685670e0616ec4e6860f1c422a5c1ba8e04939b37746e586a38a6a1a8a42ac2d505d620844e68341068e29b2305c85501ae12c40a88131104203dc551860b152e38e2551ca97139b3cb43938efb13992a5e1a08349209d27661748a0f2095273623a8e7a90ab11942cf857b096235e433582790e060a7442a47038962054409882790d9a159c1bc83210e06183c79687290df2273446189010826236413485bc939b3cb439586770d9a03dc174815f139a02742098f07019610844ec47039f0e17f479687270da23c4c30a8537139919ae232866b0e06208437a886c8e070bd413f8f170b770de419086cd0e06183c36685671546419c54b84130b76413a551c56714263cb4209872913e21be42c385b48e07159c2568d8b1b961a8c2098ddb08421c0c5008aa30bfa0894765470388260c747838a188d472a5c18e8a128cd70bd425885f108ca167c2bd908704ea35e47a38378859f30dc62185f1029611942b3859f1ece245407b82cf0cd6277478e88990a6e1a8c2bd8dd505d62a143818f209bab2aa47408ddf150a0dd453083431ba91a8e13c907114c22a141a181950bfe3c8474482b88cd70b3c6218c37122a17c40a584650ace167c17a903505ea2aa47918a84859f30dc48a8f67029611942b3859f095a2a9c7e189dd1e3a14dc44c866b0d460a741759037150a286c79082cf1f3d1a8e83c8dcb063a286a335c0f701ae15ec13c9079053a0bac11e8a850ab217fc19c8f210aea1a8c386850b057219ac0c9811d00ba070283cc2791d013f0e0a58465186e41e417a8aa70ace167c65b831d1f86286a83cc2f50b3e40d62bd8fc384ea3a0631983809887052c61b8c4308ca12c47d38567095a40d41a08e809e8f03840768187054e05ec7e182c503da07bc285857509c213ac7a38544a05712c47d34e81a06a0d245194c439886052c232859f1d013c7648a82e913b93a063198ce29887052c2328567095a0a842cf863306fa0c8481a4c3781e2052a614cd79040d277e2ac85748e3313842ba446581ae03c423282d505ea1c6484789df05d6245c54385ff01ee3b1c1a38727186e1b44350907890ab08f42ac82068e3303c423282f505aa0d7c0ab8e810962035c3188a071e36133c7c38403104217f443f88490a76017c38c446581e20d7c0ab8e8110aa232c847846501ae30a46218aa9122e3c945434c43985203c41af81571d02215446584651552425a614c0f106be055c74088552126232e318827b0701215606b846501e2215484788cb122e2aa4543908d1e492aa61a58f0d05223c72465c4ad143a41ec554485588ca0d7c0ab8e81096218c478d8f59099e0e042eb85dd185221543078df90c3e388242ac157016e38a442a8c42918b230c16f88e688cb03c415190910be20d7c0ab8e810962035c46589bf205635e47d38465213209d448b82e91189119648b80f708c94266103823ea0570d7c0ab8e8109623e9c8155097922e42361708a86a05712b48468aa9068240d261bd06d0ccd232e07882a1054642442f8835f02ae3a0425884ad0c623c6c7ac84cf099a0e041be827b0502175c1908c371d6230a461f90350ada19bc16f88ca987f0b8417489b09853055c05b8ddf185221562b68854986f055c05b843f040240ac42a8c3f17220f9c61b502b8ada40aa232c5fd08c9217e1a0834710bd40e684b8347068240e284bc54d19fa28547025095809201da849c9170dea2aa2848c4d909d217e2847c475122d42362b68a1ca10308ec2bd506583de41940fa49bfa10e4202462c8c50dea26fa737c4b3053e39ba81ad0351e59421e26d84e90ae9421630b8dbf0d9a17dc1cb4f2385c232a2381cf230e053ce675c906a9d03047c0a5819b1d023ce27b1c3d1080e162c074862c9d033a042ff846d095203c407080ed106a0a147b18705068a25127b1c76d0ed6100c208840712de)))) (q (q (ReplayFast.packedGroup 6 0x1b4a478c0d7023922de2038cd482e705cc656486f882e21ba0b9c173192d21be36c8fcc90d31aa43454825937a07ac4d9481f804e274a358ceab0d611d6e2fe8f3686cb2cc463081ad18e90d861b08365191119a61b18cae876f05ec0bc831085f30cc477040eb823603ac3ad8abc833711fc21586ce81d7066c334811b0eb623dc75384271566108455d839d08e210ac5608535080612bc23b82f9132a03ac4e18a7105be0eda3adc19b0976009a38bc0fb06861c5a39bc5150a261102342c18704ee0912336c569196d19a608d819b021a1cda311c349147111962fe83490c510d4e39386d10c210cb62058ade83373f640cd4309894205420cdc3530336411c483819b208e0c2416a811b08ca066c8238353023623e20cdc3530d0a0d4c18482d5023612b4013846d103e066c2cf84150ace12fc36c86db0dbe02e475c86f9065a23bc835813704f2188441283790c1e239c19085bd0b6a03ec0af825111b10d4e18482d505c20ba41a986690c461d6c53f89af09563b0c13f86d920de0de2311c11b157e12ac3118ec28cd30d4c823830905aa046c334846583361d6c2cf8e8104fe1192334c02720be188e36c9047023619a483643538612188c1a98c3715c20ba416a84ab1d861b64336906c8fa312ac782466d86420de413f89a1067a26e21a9c11b157e12ac1a98ec28c470c2417482e105aa046c013905f0db21b6c05c8eb90c46066c2cf832d0fa220941bc866d14d91f46256827904fe19bc7cf89ba8c47009c82f83538db202e408d8c3706a50c263118309208e241c18490471ece188c08d84ad10d21d6c3e84869a08e23e2184c62306121a1661b89068613188c342811b095a009c236881f0336167c20a84bf0db21b6c36e80b91d721b4418488ef20d604dc13c882511ce17fc07d83390c2a3c440af8537120202744618073018920961758e80861303c41848e6c903f30dc47c475b86960bac83e86ff8c660df2311c6230dfe30dc57046ff88ea1d6a1a9c353151d188e23a86228d0b30dc3428907186e1bfc3428469095a1f46013811b11f2239c0cd85ff0b3e105425f86dd0da2185429b88c30f2f0bd413f8e808d0b1bfc61b868515c23b4c53e46ff986e046c37f87971d6223e23cbc6ff186e1e5c48347cd84f20de23cbc6ff186e11a408d84ad004e23e4175819b0b3e105474084bf04f23ce436d475b89aa1b1a37fcc3708d21a140a580d715c21b1e255905a8d0b11a4311c02720be1b7477d8e7b09ab035c0a5432d8a820c262f8879682e70d9c65d412989aa1bfa08dc35f02ae04a419a8637198a0d6c7b2872b1dc61c6c08d89950659046e7b2872b1dc61c6c3118291193e05cc08d83088c473d943958ee30e360c9c3e8811b11e10cb60138ae0864f0c6c65d4129865a11fc367832d0eee12ec3428137064e0c6c3638129004e29f2094c47f095e03ac80a8eeb0a32182c094812701ea188a342c68509761d6c752832c8eb7009c54e46858ad60cb61af875b0d0a12ec1af87cd065a2006013881e8eb73d943938efb10020b9c07b875b1f51200625d90470f9b009c483477d8a1206123adc0d7096226623acc4051d091d4e36c8ef11c711c6e23686a28d8f0b6c75f46a5884e3a9a351c4ab09811a3e2368f6088af113422b439b880e0e6a334c349147d188e16a8eac8ad712c435a4565936e14dc54c4531916e0da2013cfd9004d122e256831f1ef510d62568622859f190432c4027859e10d401343d78ac20f5a21ac4350d9a121c3e6882088a30a4480c4435890e1d4c21a87cd1042114448786690b122362228c7530c6a3e2221ac7530efa121c4128903122e3a9c2018421122210d435188f2886b397c1e8875b0eb21b1c2b685650ad60c6c1938137073a0f4423884ad0c461c5438d86a50d92282c24586d106160fc422884351ca2184434785310dd11b1e18d84ad0c4a1c7436383e9071a36fa3a9c77d090e1d4c3e68821085640ac47784ad026e0c6c76c8901121e1c941e884051612190a3a9c77d090e1f34410902b083e12c4265845b202e121c400864701561d4c3aa814b103b36ec8084801900215b4468480191de12b418d86250e2a1ffe7678ed88f9b12b43be8487065a0cd479687251d72185c35185f10c46206a3bec4870e6e2072351c13f0d451cde243832d11f11abe23b8ef88d5b0e247474487a056121a351c0f11dad1a7e20c83a108fa3d0c75d46578a2a142c1e2464d8cae1932243c4870d0b1a1417390530f9a046a342c32d05ce414c39b811a86a70d4c8034487890e1bd4547444f889e190a339c6430ce1121e35180f71cea21a21b5c4211f2d0d4e19e8a3e865b3ed4753842b0c690a36495812e804f0a340138309a08e2452155c5ff05b6184a146c02711e204dc1678c4911f63b643928eb90d4e12b418d8623061217c448a828d055504ce0b780450d09027e04f8a6504da269a04fc26704d6278a013c353004e411c44c40278d3e1df41a9904714c20dac1a98277208e1a7c6ee848705ce03dc54285ff20420cb4339901d1d4638fc0ae87ff1002009c0998135013e002a1b5c3531bba1a7c24382e706d6411c50d436b895a0c7c54843538d3e377424382e7059e0dac1a986ad10dd0d4e0ab8353090e0b9c35782fd20a626f46ec8a3504ce18f413e8d868d5f0b9c24386af030e09dc11e824502f2) (q (ReplayFast.packedGroup 6 0x288a0f3c9f313ea27dc331885083af17f41a990328023004414b4193869a0d3c14b418b824a00d40f380bd21290416237872080eb07cc54c887700ea227408288210696218c17080f9069a20d442d832108ea119439386a11522212417a89cc80eb227454c887700ea0df417a884910b60bac4318499031620d415d86a10e4e11920c5c84910c6216c0ca807503e605140b2845f068a2c32082ca9910ee01d45a2810510922a6443b81f3203620d444e83210696216c43182bb02d71a843938f2c820b2a6443b81f305ee01d444e885b020a0d2c431838104c20a0444d85871c4a1ca439586f91dc605ac44c846d016222220b5c075180e1002082ca9910ee2d1403ac1f302d601d42b5889880eb01d444e846d020a218c54c887703e605ac80d883501f617fc1a38ec70e4e1b4435082f701ca0adc3094075913a11b454c887703e605ac80d8835020a218c2ff82df10921ad403a84a71ea905ae410816b0a5e227454c887703162264318889b0a6a21fc54c88770c62226c26a889d020a218c41082e101f2064c44889e91baa1c9a0c9c3a120861a7c20c849109ae1364813418b83e62a6443b84d5113a0414431882105c211d43a0873f0d8e20d41a6814b01a305140b2816701da03440a880891f4905ae44e810510c60b8423a886d0eb5041654c887703e60d2c1758eb10522395c082810105a2181c0eb410583e62a6443b834b05220bac3a08821020a0aa415380d7031621240c9883502d6042423d4193913a0ba423a8a9910ee1b1c73d88990c9218c43878f3b113504160c984d70209064e41085f1153221dc2bc889d08ea07cc54c887706960bac72b819305220c4442d834908ca1cac24288990c6222742fe889b03ee216c74f83491e1e161c39387290da21a54308825f0a6a0274050887f1c862242261c415098521b61a2885a873f18c47bf41f383e622741cf8bc510690e7e0f98f29113107ce0f9889b10da366c4318f330e563b8c4448c95016107ce4368d9b10c63ccc39386a1153221dc0f982f505ee212441080f91522216a0f9c1f310b501d603a887f082222220f9c86d1b36218c79987270d423bec368860506762a6443b8fd9104203e42378a9110920a0444e8e3305c20e7c06b81f30239366e4368a9910ee15e46cd8f1e9c2b391c7d844859532121443b498b826e262a242cedb090a20d26aac677200d2c3658680571aa903a62c583d101d23f526cdc4a911112a6642d83331532226444e85f588da14ca094c1290be93256236889c95333ca454c4c07880616e42b38888978b009c44446b186be18d2295c4ab08de1ac42954b0588fe1b3a54cc83502362272340c6ab15323b3c334c44b0c51197e08486e08af33b6c41a45538bfa0b9c760436395761b621b0c66906c60d8465042598aa609621efc3df07620e3a200c47f08010e461048578849f174474d416d849e0d6a0aac16d192a0554609416d82da094412e8c6482db30241268c0681b3005c007807681232f146cd823104362ea2005c16d0a0a0e0c32f8185001602441c880d88cbf3eac340460d80562c140304087810e3944051865f0d2105c60cb800502e114ae16c83228a33159c135860c828305040b1447b85d60a4472b82d10a561b92083c421020d056e050833102b63c0c82641278eea2cd428c80e7096611ec093860b1d4d19966628fb9193d0e4633283909c0b06b40df8d3c9bbb2db41d98dec9bb71c6474d4b05960a06026ecc46d1ebd02a620e908a80b702a402b805a9b0f361c6d985a71b59361e2d585a91c2d359e09b80fb0672057a68bc0431a07009403047178112081a333c7170ccd278e25c813913c533ee7688ed899bb11b426242958d923b3c14a4bd188ea0b9c309424b808e092c0cb41d3809a074c03d41678272059a38bc71717a2087c1108be897a31c5c5ea822b19f51c5e116822f04462f42333c7170cce2eac1188cfa8ccf089c33347179a062edc1128d168c4f14b476e455f8abe08021fac35f01d50aee2ff82df0e2d0a561fa84530c4d062614a82bb004606240f84107815a041c248849507f629ae2318162907b29ac7124323864620f24facd6710a127ae2588f1a8cc712c44fa89ed1cba27ac33189ef084233726b3c42b19bb3a9c4f840dd81ba050477b4c878b0a3372624c5591c61075e0968379009a075c0d042ab85563b9c7664ab3866a3b3c05c8ab28b7712ac26143f388120fca2b0c5610b75198e2048f0688e311c4331418b82ea062a2f6c4ab0bd903be0778f3e975f040c7c74b09895a321a55dc1371d9e02e475945298a523a7a559ce4502b92a9e767862a95330cd43558ef31d9e3912333c229175d113677e8118875b0d247ea83ad0e56113477186a2875b3f5439580a1075905663338efb01721b740ac4a9185ba1bca242cee30cee0566761848502b129b623786c694d73a4c3954a6581ee057251cc63f10cd28d623786a28c7f12ac237863e8ea703dc23685fd20da1d4a3c4c41d0f11280e19e8a6a93c710e479e49d38432359a4dcc17b20c11ae625586a31c8e1892332c6650d71150e2a183c4936f0ba479a49af8be226ba06ac0e101a926be175854093170cf43e841f383e60ae2495c4a90de124861d284b68a7f14fc1e44915988a3f3a0c6c535031924462548f6285df0bbc0728126920714dc79048fb827e) (ReplayFast.packedGroup 6 0x126c205846b0fee1ffc74843f181e241da1cec7f30326126c408839d0d961ca476c439d902210141e8839d07e20274013876f0bde13d622f903b10050f1e03b83c689371cec3f0849b0fbe13d417f84008937064c2f98543093517ce20387d88a8712a43ec449b8fc217f4236849a8a7b11e481d44f581d61d8a273c4772075126e382833f0f3d125e1c3838908fa10942a1447b9db61842234c4eb003e081c272801b034a0d746198d5304aa35ea22cccbb190a0c1464f4401897210e425883a9827230fa1c2c3291d410b7e08486c6855f3d3c66d41938ff20e1c6df82df0fb6064c3a887fb08de1a8c36c8ecf0ffa3cb419987a883270e143fd84b1055e1ef40c9876903d61ad43e542af870a1ddc3fd4193870a1fec23f84b501fa12f415787bd0cbe17bc36382bf03250abe1c287fb08fe03f425a82af18850e163fe82df0fb6046c3b480df81be396a16fc2df208e1fe217dc4af20510b7e16f876920d21fe216fc2df0f7a03ec3e58e750ff90b7e16f87fb0f9612ac76d8f1f0ed10b7e3bb87cb0ffa1d4476d86f50ed102467e48090832b0d147ca416f8936125c23341698ae613d20a2c5510cc1016e02d906910b504b641a8b9e825712c426740df864217d206ec6690d45016e02d8f2920d22982031c58519c1016e02d80df01ba04ac031832105c203e4255846d0bfe12ec79687270eb61c143688efb0d4238cc30982b901ae17cc290811d076a06ec0b780450d121a2c35e853d0b3e103c3198385160e1162095c05b027205a4031812d0c0a04aa096c27f04f20512095c4ab06421c142018a591f3a101c52f40dd80c6016c19080dd11ba11bc7ca40dd80b6037406fd06911b1037623682d500c617fc1908f2d0e4e1d6c3508efb01f20ae407c82f505aa41a44d2814b037623c2035cec51d39018e1a78a2f00b60d3c46a846f1485016e17b805b01fa050c1a7832101ba018c23580e714561814255870480c7392c3d087a30256292a02dc0fd025a016c03583731c96018a035cfb51f0a292a02dc12d01fa050c1a784b90f5e1ec45268a611caa12040388e4b086e01ac06f82fb0d5a016c011412d825a039c530412d8756018c1b98d1a80c712e41a780fd08fe310c083812d00c6065427384f10f560ea43048e58832711fc7808b0481bb03f472582df032603745268a5b080a295a06ec2df01fa392c06e8285080229242078a4e8803105c2058a5c81bb03f472582df08060d3c06e80cf00de10042058145145110061a78145144d0b7e07e89528327100c07e8e4b1d4e1004318847b14a9037620180fd1c9609e406580ad032618bc18980dd0f4610143d240dd81fa09e420180cb015a064c067806f1c960d3c19080dd08d211fc5338a2d149a269c16f853b0eb518be05687a70f52296c0cac47f01b9064e72581931492104452941939c96101c2058a4682d311bc35f88d8828b05a40a290690f5505a683487ac828b36ec09c86bf069a00740a2831d146505163618145014a008c070814a828b0abc361819d02720d3400e85ef02060a4c0a884911c92080457a86e709d2199c0c9837506e235446de82b11b9d00767ec801d028a05a419081e70f062324302846f1b7612ac382840313da101c4f78953015a2eba0b4c145003a1e0c3174145803a19bc1578195028a05a41a28c6a8e9714dc4fa41458cde3f64190834d0e96051416e82df11a51d2e46680f9152205de35087271e61051633781950c0a0c8479987270d420ae47ec80f920d2234200ecfd90cde1d2c07c82dd0f3217fc3c08195003a0c841a682b91ed61e1200ec7810cde05e40bb817b003a1e144448876803b00740bd8145069a3d724fac40f1bb1201e13f880693e7101c4f986c90d961b6439486691f6127ce1e8840709520fc422484530e09273639486cb0eb1264e08485ee92a702b42f7444f941a113c39249398636264a313c2eb1551016602c8626913b31bc0e28c4c913703e4548489996a62d1c0d48b369123408c1534889832a0cdc69b83051a8d21de0ca887690ff00f41ca4169833e3fec0ce84e5001a05a243bc3371a7d106e20d8e968a070f8c28146a987f61672330c5a30a460fb4051858d0d52198243ac563106320c45cd8b9704362e82436c03719d1218e4318c4f045631e2431c219042a3152428c29d029520d663f8219196920c64188c81043232da418c231043a31e2410cce319b6183c6564787841e31e23a0cb9b041a2e5a39fc4e90af91c3e371870f1902083465b470f844e084463c46e398ee324c10d8c8881df1b0c07746d7866a2a9a338c7250ce2391475b436d98ca31440d68b2286470cd455d831b06d9039e25980e70f0d0b6e16d83228d8f17bc00d801f01691a7e7e7858b1271115e173845720391a5619989108cc703c47364649951a2a1c3248a79023641a44a946498c920d7c546811f1501192654684bb0c22254c0138a808c5f36ec1e7461182721afc54340e98952101c0744607867e162c3174579867e0d2449345559f4a3e9a0b8c5230aaa095c0b8456b8d0e1a3473084d30dad12160f4854888f711ec209840514b911ee527840914910d4e2858574822f045c26043078dc61564045820485a303f42f742bb93ce046c49942b7804e2b4215ac831004e21d2154c5391109097e10e8cee84a728c44a08339144907ce1838253056a))) (q (ReplayFast.packedGroup 6 0xd8e0de8c6683970d8c1c2898d039607245a5438586c62d1c69c81cd1a850d8e1b18385036606d45b0438586c62d4c0dd8d8886c706c40dc81b716b50b6e5b181ad1a1d0aae2038894852f3ecc411429599ca0a542d285a919ad0a5664985a1192107ce0f98c730492318a0f9c24d048e320a0c9cc691912093465c415b997e327464081f318e1018e6708cd50b46337a010c3331dbd00760c3870a802b018c00a9047003a00840ad801509de13742fc86271da60fc20adc15b00420e1400e415ba0560052031c0630042046c00e4063803a0084075873a802b00540c9802100c6056c14a86310fa60eb43ce4295802a018c31984e70f9d018e031815b80420074075829680c70a5c031801502b61f4c0c982950f8e10a445b87c8852b007400a815b0fa611b401081930816131436c86c906c61f220adc06313d60a5a031c01d002a018c00a87d5004200740c980b50fa611b43e4839d210502d623e8ebc80c71f543e385451f0500860ad80150042018c20087d280c700840ad80b500c6059627a8e3480c702d4010801d00c61d5c23a87df02ca1f0414a8803070e12cc22385f105550a56078880282cb263c0ad40b59e52056a031c15b097203f405a816508fe018a0b2c15b016a406c07e8021097200740c987df0bfa263c62187b109020cf42c587e90e521b2c3ac87f2816b056c01080150fa612c427280fd097211fc25e84ef0c12132c09c80fd097211fc25e801f003605940b182bf016a02fc57e402182b60b6c7ec801d002a064c01082950f8e3b6c3db85ff1f961e721f7c4410546110a1e5c6670cdd0a561a6801f00363e6c05a8021069a3e6c04e83cb100e0fbc14a837c87df00841a688071f3602741e584bb0c660a141bc829585aa007423681930fca125c2fe86d90dba0a54368858b0c2a1de429d87a2879738d422f903a804300740c983ef004214f41a68f9b1c6a117c1e5852f08da139426e88070a8e0a141bc82d50bfa18543868ee321061fc21e5c38707120f1405f83ca804300842f88387081a01d2010c53d0eaa3b6c00e81930f7e17fc17084ab00421a3a1f7c0150a7a1f3a16dc2db002a1f140c9801d08da109426086d91d9e0fba212c4a90f910fbe2fe833d0f390b6e82387dd003a17f416d8192867b162c199862c85b71fc434a87ac82b700740ad876f08da064c25582db097e1b64767833d119d0f1e3a687b30daa1e8a1d4c4070952112c22984bf188a39f21cec6d90d9234ec3ce43639fa602843ce433d8b161d8216fc4a907dd0a5e00a873880c7263c621401d802a1f5c8238808802b00540318193052e204416f87731db61f0c3fb801d0f690b7e00a8297102204dc16f875f0fa20cf43da42df870e2cd44044297852e0054409819309d6139426e87f70aea159c2c98c86852f018c00a86310afe1d1a0d1c5fd08da15c200ac0630346005427386310afe01d200acfd9052e1d5c00a8297032617f450786790e5a181c3d84297802a2aec36c871a8347068c7ec801503260a5c16f86f50ead0b7e207836319b90a5e37a875c834700542738fd90bfa415c3aa401583460a5c00a42db880e1d9a14bc387166a1db200ac01503460a5c3a48761034617f423a801500c60bfc0c984eb003e139400d86070b160cfc05d859d0e5611a477182eb0ece0e0484186310edd0a5e03182850e61068e03181931fb23ca476d813909720bfc21c8c3f094e12cc7b3880303460cec3df41a38bfa1c14010c4070fe1007619d80e8802b0bfc21c8015096a12c41d4815b002b064c00a876f0ee211b42c288cf0e563b8c8418766802b018c00f801b0c6600540b3837f016a1374275857505fe00842778edb052e007c13c82070f1635a200ac4eb0972018c76d801d05b6139400d81a3002a310c2c9805b02c20dc40aa42db89ca007426e8547002a13bc319903b0bf2208200ed069002a018c17a8edb09d60bfc01084ef052e0e1c2798389003e137431985f9070227e413f8891040a10c41e2887d1b85005603182ff0326007c00d845f0bde1b8404e80b50f2e0c84275801f040e3b6c00a84dd0aea3b940c88091003a27ec4f9879482b7139c3b6406385b610941e3839d02b6064c27584e50a66126c16f85930c76018a16fd02d05be1cc224dc0270fe640b439e42db884a0f1c0ad82db0f8240b439a42db873a126c16d87ff0d5514ce3a2902d101d125e7d887f0884b126c212839c878f126c1ce83c7084b11b41948532878f0e740ad849b084a0f1c3ab8497070e3dd43bf82e71d52099c3d84497884a056c1e38742884b056c50386d50e850f1e36683c6881b11e47ab43c7870e00541c4801b08fa125c21283c6873b056c29e8808870b009c3f9415b82b612d417f843909620ea425d839d070a1dc440980270fe90e1624d8193081a1fac1c287290d961c8c3fb440d8326150c3b2840d1e0e1d9a2a1c4eb073a13942c985450a86064c29a858519b1150e25d80270fc50e7624d815b073a139c3a384b109de0bfc275861d13c6046c3b6439d885612d417f8439096230fc7538139101203ac3b6415b8936064c0ad87eb0fd211b476c872b1dc6420c3f1415b873a150c0c9846b21061b643648fd3013a3b3c25483d10816126c2f9815b1e661f0a0adc15b13261dca0adc13702b61ed21f8c38707e21efa2f9c46b19f6420a2a1c193073a) (q (ReplayFast.packedGroup 6 0xe4e1e8839284a309445594393880a0e4a21bc05f05c62c92218c58b139a3f52206c58b07521a521e5c03f07910d3e1fd801483cf159c0f3432d85da1142187c329066a257a178c333065224fa131c2630dc50b1e19982c685970cbc1948a6e859308bc5cd425184a21b5a163c35f065e3f5c49e42a58666236a0f7c9ff112d07b64cd8c9683cf10542dc41bf8ace16da0dec2691b6506e64058430825309e41a782eb06f10236194831b011903ce2fe89b681c711b42fe83490e41016602c80e312ee06e457081bd120e3b6c53e8605095601d472d832101fa06e457087f10fde04a406d895301e61c120dec1bd153a038c4bb8edb14fa0cec30281b9020a2b820dec1b915c22b940718977131e29f40df85f481c73f640dc8ae115ca241c0de875280b32af403a80e312ee016452a41b983723ca44bb41bf868a29520dcc1b91fb2241a0dccae501c62af403a89eb00ea06fc7c28ad30372274429d86fa837f06e44e880e3157a18c45728ae308ea0ba429b875b037b0d2452a41b981ee038c55e8ae51cea2a7423a807509620bc44cc8a7d01ae0b8479241298fe21fbc235846f15a6036c48340f3865a2b4a071cae507ea01d2046c553095611bc07186a30e421b6436d86010c063b3c75c862b0c4a13fc2a8812880b301642c085870b162b8c25b8ade80b31fc43f780590e563b8c7948ae1011a1a8c483846b01b62b4a046c0590e563b8c51a40599d9a18ac53e83210cbd00363528477095e0fbc35284af1e3601647da81bd06ee09e4006866a80af015c0468d1504622ed2046c22d045e2f9a02bcbf91a5a08ac6fa400d8af63a9c21084af0d4a10dc25a800f001a015c048808d03fe1344252830f01e5015e2a681b90cdd00360068477086e12d402b81a10a5a0b1c079c0f3054906f635284af1e36016423b8437096a421438980c503ce06fc0de82eb00ad06fe12281ed047906f62a6857b081a08443378a15037e2d6c5b081bd1679079e2578477210a1c4c3528f1b00b215340e085bb03ce09140f6c73713bd079e2bd83ca82ab0d3c1e74059895e3c6c1eb8ea7084211dc352827f05ea07bc1f78dbf02aa1abc24d803d09ae136422085931fbe02fc0f686270e6e1fb438084bb0af60804108805903ce24dc6608471191507b613f906482ab0fbc2fb860b03d9016623b8437096a12ec2cc81e702aa0b24165805887df39dc1f745f3804e24ca227c9e907a2113a2ddcd61047a19ba2c6c591124115e62088fcc8ae300d4063411788de045a25bc0ad08460ff425b84a114d50c6624a83188a8f17fc6ec4545808a14847c645078a0e36644e98bd88a1b0e2c28645438922125404745078a0e35dc1128bce8a7b0e241c583f9002914ce1c4838b002a108c291c3f910a63cbc1fd450f9eb60642286c389042e0052283c20f041a2fb2280c0c5002e003c19bc42900f5085e21183fa8423084410b425f88da12fa10bc337042e08bc12f42179756085c5e044f5856232620dcc1b9113a319a0dcc1b9194e06ac62d41b9835e06e462944f39d4a01d2277c5fb0dd913967ec827904ea205c13a827909ca212c2778f29105113be13a827909ca139e4278027108d139613c8275107e09ec273882900ea411c421884709ca24aa273c27904ea20fc13d884d1db6211c2728841095220f2272c84d082a211a269c5791fc5131614c814a837f06fc0e181c91a0106fe6c481bf1a1512f631a84ce868712ac58484151d290cde1088d6481bb3b3c77180dc8063253401884bd066e0d0c4ab44bd9406253a25cc4971cc60b8c16b88ea893740c471586ae871f1404017838e892f125c45f8e63118d125e24b89ad05c2272a24bc2d91cc626d2240c333066a250a23fc4fd038e38b2099c025026507560ea8e8288e309241288c7b0e2e3032234c4151c2a3e02167c2cf16911106287850d08810b3e1678d4c88af145c7d142cf838e339a125c2ff0b3506d60da82cf04950fde1fb8fdc88a7141c0c2444b89a63dda223c2491fd5110e24e848f02a1092e290824a8873142c2e78548878f172431a42238a463fa4434858c842308441108229041e33da108c211176e082c5e642118422088c5d4438789ae13642ca4385831e090a059c43720fd006e00d801f01650bee76a85ba84b7022405940ff802a03fc12d84230e65096e00a838907160fe42c0825b0f620bec25587b508da3bfc46742fb8e661ed412d87b101fe12ac00a838b07120fe42c0859f119e1cac7718ec3078e10443d2425b8f5a005407f87b507120e2c20f83f90b02233c3938efb0da20e1c3849031202a0bec31885f101ae1d3422b879e81ff03fc1eb873281ff1ecc00a838b09d60e2427287b10e6603fc3cf8595084a0fe404e80ad083a1d843d18ab310dd03fe39984e509d600541c5838901fe107481340ff89ca13ac3d987b10f4600543998389071616541fc87a501fe1b6476784a9084a030412d87611d8e3c7c3cd879d06960e1212dc733002a02b42124253866a1a02043c25b010d00c64a68252801700c400543df8a020f7a054c0670151074e01b81d283bb07748044425954600521ebd02f0029023604683d6881b1b942708e30881703e4719440184ea3fe21f8c41708e101a60068068875b11bc73d439d81e239ba1c2c63306fd0db6259839886c70db41c2836318990e160d981b11131) (ReplayFast.packedGroup 6 0x376c0b3837300b606f408f80588c03017c2ffd06900e9017e175805e898326f45368926823b14dc446405f986e034408e805f00ea09e40a5829d206e08f457685590981017e03a814b053a40dc13c823d0ab20474068805f150a13062588c2880bf01d417b814b01ae047417a82d5098217fc497847512fe26043668537120625bc02c805f082619122ffc11d0e01130638088ae8973009c435411d85ee034416a84b9098209e40a5829d206e08f42ac80d7023a23ac5368954823b035c2ff84c109761c1c7b48601116a184436e8efb023a017438b80c48c23262405889788c03035c71e89188bff23d4536895e898312ac25d870709821b6405c887110ce2be441d44b985ee0bd406882d500ea09e40a58dbb0626035c07084b912a2151e53688e6897318043088e3d0bfe12ac4c0892f0eda14dc3a58547097225ea308c5ff0956245c46187550a6e1d2c2a3890f0973100c25c460192b2159653688ee89ff256c5578027153d05960d3856481c705940718e0509fd1296769864883531abc59840d1a05603420b2c0e3168606a45a740e396ba381468240d1894a038c0b280d0894b0bac17a8fa70966038c16a834d12fe0eb630884a50e022a2a1a6c601126105ae40a8ec71031038e1a680e305ea3b6c83480d108e203fc3bd873502d61d1a1a6c0e3203641a43aa80d1869a03440a540e385d6038a0cad0590759038e07182d5032a052c82380d714da25420cac2f501c60b540a5904701ae0654536892e832b1cfc53681948e7f29b40b58944832b05dc4a540e385ea0b5417b819511aa22a407188ea832b06544638ed3114906560ca88b5094a23720cac46d1da6065239ec11f121505de44d834502ed129607d84a51d8d05ae44d834502d51096416802710c1006e00d84248e772c9c597861f1655111623780f7088a3b0a226c46f01ee113476146ff85d60d2c37f45658a76159239cc2291b2506564548195114d06f629b81bc82f705ec76241f383e63ba2154c84505511cde2d08da88e672c5c5ef81cf17f51cc637c81e68ae713640c785730fd91c8e5fd8bdf0c1e300a38ecf9311d5138e27184e920ca17343f644af90e23ccc433434f869e2eba086c2e302190fbe25783ee8a3f13e428f409b80a2026a2a2c1bb0a8904ce0dd8132867b17f419e41eb83d62a2a06ec71501ba1c7219fc329067d1bee2f786fb02cd1c8608e8efd097d1c4e43a8cde865f0cbc32446f3835e2d3a178c6f311190136026807a85cb0cd4178410d821a0b9416e8a7a8e17272c07589288e1322b407588fe8e03009c02c42b5856a21e219fc341067d1bf672f88ae8df704241aa46f58236247a379c8a3004e20e2376c5bf0a790cfe19f89408dc7027453246d59dce2f42363c4ad00b11af617284968bef17dc45644919cbe2562089c4b10226132a1ffc3ff07fa116c24884ca8d6b2bdc52246af910a017c41345bb8b7620521efc029038e0ed480083de8d2f0eac2a546738ce61a5a356c4d70d590aae155889e8d5b13842be46a98ab208e428b850e8d4b020c32646979bde2d9c1d98de68283083c5f24103820605021a7c38907160d3a317c0171e9508061a58200842b34446b7821517c109be4318b9a845f08bc5f64249849209bc34d86970cfe1a34317469589ae136480581a08d1f0824101404f8096013a345c001032d1a260228d02887b3e9c21e468193223e9a21ecd790879156e29285990b2a0e1c2ad86fd1d0d19ce3398de9076a2d92339c3af07622da2334c6691a2a2ce40e78d088cd319a40e181c516d119a66e481c716bd0b3e33482ce8ce330bc5c6822f182d19ae1178be08cd319a40d781bb167119a668a8b69035a353223bcdf11a2608bc5f243ef88ee0fba2aec55d1ca61e2410345618a4a3a7a05dc017001e01ea05ac2930bdd026e0448161017502667ed855d0ac21aa2001c0990006026a03ecd1b016a01f2111c55104451986320865e82e31a340b8465f849a3f821cbc3ab072d04960928fbe8c9b00a47f883de8c5f111c0018e2c8307060c03045c1966602c20a4c5c102910aae155888c8a3f168428f462d804a1896746864d1fed04be11a8089025d188e28b823b10d9025604180948c3b00bc1f08f0b0135105e20b841511050c2624883088c2b04940a54095875e0252219c0c3086502561f084fb0129105e446841710f5184e31189608c23295c0138a66813f027c4e48acd04d22902305c6871cfd18266ee8df88c0f104c4454601903e2792050c8590142221a2fcc02711150ade15b8ac08bef23dc01388fe8b77200441345b78ab2158404582068b272c247a6807e8b1712b431243db87b6190a2c2c58512d60ca44ae4585866a0d04549456d826e19ca2b4c9091162009c48e415b90ea056a2a9ca9501d6255a296c875196d08861108c548a332f6c68482151ad50b2665b82c918a90a2e104828a8a1b2f6c684822f1b9513fe0d98cec89b7136c39f44d18ad215b456044b9862a032a227cfe506f91026204844e896f161c2c28a3c894b1c9c35086f289370d343e6447f8a96178a238c015015a1434212446b813a0e6a228c4090a31011e12e804688030d7c25c43df805211fa1c7c3e7071d0ede01583de83133ebc0c440d1876e03420a2c2f50801011e023814488830d04338422387da0974111433d8b16273419e4405922a))))) (q (q (q (ReplayFast.packedGroup 6 0x66450e870d1dc63eb40b5840f142602a450c40e99fb223446dd87930f1e11b425581a912760f3c2fe89f106421c1402c80e908063e7450c41a98be212ac76186d91d9e3b4c4fe862720662802054cdbb0f261e3c3c4841d0e361b74368819901523e74011893b01aa3b4c4fe419988da12ec13f82850cde28744f8890313fa1bfc76d8fd9140224ec4c588d082d715e402c412584c20494094415f82f207f20accb7f035a35720a9cd871b72388c2d98e1c828b04c46d28daf0b4636c2098c1310b5a169c6da41318e6e369a094ce130b5616c470f41258b5216cc70c411d83762e9a08ccb171776071c5fd410b82162e2c1188c18821708b41158b8e81ef03dc116822b174103de5c9823118b902861188db680fb2e645cd821f1725016e4318fbd04dd006e03e801b00b641f41908fd9021609e40a580f10e0e035c18980e11b7603dc09480a115da042c00d8fd901ee04a403e805b04f236ec0a580e101e20c4c06b870720fa0c84050870102d5028636381190142049208cc9190d8e046207bc11d00fa006c02d814b04f20c4c1c080f11fb2042c07b812795da1c044bf411d803601f40a580f10d8e016c83e83211fb2042c13c83810e0e035c18980e11b760474050812501ef1b0c07b8471103a09ec05285010c8d04964c186c70bfa1c1402c876d0806101c323831512f504763638fd9023a23743af890d1ede1c144888403079a244a08ec6c71fb204662fe870500b21d5420184070c31037625580dd0c41042e03e805b119503de00d805b0935034639e891e80fb006c13c805b00fa0e0409c8151096218ca050c46f02b23b0c07b81190db2017405c86e3018901f600d827900b60e040a5837906260c8403e80d10142003436683d7096235e40a88fd91b76207424e84a106d60d74085811d024a252c4ba8979086225f2092c125096a0314067809d00aa131c2778466824b12d402480cb098e1c442fd86290e56355448c411d954228dc54d84311549034600d80a1001a12c40a884a104f20f5c0a583131af220741b5813109761c0402c86c712f610244c040a1803609e402d8e8080fb006c13c805b20563a02034c4171102181c44f401b824e3b6c03e805b11961ddc05088151b76035400d84b11af21cbc0d48023105213940c3819900d235cc1e18dbf00e9028603e805b1196054c050826104ea139425880d1114621744478f0f0b0e1ca436586f91a7606fc44b90430551034625d802708ea0ba408e81bd10b1028603e805b06f20c840938f0d02a603dc6dd8777119612c425d80d1026e0284451885d111e049478785870ace410c39488850df2104c2dc85b504d214bc0a2884e814304dc07b84b10976009c23a8f2d111a1cac33b815f0142410c43d853503ae26bc03a415380fa049c3bb84bb1db616ea03ec15300fa049c76d883a82a7054c03e88a082a712ac03e81271e3e21c41a5815301e201d20b5cedb12fd01f60938edb02d601f20bbc8f31e3e22ca093c5ff02ee049c25d842510cd049e2ff805b02ee232c25d82ad024e16ec17882b9111e12bc25685670e4a3ae431085f10c2e01d215cc2e108ea016c8398f7310aa1392093c17700b6049c03a42ada05605da14bcd45169e070c676417780ea41a40bb88a109e605dc4138a39107505de03a906902d621940b5807500b60a5c0bb8f2d0e4e03c42054297852e05ae02d85f5064205aa14bc4f3104509ee2b9818709c60ab42ec88c483df15b480341eb83562d0a0d4c83b107220ac2fe82e908ea14dc2c381a8837b0d243ad41a99eda233a0bbc345068e251a0b5c44f06f1049644788a303de217207cc4a900b1034625c887080fb17e441b405b81a2016c13d807d01f2052c36182f705ea36ec14e8f790c8e0cdc06240f98bfe01f617a82eb05aa034402d816b05ee27ac03e814b01ae049413d80f1069a1c1c363817701f105ae03e805b01a20bd417b82eb02d612ec3188fb509ce24ba0b5c16b114a2494493893108de3f9c7ca416b904a12ac78f89ab0c7e22f203ec2eb00fa052c06b805b13d609ec06882d505ee03c438386c702d625644bf80f9915e254407c833b0c0a3cc4382872708063bec7a0416b80b601f417b814b01e21b1c4f5870701ae034416a816b075a05de2a383390c0a3cc482e872b080619dc323809d1acd05ae2b284fe81f718c47da407d80b609ec17582f702ee034407d883b034e3fcc0f5839f0c6201f40d440fb85d60bdc07d882d102a3d4c7a885f10a7601d43318479106503ee09b82eb10be365c17582f70c620dcc2fc85fd05aa11b43e8881902d61d6c07d872700ea1a841ce8fc1057105de17582f701a205dc43884b9105d05de40d846f0d461b6476788710bfa20bc42f8628824b130445e405f895611bc390405b80be3ca40de805f20d20bd44f0805f05ee06f402d847b123e05dc534405b80be0bdc17a9069037a3b6c0688601052e09e40a586c306fe067414e805b206e038c7bc823d04d21c640928c250aba34f412e8db8852f1b1c3838edb01a221c414b886702ee217214bc91d052e1c747b787048c03017c068837306ee059c0a5829d1ef106f602f8f2900be06f427280d120d20bd4363860102960a747bc81670196016c20189bb03462772300c05f05ea41a442481bd80be3ca40d3805f01a20d7c834860104f2052c14e90371ef2) (ReplayFast.packedGroup 6 0x256209bc1f70336016425d8137004e0b9414f88aa85cb3b643928eb909760164013842b1d4e12c4245876b02960bac0948d7900920aa209bc1f708563a9c4c1805903ee10ac3668ea720aa2aac18d84ad026e11046588afb19660f6432141f783360164172835710e20d7402c82e51576110409b87150d4e12b418d8323086a162c18582610be2158c0fb861701fe27646588afb07b50d7602c819b05ca20ec1abc4bb004e17f41ab88ab095a0c6c37e8eb486af0b9c49c829f8976009c24883d483372c140cd85d30bbe17fc752835f0eee00c41ab8361053e330c657861f197d0a7e848829f19fa0d7218cc49306310f562fe86d51e59016661b8058821b1af42008497021a23fa1e7c18704890f362f585d887872db45c3861f17050eb6024801e84430fe422d86ce82ef05dc11c847e80fb0eb403e822504410eb603e8c89045631421d1c0e101da007a1cfcbf5044e2f4a0bbc51702ed0e6e05c86d90cea1b2c841844907350dee1bd85ab0b62389a1bdce1b0b4a3872179ca11016e0f5420d862e8573349c1d98b40854b3fc47164145806a40947df412984fa033a092c145024a16bc09441778a22178a080c4fb07661512068c0a50a85003600681390d7e245a006c8b30dea23f400684bb01a1036e1568177100a245c08082a513023b6c564807501b6254c15c8aee854b12ec3198aef02362b241798a890be905de4ca84ab097603c4319891f02ee23f415285f482ef3b6c1bd8176841312ec1564011841200421cec20909b5057e1048f7c811b057c046438b9ef2023200dc01b01190e2610486ac870b082434a4201841208021bfc209161505261048148865b0cb40464121841204821bcc2090a1d0c1e104830686e70e14046401d803a02320b4c16901190d763f6808c869708246244347841222421a2c68501190cf6104855e83130624046433b84123cba146c20905190ce610486e6866f0824581432b8412401218ac20915e90c4e1048fb68623082442942f78412399217ac20920810bc61048e3085d7191c04642dd841239a2147c209051d08ee11d808c847308e40464235846a023211bc2370119061e0c3808c832308240c8428784120a1a144c209051107fe10481fe84fb09f404642db841215ea164c2090af908161048204848b0914046418f831e023211ec23d011909de13b808c83f707ec04642b995ae0164531833d15d10ab600680d50c6a0ab415c8fb515dd0ae60758fb51e522602156c635023f3ed403a400d81aa003406a88a3111a009c794883881ab0354573835f023e2bc206acacd1fb2246c06a8985055a2ab403f86790e5a3b6457842ada08e2baa06ac89f02720ab40468acd101a1b0c0a5815105520354052854303f62ab2156cacd063e02c2155c291054d05c65cc8227174102a63438170802b005405440ef802a03ba0afc01502bd02be00a80ae8553005440e40b5802a02d20b4c01502d10a5e00a8fa08527005418a4189802a062206dc01501b5051e00a8146850b00541e7427b802a393213cc0151c9d008e00a8022801b00344f58aef1e5227ac00684bb00b2009c4c042758be62752137c29b062105960b28a9b0a722ac2108c477042208b41188bb284c708b41188bac84870eac2a4423f802a0a4c37041eb8902184a0dbc29705b606dc0f5422f845e34645dd82311a6508be11f822f1bf508fe116823e848303dc81f805a847f08ac5ff42119a5208ac5fa40f781ee0b22101ccb304622e720fec3b30265079e155889303ce103c44541e79126221a0ebc875199d05ae0bc81750626358404640ff847e0844046406b89ae165a00fc01502f23d22008c8c500d600440c84015986e005400f80ff1f1201d207fc01f002a03fc0eb841f0dd903fe0b5835f0c6a03fc00a801f083e14f42588075087a362a07fc16b003e137400a838b09d60e24046857d03ae107c291853d0b92098c07f41d78d6205ae0b5801f00b20f5c3a3801f0976009c794876c82d705ac3ee401f803e1f7407f8809100611b40dfc6a3037b1b6476781a986663cb20ccc5c103cd007e00d84eb09ba05ac2bb86330f16006c04684eb003e2ffc6fd8219040636020b5c075003614cc14284eb09ba15f407c41558b9203e2087c3af16e103e63878241011902461218091011903a6074893f066a28c2074c3490666255a06ac31b016318e465d40a99b761b0c08480d50745023661b808d143602a4794893a815302c4046c08d01d224ec4c789fd0152043c4f8832b0c0a03e408288d0811b280407c88d10f1a1e44054808d021d02a603a80a901f301d4074893b05a202743c9878f01b602b4509805901f2101450c40e9943e3d143a98fd911a102c63808a1e815323440548a1308e636ec3c9878f01f2016420884bf0db23b3c058893b079e05541908f3113f902c607c8f1f0c7e28044cb89fc81531b3450d80591e32234405880a9143203a4214819881d31b3450d846f1432420c0b580ce81531b3450d80a9143d02c63668a1b1e322344237805901f236ec3c9878f00ba019c039866f016203a450c841d1f3a1e2449d8023088a035416e89fc81d301643668a1b1e32234423780730cde420c36e86d1143e03a41748f2a83330b7c50e40b18d9a286c14280bd143a0c240589045143205ae1428a1d13e2162413087310dbd03a623680e9050a)) (q (ReplayFast.packedGroup 6 0x3e9a13fcd8f062a09fa16bc2d705ca1ce45f242e584620e7a16bccb71b4e08945fa42b585c60b5c47240fb8a4219fc320868b0d8101d615a80fb00e90b4e7ec810c8577339c6a78d4b177a1544281408780d218d2000ce510d22196c04183ed0126000404342b786f208d2156c0690701025e126809704e20014330869a843f3eec1bb821f044a2eca02dc05b045d022e24a849d027e022a152c2dd01ed0a5e2ed822e852b1444200423d946628fc46c8a2b0a5629820cbc045048e112c0cb4129810a04a2114cb831c2238840808d5e843b020c10ac02d054908061ae823a82470ce410040a1824602820fbcdbb0509043e0878b291bfe0ecc701410f821e2dbc1da8e00821f0ec408741d39ac608645e941cf839e074c112821918ed074e3c38c88839f1d045cc4069803601a402d817182e232dc6498225174105c60e7823102e1073e64482291735072e5a8821d162505de0998b3e82cb05942d685a71a61059669485a11a5504ee09c80b50a860542094c0250125048e0918229044a37ea091cbff044e2fb2026c37b1b6e36e42d18dac806312c425a8fa702a21274251804d02ca0f6425a84b11f4e054424e84a3009a05940c384b11f4e3ca40a8849d009a05ac13d81290062031402984b5094605940a58e5d053a15340e584b11cba15347ec83590c6a134c0918e08806301340b584b102a209ec09484b51f4e1274251816502760c241b5814b1cba3ca47ec84bb03a60fbc14d829d06b20ab42cc837106c200c425b8d7b1bc60b946e04129885604a402482ea827712d42588fa702a21274251804d02ca05ac09d8d791cba081c21e84e1039e10ac094829702ed073e2588d791f4e081c27084d9096a054424e84a3009a059411c8e5d039e0d142a441cf89623e9c25a8151093a128c0268165087a08e425d82950559059611e85b70335013613e8dbb009a137c0ba817909da15d4048404d809a12c40a8827b02ca0c241b5827d0b323ca42588fa706b2052c14e82771cba3f6425d84bd0e32030c06084390c6a09d410a8b7503ed0596184836b04fa12c47d3814b05420a746bc8e5d0122081c26c84e1090a12c42cc84bb055a3ca47d383590c6a09d44b98e0b0c3e3792026c4b104fa09dc7d3814b009a08ec15184bd01863ca431a84b11cba153466d84b11cba3f6425d8123078605940e78dce82470aec385404d89623974184815104f60dac13e827702963ca47d38fd909761534218804d0246030c367845d05a505962a78165086a0c6c15b444187da0974529443582ca14e429b831b15710b4e1ac82ad0b3209d4169810d1bae374c2d38dd0886312c472e8fa71e52054413b827d0a9a0c2413d836b09760d64156859904ea33044d18b3b194509d619f80e883ef07dc385827513ae270446389e70b2624d213ac0eb04ea162449142bb8a9e046c15d89d71382164c46342159a3e381c5f88b730d4a30ca100c20104290dc6739837086ef0ddc5e943cb986e01d201bc0370795081626c8204884b0c7c4e542b58bfe12ec08f82b48423177c2ea82108837377c1188bde882f071c0d78b4c881f2d340d78b7a88172ef45f5822317d109fe13f840b046208b45d8440b8cd63442109c2130a3110266978ced03762d0a10dcceb1a5a06ec59f415b8812056c10e82311ad5056e5e1821b02b510266b68bdd0432372a1e3c3b30dd61944344439d843232121bece290c1e38821b8c63509990d760f0828885cb0c14547426f8a220b92109c26f04320f1a100c40919ea08ac109405b80b6156400d835d06e20df41ce82c90a2608021bec40b00d20df41b8c05b00360ce4205837106eb1314340420184020dd2205c01b00fa0d7602d855906ba006a02dc05b0036102c2078219041e3222207c05b1732006c205820d1735102e5cb805b003631dc1128c7880b7006c02d851708020a0416d41e983d2093a204c2150432084a1d2c4ed0591084e10a8bc704262ec21bbcd93045633fa1bac2a7061a23120a0cd710282364a027c0670906013a19ec3fb07fa0e942e4859480b7016c00d426f867a2f6a034c069003609bc16d4069803601a407b427f9a3a2fbc1158de084df01a400d81ff8baa03da0dcc26300ae07140e78b0f0cd208c459f406986ea01a42ea840900360a040dc415b9b9608745ed4069a102052c13f81d106ea0ddc0ff806906ea09bc1ba8069003609fc0e8829b02b51026418801a84ff01a400d8405106101a61ba801b00d209fc0dcc31502960a6c34040698dde0dd400d81e702960cec14d868106260bd40dc80690406079c17a833b062601a40dc8cce83cf12c40f38a0883ff0a6c16641e79f4e04f40ff40698806079c7208068880b145c200c3d903210f6e63e8cb304263162008c20509b213a400843d98076052a159c2b309e90f5e28b803b03210f561ea8bcb046235fa1eac21b04322fe2131c2630a190f1e6788bc3045635aa1afc55906bb145c164426384c62f741158d0c867b2f0c1098bac81170cec19e808b03fd042e0858670814336640508bd886af17742e7819a868f12a4261432386ea0f1a080c02b02010c2e019877c8403080400d42499ac208f2105c20b04910b960bd8346853f145c28885e0848b04fc18b41f7925a276c01389ce823f04dc2bf811e8337199c122413789623e9c79481f708563a9c09b83350652) (q (ReplayFast.packedGroup 6 0x87469a413d941204f40a2c15b079504f609f813d0296057c1ec83d70322081407c4105828a0412179cb6b1bd60ecc6fb425b969235241d98d4c84430f2433980b083cf10a405841d786123bb20e5c3b3016106c61938cc482ab066c4ef8248825f0e84058412b88fa02c2053c30101d101d61b381b1062d003e007807503ce056a007c00f02560242007c4b10256029c097800f1fb217fc7ac81cb1d760124179825b02a9072e097800f0bfe41447ec8a051cee02c409785ff014e107c7d38220825f056c097800f014e04ac20f823d050602f416e8ebb099602c422d81cb07a60bc2097c00f014e04ac20f823d050e077c75d841f0256029c007823d050e077c22184b5016239dc09781cb8ce6075c1ea83af076a072c5bb423d8bc60c4407c400f801e01d420f80ca8037006c11e42d380360b4a100c01b0401109600d8424821b006c086433f80360cfa074c01b01d1106e00d86fa882f006c384440d80361ad2203c01b0bed0ffe00d900c87f3006c2c243f58036154a04fc01b013d0fbe00d84d087db006c25e416d803605b21e1c01b090d0e9e00d89c8850f006c14343a58036270a1cfc01b12c50e7600d8ac28703006c55f437d80362b121bdc01b14790de600d89c486ef006c4b2437180362a3a1b7c01b11f10dae00d8ac686bb006c565435b803624a21acc01b138d0d5e00d88f686ab006c47f434f803622fa19ec01b11d90cce00d863a864f006c1ac4319803628ea18bc01b133d0c4e00d8a3e860f006c52042fd8036235a175c01b12d90a3600d8968848b006c4b5414f8036259a089c01b1281041e00d82fc819b006c1ad40ab803629ea04cc01b15a101e600d8ace8063006c564400f801e107c0188079046a006c089824480f3006c20f800f0062110c25a8113027e0a3418b4031893e186c1fd833d0991003e007841f006217242674031883e0ffa007c01b014e107c09585e30b1e164407c8099040e0c4c1d383a1001e02c473b80ab1fb200c403c82208157041c03a40a780ea029c8218511083e16342a5828303ca0332053c41f014e171426740a780ea107c05580a70996116c1fc84a102ea053a13ac01b062d088600d835904ea043a095c41f025616fc20f830904410b3e1ce8ba4845b1c8c118837c823b015c167811d045a105a08ec2cf00ae086c118811d161d053e154814e811f008c0a381fb011d0ad600d8636855b0f24058428b803618f428380a11f8e285a133ccdb19aa0ebc6654137803604da10bd089033506fe0c381f4820b18242e9867281d7006c52240e78a2e15d206fc567196d02c606f902b0161037e08280b101d6039c06f8add037e241451a86d91d9e085a082c0b101d6047c06f8104816302c4794801b0162099c31a8fb512de03ac08d828b197502c607580df01620a2e075831b153502c600d80b104cf006c075811f01be18dc1938a9a84c7006c1aa40eb803603ac2598ab481d73c9c00d88730036258400d80eb157107ae00d80ad03d61bea10bc02114a106fe09f8ec915b2037e0df83f501bd06fe073846d037e215a0f5c0ad0846254c2318dbb042e0d3c24f88fa820b411c56c40e781ce04144b841b986362c241358530820b006c4408ab707ea2b6a077c01b0515037e0dc80df12e217d400d81ea81bf06e406f80e78fce03ba06fc1b901be41a448085fd020a0ccc52540df81ce037c56a4213803602c2077cad501de22020dcc1b91e5225ba09bc1370c6906e600d811f0c6a3ed20dbc31f0cd9065600d80ea828b17342e7814482f72d941f38b10828b37b45b683b11be5006600d899d0636267a008c01b1fb20bf461b801b028a006400881451fb20ab44a88a8511ce12ac17184d50329006618c894e8023004461b8013803629d2008c14b0026005c25884b5186e28247d384430946056c00c801104260c1c131415b803600c2008c2a307ae00440ad40199fb20ab417188e680273f643668013141236ec13d401380360ab400c80130f721d3c3dd807b086d05160a284df09e226e42ec817a828b006c0db8f27094e052c18486c31fb23efc7768f2901ae03bc0a28a75033a0ab40dc805d1a82373c15a8117145a099c6c280bd1e12309c12e8dcc856b23a447188d511ca101c1338dc7018636120dcc2ad056a0b8c47488e3081a23520a2c01b1fb2043400d81b706121b0c7ec814b1f7e3bb4794805d01ae04e40a28a7714e229cc470846f080e420c02f86d901ea1154364846b02c505160db8f27094e052c02e80d71fb20d5c08b83090d863f647df8eed1e5200d40dc831f0c92051415480a505d50d5e79386c306360c7c15488df03f603420dcc6c314fe28b4541831b063e1144537809d055207ec09d41b780361b0c1568f29068a031c062835d0372067431c81b68513006c14441b984fa0d5c2eb81b886bb006c1a280c5018e3f641ec813b0d5208d414485df021a0ada1a2c14b06731b0c02d4253866a094a18cc0eb14f5094e129836e855b006c15689b3136a21040758f2912490ab600d89ad055a249408d89b4855b006c4da846d0bfa0c6445d82fd021a28d475782ac863338ec72d42ad9e561c0c4d842819f16147a10cc4df074901a6249904880b70294154401b80d2006c02d885100d20ab465d801b174a08c410c8cdf0502321215bc41b1b9d0a0628b8fc70ab20a0415b42e58632) (ReplayFast.packedGroup 6 0x8bc13e407b84fa01ec14186a9011733cc65d407b827e015413e828300f60f5c0a6827480f733e413e407585ba0dfc08782ac80af0cfc07440558d86052c02a80a500ae01860ba82a880af015c02a814b0d86017e1d1809080af0154052814b0d860144154405584fa0a0c02b840500a9015e14185ef0212052c13e80570bbe08bc14e82d3056d015e13e82830bde031c16886c3029615c403d80f708c6117c16e832b078901562eb80c7017a175c2ea827d0506015422f846301fa33e42ac81210176195c1644055a07a0902028c4df09da05ac10c827d0ae9013e1c482190592156413c402b9b3e0ecc6d2401b803600ac16d401b803603da015c01b00ae00ac02785df045d013e00d802b00ae013c14b82208057013c02880568037013c02b801b005601462eb85d1044100ae00d804f00ae026c015822103c21012015c40300ae09840be801b0ac6014411986930dee2c9c0458bbd008a013c5f1802b01822e3402a8be700ea0ecc0dd80610c961a1c7f485b880a3015c593808b00360144100804f00ae088428b80ef018230ac6168c1d203e05240fe8c1f04ae30c2028cb270036145c045804f00a2027c110805f029231a4053825d04aa35d2053c1330259017e027805e80ab080402b40519f8e006e593808b009e006c02b8cb70442014465d805f00aa2f8c6a48de901de06ec0228025016210741408f091bd5015605880ef0182107402a838f0d76194c0538c2d183a06ec34440a7871e1aec3298d17034e0a2202ac02b171a2f9c5de804303760a047848bea80a3013c00d822100ae172c2ef8cb701162c9c02a80511bda37e45f68d511bfa0f1c28f401b80ae006c04fc07700ad022e02b83b90a5a015c0e8804f05120cdc2eb822080ef0784144404f8796015c03b828305ba025c048822f0bb6022c04f811d009d022e03b805705060b7404b809106762bcc04580690165027e1478385073101de03b803d029501de61b80770729025e61b8096813703bc02b40979cce052a03bccbb0d9a0cca02bc171039e0b6c03b83cb00ae025c21480b1142e39dc082409781920c442f2405780ee0f2c2e9805680ef0f2c1a580c90ab2173c285839080bf2c9c65a83b31961013e02785d3196e171c2ef819b00be0f2c2cf84291cee02c412d82f300ee2d545888b6502f600bc04b4077808a01dc6ca81011b2101de126860b0cbd01d65f1810117cd017e02785d30bbe05c202bc0c9069608f2027c205009e0f2a02acdf916da06ec6a84051875639dc304404f850609f411082dd0b3e17242ea80910422015c579808b009e0bc40a5815109b200f41b6404f996e0aec27c804f02160ed420580250a89013e5a48b6b16ce088c58d401b8bb632ea00cc19b0a260552008c01b0296004401a816b01c2039400c8049075a4254154824902d2029414d805102e611641fa4019879600440a5801901ca03c400d805d027a035c02881730d8e013a028c13d0569013e20b814f032a113403c401982960394078801b002200d402e813d01ae05ac1848139016a058c0b381511c92036405d80f502120c8425380cb080610a41458333021a07ec00c8d8c8097032c1e5401b8022052c01a80e1053a09241d6801b002e012c0cd8559053204f4103868102da3e9c247814b05321a0407884990c2a0afc02783ca803700440a5803501c20a7412483ad03360a6430a813d02d60c2403b807b0552032c040842902aa0b6c27b808f020e0ccc00a8327174a3ff46838d21014e346200cc09f0036006408b800d069e23040dc88bc803309a402f800c80230044062816b02960ce41e54011802203140b5814b01c203b414983ca80230044028837500a23e9c259848f091a0044062813d02960384072829d01da05a40cd807d003e39ac04d90130082015405b80cf020e0afc00c846701c62cc46308ccb09060eac3064051802203140a5829d02bd00662e98332802300640a5801102d201440cd82a3195232ac30f8ca0803301d400c82d500230c9c0084075803206740a582d501da039407080f10022031409e816b02d20e8c0298051033627641e580cf0526066c15180c50e760c8404e81c900ea0d9c65d8cb7173632c41fb83e70326268203ac3a7069e0e941bc835b02220e6c0ae4051818a0d2c11c80508033052c062801900ea05a200cc0c50296006403ac3a30d860f2a00cc19d018a052c16a80e700ea07240a1838b031e039409e80f90ac602bc04f8fd103e6006445c81150d71039e062814b0022014c3728161074613840a180f9049202bc073419d827a0ad464b41698296092414d82e482c3052c029819d07460b141724075818a2c8c5938b1f00ea09341238b2d1fb62c820a1c2f501f20f5c12440af80d2052c028829b04720b9400880c5027a05ac0b4820501da03841938161015e10bc3618143055105a60a580f101da404c028829b054605ac11f843b02d214fc21483ca847f11742308a9680a3052c22180e501e2126400880c5027a09241d1805500a2166c18682a70a2605541e6846709063e441e5421d856a05ca008c361027a052c07880110492155414d82b50cca0dc2102c0cf079500460a580ed01e20d84062816b01120e8c11f805300220a6c1b1835882bf066c2cd824880230f2c0628053059a1a040088f7319460acc63540c5818a0f2a0adcc011882)))) (q (q (ReplayFast.packedGroup 6 0x303c0ec80bd00ad03fe080807d04c2092205bc10118b2041c663850900fa31f42cf801b01fa323c07f8cd50b7e334405b820a820f040403e80970121040603e8cb302960a6c08082e501d1015e6668b2900ae331a03ec07d0b3e021c66a40f5835a071c63681d9199901f6006807d0036323a03ec0f504c201f4008818704c200340cd85bf19a903d6130820501fa01f40088b9d1966334407a8c59033600b40838cc70302142433e869904e209cc126836718da076c65240f58472079407a410980360032083c51500220814039806d072d01f60b8807d0dde073a082c4b10256132a080cc7d060a326a06cc0d9001903f60d3801081eb04942f1800c81d3005408080fd020a0ad4074810701ea257c51a86d9061e0c9c006801b1b3a094451b410781ea03a451a86d91d9e046c0d4893e820b03f40808103823e0032080c59f010e005407e8101061e06c2080c015023604040a540fd81fa052a073c4b101cd0406078895881fb03c41b840fb807202ba073c12b01cd03d67ec80f5067a046c47a40f5802a22aa077c0cf037d03b606d800c81d3005427f40e780e2132a006c0150019038e09783fa818f031c1e540a181420f2a06dc1e7079501ce03983ca81b3108c1e540d588420f2a060c0c10795034621583ca817f02fc1e540c381860f2a036c06d0795033e13b83ca80cb01941e540bd817a0f2a00dc01b0795032e19281b8813f027c5b240c9859e32ea05dc1b3032d02de09b82b4816b06bc07d40b1841e04a200ac0150bfd02be1d58394815b0eac2a640a7877e02c2052c3c10161028620e80b081370eec058407380e602c204cc3bd016101fe23c80b080630d040f7400d84120354006846f0d461b64767803100fe26240d4894880ff00c406a800d08de1a8c36c80b9023601fc5779047156100c606a800d08de1a8c36c8099006241b482383f8801b035404d800d1312036c19785f4801b003408d8ea515dd026e06a82450132036c252408f962e3ffc58e407b8052060c08c81c71ffe30ea02fc05f16f101de2048159038e1bca03ac3ff05820b0c0b78e7880e302c421383ca80df01bc1e5406781920f2a030c14103a608941068bc880570f24058806100ce00ac5ac4067875e0ed45ab4061879202c46d28b5b0762368202fce170766383202dc28700360a2202bc3c90395014620c80b0809f12ec08f84068077285c1af80a0802b014400d80110272282402b8015030e0ad4050401580a2006c0b5814b00ae00ec14281390536013c00a8262809f145c172804f0471015e028801b02961b0c12480570746085a02bc051003605ac0a583090d86285c02b81030836031401a808e80af006c124814b0d860e8a028c051027205442598a090666015c056859900b601dc02f827702aa066c033850b017e054c018405f82722824199805102a212cc0a586c306b2017c00880bd0e321b941b2405b80ae02940a586c300c1015e09c8a09066601440a5806906121b0c2f7810308360424369805700760a6c047813b05b60fbc05082a3053a0ee465b8d5f1b8a377c137822d056202aa02bc13900d2106c369810314120ccc0a583090d8601ea028c13902a212cc504814b061201444a980ad03d6075c23183fb06a20ccc058887f070e3f4402b843300e2016c048407180a207ac09c8a090612254c23180ad07f6054425981d706660d441c38057086601a420d86d3029621fc058803b0276016e2b0803680af0044062817303c60552028c05102d6052c02b83390195014609c8a090036014402d8235063e084a02dc14b027205440ba86c301a20aa2028c05b02f20144048405b80b60d1420d405b8272282400d833300ee015c0a5806906121b0c369805b020615c40474057827205442598a09029601a418486c300ae02c4214833300e2030c060841b0bde040c369807500f701dc076808e80ef0b6c11740758076276404780771f3101c602b80b102961b0c008816b00e6016c0624067818a0044361819b0492055438c859b08ae263c0d24057827228240a583090d860eac216801b02d6038407682a903ee00540528263011e015c10b8a1680af0a7410e405585d61bc41aa4047881e086a01bc2af1661006e13e80570baa20c402b85d50bbe172413e828301360ee401b801b196e02f41bf84d90d1e020465c820318d2011c605403784fa015c2ef85d5006e080c667403781360ee4141827d00f6015c2ef85db0b92175403a80b1006e0f240c880bd09b21a3c040805500ce2e841f08cc880cf08c4053405580f6015c2ef85db079201c402e828304fa026c18a803702f2019c0a38a0900aa3e9c0a584a701ae0c7c1cf8381089a0d5a053cb951712011c5d1407581360ee413e833b00ae175403d85df0bb617240538b9f0462387c70780751ab60f8405e83fd088230e2053c3ab04fa0a0c04d80570baa01ec1da83af013e0dfc26c868f1fb202ea04dc27d03fe015a03dc05704fa175414182a480eb2dec1d88e0e80af015413e828300f60c9c02b827f0b8617442eb8123053e01d203dc07b01361c4c13e409b80f609f404d822e813f2c4c1188b76813701ec04d827d05060a5204dcfd904fa0a0c2cf809b05ba0ee404f801b0802052c28d829d056e08a411682310e66109204fc27d06760a0c05e80c306fe178426b84d905ee167482280ba8137) (q (ReplayFast.packedGroup 6 0xe405e8fef186a355c04181af042900e604784030a5e03645bb4003807e033c11a801b011e000c5db8039162a0f7c02080451fda2efa01cc03f046a006c2018039017a10f418484b306da02bc071806a800700fc001804309fa3ffa021c03f046a023c62e4003807e08d400d808f000634cc60c80c100860ad2001c02d09fa00fc06782350036023c0c28ffd0d06001432d83df0006027403d8c11011e100c29780bd1d06011c00a81050699006e043808f080614bc5fe813909fa3ffc7fe8c3d000a02f41ef801a807f00fc0478cb7012a100c297805b00e62fcc1158d2503be027c06cc3b5055901ce01280f6807f025404c808f080604c46d183110336147401f82dd00ce0e5c03940958132023c20180d9027604f40988311184602545ea413d8a5e0e3420183af055a04ec039805a8277036420183af09f6023c30e8bff020a0ad206cc3af09f6026404380fd046e18745eb80c78ab2031c06c40db8a2a0362021c4b101b50036021800c809b0134006410d821a003200dc01b00190346068800c803300640064107820e0032065c0cb001904e60b2800c80d701ac00641018202003209bc347001903f607e800c82670664006413182620032079c0f3001903ee07d800c825f164c00640df81be0032096cf1500190326064800c818f031c006412b86860032094c4690019049616f800c8043008400640b7816e0032056c0ad0019048e0c6800c82430be400640a981520032053c0a700190296052800c823f0fcc006411d9612003208dc3f100190466777800c822f160c00641158b520032089c53700190446136800c8213099400641038b0e0032076c5af001903862b3800c81b33a2c006409d8826003204cc5b30019023e2d6800c810f169c006407b882a003203cc5b5001901d62dc800c80e314e400640638b12003202bc2690019013e135800c8097021c006401f8b7a0032007c00d01fa06da006c00d02060424007804f003e012a027c00f02960424008816b002a00340c38dbb01c2013c0cd824900460264038807b03d9007e0a581090022061c6dd80e1009e007c124400f856a04240078a16809f04240cd801100c60194047809100a60312007c109001d00ee01d8506801f32ec64b820d044e32143778cde801b04240b58015009e044c008814b01ae015c17e8079001a003c504806300ea09ea03cc31902120c1c254905f089a1b6402e86c9040a031406c80ed013a0e4c1bd40579d4a0c4a027c057009e0e0400a839f06920e743a98fd906ad015e03c810901da015c0084079809e005403c810f095215e420886d91d9e11940a781a30079043e087828c80f3013c03c84a902220364076837d081a0ea434f4111809e0ad4000404f802a00347ec8ea7009e0d741e1814e821f0e04013807880c3018410f86ef05ad04362cf8ff481a3167c510400d81a20032027c04f001900662cf801882170bfc0af41078b3e0552035c59f00d504062cf856081d31a0407440ff865a03a207ec59f05b5023604680e881f7167c29440f585fe0b2a06fc59f07dd036e7d380e88193167c1f640c78b3e0e1a060c2ff1fb502de2cf8352816b062407440b391f603a2056c59f1bb502a62cf8718814f167c84340a58b3e26fa04dc27901d102662e9800c812f0bfc103408f8b9e0032045c13f01d1021e2cf808680f70bfc193407785fe098a03ad00f006a019a038c1fb01d100f682380e8802f00f4038801680870c6c06f4029931e03a200bc029007a052c21f8015013602640128c371ee2399c26b84d906e6066c06781a1033e005c103829100ea0aaa014c03d014e009405280a900ee025c06d814b087e0244060800d014230dc7b884f700d6056c4b9808b02fe023c341807b0052196c002804301262e42054c03d01b60cca045c0a901162edc60c8ceb04ba05da054c00d0b42316a048c1f1002100f6012814b007a02a404880b31af23e9c10384d9015902ce25980ae815b052c01e8396815314541cb408b97f234b47ff8c3880c701941024025986e2762007c00f0019006e5c085ad16f9000600080111602052c034830902d608140258035009201cc13d80b301f6099c0f283a30491000600d80011662018c5d280c7004a15bc64280c9010a033c11d809318c2196432a864d0c9e336c28581d918ea0d9405480451a063384292824280c700cc00d800d19be16b466d8001166232ec5d2814b04620f8c00186590d6e0edc665803d186e38ba000c01b001a32ec01980bd174a00040318cdf0b5a08c466d80cf0ab500065d280bd182a020c3118c61011600b411b8093190a196432a800119c23fbc63a8255016a15ac66d81ab0a4a07a4656405780e60812019ccd500fa04041ed8c7d01fe03f401980570cf61a3407a8ca5015a311c7f78cd1029639440c58c0e815b03fc0d380b7015a041419940f580ae19ec346803301fe03f403e810107b6316463e81c5035633346368fef03b233447288c0e80af040462c8107198e01f41ed830a806703fc07e81a7016e040462c8107198e00cc03e83db18fa2ca402b81ad01ea070c6368c0f194a149c1278e99199e334c229867b0d1a09640ee8cbc81ff02dc03e8c7d196603fc190830301d23e941f6833281ff03fc6478cbd02160c8c668410b820231640838cc700fa0f6c0c0867b0d1a31f40548e5118da) (ReplayFast.packedGroup 5 0x2e011800d009e006c005846d0049002e0058015007a049a00dc023001a005416a801b130e04843558ecf0041006e011800d0016005416a803d0036260a012c1030265006e02783310035008e005803d0626002c00a810f00f600f4256802304be1b647678465029d008e005803d06b9002e00584ad004600ac00a810f00f600941ae877500a90096011802b002a043c03d800b095a00940a786f11fb20dba015c00b004603ac1898025895a0b5433184b301e201fc04e802500530054087402584be046c36e402385aa032c006c2b500460c6c006811d02561c5438f8ecf0d66009407a80771bc9009615a82d505da02b46fc83290c5604541b440238046299c0138015128d008e00a8fd9007a008c00a82b5058e03346624023895a0b54176870720ea1b647678023004a248c079894a804b3d9412981111351008e4538f6511b9006e03d82fa8023142c068400b8542052a004c01100760f3a001c00500ce2fdc0308dad0012002c12480030ab202dc70b400b96f200943778d7d010a02c432c86550c821a3405d84471ab238740ea805f055900266d68e1b01f2013407681011c2d0016019805d002a030c0b58011029601bc036806501ae09ec5048151094e12cc1b5836f089a053a001c0030012001406380fd09fa3ffc08a8ba28007001408a8003001602fc0638c12801703f411b80c501fa08dc297801101fa1bbc11b81f10496014c0fa80890152069415e80b501d1000e001807c8013000c03e8005022a1bbc62f855901b61bbc62b80fb000a03f43778009189a006c5c940098dde002405f8c048013001408a80fd0dde08dc29780090016005c15c80c50aae0242005c0090dde15640018b290766036c69140098ab214bc00480db0559002600280fd0dde14bc00b80a100120464005401b805e06d4746400b822a349c5a08c1b177200bc0e68624801303f437782370045001607e8237000a1bbc628400581fa08dc5cc80fd0ab208dc2978009003603f4005808101fa08dc0048017010600a40028c8c80531bbc2ac80fd046e14bc0d381c700e2070458c80a11ff639ac04b8028800b020c002852f01fa08dc004802b07662c8a015c0fd0dde08dc050860d1632008e00881f1002a39aa004c6ef01fa08dc00c8008801713f47fe400989fa03f47ff800301fa08dc2ac80db005613f4604802d01fa1bbc11b8179017e02246d584531ffa19ec00280090d3a01240058c4b006a008c0698d830bd2042c0fc402b9b3e02fc61040038132025400180fd046e156406d8c8c8037036c01540038132025404780031b4600940cd4003812a00fc11a801b011e000c5f98d2509fa))) (q (ReplayFast.packedGroup 4 0x37c66f400b89620354064400980a20412001c2b5001632b40048007001e000c00a89871fb215a409782d905c62a2c4f280cf030e006407f4009800e000c1738027002a3f6445840078052000e003812b000e000c2568009026e1b6405c8af90156055c03d80eb00aa00141774009800e000c03d82b5095a097c23686d902520c74256800115fe005c5058ccb07ba2e92003c00b056a001c00480e1011632b466f800d0d7e03f41b780a505c20ba400980ff06b1003607e8ec9014a208405680e5003900260038003026e1b6409680ea800f00240018335026e1b6c36286d91d9e003c03d84ad01c204942f68ab30c521b5c06e8489026a180c2f3811707d20fac1c1802f0a0a024c32c86550dd2197400380a28013000c09b812d0db1000e00a84ad00f6002412f86db1d72002c0708003023a18842f88541029d000e001803d1289002600180151295000e001801505d6013c7ec88b508de0092001c015001a038403d84ad04be1b7c37c801f001600141ad80030b0201e403a852f021203ba001c2b500f6001407084ad04be1b7c37c801f06b6002c01080cf00060024077801b0152004200fc0570226007a010c0fd0212386c713812300c602841bb401b8db61b1436c86c901420ddc1e88063023e0fac3168b84801b12b403d81bd04bd) (q (ReplayFast.packedGroup 2 0x4025800307863ed40a740018002039c005400180b2000404e8005021a00ca002c04b1f6a0d72000c2eb000a002415a80a10001002e0018058800b002c02c809d056a00140198aff00d2052c5d2800d002e332c01b83e707ca0f7466f80310152029c285808b0166023404d86970536033c083400d81fa) (ReplayFast.packedGroup 1 0x2002c0078144800300540008fd9000612ec2034003800e0162000c01500b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20431 : (runProg 6 (evenMask 217) (s20431,get4 s20431 0) p20431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s20431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4675 u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1090 u87 87),(R Z5458 u42 42),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2048,(R (R Z7035 u64 64) u70 70),Z2048,Z2048⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7798,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z194,(R Z4871 u8 8),Z194,Z194⟩,⟨Z1245,(R Z5683 u102 102),Z1245,Z1245⟩,⟨(R u107 Z2277 107),(R (R Z7328 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3493⟩,⟨⟨(R u107 Z548 107),(R Z5023 u42 42),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1467,Z1467⟩,⟨(R u49 Z2528 49),Z7429,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩,⟨⟨Z906,(R Z5299 u42 42),Z906,Z906⟩,⟨(R (R Z1677 u80 80) u94 94),Z6878,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2787,(R Z7629 u64 64),Z2787,Z2787⟩,(R Z4314 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u8 8) u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z5503 u124 124),Z1107,Z1107⟩,⟨Z2084,Z7111,Z2084,Z2084⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7845 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z320,(R (R Z4895 u8 8) u124 124),Z320,Z320⟩,⟨(R u90 Z1349 90),(R (R Z5729 u102 102) u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2326 109),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩,⟨⟨(R Z591 u16 16),Z5193,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R (R Z6766 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u49 Z2579 49),(R Z7467 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3880⟩,⟨⟨(R Z985 u87 87),(R (R Z5332 u87 87) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2841,Z7668,Z2841,Z2841⟩,(R Z4386 u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4787 u8 8),Z88,Z88⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5546 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2202,(R Z7171 u64 64),Z2202,Z2202⟩,Z3322⟩,⟨⟨Z389,(R Z4944 u102 102),Z389,Z389⟩,⟨Z1394,(R Z5764 u102 102),Z1394,Z1394⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7374 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3654⟩,⟨⟨(R u109 Z657 109),(R Z5225 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u63 Z1588 63),Z6790,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2667,(R Z7522 u94 94),Z2667,Z2667⟩,(R (R Z4028 u8 8) u42 42)⟩,⟨⟨Z1002,(R Z5370 u124 124),Z1002,Z1002⟩,⟨Z1876,(R Z6959 u70 70),Z1876,Z1876⟩,⟨Z2869,Z7709,Z2869,Z2869⟩,Z4496⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4841 u8 8) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,(R (R Z5572 u42 42) u87 87),Z1201,Z1201⟩,⟨(R u107 Z2238 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3390⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4992,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(R (R Z5823 u42 42) u102 102),Z1423,Z1423⟩,⟨(R u113 Z2511 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩,⟨⟨Z767,Z5268,Z767,Z767⟩,⟨Z1626,Z6843,Z1626,Z1626⟩,⟨(R u113 Z2726 113),(R Z7569 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1028,(R (R Z5405 u42 42) u124 124),Z1028,Z1028⟩,⟨Z1956,(R (R Z7001 u70 70) u94 94),Z1956,Z1956⟩,⟨Z2887,(R Z7772 u94 94),Z2887,Z2887⟩,(R Z4580 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4684 u42 42) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,Z5466,Z1095,Z1095⟩,⟨Z2052,(R (R Z7056 u16 16) u80 80),Z2052,Z2052⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7811 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4877 u8 8) u42 42) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1249 u87 87),Z5698,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u45 Z2310 45),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩,⟨⟨(R u107 Z557 107),(R Z5031 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1489 u61 61),(R Z6577 u94 94),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u49 Z2532 49),(R Z7444 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩,⟨⟨Z921,(R Z5307 u124 124),Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2797,Z7647,Z2797,Z2797⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4768 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,(R Z5525 u87 87),Z1111,Z1111⟩,⟨Z2094,(R Z7136 u64 64),Z2094,Z2094⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7851 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z331,Z4925,Z331,Z331⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5739 u42 42),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z7358 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨(R Z613 u80 80),Z5198,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 Z1576 63),(R (R Z6773 u16 16) u80 80),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2614 113),Z7475,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3884⟩,⟨⟨Z990,(R (R Z5337 u87 87) u124 124),Z990,Z990⟩,⟨Z1833,(R Z6933 u70 70),Z1833,Z1833⟩,⟨Z2847,Z7675,Z2847,Z2847⟩,(R Z4396 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4793 u8 8) u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R Z5552 u87 87),Z1152,Z1152⟩,⟨(R u43 Z2212 43),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3339⟩,⟨⟨(R Z402 u70 70),(R Z4952 u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1403,(R Z5775 u42 42),Z1403,Z1403⟩,⟨Z2482,(R (R Z7379 u16 16) u80 80),Z2482,Z2482⟩,Z3680⟩,⟨⟨(R u109 Z664 109),(R Z5231 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1592 63),(R Z6797 u94 94),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨Z2677,(R Z7532 u94 94),Z2677,Z2677⟩,Z4056⟩,⟨⟨Z1006,Z5377,Z1006,Z1006⟩,⟨Z1886,(R Z6965 u70 70),Z1886,Z1886⟩,⟨Z2875,(R Z7736 u94 94),Z2875,Z2875⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨Z177,(R Z4849 u8 8),Z177,Z177⟩,⟨Z1208,(R (R Z5581 u87 87) u124 124),Z1208,Z1208⟩,⟨Z2242,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2242,Z2242⟩,Z3434⟩,⟨⟨Z500,Z4997,Z500,Z500⟩,⟨Z1433,(R Z5839 u42 42),Z1433,Z1433⟩,⟨(R u113 Z2515 113),Z7406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3769⟩,⟨⟨(R Z775 u80 80),Z5272,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1647 u64 64),(R Z6851 u94 94),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u62 Z2749 62),Z7584,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4228⟩,⟨⟨Z1033,(R Z5421 u87 87),Z1033,Z1033⟩,⟨Z1964,(R (R Z7005 u70 70) u94 94),Z1964,Z1964⟩,⟨(R u49 Z2902 49),(R Z7777 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4700 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,(R Z5470 u124 124),Z1099,Z1099⟩,⟨Z2060,(R (R Z7064 u16 16) u80 80),Z2060,Z2060⟩,⟨(R Z3073 u64 64),(R Z7829 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z257,(R (R Z4883 u8 8) u42 42),Z257,Z257⟩,⟨(R u90 Z1281 90),Z5712,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 Z2315 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3524⟩,⟨⟨Z573,Z5038,Z573,Z573⟩,⟨(R Z1513 u94 94),(R (R Z6722 u70 70) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2552 113),(R Z7453 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩,⟨⟨Z932,Z5318,Z932,Z932⟩,⟨(R Z1756 u42 42),(R (R Z6900 u64 64) u70 70),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2819,(R Z7653 u94 94),Z2819,Z2819⟩,(R Z4347 u42 42)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4774 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R Z5532 u87 87),Z1115,Z1115⟩,⟨(R Z2099 u102 102),(R Z7142 u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z3310⟩,⟨⟨Z344,Z4932,Z344,Z344⟩,⟨Z1362,(R Z5747 u124 124),Z1362,Z1362⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3618⟩,⟨⟨Z618,Z5203,Z618,Z618⟩,⟨Z1580,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1580,Z1580⟩,⟨Z2636,Z7483,Z2636,Z2636⟩,(R Z3984 u8 8)⟩,⟨⟨Z994,(R Z5357 u42 42),Z994,Z994⟩,⟨Z1850,(R Z6938 u70 70),Z1850,Z1850⟩,⟨Z2856,Z7679,Z2856,Z2856⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4799 u8 8) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z5556 u87 87) u124 124),Z1158,Z1158⟩,⟨(R u43 Z2217 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R Z4960 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z5783 u124 124),Z1409,Z1409⟩,⟨(R Z2486 u80 80),(R (R Z7385 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3719⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z5252 u42 42),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1610,Z6811,Z1610,Z1610⟩,⟨(R u49 Z2682 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4096⟩,⟨⟨Z1016,(R (R Z5391 u42 42) u102 102),Z1016,Z1016⟩,⟨(R u45 Z1892 45),(R (R Z6973 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2879,Z7742,Z2879,Z2879⟩,Z4533⟩⟩,⟨⟨⟨Z185,(R (R Z4856 u8 8) u124 124),Z185,Z185⟩,⟨(R Z1224 u8 8),(R Z5664 u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u43 Z2250 43),(R (R Z7316 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3462⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5007,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1444,(R Z5863 u124 124),Z1444,Z1444⟩,⟨(R u113 Z2519 113),Z7413,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5280,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1656,Z6858,Z1656,Z1656⟩,⟨Z2764,(R Z7599 u94 94),Z2764,Z2764⟩,Z4240⟩,⟨⟨Z1038,(R (R Z5425 u42 42) u87 87),Z1038,Z1038⟩,⟨(R Z2018 u47 47),(R Z7013 u70 70),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2946,(R Z7783 u94 94),Z2946,Z2946⟩,(R (R Z4628 u42 42) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4739 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R Z5488 u42 42),Z1103,Z1103⟩,⟨Z2080,Z7078,Z2080,Z2080⟩,⟨(R u109 Z3150 109),Z7837,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4889 u8 8) u42 42),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u90 Z1336 90),Z5721,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 Z2321 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3546⟩,⟨⟨(R Z587 u16 16),(R (R Z5044 u42 42) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),Z6736,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩,⟨⟨Z970,Z5323,Z970,Z970⟩,⟨(R Z1782 u102 102),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7659 u64 64) u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5542 u87 87),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7163,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R Z351 u87 87),(R Z4938 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1385,(R Z5758 u124 124),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3637⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5212,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1584,(R Z6784 u94 94),Z1584,Z1584⟩,⟨Z2647,Z7502,Z2647,Z2647⟩,(R Z4008 u8 8)⟩,⟨⟨Z998,(R Z5365 u102 102),Z998,Z998⟩,⟨Z1862,(R Z6943 u70 70),Z1862,Z1862⟩,⟨(R Z2864 u64 64),(R Z7686 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4818 u8 8) u87 87) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1162,Z1162⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z7301 u16 16) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3375⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R (R Z4973 u42 42) u87 87),(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨Z1419,(R (R Z5804 u42 42) u124 124),Z1419,Z1419⟩,⟨(R u113 Z2507 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3758⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5262 u42 42),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6823,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2714 113),(R Z7556 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4105⟩,⟨⟨Z1022,(R Z5397 u42 42),Z1022,Z1022⟩,⟨Z1944,(R (R Z6981 u64 64) u70 70),Z1944,Z1944⟩,⟨Z2883,(R Z7747 u64 64),Z2883,Z2883⟩,(R Z4560 u102 102)⟩⟩,⟨⟨⟨Z189,(R (R Z4865 u8 8) u124 124),Z189,Z189⟩,⟨Z1241,Z5668,Z1241,Z1241⟩,⟨(R u107 Z2270 107),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3467⟩,⟨⟨(R u43 Z522 43),(R Z5015 u42 42),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1453 90),(R (R Z6169 u16 16) u80 80),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2523 49),(R Z7422 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5289 u102 102) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6873 u64 64),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2783 u102 102),Z7608,(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z4260 u87 87)⟩,⟨⟨Z1065,Z5444,Z1065,Z1065⟩,⟨Z2043,(R Z7027 u70 70),Z2043,Z2043⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7790 u64 64) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4652 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4676 u42 42),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1091 u87 87),Z5459,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,(R (R Z7036 u64 64) u70 70),Z2049,Z2049⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7803,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4872 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1246,Z5688,Z1246,Z1246⟩,⟨(R Z2294 u124 124),(R (R Z7329 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3495⟩,⟨⟨(R u107 Z551 107),Z5025,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R Z6316 u94 94),Z1468,Z1468⟩,⟨(R u49 Z2529 49),Z7430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩,⟨⟨(R Z907 u26 26),(R (R Z5300 u42 42) u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6880 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u63 Z2789 63),Z7637,(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R Z4316 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4746 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5521 u87 87),Z1108,Z1108⟩,⟨Z2085,Z7114,Z2085,Z2085⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7847 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4898 u8 8) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1353 90),(R Z5732 u42 42),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2327 109),(R (R Z7354 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3578⟩,⟨⟨Z593,(R Z5194 u87 87),Z593,Z593⟩,⟨Z1573,(R (R Z6767 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u49 Z2588 49),Z7468,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3881⟩,⟨⟨Z986,(R Z5333 u87 87),Z986,Z986⟩,⟨(R u107 Z1819 107),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2843,Z7669,Z2843,Z2843⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4788 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5547 u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2203,(R Z7172 u64 64),Z2203,Z2203⟩,Z3323⟩,⟨⟨Z398,(R Z4946 u42 42),Z398,Z398⟩,⟨Z1395,(R (R Z5765 u102 102) u124 124),Z1395,Z1395⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7375 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3656⟩,⟨⟨(R u109 Z659 109),(R Z5226 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,(R Z6792 u64 64),Z1589,Z1589⟩,⟨Z2673,Z7526,Z2673,Z2673⟩,(R Z4032 u8 8)⟩,⟨⟨Z1003,(R Z5374 u102 102),Z1003,Z1003⟩,⟨Z1879,(R Z6961 u70 70),Z1879,Z1879⟩,⟨Z2870,(R Z7722 u64 64),Z2870,Z2870⟩,(R Z4504 u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z4843 u8 8) u42 42),Z172,Z172⟩,⟨Z1203,(R (R Z5573 u42 42) u87 87),Z1203,Z1203⟩,⟨(R u107 Z2239 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3412⟩,⟨⟨(R u78 Z496 78),(R Z4994 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1430,(R (R Z5824 u42 42) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2512 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩,⟨⟨(R Z772 u80 80),(R Z5269 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1627,(R Z6847 u64 64),Z1627,Z1627⟩,⟨Z2734,Z7572,Z2734,Z2734⟩,Z4216⟩,⟨⟨Z1029,Z5408,Z1029,Z1029⟩,⟨Z1959,(R (R Z7002 u70 70) u94 94),Z1959,Z1959⟩,⟨Z2889,(R Z7773 u94 94),Z2889,Z2889⟩,(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4693,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z5467 u42 42),Z1096,Z1096⟩,⟨Z2054,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2054,Z2054⟩,⟨Z3056,(R Z7814 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4878 u8 8) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1251 u87 87),(R Z5699 u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z7335 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3506⟩,⟨⟨(R u107 Z558 107),(R Z5032 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1490 u61 61),(R Z6588 u94 94),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u113 Z2549 113),Z7448,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3862⟩,⟨⟨(R u90 Z923 90),Z5315,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6886 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u63 Z2807 63),Z7648,(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4770 u8 8) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R (R Z5526 u42 42) u87 87),Z1112,Z1112⟩,⟨Z2095,(R Z7138 u94 94),Z2095,Z2095⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z333,Z4926,Z333,Z333⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5740 u42 42) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7360 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3614⟩,⟨⟨(R Z614 u80 80),Z5199,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1577,(R (R Z6775 u16 16) u80 80),Z1577,Z1577⟩,⟨(R u113 Z2616 113),Z7476,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩,⟨⟨Z991,Z5352,Z991,Z991⟩,⟨Z1837,(R Z6934 u70 70),Z1837,Z1837⟩,⟨Z2850,Z7676,Z2850,Z2850⟩,(R (R Z4398 u42 42) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4794 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z5553 u42 42) u87 87),Z1154,Z1154⟩,⟨(R u43 Z2213 43),Z7232,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3351⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4954,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1404,(R (R Z5776 u42 42) u124 124),Z1404,Z1404⟩,⟨(R Z2483 u80 80),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3684⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z5232 u87 87) u124 124),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1599,Z6801,Z1599,Z1599⟩,⟨(R Z2678 u124 124),(R Z7533 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4062⟩,⟨⟨Z1007,(R Z5379 u124 124),Z1007,Z1007⟩,⟨Z1887,(R Z6966 u70 70),Z1887,Z1887⟩,⟨Z2876,(R Z7737 u94 94),Z2876,Z2876⟩,Z4528⟩⟩,⟨⟨⟨Z178,(R (R Z4851 u8 8) u102 102),Z178,Z178⟩,⟨Z1210,Z5653,Z1210,Z1210⟩,⟨(R u43 Z2247 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3437⟩,⟨⟨(R u90 Z501 90),(R Z4999 u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1440 90),(R Z5853 u42 42),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2516 113),Z7407,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3799⟩,⟨⟨Z776,Z5273,Z776,Z776⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6853 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u62 Z2751 62),(R Z7588 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(R Z4230 u42 42)⟩,⟨⟨Z1035,(R Z5422 u87 87),Z1035,Z1035⟩,⟨Z1967,(R (R Z7006 u70 70) u94 94),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z7779 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4712 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R Z5475 u42 42),Z1100,Z1100⟩,⟨Z2061,(R (R Z7065 u16 16) u80 80),Z2061,Z2061⟩,⟨(R Z3075 u64 64),Z7833,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4884 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u90 Z1283 90),Z5713,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2316 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3528⟩,⟨⟨Z579,(R Z5039 u124 124),Z579,Z579⟩,⟨(R Z1514 u94 94),(R Z6724 u70 70),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2553 113),(R Z7455 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩,⟨⟨Z936,(R Z5319 u102 102),Z936,Z936⟩,⟨Z1772,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1772,Z1772⟩,⟨(R Z2834 u127 127),(R Z7654 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R Z4348 u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4775 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5536 u42 42) u87 87),Z1121,Z1121⟩,⟨(R Z2101 u102 102),Z7149,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z347 u87 87),Z4933,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1365,(R Z5753 u102 102),Z1365,Z1365⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3619⟩,⟨⟨(R u45 Z631 45),Z5204,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u63 Z1581 63),Z6779,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨Z2642,(R Z7485 u64 64),Z2642,Z2642⟩,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z995,Z5358,Z995,Z995⟩,⟨Z1853,(R Z6940 u70 70),Z1853,Z1853⟩,⟨Z2859,(R Z7681 u64 64),Z2859,Z2859⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4803 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,(R (R Z5559 u87 87) u102 102),Z1159,Z1159⟩,⟨(R u43 Z2222 43),(R (R Z7297 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3359⟩,⟨⟨(R u65 Z440 65),(R Z4963 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z5790 u42 42) u102 102),Z1411,Z1411⟩,⟨(R u49 Z2495 49),(R (R Z7386 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3733⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z5254,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1619 u87 87),Z6819,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2688 49),Z7543,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4098 u42 42)⟩,⟨⟨Z1018,(R Z5392 u102 102),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z6976 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2880,Z7743,Z2880,Z2880⟩,Z4536⟩⟩,⟨⟨⟨Z186,(R Z4859 u8 8),Z186,Z186⟩,⟨(R Z1227 u8 8),Z5665,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2251 43),(R (R Z7317 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3463⟩,⟨⟨(R u90 Z505 90),Z5008,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1445,(R Z6044 u70 70),Z1445,Z1445⟩,⟨(R u113 Z2520 113),(R Z7414 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5281,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1658,Z6860,Z1658,Z1658⟩,⟨Z2773,(R Z7601 u94 94),Z2773,Z2773⟩,(R Z4244 u124 124)⟩,⟨⟨Z1040,(R Z5426 u87 87),Z1040,Z1040⟩,⟨(R Z2020 u47 47),(R Z7018 u70 70),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u62 Z2957 62),(R (R Z7786 u64 64) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩,(R Z4632 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4740 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R Z5494 u42 42),Z1104,Z1104⟩,⟨Z2081,Z7079,Z2081,Z2081⟩,⟨(R u109 Z3151 109),(R Z7839 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4890 u8 8) u42 42),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u90 Z1341 90),(R Z5722 u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2323 109),(R (R Z7347 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨(R Z588 u16 16),Z5047,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 Z1523 62),(R Z6739 u94 94),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2557 113),Z7463,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩,⟨⟨Z971,(R Z5324 u124 124),Z971,Z971⟩,⟨Z1784,(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),Z1784,Z1784⟩,⟨(R (R Z2838 u87 87) u127 127),Z7663,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4781 u8 8) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,(R (R Z5543 u87 87) u102 102),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7166 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z352 u87 87),Z4940,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1388,(R Z5761 u102 102),Z1388,Z1388⟩,⟨Z2435,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2435,Z2435⟩,Z3641⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5216 u42 42),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1585 63),Z6785,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2648,Z7507,Z2648,Z2648⟩,(R Z4012 u8 8)⟩,⟨⟨Z999,(R Z5367 u42 42),Z999,Z999⟩,⟨Z1864,(R (R Z6945 u64 64) u70 70),Z1864,Z1864⟩,⟨(R Z2865 u64 64),(R Z7701 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4478⟩⟩,⟨⟨⟨Z139,(R (R (R Z4820 u8 8) u42 42) u87 87),Z139,Z139⟩,⟨Z1164,(R Z5567 u87 87),Z1164,Z1164⟩,⟨(R u107 Z2228 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3378⟩,⟨⟨(R u78 Z486 78),(R Z4975 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1420,(R Z5808 u124 124),Z1420,Z1420⟩,⟨(R u113 Z2508 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3759⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5263,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6824,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2719 113),Z7557,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4107⟩,⟨⟨Z1023,(R Z5400 u124 124),Z1023,Z1023⟩,⟨Z1949,(R (R Z6992 u70 70) u94 94),Z1949,Z1949⟩,⟨Z2884,Z7755,Z2884,Z2884⟩,Z4564⟩⟩,⟨⟨⟨Z191,(R (R Z4868 u8 8) u102 102),Z191,Z191⟩,⟨Z1242,(R Z5669 u124 124),Z1242,Z1242⟩,⟨(R u107 Z2272 107),(R (R Z7324 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3488⟩,⟨⟨(R u43 Z531 43),Z5016,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1456,(R (R (R Z6257 u16 16) u80 80) u94 94),Z1456,Z1456⟩,⟨(R u49 Z2525 49),(R Z7425 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5292 u42 42),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1673 u94 94),Z6874,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7609,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R Z4292 u42 42)⟩,⟨⟨Z1076,(R Z5446 u102 102),Z1076,Z1076⟩,⟨Z2044,(R (R Z7030 u64 64) u70 70),Z2044,Z2044⟩,⟨Z2999,(R (R Z7793 u64 64) u94 94),Z2999,Z2999⟩,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4678 u42 42),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,Z5464,Z1093,Z1093⟩,⟨Z2050,(R (R Z7053 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7808,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4873 u8 8) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R Z5693 u42 42),Z1247,Z1247⟩,⟨(R u45 Z2301 45),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩,⟨⟨(R u107 Z554 107),(R Z5026 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,Z6336,Z1471,Z1471⟩,⟨(R u49 Z2530 49),(R Z7433 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3859⟩,⟨⟨(R Z908 u26 26),Z5303,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6882 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u63 Z2795 63),(R Z7643 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4747 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,(R Z5522 u87 87),Z1109,Z1109⟩,⟨Z2092,(R Z7117 u64 64),Z2092,Z2092⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7848 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z328,Z4921,Z328,Z328⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5735 u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z7356 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3589⟩,⟨⟨Z605,Z5196,Z605,Z605⟩,⟨Z1574,(R (R Z6769 u16 16) u80 80),Z1574,Z1574⟩,⟨(R u113 Z2602 113),Z7470,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩,⟨⟨(R Z988 u87 87),(R (R Z5334 u42 42) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1827 107),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2844,Z7673,Z2844,Z2844⟩,(R (R Z4392 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4790 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z5548 u87 87) u124 124),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2204,(R (R Z7182 u16 16) u80 80),Z2204,Z2204⟩,Z3335⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4948,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1397,(R Z5771 u124 124),Z1397,Z1397⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3672⟩,⟨⟨(R u109 Z660 109),(R (R Z5229 u42 42) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 Z1590 63),Z6794,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R Z2675 u124 124),(R Z7530 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z4036 u8 8)⟩,⟨⟨Z1004,Z5375,Z1004,Z1004⟩,⟨Z1884,(R (R Z6962 u70 70) u94 94),Z1884,Z1884⟩,⟨Z2871,(R Z7729 u64 64),Z2871,Z2871⟩,Z4516⟩⟩,⟨⟨⟨Z173,(R Z4844 u8 8),Z173,Z173⟩,⟨Z1205,(R Z5577 u87 87),Z1205,Z1205⟩,⟨(R u107 Z2240 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3417⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4995,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,(R (R (R Z5825 u42 42) u102 102) u124 124),Z1431,Z1431⟩,⟨(R u113 Z2513 113),Z7399,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩,⟨⟨(R Z773 u80 80),Z5270,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1630,(R Z6849 u94 94),Z1630,Z1630⟩,⟨(R u62 Z2742 62),Z7574,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4220⟩,⟨⟨Z1031,(R Z5409 u124 124),Z1031,Z1031⟩,⟨Z1961,(R (R Z7003 u70 70) u94 94),Z1961,Z1961⟩,⟨Z2891,(R (R Z7775 u64 64) u94 94),Z2891,Z2891⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1097,Z5468,Z1097,Z1097⟩,⟨Z2055,(R (R Z7060 u16 16) u80 80),Z2055,Z2055⟩,⟨Z3061,(R Z7822 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4879 u8 8) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R Z5702 u124 124),Z1254,Z1254⟩,⟨(R u109 Z2313 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3517⟩,⟨⟨Z565,(R (R Z5033 u102 102) u124 124),Z565,Z565⟩,⟨Z1503,(R Z6626 u64 64),Z1503,Z1503⟩,⟨(R u113 Z2550 113),Z7449,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3863⟩,⟨⟨(R u90 Z924 90),Z5316,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1731,(R (R Z6892 u70 70) u94 94),Z1731,Z1731⟩,⟨Z2810,(R Z7651 u64 64),Z2810,Z2810⟩,(R Z4345 u42 42)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4772 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R Z5527 u87 87),Z1113,Z1113⟩,⟨(R Z2096 u102 102),(R Z7140 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z335,Z4927,Z335,Z335⟩,⟨(R (R u90 Z1359 90) u94 94),Z5743,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3615⟩,⟨⟨(R Z616 u80 80),Z5201,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1578,(R (R Z6776 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2617 113),Z7479,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩,⟨⟨Z992,Z5353,Z992,Z992⟩,⟨Z1847,(R Z6936 u70 70),Z1847,Z1847⟩,⟨Z2852,(R Z7677 u64 64),Z2852,Z2852⟩,(R (R Z4400 u42 42) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4795 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z5554 u87 87),Z1155,Z1155⟩,⟨(R u43 Z2214 43),(R (R Z7293 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3352⟩,⟨⟨(R Z404 u80 80),Z4955,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1407,Z5779,Z1407,Z1407⟩,⟨(R Z2484 u80 80),(R (R Z7383 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3686⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5247,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1601,Z6802,Z1601,Z1601⟩,⟨(R Z2679 u124 124),(R Z7534 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z4068 u87 87)⟩,⟨⟨Z1008,(R Z5384 u42 42),Z1008,Z1008⟩,⟨Z1888,(R Z6967 u70 70),Z1888,Z1888⟩,⟨Z2877,(R Z7738 u94 94),Z2877,Z2877⟩,(R Z4529 u42 42)⟩⟩,⟨⟨⟨Z179,(R (R Z4853 u8 8) u42 42),Z179,Z179⟩,⟨Z1219,(R Z5657 u42 42),Z1219,Z1219⟩,⟨(R u43 Z2248 43),(R (R Z7314 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3439⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5002,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1441 90),(R (R Z5854 u42 42) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2517 113),(R Z7410 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6855 u64 64) u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u62 Z2754 62),Z7593,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4232 u42 42)⟩,⟨⟨Z1036,(R (R Z5423 u87 87) u102 102),Z1036,Z1036⟩,⟨Z2006,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4624 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4734 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5477,Z1101,Z1101⟩,⟨Z2063,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2063,Z2063⟩,⟨(R Z3077 u64 64),Z7834,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4885 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1292,(R Z5714 u124 124),Z1292,Z1292⟩,⟨(R u109 Z2317 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z585,(R Z5042 u42 42),Z585,Z585⟩,⟨(R Z1515 u94 94),(R Z6727 u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2554 113),(R Z7456 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩,⟨⟨Z941,(R Z5321 u42 42),Z941,Z941⟩,⟨(R Z1779 u102 102),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7655 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4778 u8 8) u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,(R Z5537 u87 87),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7154,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z349 u87 87),(R Z4934 u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1371,(R Z5755 u42 42),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3620⟩,⟨⟨(R u45 Z633 45),(R Z5205 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 Z1582 63),Z6781,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2645,(R Z7487 u64 64),Z2645,Z2645⟩,(R Z4004 u8 8)⟩,⟨⟨Z996,(R Z5360 u124 124),Z996,Z996⟩,⟨Z1856,(R Z6941 u70 70),Z1856,Z1856⟩,⟨(R Z2861 u64 64),Z7682,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4412 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4806 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R (R (R Z5560 u42 42) u87 87) u102 102),Z1160,Z1160⟩,⟨(R u43 Z2223 43),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3372⟩,⟨⟨Z455,(R Z4967 u87 87),Z455,Z455⟩,⟨Z1413,(R Z5802 u42 42),Z1413,Z1413⟩,⟨(R u49 Z2505 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z5255 u124 124),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6820 u94 94),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2694 49),(R Z7545 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4100 u42 42)⟩,⟨⟨Z1019,(R Z5393 u102 102),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z6978 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2881,Z7744,Z2881,Z2881⟩,Z4540⟩⟩,⟨⟨⟨Z187,(R (R Z4860 u8 8) u102 102),Z187,Z187⟩,⟨Z1238,(R Z5666 u42 42),Z1238,Z1238⟩,⟨(R u43 Z2252 43),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3464⟩,⟨⟨Z512,(R Z5009 u124 124),Z512,Z512⟩,⟨(R u90 Z1450 90),(R (R Z6068 u70 70) u94 94),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u113 Z2521 113),Z7415,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5282 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1660,(R Z6862 u64 64),Z1660,Z1660⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7602 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4254⟩,⟨⟨Z1041,(R Z5427 u87 87),Z1041,Z1041⟩,⟨(R Z2021 u47 47),(R Z7023 u70 70),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2970 u26 26) u42 42),(R Z7787 u94 94),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩,(R Z4636 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4741 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5495 u42 42),Z1105,Z1105⟩,⟨Z2082,(R Z7086 u94 94),Z2082,Z2082⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7841 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z300,(R (R (R Z4891 u8 8) u42 42) u124 124),Z300,Z300⟩,⟨(R u90 Z1347 90),(R (R Z5726 u42 42) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2324 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩,⟨⟨Z589,(R Z5048 u124 124),Z589,Z589⟩,⟨(R u62 Z1528 62),(R Z6747 u64 64),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2558 113),Z7464,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3878⟩,⟨⟨(R Z983 u87 87),(R Z5329 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7666 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R Z4380 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4784 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5544 u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7167,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z385,Z4941,Z385,Z385⟩,⟨Z1391,(R (R Z5762 u42 42) u102 102),Z1391,Z1391⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7371 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3649⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5223 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1586,Z6788,Z1586,Z1586⟩,⟨Z2651,(R Z7511 u64 64),Z2651,Z2651⟩,(R (R Z4020 u8 8) u102 102)⟩,⟨⟨Z1000,Z5368,Z1000,Z1000⟩,⟨Z1874,(R (R Z6950 u70 70) u94 94),Z1874,Z1874⟩,⟨(R Z2866 u64 64),(R (R Z7704 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4488⟩⟩,⟨⟨⟨Z141,(R (R (R Z4823 u8 8) u87 87) u124 124),Z141,Z141⟩,⟨Z1167,(R Z5568 u87 87),Z1167,Z1167⟩,⟨(R u107 Z2229 107),(R (R Z7303 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3382⟩,⟨⟨(R u90 Z488 90),(R (R Z4976 u87 87) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1421,(R Z5811 u124 124),Z1421,Z1421⟩,⟨(R u113 Z2509 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3760⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5264,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6828 u64 64),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2720 113),(R Z7560 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4108⟩,⟨⟨Z1024,(R Z5403 u42 42),Z1024,Z1024⟩,⟨Z1950,(R Z6997 u70 70),Z1950,Z1950⟩,⟨Z2885,Z7759,Z2885,Z2885⟩,(R Z4568 u42 42)⟩⟩,⟨⟨⟨Z192,(R Z4869 u8 8),Z192,Z192⟩,⟨Z1243,(R (R Z5681 u42 42) u102 102),Z1243,Z1243⟩,⟨(R u107 Z2273 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3489⟩,⟨⟨(R u107 Z545 107),Z5017,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1464 u124 124),(R (R Z6269 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2526 49),Z7426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3831⟩,⟨⟨Z883,(R Z5295 u124 124),Z883,Z883⟩,⟨(R (R Z1674 u80 80) u94 94),Z6875,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7622 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4293⟩,⟨⟨Z1077,(R Z5448 u42 42),Z1077,Z1077⟩,⟨Z2046,(R Z7031 u70 70),Z2046,Z2046⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7795 u64 64) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩,(R Z4664 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4680 u42 42),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1094 u87 87),(R Z5465 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2051,(R (R Z7054 u16 16) u80 80),Z2051,Z2051⟩,⟨(R u107 Z3045 107),Z7809,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4876 u8 8) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1248 u87 87),(R Z5694 u42 42),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 Z2308 45),(R (R Z7333 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3501⟩,⟨⟨(R u107 Z556 107),(R (R Z5030 u42 42) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z6565 u64 64),Z1477,Z1477⟩,⟨(R u49 Z2531 49),(R Z7443 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3860⟩,⟨⟨(R u90 Z920 90),(R Z5304 u124 124),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6883 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u63 Z2796 63),Z7644,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4748 u8 8) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R Z5523 u87 87),Z1110,Z1110⟩,⟨Z2093,(R Z7128 u94 94),Z2093,Z2093⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7850 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z330,(R Z4923 u87 87),Z330,Z330⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5738 u42 42),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2329,(R (R Z7357 u16 16) u80 80),Z2329,Z2329⟩,Z3591⟩,⟨⟨(R Z612 u80 80),Z5197,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1575,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1575,Z1575⟩,⟨(R u113 Z2605 113),Z7471,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3883⟩,⟨⟨Z989,(R Z5335 u87 87),Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z6932 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2846,Z7674,Z2846,Z2846⟩,(R Z4394 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4791 u8 8) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R (R Z5551 u87 87) u102 102),Z1149,Z1149⟩,⟨Z2206,(R (R Z7183 u16 16) u80 80),Z2206,Z2206⟩,Z3337⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4949 u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1400,(R Z5774 u42 42),Z1400,Z1400⟩,⟨Z2478,(R (R Z7377 u16 16) u80 80),Z2478,Z2478⟩,Z3677⟩,⟨⟨(R u109 Z663 109),(R Z5230 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1591 63),Z6796,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2676 u124 124),(R Z7531 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z1005,(R Z5376 u42 42),Z1005,Z1005⟩,⟨Z1885,(R Z6963 u70 70),Z1885,Z1885⟩,⟨Z2874,(R Z7735 u94 94),Z2874,Z2874⟩,Z4520⟩⟩,⟨⟨⟨Z174,(R (R Z4846 u8 8) u124 124),Z174,Z174⟩,⟨Z1206,(R (R Z5578 u87 87) u124 124),Z1206,Z1206⟩,⟨(R u107 Z2241 107),(R (R Z7310 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3432⟩,⟨⟨(R u78 Z498 78),(R Z4996 u42 42),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1432,(R Z5828 u102 102),Z1432,Z1432⟩,⟨(R u113 Z2514 113),(R Z7402 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩,⟨⟨(R Z774 u80 80),(R Z5271 u42 42),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1636,(R Z6850 u94 94),Z1636,Z1636⟩,⟨(R u62 Z2748 62),(R Z7577 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4224 u102 102)⟩,⟨⟨Z1032,(R Z5412 u124 124),Z1032,Z1032⟩,⟨Z1962,(R (R Z7004 u70 70) u94 94),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7776 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,Z5469,Z1098,Z1098⟩,⟨Z2057,(R (R Z7062 u16 16) u80 80),Z2057,Z2057⟩,⟨Z3067,Z7823,Z3067,Z3067⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4880 u8 8) u102 102) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1279 u26 26),(R Z5711 u42 42),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2314 109),(R (R Z7337 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3521⟩,⟨⟨Z567,(R Z5036 u42 42),Z567,Z567⟩,⟨Z1509,(R Z6716 u70 70),Z1509,Z1509⟩,⟨(R u113 Z2551 113),(R Z7452 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3864⟩,⟨⟨(R u90 Z927 90),Z5317,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1754,(R Z6897 u70 70),Z1754,Z1754⟩,⟨Z2816,(R Z7652 u94 94),Z2816,Z2816⟩,(R Z4346 u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4773 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5529 u87 87) u124 124),Z1114,Z1114⟩,⟨(R Z2097 u102 102),(R Z7141 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z341,(R Z4931 u42 42),Z341,Z341⟩,⟨Z1360,(R Z5744 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩,⟨⟨(R Z617 u80 80),(R Z5202 u42 42),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 Z1579 63),(R (R Z6777 u16 16) u80 80),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2628,(R Z7482 u64 64),Z2628,Z2628⟩,(R Z3982 u8 8)⟩,⟨⟨Z993,(R Z5355 u102 102),Z993,Z993⟩,⟨Z1849,(R (R Z6937 u70 70) u94 94),Z1849,Z1849⟩,⟨Z2853,Z7678,Z2853,Z2853⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4796 u8 8) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,(R Z5555 u87 87),Z1157,Z1157⟩,⟨(R u43 Z2216 43),(R (R Z7294 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3353⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4956,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1408,(R Z5780 u124 124),Z1408,Z1408⟩,⟨(R Z2485 u80 80),(R (R Z7384 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3716⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z5248,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1604,(R Z6805 u64 64),Z1604,Z1604⟩,⟨(R Z2680 u124 124),(R Z7536 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4074⟩,⟨⟨Z1009,(R Z5390 u102 102),Z1009,Z1009⟩,⟨Z1889,(R (R Z6970 u64 64) u70 70),Z1889,Z1889⟩,⟨Z2878,(R (R Z7740 u64 64) u94 94),Z2878,Z2878⟩,(R Z4532 u42 42)⟩⟩,⟨⟨⟨Z184,(R Z4854 u8 8),Z184,Z184⟩,⟨Z1223,Z5658,Z1223,Z1223⟩,⟨(R u43 Z2249 43),(R (R Z7315 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3460⟩,⟨⟨(R u78 Z503 78),(R Z5006 u42 42),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1442 90),(R (R Z5857 u42 42) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2518 113),Z7411,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5279 u42 42),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6856,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2757,(R Z7597 u94 94),Z2757,Z2757⟩,Z4236⟩,⟨⟨Z1037,(R Z5424 u87 87),Z1037,Z1037⟩,⟨(R Z2017 u47 47),(R Z7012 u70 70),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2942,(R Z7782 u94 94),Z2942,Z2942⟩,(R (R Z4626 u42 42) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4735 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5478 u124 124),Z1102,Z1102⟩,⟨Z2066,(R Z7073 u94 94),Z2066,Z2066⟩,⟨(R Z3078 u64 64),(R Z7836 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4886 u8 8) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1306,(R Z5719 u42 42),Z1306,Z1306⟩,⟨(R u109 Z2320 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3545⟩,⟨⟨(R Z586 u16 16),(R Z5043 u42 42),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z6730 u64 64) u70 70),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2555 113),(R Z7457 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩,⟨⟨Z959,Z5322,Z959,Z959⟩,⟨(R Z1780 u102 102),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2836 u87 87),(R Z7656 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4779 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R (R Z5539 u87 87) u124 124),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7157 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z350 u87 87),Z4937,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1383,Z5756,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3635⟩,⟨⟨(R u45 Z634 45),Z5211,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1583,Z6783,Z1583,Z1583⟩,⟨Z2646,Z7493,Z2646,Z2646⟩,(R Z4005 u8 8)⟩,⟨⟨Z997,Z5364,Z997,Z997⟩,⟨Z1858,(R Z6942 u70 70),Z1858,Z1858⟩,⟨(R Z2862 u64 64),(R Z7684 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4817 u8 8) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R (R Z5561 u87 87) u102 102),Z1161,Z1161⟩,⟨(R u43 Z2224 43),(R (R Z7300 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3373⟩,⟨⟨Z459,(R Z4969 u87 87),Z459,Z459⟩,⟨Z1418,(R Z5803 u42 42),Z1418,Z1418⟩,⟨(R u113 Z2506 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩,⟨⟨Z724,Z5258,Z724,Z724⟩,⟨(R Z1621 u127 127),Z6822,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2708 113),Z7548,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4104⟩,⟨⟨Z1021,(R (R Z5394 u102 102) u124 124),Z1021,Z1021⟩,⟨(R Z1939 u102 102),(R Z6979 u70 70),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2882,Z7745,Z2882,Z2882⟩,(R Z4544 u124 124)⟩⟩,⟨⟨⟨Z188,(R (R Z4862 u8 8) u42 42),Z188,Z188⟩,⟨Z1239,Z5667,Z1239,Z1239⟩,⟨(R u107 Z2269 107),(R (R Z7320 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3465⟩,⟨⟨(R u43 Z519 43),(R Z5013 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1451 90),(R Z6088 u70 70),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2522,Z7419,Z2522,Z2522⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5286 u42 42) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1669,Z6865,Z1669,Z1669⟩,⟨(R Z2782 u126 126),(R (R Z7604 u64 64) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4256⟩,⟨⟨Z1042,(R (R Z5428 u87 87) u124 124),Z1042,Z1042⟩,⟨Z2032,(R (R Z7026 u64 64) u70 70),Z2032,Z2032⟩,⟨(R u90 Z2992 90),(R Z7788 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩,(R (R Z4640 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4743 u8 8) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R (R Z5496 u42 42) u124 124),Z1106,Z1106⟩,⟨Z2083,(R Z7098 u94 94),Z2083,Z2083⟩,⟨(R u62 Z3176 62),Z7843,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z317,(R Z4894 u8 8),Z317,Z317⟩,⟨(R u90 Z1348 90),(R Z5727 u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2325 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3572⟩,⟨⟨(R Z590 u16 16),(R Z5051 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 Z1534 62),(R (R Z6765 u16 16) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2576 49),Z7465,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3879⟩,⟨⟨(R Z984 u87 87),(R Z5330 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1807,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1807,Z1807⟩,⟨Z2840,Z7667,Z2840,Z2840⟩,(R Z4384 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4785 u8 8) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u94 94),(R (R Z5545 u42 42) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2201,(R Z7169 u64 64),Z2201,Z2201⟩,Z3317⟩,⟨⟨Z386,Z4942,Z386,Z386⟩,⟨Z1393,(R Z5763 u102 102),Z1393,Z1393⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7373 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3652⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5224 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 Z1587 63),Z6789,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2660,Z7514,Z2660,Z2660⟩,(R (R Z4026 u8 8) u42 42)⟩,⟨⟨Z1001,Z5369,Z1001,Z1001⟩,⟨Z1875,(R Z6955 u70 70),Z1875,Z1875⟩,⟨Z2868,Z7708,Z2868,Z2868⟩,(R Z4492 u42 42)⟩⟩,⟨⟨⟨Z161,(R Z4838 u8 8),Z161,Z161⟩,⟨Z1174,(R (R Z5569 u87 87) u124 124),Z1174,Z1174⟩,⟨(R u107 Z2230 107),(R (R Z7304 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3388⟩,⟨⟨Z489,Z4991,Z489,Z489⟩,⟨Z1422,(R (R Z5817 u42 42) u102 102),Z1422,Z1422⟩,⟨(R u113 Z2510 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3761⟩,⟨⟨(R Z750 u47 47),(R Z5265 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1625,(R Z6839 u94 94),Z1625,Z1625⟩,⟨(R u113 Z2725 113),(R Z7563 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4112 u124 124)⟩,⟨⟨Z1027,(R Z5404 u42 42),Z1027,Z1027⟩,⟨Z1955,(R (R Z7000 u64 64) u70 70),Z1955,Z1955⟩,⟨Z2886,(R Z7765 u64 64),Z2886,Z2886⟩,Z4572⟩⟩,⟨⟨⟨Z193,(R (R Z4870 u8 8) u42 42),Z193,Z193⟩,⟨Z1244,(R Z5682 u102 102),Z1244,Z1244⟩,⟨(R u107 Z2275 107),(R (R Z7327 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3491⟩,⟨⟨(R u107 Z547 107),(R Z5018 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1466,Z1466⟩,⟨(R u49 Z2527 49),Z7428,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3842⟩,⟨⟨(R Z905 u26 26),(R Z5298 u42 42),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z6877 u64 64),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7623,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4296⟩,⟨⟨(R Z1089 u87 87),Z5454,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2047,(R (R Z7033 u64 64) u70 70),Z2047,Z2047⟩,⟨(R u43 Z3009 43),Z7797,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4673 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20431 ok20431)
