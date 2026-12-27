import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 1135030264486920288) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9372062976718496792620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 936853185627815950) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 116011094343692) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144620) (lf 91270471270436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 12684927125) (lf 138552693194836) (lf 12684927125) (lf 12684927125)) (node (lf 2023641) (lf 116011228921912) (lf 2023641) (lf 2023641)) (node (lf 132507124957392) (lf 1071957873766367280) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10478164980977407000588) (lf 16107044899) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 1080987063388209180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826975) (lf 12751798280) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933528) (lf 134155988795496) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 123154966773776) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 9150512907644345892928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 765702107344224292) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 3293521) (lf 10403045515) (lf 10403045515)) (node (lf 7449436175) (lf 123156577386536) (lf 7449436175) (lf 7449436175)) (node (lf 132505178595529) (lf 116011094409236) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484269) (lf 1044938478649671716) (lf 16980484269) (lf 16980484269))) (node (node (lf 114908697059465) (lf 3473791) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512781245968695334) (lf 900806791724777500) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120901705) (lf 130856045232238) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798484) (lf 1062977062656868400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140627843104910) (lf 107212987154460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926222979120) (lf 9371702681051725103134) (lf 175926222979120) (lf 175926222979120)) (node (lf 942183) (lf 6272631652368769122316) (lf 942183) (lf 942183)) (lf 17114816755))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 8855211853688846254096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611409) (lf 9372081006510169096264) (lf 15906611409) (lf 15906611409)) (node (lf 128108474212521) (lf 1044928582776586282) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887652997286160605188) (lf 3440993) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 950360687451242532) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 8560118003799113007142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 1335324) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1080958476085461020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 630578717843881992) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 107764891746372) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 900827138461597726) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 936852085981970444) (lf 1990819) (lf 1990819)) (lf 1139544861982818492))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 9372062961325334003728) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 950336496316022792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 127555966599272) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3244397) (lf 5301723143) (lf 5301723143)) (node (lf 16308953267) (lf 113263120072776) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 14161330214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 936852087995236394) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 12214362166) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 927851479636181020) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 6789149491433807593480) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 16376103028) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 9371954888128416448552) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 846770197963816974) (lf 15638241477) (lf 15638241477)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 1135039060579942512) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 9150539923744552026166) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8781587005880947834894) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812293645844612) (lf 3457353) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062944631225090188) (lf 116558836432926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434513) (lf 950350790370050062) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484331) (lf 8707628904894762926116) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398543) (lf 3219847) (lf 44533509398543) (lf 44533509398543)) (node (lf 846777896962130068) (lf 138553498501216) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728663) (lf 1071972722139840568) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 114361826410544) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081172555055126) (lf 16643981347) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 105565935550622) (lf 1117024657037197340) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348696) (lf 720654015100207116) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1121531562716496056))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 139647641436176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695947) (lf 9150593972437638709312) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205353373736) (lf 1062939682751217700) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 1360147563826954254) (lf 139649252048936) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 132505178595473) (lf 1071972719723921428) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211047) (lf 114360215797796) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817677) (lf 10939924496) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015777091751) (lf 1080950779503951900) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 14161576004) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576213) (lf 15838576688) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123705863954577) (lf 109964249595932) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557171361) (lf 9150359766565317345310) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925349) (lf 8707601870102859120652) (lf 1925349) (lf 1925349)) (lf 14020088513050675347548))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 352267) (lf 7600923328666862616592) (lf 352267) (lf 352267)) (node (lf 15906414733) (lf 9372081009808703979598) (lf 15906414733) (lf 15906414733)) (node (lf 136904835670185) (lf 11409817642) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (node (lf 1990867) (lf 950373881590972452) (lf 1990867) (lf 1990867)) (node (lf 1144046262788374734) (lf 1071960076548161574) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509587) (lf 10940039198) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023607) (lf 900819985864507420) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 846754804398145544) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 1556668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9150666011339979096094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (lf 1720444884563640414))) (node (node (node (lf 40133315338247) (lf 3522875) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926672416805) (lf 12214255644) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 1004392885984198664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 1556640) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416606357) (lf 136352864600136) (lf 12416606357) (lf 12416606357)) (node (lf 974937) (lf 14161510448) (lf 974937) (lf 974937)) (node (lf 111225344864161882050265136) (lf 12617859114) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 819742003734659206) (lf 12885450816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8254808107) (lf 1117002666804314140) (lf 8254808107) (lf 8254808107)) (node (lf 1843421) (lf 828737101985349640) (lf 1843421) (lf 1843421)) (node (lf 66528306077753) (lf 127556503011396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6912663591) (lf 1144024267454660680) (lf 6912663591) (lf 6912663591)) (node (lf 15503794375) (lf 9150404810258172526636) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 103363622862862) (lf 15906676901) (lf 15906676901)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 86871082516496) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 7600959383852160712768) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243881) (lf 765699907515662356) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3342667) (lf 1006739467) (lf 1006739467)) (node (lf 3288686631) (lf 138549069316126) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192721) (lf 116011228577806) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 104464610885668) (lf 16175177957) (lf 16175177957))) (node (node (lf 44533509398537) (lf 3441021) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098981675118133396) (lf 139654083887216) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2023575) (lf 116012436914256) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 1540144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88521357615247) (lf 16912449571) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019871287656606) (lf 1144050653250650140) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8389615723))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 819734300642738192) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 9298239982621621616704) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 103365234393126) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957888523) (lf 3490135) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288702993) (lf 113261241024556) (lf 3288702993) (lf 3288702993)) (node (lf 16175079633) (lf 116010826072120) (lf 16175079633) (lf 16175079633)) (node (lf 8523735147) (lf 8781415882289246978086) (lf 8523735147) (lf 8523735147))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642841255) (lf 900812289282998300) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 15570985064) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 104466222612536) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 123156108132496) (lf 131954482479132) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115624304800) (lf 8855301933377975222302) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 8707628891700623392780) (lf 1925351) (lf 1925351)) (lf 139105067245805))) (node (node (node (lf 1006706695) (lf 3309875) (lf 1006706695) (lf 1006706695)) (node (lf 128654404575394) (lf 9371810759746200797200) (lf 128654404575394) (lf 128654404575394)) (node (lf 1062963874826322060) (lf 9298239993616737894484) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9150634525732254580904) (lf 127554087092272) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 109964048269376) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 1071972720797663268) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 103365501911082) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 11274838056) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058262908968) (lf 900825483422728220) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 2056395) (lf 103364831543304) (lf 2056395) (lf 2056395)) (node (lf 7986798647) (lf 1044949475376562256) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348921001831055364) (lf 1116999921515298860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490495621) (lf 7822239234749645635624) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 1071944681774759950) (lf 7852630117) (lf 7852630117)) (lf 1148555360443678942))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460059301) (lf 14227767324) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 116011094310920) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 15570567272) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (node (lf 12013838485) (lf 123159127523406) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 116012436029488) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 127554758180906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 13423370312) (lf 253979) (lf 253979)) (node (lf 172631513186330) (lf 1080977167783411740) (lf 172631513186330) (lf 172631513186330)) (node (lf 2072797) (lf 9127198728) (lf 2072797) (lf 2072797)) (node (lf 113643491687329514818043960) (lf 9003056057440805912656) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875298439) (lf 1008922871206674499) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 8265096202707324796972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 9529851918) (lf 1892455) (lf 1892455)) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 105562780467216) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 9298059838636526469184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 9932505108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 7449485351) (lf 105564391079976) (lf 7449485351) (lf 7449485351)) (node (lf 15101206735) (lf 1098994317085540366) (lf 15101206735) (lf 15101206735)) (node (lf 16175177901) (lf 8560118002699601379364) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 756691601501437980) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385289) (lf 134154580099188) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 1044949469739221040) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 105014166282383) (lf 17046683683) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926222979120) (lf 8264898036627138740254) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976446263456) (lf 87970325856268) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1007723))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 7084306408210998558736) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906463885) (lf 7822347338732888768584) (lf 15906463885) (lf 15906463885)) (node (lf 132506789388489) (lf 828755800662409258) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 136350985551916) (lf 7583703081) (lf 7583703081)) (node (lf 123709085524113) (lf 747687703667327012) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735783) (lf 1044926379994775590) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 1116999919636250640) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1134999473395925020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 15973638254) (lf 614427) (lf 614427)) (node (lf 16712114389) (lf 12752191544) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 756694358199435294) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9150485867354883948574) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1044912086343614476) (lf 1990891) (lf 1990891)) (lf 1139548161054703804))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9150666003643397701648) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 1044936279357980728) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301739535) (lf 3228009) (lf 5301739535) (lf 5301739535)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 116011094556710) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 8781451913285289263146) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563207) (lf 11543273516) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719529) (lf 1080969471201902620) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 846766899026231304) (lf 1810525) (lf 1810525)) (node (lf 16712130743) (lf 1099005865044639848) (lf 16712130743) (lf 16712130743))) (node (node (lf 15369314469) (lf 1116999922857476160) (lf 15369314469) (lf 15369314469)) (node (lf 14295801989) (lf 9371900844932887904296) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 846767998940528654) (lf 7852564517) (lf 7852564517)) (lf 9408965512754617893054))) (node (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884139) (lf 16912449564) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125265038) (lf 1044957718224109576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 747687701318516772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764486) (lf 3252619) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443220153) (lf 139651802185806) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038938879508502) (lf 1044951123972915250) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587536) (lf 1071954575231434800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279038238836817932) (lf 15033172003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980123837) (lf 1080980466318344220) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 936852085713534984) (lf 778271) (lf 778271)) (node (lf 136905641238745) (lf 130855843250256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8486322021408760414342) (lf 1135023667417153620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9150593961442522431532) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 936852086116188174) (lf 16040927463) (lf 16040927463)) (lf 3326217))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 8265006136212335362102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1071961174449176590) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3293509) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884109) (lf 105563719991326) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523123217) (lf 122608164110348) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091627) (lf 765702099828031524) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898509) (lf 3506553) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220133) (lf 139652204838996) (lf 16443220133) (lf 16443220133)) (node (lf 1777815) (lf 950367285863284792) (lf 1777815) (lf 1777815)) (node (lf 132506990739664) (lf 12348489776) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1279072873654419468) (lf 16107462768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200686117047) (lf 1117015860944044060) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 130857722298476) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 131951059927056) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 9298086860234290741312) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 90170691289124) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 7449403407) (lf 131952670539816) (lf 7449403407) (lf 7449403407)) (node (lf 114912858284177) (lf 950367283447365652) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 1062952877159186468) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114909770817679) (lf 3506559) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512781245968597014) (lf 927828389891653660) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15101272277) (lf 134154580115572) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 1071984262045827120) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140627843072142) (lf 107213926793244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421881) (lf 7379472335485979164702) (lf 106115691421881) (lf 106115691421881)) (node (lf 942187) (lf 738667307924226060) (lf 942187) (lf 942187)) (lf 17114816747))) (node (node (node (lf 10000375941) (lf 3522863) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962452104) (lf 9150359758868735950864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906513037) (lf 8855392031758801862734) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803273) (lf 1062942981286101034) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 113261912113206) (lf 26941055115281) (lf 26941055115281)) (node (lf 680003) (lf 116011094540324) (lf 680003) (lf 680003)) (node (lf 9372026984762366017742) (lf 101166210285606) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013723795) (lf 548892) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1116987273641295900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 846753704886501384) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513108) (lf 114361961513040) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 954870333990141982) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1044938477039058956) (lf 1597603) (lf 1597603)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 10603446300) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 950337595827666952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 129754989854828) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 3309933) (lf 5301854223) (lf 5301854223)) (node (lf 1089971177395601554) (lf 116561655005256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 11140849702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 1044938479052324906) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 13087719478) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 954873077803057180) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 8560036922513145774088) (lf 6241820701) (lf 6241820701)) (node (lf 16577781943) (lf 13960200272) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691323431) (lf 1080973874818842696) (lf 3691323431) (lf 3691323431)) (node (lf 4899528711) (lf 9298275998224501112872) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 855777397218557966) (lf 15638241445) (lf 15638241445)) (lf 3260675)))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1135043458626453624) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9298113876334496874550) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9002947934765865107470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294115631238) (lf 3162443) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062952877763674252) (lf 123155906297886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 950357387439915022) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639725) (lf 93469494558756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 3375485) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675520901284) (lf 139653010145376) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2023647) (lf 1098994319904112696) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 127555966140464) (lf 16846348531) (lf 16846348531))) (node (node (lf 1288081172555055118) (lf 16644333688) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 139650863194294) (lf 1135039055815114780) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457348688) (lf 639588116121894924) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1121530463204868280))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 9298167925027583557696) (lf 1925323) (lf 1925323)) (node (lf 136905372803303) (lf 11007164452) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1360147563424301070) (lf 100067101294636) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 15101206729) (lf 14161182740) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574799) (lf 129753378816036) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114909770817673) (lf 13087408144) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015777091735) (lf 1116979577059786780) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1062977069569114216) (lf 16711950553) (lf 16711950553)) (node (lf 16980549875) (lf 15972810800) (lf 16980549875) (lf 16980549875))) (node (node (lf 123708011454623) (lf 116559171977244) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 7084369466302363254814) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 1711436586065756252))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 876587) (lf 8265006115321614434320) (lf 876587) (lf 876587)) (node (lf 15906611341) (lf 8855446078252865290324) (lf 15906611341) (lf 15906611341)) (node (lf 9150666052579048063176) (lf 101165807632432) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731940485) (lf 3162467) (lf 9731940485) (lf 9731940485)) (node (lf 62125695672337) (lf 136351656640566) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 1044951123033391140) (lf 1728659) (lf 1728659)) (node (lf 1144046262788341966) (lf 12617826342) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46731190509573) (lf 10603749406) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279136297) (lf 954863182198259740) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (node (lf 8523800691) (lf 936856487249707076) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773096719422698307588) (lf 1135014319756378152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953940565910645915652) (lf 9298239963929923944478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 130851279847436) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902529118))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 12885426204) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967755) (lf 116007603929096) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 13154648132) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685041829) (lf 138551887888456) (lf 12685041829) (lf 12685041829)) (node (lf 729111) (lf 14966816816) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 1062953977073467434) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 172626681348122) (lf 1135017065582231580) (lf 172626681348122) (lf 172626681348122)) (node (lf 16980386013) (lf 103363220209672) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 130855037943876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 936826793187737614) (lf 16443547845) (lf 16443547845)) (lf 3326211)))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 92368640737296) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 10738630676) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 3288686607) (lf 139648580960286) (lf 3288686607) (lf 3288686607)) (node (lf 12396644407632502259728) (lf 1044951121556996110) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507057823917) (lf 1044925280483147812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750796) (lf 3473789) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098981675520786580) (lf 138555109113976) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076798002143725928598) (lf 127557510332520) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 129755123646512) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282395) (lf 16912769148) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796011678) (lf 1144052852273938460) (lf 139650796011678) (lf 139650796011678)) (node (lf 8302034753247350751392) (lf 7231790286609372577804) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1024123))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 864770297587531792) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906513099) (lf 9372026958916594040896) (lf 15906513099) (lf 15906513099)) (node (lf 136904835915945) (lf 11141382182) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 116559775957036) (lf 7583703085) (lf 7583703085)) (node (lf 15101206673) (lf 14966833312) (lf 15101206673) (lf 15101206673)) (node (lf 8523735119) (lf 828753594659766310) (lf 8523735119) (lf 8523735119))) (node (node (lf 936836693155233932) (lf 1008913528579162128) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015642841239) (lf 1008898681950502940) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 1071986467847127148) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 882808893406216248) (lf 16980582645) (lf 16980582645))) (node (node (lf 123158188531870) (lf 136352529055772) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624272032) (lf 9371810767442782191646) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (lf 139105067180221))) (node (node (node (lf 2617319431) (lf 3326259) (lf 2617319431) (lf 2617319431)) (node (lf 1053936882281627786) (lf 8855337954478412857360) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472298791052) (lf 9372026969911710318676) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9150666052579047833768) (lf 129753110380592) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43431850270727) (lf 3342691) (lf 43431850270727) (lf 43431850270727)) (node (lf 62126769446929) (lf 113262583201856) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 1098994318561935396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 104465013538858) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558232961156) (lf 13087604776) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526455) (lf 927847081589604380) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 10738532360) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 1071971073140834384) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348923200854310916) (lf 900827140072210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 8265006128515753967656) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 10738581518) (lf 7315693637) (lf 7315693637)) (lf 1148555360443547838))) (node (node (node (lf 9740205152083120300038) (lf 3473729) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 15033171996) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 116011228528648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 15839002732) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 3539313) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443138213) (lf 131955220676686) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 127558314950704) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 129753781469226) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 13826023502) (lf 10671579283) (lf 10671579283)) (node (lf 1414197356559417370) (lf 1117005965339246620) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (node (lf 13872496543862660726840) (lf 127557308317776) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 819747502366670982) (lf 1008922877850550356) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 8855392013067104190508) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7674647253467540111374) (lf 7449944167) (lf 7449944167)) (lf 3211529)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 109960827043856) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 101165002326036) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3490127) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 109962437656616) (lf 7449485327) (lf 7449485327)) (node (lf 16174948559) (lf 14161133582) (lf 16174948559) (lf 16174948559)) (node (lf 16980484325) (lf 101166076067876) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520417992845) (lf 3383707) (lf 88520417992845) (lf 88520417992845)) (node (lf 30239992635415) (lf 774706000279355420) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 1540179) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 1062963868517138480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014031999119) (lf 17046986878) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475369016) (lf 8855193846986918133790) (lf 21475369016) (lf 21475369016)) (node (lf 843877) (lf 103364831576076) (lf 843877) (lf 843877)) (lf 17114833147))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 8264898028930557345808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832771269) (lf 8265096218100487585864) (lf 14832771269) (lf 14832771269)) (node (lf 132506789388457) (lf 103365502828586) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477585) (lf 138550008840236) (lf 4362477585) (lf 4362477585)) (node (lf 132505178546321) (lf 950350791846445092) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058063) (lf 1071947978161651750) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1144006672784883740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 16376291444) (lf 1007643) (lf 1007643)) (node (lf 139104664461525) (lf 107764488110136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 774708756708950046) (lf 319523) (lf 319523)) (node (lf 614467) (lf 7822347315643144585246) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9395634188) (lf 1925315) (lf 1925315)) (lf 1139548161054572732))) (node (node (node (lf 13355786375) (lf 3178809) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 9298239956233342550032) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139599) (lf 9372063005305799114848) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742795) (lf 12349341752) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080497675) (lf 3309929) (lf 2080497675) (lf 2080497675)) (node (lf 7717969971) (lf 136352327729216) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406084) (lf 116011228774438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 8781478934883053535274) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 13087637548) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 1116998268757737500) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (node (lf 17114783987) (lf 15570796648) (lf 17114783987) (lf 17114783987))) (node (node (lf 11611185285) (lf 1135014321366990912) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 8855446054063609479208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 7674593210272011567118) (lf 6778560549) (lf 6778560549)) (lf 3162371))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 17046683676) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 1062965519663857672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930661) (lf 6789149506826970382372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394254614662) (lf 3375481) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416491669) (lf 123159530176596) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 1062965522482430002) (lf 1777875) (lf 1777875)) (node (lf 132507124990184) (lf 103366441500720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472877) (lf 1117009263874179100) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1044938476770623496) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 8781713156148537688168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035927981061849222) (lf 1144030866671910996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1044938477173276686) (lf 16577798375) (lf 16577798375)) (lf 3195149))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 155655) (lf 155655)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 7822347328837284118582) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 12751847438) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 109961766567966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 950340894765252622) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 846770199440212004) (lf 16175177963) (lf 16175177963))) (node (node (lf 26939175854089) (lf 3539321) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220117) (lf 131956428636256) (lf 16443220117) (lf 16443220117)) (node (lf 1728711) (lf 1044951124375568440) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 12752224304) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 1135030259721961500) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1121531563521802424))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 136349106503696) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 9371873836529263165504) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 828752502127525924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 1360147563826987046) (lf 136350717116456) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 132506252353743) (lf 1044951121959649300) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 12617809956) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015777091763) (lf 954849988058529820) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 1728702) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 15570108464) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140077751713934) (lf 100066497314844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 7822194193255813709854) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 846766899294666764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1144052860663513322))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 15906611397) (lf 9371900865823608832078) (lf 15906611397) (lf 15906611397)) (node (lf 136905372803241) (lf 1071950180540858410) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731940491) (lf 3490145) (lf 9731940491) (lf 9731940491)) (node (lf 62125695672361) (lf 116560447045686) (lf 62125695672361) (lf 62125695672361)) (node (lf 1745107) (lf 116011228758052) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374758) (lf 104466222465062) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7748434236364146507923) (lf 1597468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1144008871808172060) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 720654014831771656) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 127556101046376) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 1008895937332641822) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 9150593953745941037086) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 1062952875548573708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1720444884832141406))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 11274616860) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 950340894362599432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1540256) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 3342701) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685090995) (lf 123158724870216) (lf 12685090995) (lf 12685090995)) (node (lf 729171) (lf 122608164356138) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 1062952877561839658) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282224791) (lf 12885426211) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184553) (lf 1008916274136809500) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369885) (lf 91268592222216) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 15570813032) (lf 2039929) (lf 2039929))) (node (node (lf 30239321546759) (lf 1117002671837872200) (lf 30239321546759) (lf 30239321546759)) (node (lf 6912794631) (lf 9372080988917983051816) (lf 6912794631) (lf 6912794631)) (node (lf 16443613413) (lf 7674611224670521081870) (lf 16443613413) (lf 16443613413)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1144052856904466556) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 9371900852629469298742) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631236) (lf 3244363) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709974640019669132) (lf 131951999451166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 950360685974847502) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726061) (lf 828752495148138532) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520901268) (lf 136355548954736) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2023623) (lf 14161526972) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 129754989428784) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081172555022350) (lf 16643981379) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1144019871287656606) (lf 1144046255204073500) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457315920) (lf 846754804666581004) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 756683904920027152) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663115) (lf 9371954901322555981888) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 765703206855852070) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 105564659515436) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 90170691575844) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 130852890460196) (lf 8523751535) (lf 8523751535))) (node (node (lf 720655664502898824) (lf 107212047613968) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1144001175226662940) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1071984268823871592) (lf 16711885001) (lf 16711885001)) (node (lf 16443662549) (lf 16375513136) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454609) (lf 116561319460892) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624304824) (lf 7822239229252087496734) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 765688905688498188) (lf 1876163) (lf 1876163)) (lf 1711436586065690716))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498123) (lf 8855301925681393827856) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062970472298791108) (lf 9298167936022699835476) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579048063144) (lf 12617777200) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11611021453) (lf 3228003) (lf 11611021453) (lf 11611021453)) (node (lf 35737416572945) (lf 138550679928886) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 1044957720103157796) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 12752044070) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1243039678052057092) (lf 13087522846) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 1116992771199516700) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (node (lf 8523800679) (lf 1044942878306795588) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773348923201055662114) (lf 954870334929666092) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14295834821) (lf 9298275992726942973982) (lf 14295834821) (lf 14295834821)) (node (lf 7047258181) (lf 765699907113009166) (lf 7047258181) (lf 7047258181)) (lf 140204578824383))) (node (node (node (lf 9740061023700435124228) (lf 3375425) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 13422362652) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 122604673695752) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 13959954512) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685041813) (lf 139651399532616) (lf 12685041813) (lf 12685041813)) (node (lf 680007) (lf 14161526832) (lf 680007) (lf 680007)) (node (lf 13577312605488242360368) (lf 12752076842) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080612379) (lf 13422362659) (lf 2080612379) (lf 2080612379)) (node (lf 172631513251882) (lf 1144024264971190300) (lf 172631513251882) (lf 172631513251882)) (node (lf 1810645) (lf 104462731837448) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164280) (lf 8707908152260916215888) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100616656707719) (lf 1008922871206674467) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 9150485875051465343020) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1044913185855242254) (lf 16443547813) (lf 16443547813)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 94567664025616) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 8855337980866691924032) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273269289) (lf 7231862348601457147924) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5033271307) (lf 3408207) (lf 5033271307) (lf 5033271307)) (node (lf 7449485355) (lf 94569274638376) (lf 7449485355) (lf 7449485355)) (node (lf 12396716465226540187664) (lf 1062965520066510862) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980517101) (lf 11006246948) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035389090457605750792) (lf 3506557) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 129756533588076) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 1556528) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88521357582479) (lf 16912449603) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 7379454321087469649950) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 738678309214519308) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1040507))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 1080943082922541072) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906463941) (lf 9372062987713613070400) (lf 15906463941) (lf 15906463941)) (node (lf 128108608430249) (lf 93469226172458) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 24740957888517) (lf 3391835) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477609) (lf 123156845821996) (lf 4362477609) (lf 4362477609)) (node (lf 16174948497) (lf 130856044986478) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 103365233475622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936836693155233928) (lf 1080953530431176720) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802505322675) (lf 1080956277062172700) (lf 135802505322675) (lf 135802505322675)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 1044938479991849016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1008911880453079184) (lf 138551552344092) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115490054304) (lf 7822320294045380313118) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892547) (lf 103363488645132) (lf 1892547) (lf 1892547)) (lf 139104127525053))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 1053936882281627786) (lf 8855364976076177129488) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970471896088716) (lf 9298276022413756923988) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9150666052578913616040) (lf 130852622024752) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2080514063) (lf 3178857) (lf 2080514063) (lf 2080514063)) (node (lf 91882494649641645356941328) (lf 116561118134336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762089264516544363790356) (lf 14161313828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 1044928579018031146) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 11543085091) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 954868679756480540) (lf 12416639145) (lf 12416639145)) (node (lf 2056347) (lf 6125057697579801018376) (lf 2056347) (lf 2056347)) (node (lf 17114800375) (lf 1098992670905106512) (lf 17114800375) (lf 17114800375))) (node (node (lf 11611218085) (lf 1008913531800387648) (lf 11611218085) (lf 11611218085)) (node (lf 117111478853765) (lf 8855301938875533361192) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 7674584203072756809742) (lf 7315693605) (lf 7315693605)) (lf 1148555359906676926))) (node (node (node (lf 9740205152083120300036) (lf 3506497) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739125925) (lf 16107044892) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 950367282642059272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 15973220462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927820697673220230) (lf 3277173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12685090981) (lf 136353267253326) (lf 12685090981) (lf 12685090981)) (node (lf 581655) (lf 1728560) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 130853293113386) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 14228414548) (lf 10671579275) (lf 10671579275)) (node (lf 1414197356559417370) (lf 1135020364117164060) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 778319) (lf 101164197019656) (lf 778319) (lf 778319)) (node (lf 13872496542763149099064) (lf 8781713142954398154832) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1035927981128999074) (lf 1080980471888609364) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 7674674275065304383502) (lf 7047274535) (lf 7047274535)) (lf 3227913)))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 113259361976336) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 8265069192104676802624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 12617678868) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 113260972589096) (lf 2886000655) (lf 2886000655)) (node (lf 14027448465) (lf 950349691261059092) (lf 14027448465) (lf 14027448465)) (node (lf 139104127590573) (lf 882808892064038948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 3408255) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 819741997224149020) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288969) (lf 1728700) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 1071971067906097200) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8191075032088930599054) (lf 17046683715) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21475369008) (lf 9150341752166807830558) (lf 21475369008) (lf 21475369008)) (node (lf 942181) (lf 1062937482385784844) (lf 942181) (lf 942181)) (lf 16980599027))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 8855193839290336739344) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906513093) (lf 8855392028460266979400) (lf 15906513093) (lf 15906513093)) (node (lf 136904835899593) (lf 104465014456362) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652997286160605194) (lf 3375457) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583834161) (lf 139649520484396) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353681) (lf 122606552743972) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 11140464678) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 900814488306286620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 5239505895649074839560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549861) (lf 127555697705016) (lf 16980549861) (lf 16980549861))) (node (node (lf 352291) (lf 878296495940796446) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 9298086841542593069086) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 104466222252044) (lf 1925283) (lf 1925283)) (lf 1139548160517701820))) (node (node (node (lf 11208351879) (lf 3211577) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 9372026932528314974224) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 9372081019704308629600) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 12752224416) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3178861) (lf 5301723147) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 138551351017536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 1062965521677123622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 104466222497834) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691175943) (lf 12214255651) (lf 3691175943) (lf 3691175943)) (node (lf 136901614297257) (lf 1135012667535654940) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 90169080578056) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 15839232108) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369347237) (lf 1144021520621748288) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 9150593959243499175976) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 8781397854696597929998) (lf 15906709733) (lf 15906709733)) (lf 3195139))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 92369580261406) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1071972718918615048) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 846768000416923684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 131955623329876) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 14161428530) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587536) (lf 104465953128496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279072873654468628) (lf 15033172035) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16980091053) (lf 1135023662652096540) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 12617580552) (lf 1827023) (lf 1827023)) (node (lf 136905641107641) (lf 129757942218856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1384489) (lf 1080987068958376032) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9150666019036560490540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1071960074937548814) (lf 15638257863) (lf 15638257863)) (lf 3244301))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 1117024662070427760) (lf 31339370061863) (lf 31339370061863)) (node (lf 110514274869385) (lf 8265069186607118663734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8707800029585975410702) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 113260301500446) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412305) (lf 950349690858405902) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 855777398694952996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443023509) (lf 136354475212896) (lf 16443023509) (lf 16443023509)) (node (lf 2023635) (lf 1062965522885083192) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 107764756545584) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551833759) (lf 1144037459110920220) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 130851011411976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9187586568371679461560))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 138548129792016) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328513094792527882) (lf 8855446067257749012544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487591464) (lf 1044925284241702948) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 3473749) (lf 11476885643) (lf 11476885643)) (node (lf 1360147563826987022) (lf 138549740404776) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 123709085573265) (lf 1062965520469164052) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211051) (lf 1062953976670814244) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697043081) (lf 136352529055779) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 1008893184392282140) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 1062965523690389572) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 1071986461069115440) (lf 16712114419) (lf 16712114419))) (node (node (lf 106113677910161) (lf 107214597963804) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691389089) (lf 8855211861385427648542) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 7231862344203410636812) (lf 1892581) (lf 1892581)) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (node (lf 368683) (lf 7379562399781945344016) (lf 368683) (lf 368683)) (node (lf 14832672909) (lf 9298276019115222040654) (lf 14832672909) (lf 14832672909)) (node (lf 132506789159081) (lf 1098971778305130538) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11610988683) (lf 3514795) (lf 11610988683) (lf 11610988683)) (node (lf 35737416605713) (lf 123157516910646) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 950367284521107492) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 1044938478783889446) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220629) (lf 10603487262) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 864791188308672540) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 639585917098639368) (lf 1810587) (lf 1810587)) (node (lf 8523817079) (lf 129755124301932) (lf 8523817079) (lf 8523817079))) (node (node (lf 1466531) (lf 954870334661230632) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 9371954882630858309662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 12617613324) (lf 1876069) (lf 1876069)) (lf 1720444884832075870))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 11543085084) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 950349690455752712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 129755124072556) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416606373) (lf 131954818023496) (lf 12416606373) (lf 12416606373)) (node (lf 729159) (lf 14161362986) (lf 729159) (lf 729159)) (node (lf 13577312605488510992432) (lf 1098981674580869162) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 1080973869248479260) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101305045) (lf 846770197561163784) (lf 15101305045) (lf 15101305045)) (node (lf 66528440295481) (lf 15973466222) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691307015) (lf 1135017070347386952) (lf 3691307015) (lf 3691307015)) (node (lf 13893181639) (lf 7822239236948668891180) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 8781415869095107444750) (lf 15906676933) (lf 15906676933)) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 9663905808) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9372080996614564446262) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454243913) (lf 130851414065166) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3293515) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 136350046027806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843385361) (lf 116011094360078) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091621) (lf 103365099257892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398541) (lf 3416479) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098979476094877844) (lf 138554572243056) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1630359) (lf 116011631607876) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 130854501072944) (lf 16846315699) (lf 16846315699))) (node (node (lf 88521357615255) (lf 16644595832) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650863194270) (lf 1135043453861691420) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709622460577) (lf 7674485122781442850828) (lf 123709622460577) (lf 123709622460577)) (lf 8523849851))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 774698303697944592) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 9150666030031676768320) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 91270202916902) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944059559947) (lf 3473751) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362477613) (lf 109962706092076) (lf 4362477613) (lf 4362477613)) (node (lf 14027399313) (lf 116009618112550) (lf 14027399313) (lf 14027399313)) (node (lf 7584211023) (lf 765703199339659302) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674566190327676371080) (lf 878301992559493136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 864783491727163420) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1099005866588143720) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028069) (lf 12617924658) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105563922088080) (lf 123158389325852) (lf 105563922088080) (lf 105563922088080)) (node (lf 869299194305118368) (lf 7822284265248361283614) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 846770197829599244) (lf 1876131) (lf 1876131)) (lf 14020088513050675347548))) (node (node (node (lf 1105927) (lf 3277107) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 9150449830861283524624) (lf 94569476931722) (lf 94569476931722)) (node (lf 990906280788394124) (lf 9371954912317672259668) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8855486620552901755048) (lf 12751994928) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610133) (lf 1062965521542905892) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 11275624488) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937331240) (lf 1135007169977434140) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1728667) (lf 87970057420808) (lf 1728667) (lf 1728667)) (node (lf 8523800631) (lf 13154877508) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274378863047984037892) (lf 1080971124496269356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 9372062969021915398174) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 87970460073998) (lf 7047258149) (lf 7047258149)) (lf 140204310388927))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 13825064988) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 113813078204559) (lf 950360685572194312) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 1071984265401319528) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443220147) (lf 116562057658446) (lf 16443220147) (lf 16443220147)) (node (lf 974943) (lf 116011630624816) (lf 974943) (lf 974943)) (node (lf 13577312604388730732592) (lf 114360618450986) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 237595) (lf 13422362691) (lf 237595) (lf 237595)) (node (lf 172631513251866) (lf 1008919572671741980) (lf 172631513251866) (lf 172631513251866)) (node (lf 16980353237) (lf 1044909887320358920) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466033208) (lf 8781695128555888640080) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875314855) (lf 1008922875703066708) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 9150512896649229615148) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1071934784022118414) (lf 15369543845) (lf 15369543845)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 100065222246416) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 9150485886046581620800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 846770198366470164) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3440975) (lf 5033517067) (lf 5033517067)) (node (lf 3288653839) (lf 100066832859176) (lf 3288653839) (lf 3288653839)) (node (lf 14027448521) (lf 1071972719321268238) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091565) (lf 846777896021721124) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389090457605734408) (lf 3539325) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 139654889193596) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 130856045215854) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 13153894448) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 105014166282391) (lf 16913031292) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926222979120) (lf 7600815249972386922526) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714698912) (lf 765699906978791436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1007731))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 1116971880478375952) (lf 128104447385737) (lf 128104447385737)) (node (lf 13624713357) (lf 9372081002112122585152) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803301) (lf 801734202898137130) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670225) (lf 131952938975276) (lf 3288670225) (lf 3288670225)) (node (lf 132506252353737) (lf 1728672) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 104464745103398) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155217544) (lf 1080971122617221136) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642742935) (lf 1116985074618007580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007691) (lf 15839420524) (lf 1007691) (lf 1007691)) (node (lf 16712114405) (lf 12617973816) (lf 16712114405) (lf 16712114405))) (node (node (lf 123158188531856) (lf 139651063988252) (lf 123158188531856) (lf 123158188531856)) (node (lf 1597507) (lf 8855337962174994251806) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 936825693676109836) (lf 1892515) (lf 1892515)) (lf 1139548161054703836))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 128654337392778) (lf 9150593946049359642640) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062970472298741900) (lf 9372081013107238862932) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1925227) (lf 1310768) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 3211625) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 950360687585460262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 11408900138) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 11544059948) (lf 2080563219) (lf 2080563219)) (node (lf 16711622839) (lf 1008911876090232860) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956932425629850) (lf 738665108900970504) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130791) (lf 13960183888) (lf 16712130791) (lf 16712130791))) (node (node (lf 11342749829) (lf 1080971125838446656) (lf 11342749829) (lf 11342749829)) (node (lf 15369674949) (lf 9150539916047970631720) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 747675606690611214) (lf 7852564549) (lf 7852564549)) (lf 1148553160883421374))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059277) (lf 16643981340) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 1044951121154342920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 16375873652) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764490) (lf 3342709) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685090965) (lf 138552290541646) (lf 12685090965) (lf 12685090965)) (node (lf 974871) (lf 116011094655026) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1044932977064558640) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86871821664394) (lf 14228676692) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953559213) (lf 1144027563506122780) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 882808890184990728) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 129756331606096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035920284480454790) (lf 1117009268907638868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 882808890587643918) (lf 7449927719) (lf 7449927719)) (lf 3293449)))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 116557896908816) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 8855365002464456196160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 127553281785876) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3178833) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 116559507521576) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573321) (lf 950360686377500692) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 936852087592583204) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520417992841) (lf 3441023) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437233557518980268054) (lf 864777994168942620) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8120967257) (lf 1827004) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 13959299120) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8191210140627843104918) (lf 17047249022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 9297915704756752678942) (lf 175926222979120) (lf 175926222979120)) (node (lf 876647) (lf 10738565132) (lf 876647) (lf 876647)) (lf 16980599019))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7600833256674315042832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027366541) (lf 9298276015816687157320) (lf 14027366541) (lf 14027366541)) (node (lf 136904835899561) (lf 882798996190953514) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583703057) (lf 105565330604086) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906933904) (lf 950357388916310052) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 846777896155938854) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 286748) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 954857684640038940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 720652915320127496) (lf 1827037) (lf 1827037)) (node (lf 16980549845) (lf 134152767569976) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 878307491057238046) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9150539910550412492830) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 882808890453426188) (lf 1990851) (lf 1990851)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3277113) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 9298275985030361579536) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 9298276037806919712880) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960523) (lf 114361827065936) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080497671) (lf 3195245) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1098994318696153126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 882808892466692138) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 12215148598) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1144019866924613660) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 747672308155727880) (lf 6510321693) (lf 6510321693)) (node (lf 17114783975) (lf 15973449838) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 9298167911833444024360) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645)) (lf 3227907))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 94568603549726) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 14161084424) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 8560036937906308562980) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187349) (lf 136353669906516) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 116011094704184) (lf 1777863) (lf 1777863)) (node (lf 132507124990160) (lf 1044936275599491120) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1279072873654468620) (lf 15033983072) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138551351550124) (lf 1144030862041055260) (lf 138551351550124) (lf 138551351550124)) (node (lf 2089183) (lf 936853185225162760) (lf 2089183) (lf 2089183)) (node (lf 136904835801273) (lf 130857453863016) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26940786663461) (lf 1117015865977405536) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 9372026947921477763116) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 12617629710) (lf 15638257831) (lf 15638257831)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p38974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44162aa87baa207240442c51018eae1d4c2e250ff9f36426287ed05f031143ee487890d0f5943e63c79094a1ef1e5484ad0952131416e82d8918a1eb0aec72b50f38d7a11ca878c57f070a067c2aa87d2a16742cc41150ef8f461e842e250ed89921e8438850eb81da11d2874c4c50ada137a873c4c509bd43961e684daa1c71274214844ea1c3056c84250df8aba15cc43688bd12160e742c586e10f59437643a882b0315436e2ee86a2a1b3108c22a50d7815a05fa86ac17f015a04b2869c4c509b5434646388c4a19f17842e2408d82de05f2045c08b00120232866c56b0f75432e15d839ca0df18dc83750c99046246c863c86d073923de2fc85dd11ed43162bc80d50319430e2758588a1831c9c39b85c4a17f0af41cf50b78eaa15fc391872f0f3642da85ec5790311229626088a4a107157484150bb917e243c48690b98f261eaa85bc7d1216b1ad435c85c4a15f15dc85750b3923622f283bc57720ed42c60b2819ea15f162445e891b20ef208c48c9076a12315dc84850798aca41e2856c17501ca0672855cf8b21530e6c853c8c5118e21d2852c52d0c861e22851c8bd2143246c48c509f8c861c0a84ec5710d2a1ef284dc8bd1f1542662bb874f0f89425e3e290959232246c436839aa1271ab43e350918aba415c83f890d09d2243c45f8588a11f1d3c83f50758af641d2846c2bd0739422e1f3841ea1133ebc3d55087921e2432842c57902e20622841c7930f5642067d78f8aa0ff15dc3c790570f8a41f6486907b921e247283cc5770f1e415c486890f104a247483bc18909ee1f1283ac52b20cd229626b88a5120220740be50738bf21f42838c7ab0b123ebe7d7890ca0df1d542bf862b0b8a1e8c35a87d0a0db1c4c3d5482b918e20aa835c7590f0941a6487881aa0cf15ac2ca50658a221e12831c0670229240e46288c7120541867c7905f87364176411905b923621b282cc57f0eaa1f4a82bc78f0f55415615e8e56a0a705b47c7817d20a3208c827c91b10313f7e2bd8fdea09b1d54825c7392093149c3c2504782ea067a0e7c039039d41162b683cd09b9182604e8fe08c0f18243038512a08719bc36250418ec21f4a3f6c1c30c121fb281fc09d019d40f6425882e84ef17743264255838a027413b8254a07714b43c2427b8cd2027413d82549ffb3ff441850198bfe406281cc6050d8940de0538556a06b14b428950338cd20942818c66305192e5627f8501172940be2fc86c4a05b06641c4502b8ace137a814c52d0c921e1a813c0a304a50f2e1dc83ca910722ec441467f8da219fa812c3eb00490f261dc84d10791408e0e385b10b7207ec00a82e2a043071c009801b03f616cc171467f8cb219fa05bc091020202da80fc4d102994076292851291ef1bc432747ed80c607e23c5c7ed11ed1e0e3c185010f15236647c88d8a037198c351501980ba07ea3fdc9090ff5405e2b887baa02b16e436247db8fb6001a809c05d04a616c40fd47dd8fba001a808c5e90d45403e36c8622a01b19c42ab500b91f22382804c3b90bae13441e55007902223e43fe5005888a10d42ab484b920e212a801c55108a51ee63dc85450f814006031851291eb17e432748818bf21932390c3b907961c8444088e711e91f9609d88810fca204c0a64fff80ba07da7fec90910893fee0f981f5002616c412b48e58fda239241dc90710753fe646e868091a716943f688d288e30efc02f84710c060fc27fbc6650cce155a7fac6630d8907c62e2802503e2171401287631fe7059c1a04ff18012002c0fb85b104a5216e3348252909f1f9442748159096241c42d47e9877a01342f783da88af05343f48814800b06fc002804f05ba0c540fc4421837e083c18b8421000a0b72228c4570a8611427f7c42d08a53fb64718801917620027f5c7fd1fd323e443f4fe7838201342f781de9fcb2384419c8f910653f8e2ea803503a5233633980a904a91f863f088cd0b493f8633782529fbf159c29185929fbb246c4114fdb8bf2192a07cc5e10c9503de07b801301f13f661a68349152d3f5e1a58abe9fab02a42ab4fd38e12177c3a14fd1814619a412b4fcf8c0a198c3664fcd8e8e3f2e3b98fc9873e2ede47f890110e12e562bd858f0fa2154423946558caa2e545dc861d176d222647788889f8f15ec29484b90b252e765428a8d0c362a3a5cdc019001217ac1ed46558caa2e7430d8b9a8cab187c3108bc88ca719542d386529f8b15ec26285230a25356e10581ff1ab53f0e2bd852b0b293f062bd8499085211d27dfc40f080a144a7dec66f0d8d3eee33882529f733e540d28fb782ea0092210c5f503d5106e21084ff08353ed606a8fb48cdb19b433585569f6b036454348a3917e18a648788a28c4f18a42cd86269f67157c0bd85871f63206c7d7c90f117d3eb6218847a91371d5c3a9879f0b891fbe3f7889a9f5714a42bd849f1f4e150c2c844f189ee13c43e24fa98afa0f9c214849708e93e9e1f3857b093e11d27d2c57b095615a42c84fa39abe35a41078d6e8d9719bc12b46c98d9616c43644fa18ec20e3a7cfc57902e21e540c58f9d8f8a3e6e41588c712453e660b7836e9f2f029c12a4f9582be05cc0d24f938bbe192a7c8c6890d3617127c7c57902da3e227c6c68b0d3a17127c5c5730a2e156c2c44f8982b606227c3c09b013e155a7c2c1b9039d) (ReplayFast.packedGroup 6 0x2af42bb8795156e0b3c1cc886d123624648495205a1fa13ac0c45201a0b60e62885c517221547f63cf879d0b892fae24e844c97d32ab45f48beb09fa140428a852b156a480c3cd87d112ae256c8fe48879202221a8d9d1b30f05469e399878497d72fa45f58755234e1ccc3c051a797d22fac3cd87550afe1f4431b86f10e661e143dc87b705ca1504388895b12ae42d288bc68f24012fae5f48aad152a2fb45f58ab5240e15ac2c0911697db0d1c8f48aaa97d72af43ca910b09d2425a5f4caad152a2fac5f4852917d943768e3839697d32a545568beb17f61e6c28084fd0fa21af45f491c9156a05bc8d38ab114fe0ad42ba90dca34f2a548e4879b208248241b391a6a3fb1e6c2b891fca3f72324046882190f220825f5caad152a2fac8ff8bed956a465455c4beb952a2ab48fd8beb17d2481c55a4be98f3646545f48bec97d748145f592078ad647328fdca95155a4724903879b20820d9c8fd91a7156a48262b59128a34f2a5415a91a7142947ee5f491fb17d9481e54a8aad17f7472455c915515792fae5fd8beaa40b2ae428f9203a2162af2900c6830b8947ee2b9912d118a231c43a91faa3ff15ac89b50dd81c643728fec6950f6e477e395873d216945562bb879522a92fee5fc8bfb0c4214841a69172a2e31dcc47d8f89923615dc8b84bef8af6419a5f4c5730a3a05bc5f7874517d20d34896862123e92fa60b78bef0ec215cc5f491df17523e24411891b117a47748fe51df8abe15cc8fd8875118e231488a91fd23aa290a5f7c57f0ae61f4435e91fd117a231448d88c7104621d48fd904123062ea48ef8beea3fb14742af8573225a161c23f8beea3f7460c5f491f9868e45f28fbc51f221705bc2af85730f2a442c2c4484d91f221328fac9030ee547ce48d891920f547c645e91ef923624648f6c795224147ae34a87b8a3d31d6439983570f0941ee3ca909890c7474c83d8862a3cf157c3ca91e582de42be85791e389d613a47ce51e182e63eda8b9c5770f2a1d1c3b9917311f544a62bd81a92251436637284610cee43628efc0e3031547762bf86bd0fa21f543b08388a1d716041f384a321d5476e1a587490ee5476645f890f103605fa820c581070e41028ebc68f0e7a1eda8eac5810d7a03b43e8850d2239474e3ca87c58aee1f128e8c0cb0049135626084d4a39f147c2af90a38e8e1e542bb90a2a39b15ec2ca8591239712f40d751c9869a2ae282ec57920b906262bc839f10da21c448d8901104623fc0c484f70ee5471e834886e90b3209c48088592301471630e8f24a1bb43741cb51c387be10028e0c147237f149c26f48a58ac622928dec347059e0e7a8ddc7550f0946e62a387bea36f21443f3c00711761f9a7f0c1c51fc146d62ee85c4a3671bc43dc44d78982051c26b51b1815a05ea8d7c5791f1143ce1f390f2a35b41a440348a9918e22a2405c8791015224e48d8892a3571ccc3dd51a9859e0b3452051a7952a022c6b4806b155d469601d80cea34315dc3a391a0a347467c376485b838a216a8d0c6ad0dda1f248cfd0a111d146763c090ed20dd466e42a886ca33314ec299817c89bf131426f519789d613a41915195869a464a872c4c521c941162629044a3270ad426d519191de23b2832c50320c9463e2b886950f6d46363ab862b0f01462e28987810c860fc28c4c5710f6d45fe30e877289b715cc8bf43d387a6136a26fc73109bd461e6b68eb704063a427d1c1e31d6d089675c82251f4546162b887bc908721e44215183869a45f28c0c1e3064545fe89d912ca2fb0ad41cf517b924221064778840a1fb15e487e433b867624328bcc3871e9145de2bc82bb01aa43741ce5175a10e21ba7cec5771f39425e2bb9096a2e7246c8b8c9190f8945be8b6830d0e5a1d042e2516d82a2053c012516b8ade1efa8b4c4290aad459e46288c710ea42328b2c5730aba1e3c8515163903205fa19dc90f11f90ce619c85110675458640f88c71229446e88d876a9f3b3e740c4515f8ec244c62bf9130a2bb0d4c1d7515b828e05f28acc4c10e36135a8abc61b0dd945563a39096a0bb062482e839ea2a711b407b51518aee1d1c3ca82d30f8a453e82d839ca29b0aec1d050b1828e023229fc5470a7e42c28a5c71b217145262bd9128a28f18a447e51458c363d928a1c74720fd41c62b9851f0aba41c242bc36f10ae4506487886290ab246c42a513fa14223ea455c91b115613e289ec75b0ebe171282fd05f21c144ee853839ea27314ec84c51378af612dc294859090ef21e443b5135924222664778898a2671a5425a8452a2631e6c3e9512f8e7e15bc3dd50ff8af243fa896c51f0abe1622895c5730e921e54851c7c521461622894c4bd0b2d449e1a491258ae6147c2af90a90b11448e290861b0ee544862bb90928b0b14742458584a23f03b47d4511d895211e288dc4f3080144662b491178962164283bc63720ee1712467c85f0b4a239c46750778d061e7c3db504f82da1e3c0be904f20ed43fe3c790ff1f11445628e848d0b0d137e2b784dea227246c48c9098a2231e5488550c390da21d448d88c7104623148618188a21f15dc35682bd073a21b448d88231232062427b87c8a21b1ab4376502b898a40aa885c577221520b643c882ca21722f4462891b118e218448c887506e21f1c884c2950739441e2b484b30b25)) (q (ReplayFast.packedGroup 6 0x1d1c8b2527b87be118a88dc71b0c36446a93cc5e50d4540ce0b39032a4ef20ac0c652758a561642451c55b0e363e2c45184d28f671ecc2ab52738abe482c0b688bd1fba061a938c467226a1f1a937c4610dca1fbe3f788f0a4db157c046526b82be0092934c74724cf1e3c3e250138d5e404a0a2c2df0289451e8a384d2a4cb10a4239526387be119a930c6af08cd497e29585989ffb3e147fe82d4a4bb14e4231525b81a2061a92cc15f0289495e30281faa4ab19b436352538fce22ca81ed03d05b94946415892323a9493e3b087d2a49b14a42c8524b823e01f47d94ff383da3fca923d2470ed549262b385230b21491e27983fca48b1af4921c79b0fa14906178822b067d48be3c383c30c1a0ff2896d12d017547762148474a3ab1ab43e451a98ad21642896c7df0ff944ae41b8801018144762b38594a22b051c87450f3807a010426e50d982ce016e02d8512a1871ce4869507787ae434a827c14709c140ce0b08024a02715d486c4ffb8c5641da7f8c575245d3f8e8ea91dc9faf15948274fb98ae6430a390c5d70e4100160e180049f6716047dc4d5b8ae63eca48dc2cf2389243e3a791809213147c8954907894243ca480c2c1235123fe2be911c91f315cc88a41cf8bb6073a477c56520ad239e2b9912c91bf07147fd48d1838a404a33fc5c90cfd232e0e29032918f174c1e548bb869a3f5a45cc2091ab522de0e28ff090f306e47f1418b8af2062a2c6c5730b190b760df82dc878f0ee41e341cd837207320e9c1b903a5118e2ba846289a71304269458b8ae6162a0c3c579030d06362bc818c8f8f15dc3e347cb8aee1f2a234c57508d1119e2ba846688c315d423044658aea11920e8c1b903a1072e0dc81ca90d321e443448b1918e22c2445c8c71115207e463881e8fbf23e43ef481191f220423fac8f90fe91f7648487dc90fb242443e480f9212203a418c909106122d648488de901323bc404489192022242457c90111fd22b648788ac907b243c41e486b923622ba430c91b10c120fe48d883e8fd721ac3f5488590d62212447c8bb111d228645d88a08fef22ec3fb485f91ce217a409c8e71025169648385a4884f241c21347db920e1f6a2d2c8cb0b4922ce46885a48a7b22dc29e48b1917214f2457c8b30a7922b645a853c89f322bc27c4891915a13e2445c8b109f1109e4458426911f223c213488d911a109a3f5c891084d001e3f580068fc71f8c00347df8fbe001a91fc747247b1e540b88f9c83d706ec0f545858ae616122c3c5730b0d4396292856d21c91f262bb87c887a715bc1e950738afe41ca883c57b220d411e2c09046a47706b48a450678afe419a804c037201140660e19018a04f07148134fff83863ffa304c1c50c113f460e28fd0a47318147de4fbb838a3eea7d6c57d1f591b2e0e286ca87b70ef41ed471189921c427cbc1c51f2d0516265814483bf07040ef41f9838607e20fdc1c303f5093e0e2824e8b2f15ec2cb45958af616522c9c57b0b2516462bd859083ef070c0fb41f5838607d20f9c1c303e5138e26284e289bb131426e44e1898a138223ac57d08e916662bd859887e30efc1f84257838a095a128c1c504a1094e0e2825288ef15f423b44738afa11ca23cc57d08f111ee2be847a8fb315fc3ec47d18afe1f423eac57f0fa90b8e0e382e2834716040d1419d8b0206720cfc581033d06862c081a08fa715fc3e947d78afe1f5a90ec529243941663cd9058a2bf0e0c8af50ed8eb643b213dc1c504f523360e288cc9f4b14a47d24f958b023e5291bc7850f0646343a99076a46b14b43218786a4671e8c3d086b920de43043c141a58b020692918c3e90a2548be0c3853908c548b62148452a457190c3c0513fa27e1dba39dc12b01150f4e262873b07a541ce3af9072a4531cec39490b4a44f1e6c82046838d0644f2912c5fb0ca11f06347873d0f81488e2be83e70a2548868a08824a15b160485644098812144a90fc423015a114a90ec57b0ad212ac2c9490d917e243c486921b8aca42e22c4c5650ae6206c2c4500b85a21bb243fc681201621fa40dc8bf121e206c90cc5650119485e0b690fea42b22a448a52138e261e0a88cc57b223148462f1864ea41f1e143c4872720dd483607280e90049208e48d8823235d482e2b98588a40f1c6c8c9c79320e12fb62148be98ad2246624c844c91db243c48687aa89bf23f43b544db89b6137c476852b156923b65f489190f36137c3aa857f0fa21a945568a9517da2adc167839710e623bc47691930ad6164423e86e98e661ba28e4c4b3035d1ba63c087b70c1a19dc374519389b62ad226fc4db17d22ab426f8ab7152a0b3c55c8ab50a5218743298f2489bf2ab454a91c91232136c8c982cf074221cc47788ed10e2240447f879b0afe2ae455a861d0ad6164423e86ef09be19dc27487b70e261db28c9cbe9156d137e2bf887110e6240447788ff11da1dcc37687450d4a1f4226dc9190f362fa45568a950b06136c28a84df068e2aac55b9041059e23160d98e5689bf157c2b98ab7059e0e5c853858889b7136c2af8bed056a0e5c4378875121e231c40d88c5011a051c26f8f8b1565136e8e484db23262ff2901c47f2385136e8e482cf09b62ae2849c48b0dd92fee30e818892332ab454a8bfb1232145429592031569246654a8aad17f62fb45568a9517d2) (q (ReplayFast.packedGroup 6 0x20947ee88ad117a108c2c3847d08fe4d6c55852338eaa1f4c91987d6a70b0d843c153838bfe07ea1f1c3e315654e0690d92b5a10e209248cc2bf1e29208e005808487c72ab41f181ab035a299c4118919256a4d3450a8a7f26e71d1c9b6c0d51f3d4d3655c92db8a5647a295ac82322be2af248ccaad14ce0f8c4118563098206ac0d68abb14fe15e40b6934d157a1e3c96d8ab90a361d1c38d85691f4a2abc30d876b11f623f4850886b0c52421c95a842309a61ea455883c30cee246296dcabb142a14ac1ad87590f1218342b4859108fa126455880d725b623a4886534d942a2aec4ad89570ac61d841c187d70d4a4d3455c851b0e36486c48a891112263e9440f9191155e05fc247861b2236042c376534d8a564d42835c35b20d5208e0d58aab14fe208c55e917f9f1e20ac4918ff18e9e4752411c1ab1fe229fc555895b12ae1cbc55c851b0e921e6c0b6856b06f21eec3898fa5155e186c3b5882311f51cbe2b5852b0e5d3fc60d581ad155629fc0b68a151576158c87f8abd1f4a2abc7f8917f15713fc6247857902b6130428d871b0e92186c3b588fb1fba224c45581871fe20f740688fc1156145fe2958361269a46ec41287930e2623b21f1cab3155a0f8c8bf915f156a2af4997d1f11f154bd602280cea2ff4cbc1f1932b155a4bd455a8ab915563e2c3a488bd11824284457917f26da0e149b9510d857e44329bfc0a300494df603d8024a6f71f8444648d1814623429bcc8bd1fba433c53f517f868a0d7c8bf53778e661e0a9bac5dd0f714cbe55683e314ce4cbc9ba835b07024db29bacaad265e2ad4556915f14fe479c55e532fa5ea2ad47c588bd21424cbc5559373a0f62af2997c38520b14bd655a8a7f1f1622f47ee90cfa1c22aaa1f1ca6707c6433c559465f8cbe1aa445950cf956a2aec7c588bf210e4bd455c43e395660f8c3678a67155a158c4ab895b156a2aec53f81a71f1622f445f90a1210e433c555879324361eb43898677265e448455e532f87020d6c3ac816506821f5c9b987830c0a4cba867cf8b117e421c83488bd214215cc4ad89570ac613040b7879320f6486c0bf87ad10d62af438980ad0cee108c3aa83850fae1f4c1b085450f461e843c184550bf2433a9b9c16507021d641ad87d7208246ec2a285510aaa14b422681a508da12fa1f1c3e315662ad455d9371a40e2ae2808c66920210f8e1f18ab2a65f178499743e394ce06140d880fd02da15e49958aad0982158c4aa8959156a2aec7c588bd117e23041b08fdd20d2421c44390e1155648643c9921b02fe052c0a4886b0e264cec26880950f0614b405d860d155e1ff424587df07c60ff29b7d2b108cd4db61bc83aca6d702741295369a27222f29b3c49b08ed4d961e08556a4c7224c931536386b20eb29a2d34524154d86269935f8786113a9aec55b0b0d4d6e35e8472a6b342cc7c553579f361f22397c79b0eaa41643e883a7074a46ec3c487bd0e5e1c8c2fc933ca6ab18fc3c1535186b64d429a9c74f22c94d463ac91bb07061e243e987d70e6e4d3e2fc90eea69b256c4ab875521c22aac1c1835b26971f4c3eb91bb0f121e8c3d093498bf2177c2e253479f164d160b89343904622f28bfd17f15294d060b8818aa15f05c43ca90ae8c8318d432085c4a67f179499ec6630b894cee389871b20d62ae299cc641079e105a99bcfeb078d4b7606b92dd08c94cd63248788a66706140d8533181ae061a997c38321de1f4a996c2151e054cae559851715693c5e44288389c333c5c2688e18a6531b0435f85c4a64f1f44352931da63a119a992c16d21794c8e1f88512a47b056c91e532192161ea298fc79310d54c7644e882d03154b8e9718186a63703540c5531986de4c5e4348916920b20b448253159f62482a989d0d124154c4604c80cea61f0f9c239530d9f2247f43db530b82da05f2984d0d10b151a0e3478682a60f1a5425a8702a60b154c22953038bd60f6a980c0d703154bfe1ed85e708a54bf602e81faa5f718848ed4ff187be3fc27fcc5a51ff14be632d886aa5ef1d543c4520f8eaa483a97ac71b24354bce33b8454a5e31e6c977c7550fa14bb60a39218a5d7160428685050fb2064c2ab52e98e9e499a973c63f0b89446e44388af223549861ef92609fa70c247e98312a5cb226446152e389ea118a970c6af0dc94b7e355846708ca13d496ec539030d4b6e85088930f1e4b6635587cb09e6119a88ec52322394b5e02c823ca5ab0f0c38990d2a5a715a47e152d1870e067a967c6450f054b362a887bea59717e436352c98a22067a963c64506c61e0a962c3551cb54b0e0b28761070e0cf2960c55108a94afe0f787630c154af60568454a5771d841c387d8a57303440d252b780aa021295ac78f25571d1c9554ff181ae3fc2959c73906c61e12958c8991051135e38984d6a55f1e3c3e552ad89ee1dba955c6ab0f954aa6020803b08a14a9e2a88453254b113402383daa54715ac2c852a18086033a94fc42b0b894a763ae82e10e214a6e29b87ca87ab0f5420c51399fba428489c91aea53315a489b52978cb217243128681116b22d446b52958e8e1f2a949c03d01094a462ef8f9302c316cc3a1414582c20512947c0a31fc14a3689e87d0a51713443b552898cee1baa943c795250b1d1c3e252838d661f22940c3c308a149fe1f38474a4fb) (ReplayFast.packedGroup 6 0x15fc2bd8581071e06cc65954a7871e0cf2a52c5650f264792a51c0ad29430914144549f80b2527630281f683d7014c0f5549b87f61892a4cc57d0afe1b22a4bc6d9292b17cc31254938afa15fc37886c8a9231a342e2548f8bf21b320bdc16d0abe05eaa46c7890f0a18ac860535d8a2e4d72a45d0a10f8d522636786c8a90f18147ff43218062072a18fc32109ee0c7aa42c30b09b20c22a41c02b1f095206031805d08e951fe2ea947b28fb3f94340547b80623e122cfc59b0b3e1a02a3cc8850ff151de3c9856502da46bc41290692282421c0bf837104ca1ebaa3ac6b30f8d0cde28887d10fa6181419b81faa8a3015ca2854738a4e15bc39890d28d771aec1f68472a8e3104c2f0804107b551be2ee85e50f0151b628e847f0b0d503628e940ca8d7439456844e789ce13d42c390b3217951a60b28381034e068aa33c55f2152482aa32c51d09164e2aa31cdb51d1e09b478653d5a7aa0942a30c9b10c3626a2a2fc1250256113aa2ec2570509516628f94590b19516e8c888c2a8b3503c461545787e6192aa2ac00f003a033aa29c5e70bd61ee2598cb670c3a2cc26abcb350c362cc26aacd57042e082c1118d549aaf355c10e82051abd4bf6a298f109aaf4bf46ab54539d4a099c6e34dc39d42370c1338f0aa8a300f4044544f86260504171544d8016006c0a9544b801200540a95449840a082c74740a183220284079544793fe186c4f05445807e510e2f481de9b2700d401c80311b2551061af83aca87f0de47a4465b8a2e196a8fac34b23e950f624c8590a8774dd432654399d3e37041338f0884ab19bc12a543784d63baaa1ace951b5609ac75554339ce609947245431848e39227cbc8cd0cde3e5c2ab539da73a1dcaa17c66f04a14bf61088e78a3eb147c30e91f52415060e30292fc82f305e429a8182a7571f0c9cd93aaa85b147c905542ba3e6482aa14c2471dd1509e23294258a62161aa11c3852419508607880ef0049507e0828dd2a83b1c4c8c9541b8e0611b437d54198b6a16ec36354178c9650562d486c6a8270f349db4f9d82b61d2428f91f31f3a482a8f9d1f311794da69b4920aa82312b434a8702a81f4644375540d8aba161aa05c53708c150261d48594a80f15b42715357a6ae3e3aa02c4bb0c8e107aa01c79b0aad50067ca9401034a3ecc2a983ef08e95006287816308ea4ffe2188024a08b149482253fd9e2e0742722c29305363912906c19f24194fee8fe87bca7f3094c466900ca41b48347dbc19f034606840b18fb6a7ef44f43eb53f580fa01dc01253f3813203d29f8c4a10d7a1c029f7c08102694fb62a8844ca7d7028c36553e9826a10fc09653e79fba3e3a9acd359235d03ae1f780eb08e93a1e1348e86a76f02049db53e5a4420dba0cfc17302be067a9f1cf17078d49660b99258a7c315c49efc6a10f794f763fb88daa7b705cc2ab53d985623c429ebc28727ab0a3c04e8256a7a7157c48453d18d2e1ef2935c16324d54f162b493c4a79f41ec58153cd8a3614845714c458d5e3112964d2c90b2a43c6280850321e14b262a38545070a4b249e5c3850fa54e562b49394a79312e40408529083d4f1e30d8e70a78b12cc2cb53c38f261eb29e0d36f030d4efe1238eeca77b1e8c3ec53bb849e3a129dcc2851fa20a3a9dbc6470976106a9dac5030b294ece2ae8908a7631a5c1474e859d0a4ecc9d88ed0a767096c1338daea76309846da4e859d1e3a1412e8da4a75f04f40b453a58a3e4e929d6c697050d4eae3a78acaa75314cc90553a782b62a3a9d2c51b15f54e8e2fe85fb0a254e8628b851915c94dd62ef9374a7174e2c2c3539f8b0215fc1c9513f8f1e44fc3e2539d9206161a9cdc7470e922b3a9ccc00b04a54e5e25285969f3b14d42998f9ca72b12c42cb53938a5216526e7c3f91cd536260b7856502fd35166c48d450216373a9c8c4910b15356e28f8d5aa617157c985406980d22aca9c7c7d30faa1d6c34190b5263b1cf43dc477190a6239434043e382de05fa034c3e314ce2ab403481ad03562adc53f8771157615ac1bc87c1254f47fc2b584b10d2a4a9c84e477182da28543b88aab263a2af48f58ab9270f1c6c83ec7470f1e486c83e87c4a63b1d841c187d30fae151435286bd226e2ac455780d507be120c98e477182da158c8f58ab90e361dc487f8abc8ee31d2428d815b0af213049958825104e18a4457889109a60f741e19387155e14a425b84170c1a191c3b8834b15294e1e1ee83df1562129435e9264a657056c86251eb8a564462034ca6707c62ab40348ab706f22ad49958aab270e47aa9c6c35b0eb242929c3d15f157a1ccc9c38ab8a7173e2445e532b86f24caa99dc81f10cd4cae4ac8abd0ac647ac39990cf92122ae24acc37911bb1e6c84e465ba1664d72213c5710d2a1132201c733259d01a69958a670ac613041f18aad219e15dc4aa8959156a2aec55b878f1f1622f445f88c120d2421c443935315560d4c0b791e72432486c435817f14fe1eb40a581490e264cec38e871b09a202540d3865b0d02140455c8a1511ba42943c184270fb62abc306848700d2100a9c4c71b0edd4e1e3a38f8b117a42848e953718a5a190c20b50cfa6560f8c5338aad156a2aec55b8abd26e2256c4ab856309821d540b7879306c2483c85284ff155e48cc1c28a7f270e0e0c86753878ae6)))) (q (q (ReplayFast.packedGroup 6 0xefc81255e7855e0e7a9cbc3551fe54b563fd87f28eeb22bc443877525aa0ff25cac6bd094a4e5c5ca8590abcb4ca43e855e3a16a1f42af0c7610fa1577e25380eaabbb1c4ca8e55db8c8e1bf2aecc713068a0c32aebc74906921dbaaeac5dd0c95574e167861d240957461a4815b21f9548e18985e52a45573e38d87aaab9b06341918297073d393e15d8e4eab97224c23455c98f364f42ae3c081083d571635e9580a6334c6485c55c383f60fb4302847aab8318141204f6f8b7e16ec1e08f6eab7f16b42da864aab7b4e8c32555bb8476406412155118b6a0efc2dd83c12a2156e602a80f2ab6f0d7c1da4d8580d63612adac6f30fa114f6448853cab6741cca1d55b1882a194a1bac1bd037e0dd2ad7c74723a956b60ea8312a89f513c18555ab813203ca03dd2d700f6090aacec61b2b3956a60f981f500c2181aad3c8fb2b4b42847f840a98152095aad1c1c1038a0a12ad0c61b1ee5567e121823b0bfe3e4aacec2bf23413b3e0fa8eceab37075414751598a364562accc66904ad507e6a9941f1cad565e28085030679565638387a4ab270154041559190c20dba927c383249d563e2d485b90e85563619882e2ab17562c1435565847a5594121558b8b524f52ac4c7610fad4c863c9931f264113f627e8556ab0f17942f384e2a63f15e498f4c3b8a36148461d5585856e37c2ac1c677051556062548476aaff17943a1557d8e260b5c186528d8d7a4a32abdc3a71cc955e63cd87bcaaef0a1c3cf93d4a03b15f41f3901ca7e307b4012528d839e4fc42a8842f0c724a32abac2471dad55ce1568f10a5af4b5c121557184b638aaab7c3e90c1555b61c183ac8d0f1a1c2e2556ba9e2075496bd2d7010955a61c183aeaacf034423d443187ce10c2ab2c05903f5558e0e08308aac3091c1b8555f8bda1efaaaec53b0315556e19d876caab31bb48c88872aaaf05c48bb5555a2ea0e72aa9c009001603ca82ec529093e422a7e6d05d09d63f32902c1712409554648082c71529553e16782c91529061e07f8186aa9b1c4c188505d8e8e0e7c82e886d0a763e229bec529093e0f9c20b841f00824df2900d201250d552e7ee90a1031614ec942554982e24ffaaa3c62f0c7643ba6abc35503aa08ea598c3bf098e144a064cb310c42355a061c0c3019200928a3c51b228d50de2d485b10ca13cfe0e381c3067d386e12e943693573cfc70d84d11e750fae1f5806480eb26ac4d6802480e7269c4d28024800301cc00080748edb1db42748774a28f451c3ba531f82e24c7a384c31306121c2417153b58342068c2a393b4a4ff128c93f554585920e62aa1c529093e164a9f7c4bb27dd5506253859309fe140c23a8553033954fe30e861b153551fe136947ea6d3157c9b451f58e9247d2a84c3652a1153c61af94f0aa7b0ddca20553ba74a2bfa451c51711454ace29392b2911f0eec447488d877622323f5c3bb0fd541e60b69078aa730de4a90436d8bd60db2a1ec56928790cde0308336a75f015c9d755378146093a968c52b2375241e0b292d0839f15fc48341b98372073a463c033118d1c3638685b90b661b1c38787d8a9d7148ca7552c983564b22a9ac56b24e90f4e29283d2aa670b5c1b9824505160bac144553186924182397c72f20e954be355940b0f8d54b61b78867228220ac48e950ea7ff43240c5447988f211dc1f793feaa57161424595299186464437755278ebe1d6c87790b50fa94076262901caa4b11fc1ef8460aa470c4c18487090e85548639987b8aa3f12d42274be9877a0f045f4551d8a46159c8695513878216ec1df85b5094e544aa8dc3bd078215a4259844caa330ef41df85b50b5a14a425c84170832020432655178e363e02a8ac37707693dbe3d285569edb3db478c86d51edd544e3628472aa231b1423d54f98aaa1ef2a23c98f0c3625c26aad44713f922e66aa94f9117239fc10a8d62aa1f05c4a86c7c52a1713dc85e55098c8a0902a83c37b07695416008801f019e540e25a8426aa03126c21354ff88fa109e1de83c1084d53f625483c1077e4d6aa7dc69706fa1ee2a7ccd551ade3a4c1018eb8a6e30ef41df9370a9ef156c8ec935ca9eb12d4067465b8cb642f2a79c165068153c60ea8242a9df0e0c17154ed83aa0c2a218c0e7086211d2a75c56709b90db626c83da86d70db429d836aa5cf18cc97354e98bf219ac2e2534b8a561d549a554e7859619f437554e582b6061aa71c58b2166062aa70c82d124a4a0aa6fc8bd214251d210ed4d30439045e0338116a9b7002400580fa98d3093c128800b29b52ef606a80d917790876634821c99670e5465954dd838a094c2dd8024a8870114a2154db8b52077aa6cc09d049d535e2f194d5808a077aa69c5ff03e953362f1823719e700fc0ef4ccd8462533265ec7f7106d31e617e87ba98d331a463c8215199931a610b8c6898db1054043421d997a31b410e8cf2a9a317fc0fc54cf86620ca418754cd8bfe01640fc503d8e0a04ec81e81d298d3088c63454cb8c0a07d2a64c05d03e5531e32c8680a98b01640fb54c380b207caa60c059297f17fc0fb54bd82561c02a5dc0ff297301440364b9781b203545cb54b785be0cf28d3c361234d52d64198320a47b1d3c91e54b3a47208faa54d4a91a3d52c62ae90aea95f157c28e9368a95b22f47ee94ab81c6062aa54c3771967) (q (ReplayFast.packedGroup 6 0xfc46e980130d960a747245205825e1d9457083f30a5e59dc39f901301930324b399204acef0d345324fcd859e3f32b3acd531c56080c71953a98a3e4ea2b39c2b5057a2cd28add15b21cd4ea64368875214243449d45671838e070c1a1557190de41a48cc5149aae2392286bc56b22912b8686b812f0ad605c47e38597097a129c573962f15c159be39f902aaa971c4c815528d86aa060a86bd28d21ae05c4097954b069a2a84b06808127fe03440718af1094604d2b06c2af156a56be1be8e64aa9705c41cd886d1fba062c06880e31f522bc29f7caa92b5e2a8a962cfdd2a96062c0b68a7aa51b435c0c296030a3e04bc96288bd117e23247ee906910ee05c40c5960d251a0d349f7908d2cdd43562af90d4acdf03440b88a750abe038c0bf8af3015a128c099566da11a2a8a9f7c0d10f363f8c9f7966381c62a72946d4671282038c85f8a6f251a29d2b06c0d1078249fc0718972a58b239c7c58a7124b71cfc872516b8e7e45aa86bcae521ae2b9c536916711cd435e86b8ae51f1622f47ee855b025e05c4857818b15da1e6c7f180e315c1435e5728ae3025e1cfc53691e715da404e3cd918e825f04e40978adc91db1e4c2b088ec825f4f1409c812f0e36464c56b4e6d8d320a3a097c13915aa581409c966f15a214842b68ad714d615740b69615117a22fc46088c3112641a4443919121ae04bc56c861b091639b424e8ad307be0ff41e19012825f04e4535816d15ae59bc56885212c2a22f47ee966302722b5c8c9813914d605b456b855d2cde2b442909615117e41a486b88c1110e22f47ee87132c1a04bc3b48621258a2a62097c4b502722b44290812f078612d4568806707fe13d492d8132ac1b15b4b3684e2825f5834097566f8ada04e48228fc7028e2b5c535851f2c2a22fc834930aa303056c8c0566d828e4c2a42cc15b10b246bab35c3df01c61fbab34c04302a5599e211886aab8f143428086472b8d599682282ff21c9477624e91dcacc746bc55f4c3d8b621a8a61ccc39091611fc6214c39987a121461c566182e2596e3c9965aacbf247c457876aacbb2454868962aacb7091c33e8371262e1eb2b2cc5bd0d45595e25783cd089d1cb6396929cacab0d4c1da5653a63e108c2295651a4420dc2b27c05500494e2628d9388ac9b146c2b0871b2bae0cec85c52fb8a424beab25c61b14d959161ce9631a38e05fab07c15b15994ea69d49284a5ff4bfc227512585760af452d4139a24a04e4b078e56ac4358c40bf561789fe3f02b07c2bd272a2c3ab02c4b31fbd449609c91251611580e1c78e68ac030b5c1b75125ac02239c46488771182221c45f9069117a3f742af851f224a04e41a68aa702da42140c5839d02fe13d406880ad0202289c099812d08fa019c0408aeb0802186c25a8b0eac0304e453c5007a00e02eaaf7c1712a59573625a8450a55b4ab41cd559183c638caaa7c2d72b2132b6ab08bf088af04ec22b4139abde04e465695312c0a2b1a9f2c0ad02da02cc50b84b52c1d32b6af78a730a3e58544648877117a21547ee81392b9a29a209cd6212bde591409c871b02da580209cc16d0272147cb0a88bd11923f7443088772c0504e62b2816d062a57bc1ca85790f26553c0bf9617005e04e40a6880d1026212c41a87ff27ca0d34656837f156a0abc7264cad954202b412c8699039607546568e2305120aec12280bb06e20254af8c8b110cd4f960b687932a9e585c09c8565073657c4436871510c20b741b74139827204ec9f25649a172245cb23c87721195886af796212c8b29ccb02c51f2c0a5852b10d5ef20aa5882b21c429093a114ab10c56502da2c143c9851f2c4155462e781d2aa9f41a4437881910c23f740b69602947b0b4c1ce490192025544aa78a3c88af115c42856418ac2452a980c171260158fe163839cac7b299c0ea8a64abdf4e549e2911d2c7648749e685610e3658f490e8171217245dc485891114363f74457861b2bdd1fbe35787eeac7b555c511563baaae287ab1cc0b302fd58de02e80f2ac6b0ad459a56018f26486c48589171fba218443b9600a193432485e5633972a1af425285430a8a11cc28687d0ac6302b409953e5a7ca4212b17c0e3057a4ffab16c2bb057a288ab15c51f2c29585e0b69616a2b315848ac56299216245498f93619152108c9b0562789021bb2b12c0cd08a1588e2b090b8ac43585445e8fb91fba2184b0055558f2655543d5561f85a6035c9ff561da14e5852b0dc4990b2558661eb951cac2f15940be56158aba482a3f7c6ed0fde119ab09d6130912123c57056139436120450e561195ce2bcc2418a22a55b4ab487e55eb8eea0b4caf55605917a23247ee886110ee5812ae6c74906925732b07c1332c1b03440c5560ba2c205fa489d1911225582672b8d53042a38aa956c87109d64ab23bac61b0a4222bc3ba84f32245581e0b69176ac0b05c4b01c7932c03062caffc39d2bfb0a4c1b84599897a1662afdc2b51f9957360ad95ccabf3191c12152318ec648c2afbc2cf0c3a0d3490248898a422222afac79b2be70e243e952478e7a1cac2e248a7a0e6192a24fc529093e1642444c4d3114e18a444488fd248d1db630e876c8edf3f243b755f1a17245d41cd52ad915e4ab2af7c76b09ee4212af6d2b521c157ae43883a0a057148c81555e98a520f9c24f8418a04b) (ReplayFast.packedGroup 6 0x416457f56b18d5e2be2a97c7c909e654bab57d0d12c2949dea3a892301c649dab56c3ed08e9509e33686c49823121407186af284e0632570cc1115c23052608c48b182131562ae855b18a95aae29390e8a6134c2449156a9acf22bb22f5c5eb08995a9e00c801f077e03cc23a525d91263f7406b818d031613d492e56a586c20eb279dcfdd2cf518e679d83f91e7910c625184308c5b18e431656a3868a0cf2316c62d0b895a8621680aaa6cb131c9b2569f855e0e729b3c6bd26cd5a7634c84528edb0d343b656958922163208bc0ad022d291eb4a8a4709223052b4dc6030d8d5a6630d86e4ad2f11542288429097d5a56246848b14995a4e2ae9056aac7071cab15691893a5a3e2148476a59b1a843df44d988a2114c26c92cc9f5f3ebc3d6568d8ab6134ab45c7932d1319f43d656878852126c229568581c62872b41c647082d4d9e2149366a2d315f48b443d987b2137296fc0d725bd5a0643e88d6a5bb035c96e52898852125cb3c84530d4a4a2296ed2dd09ea119ab3fc2cb0ddd59f638d876aacf705c498d56798852125c9875425848e59e2231c8291fba226445e942508c559e60c582a7108220a2972c7d10d4a509c0c585350a72161c9728464acef1d841c187d6a5c7035c971542790523f7444c88bd284d4d6e214849b26b5073e21481ceacd712a49ad562182521c0a899c57122654d0e9a1858695c3122c57055ff86fa0a2a80fc481203d56b630d952aaa5b38ac48e417b8abe4c540bd4c11890a30428d0c2b923414b161f68512a3b74e8c3265181a1da42d2273c61d23b504be3a4834b230103269e280c92a5a4f1496280c909ce2b5428d856315ae482c4608887115e22fc83488bd1fba04bc4b3896b21c22afc3b091df15b257fc568861b091656b427a84f707fa1dac268930aabff032496284e715aa146c2b18ad7241622f47ee816d031603447d480e315a556b628d856315ae482c45e95279fba4c928efc79b2026477c3e844e7a58a0324097960515ae549c39f946b20262b6430d896512d215c456b848b0a42157c90588c1110e22bc45f9069117a3f74266816d217a062c27384f702b2055c20083fd0ed60f0c01685d709c60f2c0a3887b02f602443ed55718d4203341be959aaa5b4b1456b9527a3ce2b7aa0bc37d2b594fa61be8aaca58b032453550d5aa4e1f4a82ac24f277d407e159966a9f270f642714e2ba2820dc2570c47f183d241671581ff1c65203e3a4834912091aa684b957107350db61c7833d05ae1e54a9640c9819204bc9f4836d20aa435c3538b1086db415406493e906da2c2c353c74702da4a1c3ca8f9f123a24948a088772bfd0db69f480c902da239c45e92c501a222fc834855f23ce2c4425a962081932b841f9812f0eca1e6c1b686cf0c3603242b58e71031341ccaea8f930f6d03263538ae106da186c9f4816d019207f429080fd03120d249f2895d12c2157c473848b117a22fc4608fdd20d222bc44384e7217a062c20083fd09ee05640ab802d0ed601b43f887f30fb6203c048901f02f51a9e570836d0c361b3c097879b07e61d943b086a70ad6165c73887d1094e41cca0b46a786da04bc9f48ae121aa0af44be89790c361e6c0b685212c5e0e749ff8af110da21c443980d101be036c7ee8861115e221c8c890bd09ea13dc0ab876b0e264a74b3b86ed0dde10041fe86a90d4e0a842e8802d24a61e5c1b8567792f625fc3cd847d0ae210a423a83ed2c2f3e443db50d58c3605b4290855f11ce122c45e88bf11823f74834888709ce062c20080d100ce43520c4cae106da186c9f4816d0a420af40c4560d8a6211821b6c12f06da435c2c19616a7cb0d24563436d86da04bcb068e5686db4fa447388bd1fba3e3c1b68ac927d2239c45e8fdd1f1e22fc834855f02da04bc732837d02fe4f94555436da7d2239c4648877025e0db48b8c39d2b5e598a1b6c76127d2239c45f9069117a3f742af812f0f3615fc0b680c915c214843b28fe30fa21ae485e818b02aa0344a3396210dea39c43b491710e7e39da025c04b06d959b6164839c9ca709b47295663857a0abc55b5617a78a2c12afdcfb90739574e35786eca7df122c2c653e9825e395c732837d055e299a920c5ef07b548161209241047545f67ce8a68a2e332dc1f9852f0a260fc4238807727d2373c6a949059f1e241489150938c36424a7e6d31310e939be3a391708b2715c406686a12c85032657083f30eca04bc8be90d70ca615ac0648fcd15462aa4a9f8a6502da4fbc35682bd124639bc8d0882b0d9211f40c5859301a2585a7e6cae10a4218841a68fcd02da0ad40c44fcd95c204bc8be90d7069a18840648a751f9a29ea8bed17d0192481455091e7155148160648ae10c420d3490295fb161548168ca917dacee03245328a7314f64ea48be40c995c20fcc09787650192435c3298e710c36188455140c9819205b4902834d1542157c4738fb9117a22fc7ee9069031605fc06880ad0266598c254966ca40b0324570812f240a59e455095d3160959e62909466a40b05b43cd85210eca396c1b387610fa61f4419486b91c66519c550852107e61d943108e71031219440ff85e31c550326b3b8ae107e64814064567388fe196a902d205025e2b841f987652cee1e6c7f18cb70f3615fc72d83670ec21f4c3e8832b06521ae42898e3308e2))) (q (ReplayFast.packedGroup 6 0x4472bd8c1a707690eae0d383aaaf5f0b5cbd6c1d5061d5eae29387392f530d848dd57a78e725aaabd2c5690932113abc2c6492f095e8e3aa9028af4306ac5f7527b890649eabcfc16f10d55e768b690e6af3715bc2ab5799a2c223babcbc81920d2428445f87c509d2482abcac16d02fe20647ee90a1264a13dc9335793ac16415abc8c79523a65e3e48e91412ea944ee473834d22755e369d1864eac470d14a3348b18f26130438d88b1122a588abc5d2212ea55e26296864eabcb0d84296875523761e2439b87270c7a5792bc3c52d24455e16296841eaf0711b436451db8bc6476ab73c1c703860ce27b5c5cd2dcd361e6c38f7f07f23daa8a1c5610e36450abc0c78f229e4a12bbfc2b90d5e0aa2bbec3790e7e4924a8e843d0f71402e30e900aaef71ccc963577986924252bbbc017003a03d23f7c0d90fdd5dd615f8a1e94730aec52c490192022ab4bba8bd5059628e2bbac2c3058a2932052c0a501e9353e6cc80ff1a9d5dce7f580beaee35dc47114e8384ca3a0a61ec5a718795dc671a82611b315a6e289866d2d355dbe0b6878f212e13dc87e576d8472194abb5d6f3285e1f422fdc5fb27463efc1ed85270ca540d6327864d0eb240d290ac5270ade5cc28acc71b243648548ac4f878ae23e1ab2fc7472cbe4a1aad9d5a91d954f067b087691eb54c763cd95b28d1f1a3c98e481587be120c06b93c08f830d4440a970a8d071e6c2b590cd0f7a1f0439586832bc55da61ad8759067921661a58858ac3715a4b0d56898aca5a22bb3c4a50dfd5d9629583610ad60de4a9c87332e4e5cc2bb1d0872d15218e4319752aec34504ba9575f90c25d4abaec03f01055d6e3ca95eeaeb306ac83a575786f60eb2baac16f2ac15d4e3c99560aea31e4c7cc574f9e2a0e8c781574d8f1e4482ba5c6972de15d2628f927c9f9b3f341ce531389d24c4aba3d0410aaa06dc48357458a021a949215743a436051c16b8713061d5d067ee88612bfb57f49a0573f86c60754973823cab930df4ae4573d86920e6ab9dd1ed2c8e2492b9cc06303ed5cde83787a125dd52860ea94a0a17f232443b90bea6331e4c98c5735a53622f2851c51f21455cce356950aae631eec3c187850bf647f2b97d05b20f54a9e7ae8ea504c63ba28f1d1e32a1a22f22f5c4b10d2a15ac3de87b9254e15442f5572daa16431ab95d0872d715ca634885c4ae4f1cdc2ee8782ae4b1d543eb57238bfe3ffab90c5e107b55c7e369849588ba1252b8ec259049d5c6e34c845083f31fb40fc80610a253f967f281d2ae33104cb8257178026002c043571584ea5332b89c0130016020ab88c6d5298d5c3e36994c6ae1b04ec0a6570b8e0a0b720e8c5d9006a07422d0c3170b415c260b296eb2e0f15540d257058bc2194225cc4b9249950fe1c2943eae0705cc0ce5541894e5502b80c171219109f613e94d68e43134438287208407080c10a8ebcadff35f41fc8f4eadfb060c30280f728321b2436390410b5243bab7dc6d90dbe3e0a09fc13f02ed538e0b69358a8f31d2442c539d8a3e4e7210ec21d2b5149ce28f9272a0db05b4a714fc783523f1a728d06d205538967288e248b4320ec42581eb0b420b72481c5cd07f20004a3c83c68f6b147c30d858512061daa3d9c7b50f655be679287691e595bdeb7b8f250dae3c7ab7bc6db0db23dcaa72c17129c95bd6028802701fe01bab51c0a304ad552e02a80851cb3002c07a4da59cb23692a3dc8bd1192218443b836f07360b5cb514f898f1e05b4864839d09ee3e2294dc89321424a6a8aec56520d2421c90c915d2171518e40c890b2432486c8aec1472a953a8e1c0915c921b24347c54e9983c60aa2746c01303ed385610b947a9b4f024405d4d9380b208a40444d919b2638546c880371b4d385601780331c29389e7468e99041639ea712ce231c4a08847134e599cb2518c1338dc49cb309b41348db49b4b3a8c6d294629ca3394410b82131cb13946728821b1c954c8e3039322a19b1e6c86656f38ce20942b78c37d2a414b8e4498fdd25c55bbe8a79286addb15bc3cd87b6add71d843ec529b88ce1194279929aa2131f1c8848370aa8303b4aa081a90a86151c23a96e98a1e067229cc5dd0ca106360c6818b09ea13dc29c853b08d244d43e556e787f20f1ab72d3091fe15b8e1b283b4adc3453c97456df82b65b760b690c8a4bf12f492f56db8cd2409ab6cd0e1216658aab6bc55f24155b560b3833cada70e2482c56d1a16e404a31ec63d0c6243ba8f1c1710f2a478c2c646f98d2a1be296ec8931fba4b72b67c55d0b155a369738788ab8f1574b4550778e6a149c83b554183525502811c5172d1930ee25d95c68ce7147c61d40a98ce602a2810c3312042408c12b518ba31a462a88dc5192235197e1dd865ead9b1c0421e86fa8ceb10ac33a50bb8aba42ecb0a56cb8e624392b63c5272d8d5b2627888bcad8f1cc4835550d82e242847ee87952a195afe23e8452aabb181482144f19fba55742785637814658daaaec0d52ab944e689c96bead8b121c2c5925d11795b0e31883e9082d4b9607192e49f133e24436550b9fba42843e387c90a76542a862d0a121bd13c68508fdd09e243126d2c26b1b495b063ab8788ad7f22f42c556bda5ce090ab5dc3c1077a1152b5cc78f0f59363e6c7810b1bd55ade3899056ad6b0d1c1cf56b39602) (q (ReplayFast.packedGroup 6 0x2fbc0d58aad1ba62ae486bc39b10da428483d8871115e1d2455e8fa5155e148489195d7156e1c4c8094dd386922ae25f7d075035614ac50a8a6709b60d8c53384db155a1ccc96791bb156e2af4169914f20f50db61b68aaa937b2aec4de8bef035a5ed25f7c9bd17de03f40d74bef86da2aac4de81af14fe2ab455d8a671f1e3f7443684db17de2adcbfa973d15712fbe2b584b9155e203c55c852b0e660d8c8dd923d157911a62b58469239926f69e28abb06da2fbc280856b0b2e5fe41f99075272a26f455e8a7f1556299c7c7882d124a3fc455b49bd8312490c7389153137a374c06a8a14972b0e3473444698a0257d21b6cabb0ad60db49a68abd0f361d84bb590412bc25fcc234859721ae454cc03446995760db455e879b2082457c0d7940b15760db455e934d2fe61e6c82095e10d4a1d84533816d0ad62e548ff8ab1155e038c23457f3956e457c3cd9041155a1d942b582bd2fe60fcc30d8f2503131e6c0c457f3aff206bc25c8aaeaf7312e40d7540b95760db455e879b208229fa879d0d921e6020a94ac3df09021aaca059294af6b06bcbbe97f2a76b080477f4e118e565ee21b6cabb2f6a0db43a38a1523a6248c492882b10ee59ec53f8e1121962ab2708ce1130190db69da856b241248ec25e859114ce140428184db06aa29fc0b687c306d94ed69da8aad2cc65bba9dad3b5302f06b49e253b58e8e299c50a8ab70d5a605c55693b514fe05b43e498199f364c6a9dacab70d5a1f0c2b581ab07024ed42cb97831ecd605e8a88a14b02b0af4b77581385765bbabdacabb2f6a2ae483a9813072a5b1c0345813957228545338aad09b60aecc058ab730231ab4c0257b5957615ac07e8ab92a6a5ed42538aad2fea1f0c55b86ad0d92598c795580f8d923caac06c3791d45602e29598098eb219141ae8788b00f39246e982931cad4ed60d58381276960163ca97f6b007154c226463d87061d841ad863d0fa560060d5911cafff232443b90caa137542c84d5785a41613ac842450d8a1a5e12bfec739205554be85088930d561224a9757fb872a06babfcd21d155d5fde8a787c6afeb285455d84bd2a695fce0d7839500d12e8e1c39588937b2e9c5d4861b174526ee0e181c1047911a64dd83df08d126ee44e882d031629fa234c4690a62108cbf988191fba062c4dd89bd23bd5fce0bf80ad22655fc60cc80f6866f0cdc991d00126455fbe924951d0bc2102c258864ea0a305b4985905121794f6e26593daafdb1d6428957e584625302bf1c7570c561e22bf0c7570ea61c0c99f8700afbb1e7480b56ed834e0ecaa3cc8611f3150ce2b785270e6248da9eec39500d20eca9a1c55f02da4d0a7b5c02d1ed54d3e39f96eca48300640118169166118f63aa852d0c7a1e228e5cec1042e3aca853c4af08a53ede3aa9725269e1f4a723c471034939062bf94cb2b52153497748578652532a18fc857063d38fe0b894789c7707d4a65875f248538e60d181a10a2215549e54e3783ea53240f985b500123eda716c01f004605dc9b24e218b661942708c1ab14fd373625892489a9b1ef417c87b68fcb44748e592488c4f0e5c853935c8beb12dc92445a18bba1bc435143c980a20fe403793dd0c4d00a6014807084fb091c71d97e31c42168471f85d304fa0fcc2fa4037806e0f222fac7e5060200dc70845a184fa0fccbf18e2104b23f9c0fe8dcd1c7216846a694cd0452390471a8e2d0b921b7c2fa86251c76235418182eb1076212c7238e370e0a10822d0cdcd1c725f8c71085a11c8e0c0c71d4dcdafc6388417a8e3a8b435f8c710804d04b23f9c0fe827d07e619dc2d08e2d045650cc71a8e412fba1b7c3b48e3b0c4e0c0446d8e110fee00a4bf245a1afc6388412c8fe703fa09f41f980531b9a384401480710fe2168471b82eb1c75168609d85a09b9b5f8c71083011c751f9618083031c22391c1e483031c8e13443f2427d9b9a3534bf18e210cee0964a198e352fba38ec920827d1fce390471f83f904462a6a920d7e31c4238ec18081fd2fc6388433b94332fba011471d83031c8e17446e68d4d1c2200a4bf68e3f2482133417582f51c6e38e409d8705029a203440b85a10f1638b438f822b2fc15fb601497e31c4238ec1818e4709a25fb43f2c7e505d638dabf6d7e31c4238ec18190091c8d3736bf18e210cee096401f94331c6a5f7471d97ed045238b414b8dcd02324c42bf6c2590606391c7f38e3f05d60c0471b8e11006e13443f29008afd7015c04157e9810a5f9e00980ceafcb01c4000805101fa4c446e657e384c63922735c4d11cd55f863b48e409b2f5f846cb825b1b295f86133825d1c415f7e6cf8e5704ba3922beecd991b3a097c6cb57dba38e4232b5ac2cd2d695f660b6931aafaf05b42af95faafab200405d57d39fce13825dbc51b0e360e6c5db95d6afa3457443757cf8abe05bc05991d90b15448698d8f9b2241543e48e88250f2a543aa3dc16f28f55f36296875906ba4cd278bcf1703715f2e02e80f4af93241c2aa92baaf8f49ac28950c7aa1a431abe2c3df0906119a938c6b324e15f0e3ca87c6ae6b5cd49ae519d8eaa4672be0c51f0e8e14dc298938aaf7f210c44e57bda206465a89fc51f227d5876b0e839caf77146c89fc71b0e8e44fa696c6d50dbe34b2bdcc79d25395ede0d980c8af6b06b47e157b3835a) (ReplayFast.packedGroup 6 0x7c00c841d010a25c414f895300d603d406c82b71a8d0a7e6fe80fb01fa004400c841d010a25cc6f184871bba3dbc2dd801f0b6a095c1b280d903f60a7a1b2c3650eaa0e0cb3b833d28324d8c17792ce853f007c00c80f50b7616d4a8484bf0d8e37946ed829f1c1137f607d841d1bba378c3aa85031d760d843c48973090e16ec2da8dfd0c8a1b1a6fec97101fa004400c80850b6a16b432789530dea37f220ecddd0eaa15fc2968b31083a3aee01180192cee1f5c1c28168883b37743aa857f0a5a2cc407d80fd083a5062758c52d06ca4cd220ec52d077a00441df90a50c860d94bf5841c9cab1e6c2bf85711c59380e05991d89bbb380c6ee836112e603ec6f18487077a265ca3995390e6637bc35089770cee1e0c4c3895b0ab660bc30688c3232259fa722c6a12a71380e6f1899f0aba42bc4a68de30aba25cc07d899f1bba121c1de8581128a5f3c972930912b622fc4b1837720d2421c0b2982b2432486c4bb84d11e9d37f60358d829bdf1a54a9c4de39ede25fa155c0d70f2a122496c40fb8556267c4a28ddd12e624acbd58def06b60e0cc10801f003203ecb52837727ba16ec00f8257129a038c1238de29bdf05bc4b98f6f1bba24ac4bf897706c2379c4b187550afe49044a6852d02b659cc4b84de7870a5bb2231c3df08fe118a6eec40312d50aae20182ab12d5374627b87ca85571f0c7b789730b7616d435986cd125625fc6e885811bba03441558165303660ac296897712e211fcb9a42ab8d6616fc01185b500320b8c4b181fb0e9e4a0c49088410556091c4ad8de706ee3b226f3c1e30522254c77c8365062e3c02155c5bb003e095c1558ed903c60c5c4a9835f1db537762dd801f04ae16fc01185b5003251a4171896303f637746f38ed91d620c5c1b08eda9bcf0a741498eba9bbb379c6ee82911bdd37462da85bb0d9a007c4b98019129a03ec0718e031bfa0e942dd801f04ae37447228e54a6134c2483d504f843e083475e4f6f88063dbc4b5894d03564b4a7b7c1850806413c4b591eb0ad214ac2bd84c70046007c0bb8f6f0eaa4904a0c9676a09f54d482784b31255413e8278972a5b320b4492882911324b62827cfa5084e035ca9a847d0ad606142bd898712e20f7c716879b133e1aac9b793008807100c827894d12e614ac0b8856923d6261cb0f892b09661642201c40312fd441e1ca96d2a09f100c827897f23d6261a827c40312e625fc295904f125642460d49106a09f2514c1689770ac605bc169839d2c8a21b443780ad2a5e421c4cf856930465aec4cb86772785100e2018973129a413c2ae909125cb51b4a6f858aa12305c4a56504f880625344b983bd132e53fca3991e312ee267c28b87550f364b92201c973077a413c848899728e64bc43cd894512ee5064820851728ce258c1a283470806254a848c7550b021574848896302ca0e1cc158977305e22f44308357067a0b5cba88944a12315743c985bf00460c541719091128a05bca339615068a0d1c45e88bf1192254c4309069210e21dc1b88d89011a1eac1ce825d028e1c4cbd6895ab05f51b49ae94df92e211f42429371130d424628b89770a3a25c439c90e4a09f0ef4a6f855d133e25140b790910e2660bc4b1907b26a6247428a851720d225dc827808cb05f606c28a91112c29537e4cb8973077a51cc4cf89770f2a53fca6f935ca9ff25cc242898712e611fc23e94ff26e2279ac11c755305e608ac1ac56b0a5647326e7cdcf1ce128361de89fb28e62832c19c3bd0022008c00f801900ea51cc4da5831870e4162c17d059032e41d2c16c3bd0e725472c15c5270eb22cc2213c4b1084d23f69c4871b11da23f2c14d2c9304f1e6c716582586ee566ac11c57b0a562cc2c10c1a7303f0e041d9581d834e38dac0dc759301b16040b28b308a9315342a48512a407147490154f98a8e53e2c03c6af18491a1e3498686afeb172c1fc8036afe71e9c1bf57b58a561e02bd0c1992b714dee24897ce87c30f7c1f0937aacfb146430d967c9a7f040469f4e5980123962ac8c8612ea14bee45f90691b1144feb0a84e924cd38de1bc8bee9bbf1a6437f4bef86c20ed23f6ca950fda0c544ab81a71c6e56423f6c1a7152a0e143f68abd20f62474843914106962ae41a281e3062a435c55d8385157a1e541a28a9514ce05bc90d83710e261e0ca698ebd05260ae410f82131bbe2adc6b28e8101d2190c01f80888fdb0e1455e8a9503c6069c18a85810e9e41ec48f8923220643448cb832302aa2fbc55c83a30fda5324a65819d14ce151c2a785531f8656a423d8ab50a5a2ac42af858708fe2aba5f7c1a7152a078c83d891f2206465c4578385062a160497d84e72ff22abc55b8ab517de44fc55984c50a4a56a41d1c1e31d863b341d18ecaab4f084c75e5383ab4e139a867c23b2706090a72dc57122d12fbe4ab895b1576396c1bc83b517de0ec272dc9bd156a299c55e855f219e2aec26d97a106c6396abd0c34508054d36850906923324262737c2bd2fed2fbe34a857107461ef425a86950ae215443ce844d0e061bfc2f094e8937b26f41b68a4383524f121b6c36d137a2aec9a68bef148639bc6e98aac9cdf0d1486b4a43a69a5fe45f78a4325925e8428a8ab9157a1e547378621152a502e1af90d786f20ed2521d34d17de290c86b8aac94872ab487a8a42a69b))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc4b14939932e157c0b783bd240e464cb1589770e2622fc834817d028e501a493c56d2a3d100e4a2807301f625cc2018927127658ac45f90692432051c49c49278abe109c49e8747285a22f485092828ce70d4c1d64427a87e3952201c9450abe147c0398973090e161c45e8fdd084e19cc4cf8977240e265ca1f915f08062532339c487133e15fc25b89970ade17d6a1f9826896f157c28f8587117e421c83483bd07821e4c6c487ad015a15b49794427928a157c4b984871c1110761238154883301cc9ca81ad06c9100e8708962839b0d4cab6415583c60ab47574073883a07344b580fb00e6055420c897f02aa109c26685bf0b5a47fc3a18403077a00440118fd906ce054c4d5442792fe17d44bb4419928a239c46488772e7a258a0aac3bd02aa251421393b7232a254a0aac3bd128a05bc339857f0ec210649db897f0a522cc4c06815512a625341a690fc883325fc1de8011077e00642948403096e1062339c97f23fe2702039c41d12d601cc4a288e7119221dc846898680e703ec0e680732a3225fa039c1cd12d625cc039892b12fe19cc4c3476f8e920d243b7467385a612241de80110782007c2b484ab089e113406782831e11117e22f83b70c73051c82244bf828e1c4c1db899686d314941b44073883a07344b58073097e157c47388bf20d202340a388c910ee4114307d0cb143d12fe28f89ad136224b42929695117e421c1b489b50aba42e422fc71321c90da61de856f06d101ce20e896b12e60044011801f0032156c21389b1125a121416990a30b1626dc45f88c9210e21dc8a589b50f36117c0398349072d117e4b9855b2d8a2684a0c92ba884f24acbff88e6883b03ec4c743b78aca4864410891721710da639f90d2839b03ec4c784271d5607341b4897f12e6261c28f84850b1a22fc83483b7028e49b44a243b78ade0ef439f84e286d325ac2138eab0c1e03ecadf89730b7616d41b489df13ea186c1db86c3124e27ea1dbc96b1d560734213860f0ae20da44f98c3913ea0edc2c089df0c360ef400883c10046007c00c879b26ca01d40b588e70abe22fc834817f097e4af21dbc9f31386478c4fd857f304d0da64b584271d5625cc1b489e1076e278a1b4c4c11d5625ac21381cd0c1e19cc07d95bf12e618e44e4855b08fe161c45e88c32322273c20e89b10b02428494389730ae215d41de83c10b7616fc011801f0c3612fc22a844d019a04744db89a30252094c3cd82c91bfa4d944e98ed51bda0b8c0b5845f1dee0da443544bf8cee0af4a95441d8ae20ef400883c1003e12fc20e49cf92d6109c75581cd0c1e25cc4e4847f0ce6161c45e90a1250e15c41e084c70046007c4db81771966500a4e4ceab135d18e60e6896b084e3aac31c49278d563dfa31cc97f02de15c4307897308fe239ca7b88c9015a21dcb5d86a1211a5a7c4e7460f81f625cc4ff8a0713ee0ede242916726b9073675580fb084e56fc4b983b71de627f431c89ff124e279462a8a0b13ee1214a068793117e41a484390b90f5a5a2c38e87170cf227444f3861f0c1e1b444e485a503aa20bc0e694191d59279e1de8f6909a248644d946398b7e16b475580fb084e3bcc3a195bf0c723554500951713e518e62df85ad1d5625cc07d896b084e3bcc4fe87432b7e0ef4242907f13ce27e430d935d1ed23e0446084d1110e387c9018f5b00ce0ef417b83010c720d3412189caa0ff25cc07d896b084e3aac77989fd090a19cc504c55d22ce161a4fec9e3140e27f450489f508fe4d7438d88ed91da22fa779c98701f625cc1de83c11de627fc4f28a0b090a50343c9855d117e421c3d6968b0cee27442b696bb089a033425f4ef3877a25142b6899712fe15944739193117e1c4c83490b109c53aae07d84272b7e25ac1de8eab130e263c77984cd29d6547418382ff060a0ef4a238ea11e6a3d3401c85db069a4ff41e54ef39de6261c4c795bf0b7e16b43a1944712ee545c4cb4ef3930e263c2bd95bf0022008c2b5879b1c5a410476c81531de63dbe1de944712ee3e0470f84d11ed13bcea2389631eb60d2417c8f3c9db30ef439f951c9d57109c4c385bb084e16d436180fb2b7e25cc4f5c99f0d56511c7bf49d38902455a4d4ceab1b920984779442781f626a421383649383263c4cb8565077a267c4cb8747270e41fcaee8976884f109c25e92490b7e16b43a183bd131e265c4bb8ebb0e360dfc7b049a992d603ec4b98ed9135227844f2816f11ce22f47ee89d3295627024e9c9e113ca157c85189eb11ce232443b973d13a61d849138165070e279c780c79328f53b664b9896b12fe3b6423f8f0092730ef449c893b2326481c3899407143d3c0628e858d119221dc865892a9df33ba4788825f1eb93b6623f8ed90b76007c12b83bd2a0612d475d837f1db62aea76cc5bb003e095c1de87a70f261574a0688bf20d2421c3d686771db212d475d89a306fe3b6e1238ee09db30ef46c480ad2b993aee25a80cd2e351066041841886771c6c9c4833b243538263a387950a3e4e2a6fec5bb0b6a1b1cbe44de3835258126eec4bd03523f7a6edc583036525c61c3970889bf1eac84384de883b113c22686a1019d100e1de83bf0a5212dcb414365877a00441e0801f0ad244647d284b10a464bfc2268699019d0a7e1c3904102ca5c1a07dc40312d625cc07d80fd0022) (ReplayFast.packedGroup 6 0x327a190c84f240a0be4190829119bd0c8612e8321105e212c09d970b062a0a44816484f827600c412e81ff19ae336466d8c8905f2337c2ec81d3105e212cb858315195d07660e4813b037a00c412e81d91a02343417c8d230bb2074c417884b2e160c541498c9083b307240de803104ba07644a88321052620dc427880104ba024c42b91e3045a318c08580ba909f33fc658884f1919254630281fd042a215ca628c6e83b3342468b8329196a327c1498c96839306f40e482d7068a0c240ec82950a0e14241498951067a32424a8ccb70526254464d4c998992131c99f4951837a072416b834506120e942a681991f42213e0cc83a50a8213ec42781230b2206ca427c1990a8213ec7b781b483b30d1416b85070a120cfc1488293205906f666a81d9052a06f48c5454f845253120dec1c105ae09740498245037a02b42a7854b098e132c1498d21062a484c1818d310156321464b8c99005e04ec302970b109e25440eb93f092a307dca62804f18c61f8c10f89509a630b5c2838509068a0cf42a68d31196a0e940cc8fa09a630c0ca43822b03aa097427d83450a0e1e1c55c8d3b0ed234c292fc1990365484e0e083450992131c262850509f60c3468b8c8f0bda1814a4385c503fa08ac0ea82290cc6344c6388d150216240c50a86df1a1e2adc50587e89a4332449098d170306323a648cc9103063482909cc9b0306327c65a518b83b20d1416b85070a120cfc148829319b240b666d8c89195f32bc64fc3a5205907668c592130386097426484c7052a092c149925f193e33fc6848c8d02760c0c30294870306342c0ec822b062a1714682970b0cc6172c4298d0711ca1b7c340525f85ea089c68b9487191d484e8c58cc1198a0ca414a829319a2060c64352038416332a8c5d20323160bd4902c29119b1480e1488cbaa3c718149468ffea3bf31bc17a8c70a3b300c410981caa39713142688ab2a32b02b42a083c30a9611528c5c29119ad189644188e311b6167c3125157ad0218928a9c11f2b25452e1f9808aa26b177437b864ea18717e486150fd86aa07ea861c4c9098e177499e50b18cc61b1a83fc051020a01ba83bc03b098e132c04c964e9d131314265966889fb13ec27e4db18ada114a6d4cf0d1b6a09947684da19b42099c135825d1d1136866d08da904b636c26d0c25f04d23682836c26704d6333a818c16d0f1e4482808c5a70b521b12079c019003e03ca800d6c91f153f4e0b693fe88df15f4282846f0aad3e861c495e1071d3e164d181b4997b1b14821903080e300ac0e58cbd00e13dbe8a985909ed33e841c44ef7804e04340374ef38282054a76ac3f50371365e6cb97709d835abc491493b859624ea520ca4113ae0afc4984a41857a0aec49b48b5895a12bc520411d8132047423697ca8cff17242f9867f116a189275cc1a72845240e01689029d5f070cb7e4ead9b2a477a0dcc03903713aae01394ba9d271594b5c4e7f81465e826edc1851bb538e61c28e389cf71d84bb54e799b2a5b4270ac2671c290f2e2ed83ca9cdb09d48084e558eaa5ed22d0c6630b4100de2eb80369b2700fc6c94c39878230e209cc7a702713946a8880729c4f544c0394e1f8502510a70cc56d20ed37f6a7e807297d32fa40394d95aa0201ca6b9c2bb05622ab26b7cfff0b62409a6b4c073231507c6b7381f09ac70d5490244d98ade13626b0c48925bd01ee004807a9aab584cb084c55819a39b261cd6a700e52cc628e93ee94170204a024a078ada595a500c56b27a10f2e01c83ca93fb1f2c4fdd1352f8927e6376945b26b927de9c090e093eb4e7c0fd806120012726127942f04a2004c4e485b103f527ce256909e93d705c4bc5967a93cf051c72849e582da58e24f1c87521a24e424f0c15b20a1277e01d931093a7091c1568e3493a30c0cbe941b98bb64f8c0dc49cf8baa3e121ecc26904d63652112c56d07b1086e70c8f2c8423084410d82250442087c6b1421b8422358475982231d81084610d82110412082c6b94211843635a41088efe8437081c107820d1add081610d82051c4e081c1078e928437273c8e5821304363ae24e7ce7b1cf2088473f420583fe08149da41a1aa6e06824e6c5d5290506860d089cb82ea093a4e4ce571c660a6473a49c783aa193a4e1c55f20d924e649c8a00938307547e940fb8b7616b407d49ad8ad2155a4d5c2af2f01268e2b58973835e165a49dc0b30225137644b891f25291066869830709b903eea8d841901f51b0e0d6925e8c9b05b40c544bf8ad206a47e144b78c8a484a201c3bd0a4e15b486140fb877a0f042598569089d01ce07d898f128a25cc03984bf0a3e05bc2af86c3090a161c45e8fdd214224f4201893b133d100e25f855f12e601cc201851f0d8612142c388bf210e41a407d85b50b5a12dc4cb87932d16486c38d87ad139a19dc1bb8d89015a566c32689a30c3a3d6a25bc973097e1b0c24284b7132d268e4e59207138d17d62bf85f4927b1e5495546c38806261a25fc97f0806261c36183bd12ee2514a75951d1db212fa361c40301f600442df80230b5a13340a986c30f4e1d0c7d295bf1edd1b0e4cb840300e603ec4b985bb0b6a24f43618fa52b7e27aa49ec56b0af660a249cc71b13e5106606686a288071064201897e924f0ef41e08926880725142019503127124eea1f915f129a)) (q (ReplayFast.packedGroup 6 0xdc10284c50a0a07647f38bd7084217a464481df116e182a210cca71a6a134469341d9858a0bd418181bd19ce0bac13881bb006e081424a8d2b194e34cc67d8d351a0e04ec38285cb03b2235446d883b10961fdcb858421062a33744688229192a3aac63d4495837a339c13888ca8773374c55543219a6a1da468342c589f606ec181850705ea1e1c0de8ce704e200dc10280ad0a9613142a0867704d60b141e187e908a60fcc25684ab081a34b445a8bf317fa2fdc0858c7d18ee228c33f42c58cee02b42a5854108a906ee056854b0a8206ec64684548377178c0de8ce7191209d40dd862f03be002c42d41bb837a339c73687a704ea19a42f181c50992131c2628d1d05d60c0c42d800b03be19043f48cab005e34a469d872119f900de10281bd19ce14142838037058a08240dd8321191209d430594cd18fd0c8616281ff19a906ee24a82c5041207fc1038205098a06ec64e8321198233446338ccf28e2331c2e9971111c23fa48048cd305f2330a0ddc2c50416082410381bb040a06f467380ad23be17646508cff1a2a345c68982e705fa19642fb8c8d19ee346468787050ba213441dc88b31106231a2ecc27105ea53346824495858a081c135849520da345417a8d06892b0b0c12c82c5041207fc10381fd037a339c262849512a232741908cc118ce327c17282f9197e334ca3885dd0cd202b42a584c50a82331c39084d10f4e287ca8f86a2892b51148ef42c599c200de0fe8205037a339c2628c65005e21ec63880372e4617fc162906d092a084c10a85d9199a51c418a878b10f21c7c41b8c971002322a3c5cd071a4e0b9417c85db19f640f469a471f8baa21e436a865928f917666318c7c892b07f4b918cd1064f0a6c64342c5838a13242638326806f31c443d8c6503fa08140de8ce718e6176412c826720da0b0c1628d6f19a2332c6438221198231bc17c8cbf19a6213c09d87050e3e5c2c4288853110622843c58037198e179c24a471f83fa321201bc03709a2188438f4495898a01041ed83f3081a125466445d990f631cc6388c65005e07f463a8213042e341417282f919f21764697813b105e212cb858c85862a530a63acc7303fa332c1108cc105f2530ca678cc498e321ec63885ff1986085c6894c7398e6085c10a8c7698e7319c1118cca98e321ec0fe81bd19ce53140fa8c71065240841844c71998a0854639487b990a153c0de8ce7190a32240fe887b18e209c47f3919518e921ee65181bd19ce32146448c6503fa087c111887b04e20bd47f38d0b1a0e340c13591ca90f700bc0568d151a3233fc68982e72e46323467b8c8f1a1e06fc09d809100a20ee426887db10f6231a651c30305fa31c410f8cfe98c70a6c6314c8d8a9613142a087e90816114a644c1c50992131c33485e90b8932162ff8c85043e088c68282f51a2532162ff8c8518ee08848ef4c8583fa06f467385a7007e077c26384cb038a016401280a304e2323c0fe81bd19ce169c01f81df04e2081414d8d1698cb08140de8ce7038a131c2658ca9191232342ff8ca50446319401f8059004a028c6424c8d9912081465481fd0a9e31941118ca52e46321614d8c84991307f42628951193a099c10b8215194a3194b919471190a328c04881010bb6335c0e943278cd246d2102ccab037a339c9f58204864307fc9014205996232bc12c832112a208140de8ce7015a0c9c13c8c891982323466c8d06991332d465d8c8919ba3366048810110f2335ebea8836996b1814365801321fa07da193c2590cde071426484c719fe330c66c828f0c0a430c2e28c991a2617642f383111a3220dc687832711065fd40fa822d18e132c614b8c9a90af089c42b432199620bd41904cb1837a339c1028cb119fd171e12c942e840b08140de8ce70b8e32c6138942e8b8f0814190c1bd19ce19bc0e284c9098e0c8430285c503ba50ba190c1bd0642339a102c345037a339c0e28205062632bc056828f19321814190d3eb19360a5c66c4205837a339c6578205068a0c3c2e384c909960b8c9f5866f038a152c26384c50a0a0c8411e8d570bf251c42e2863b1f7a11d42628d3b1956326c6948cb7020213440958a1e864332bc0de8ce704f208141a2830f0b8e19bc30283211962153428387d30d8a1b3424d8702996319bc0e284c7099218142e2854d0a0e18ec3e986c48b8f171c649c60503ee324600986ca8b8f4fac64d85a3852e3382102c1bd19ce32bc9f5827904b225441a2866f038a0bbc64885c7040a32c467381c50cde32449f591d9105e20dc41d884b1002168c645c09119ad168e6458c89192a324c21086df0b45171e0de8ce7038a19bc64882ef195e4fac13c825912a2132426386050b8a1b2c2e38013011e07dc0fd81fd062a32d48ec882f1096336c6458c85192a324c09d86df05ba168e2d1947e99b7476441b880119af040405d4cb592a232746438ccf197e332c080813b0dbe02ec3fe8803109a239416e85a30d0132c66438297197532be0de942f19cd327e1338cc2992313242639348837b06f41488d2506423382637c2eb05ca33022ecd55103a617646974951806200bc64e484f8b9e172c66945098b921a020dec1bd19f90c8626484cb2b1907662f982210ed2403a0e4c329299106f66558295039206f40ec82d70a0e1424149832119fe34046588c8d067e) (q (ReplayFast.packedGroup 6 0x36ae6d183951b560ed4a828125285201a42b787291b662a546bac2191d363a5410f8d5c843308646ba82131ae1086610c932c9b674dd4317823b0386445c9fd4db19dc2096c7844905920a3334b044dab8d2a36aa239c3bf078211cc0394dab9a6a368c34787b9254e1bfc1af8395152a1cfc03494cb120934d66d186f71b5604a409383b5046a36c49538d349b6336ac09495b6846b08d4a6b4dab8dee1ee425d8da31a7636c41da82fd0f720ed49ba835f1b562a542ff89049b631bdc6d18d3b0f720e5439f80689b47368c25a8695119a1bfc30491329b5f0d849bb4dada732077a12ac6ff251e09540994dab86be1dec3284da99b42491a6d1cda306f61a5c3dc82fd18a9368e347837b076a069c1d686970f7207141c98dfd216e368c2f68da9227a490c35c92469b530dec34b87b90bda1ad437f86fb2486075425d92249b470dec34b93b127aa04a435a86fe9adf232cb7987bc8d1f1a541bc8d6f0d1d368637f85f90e05366609496210bf21bfa6b7c73f0f711ca62b7879d0e521eea698c3bf1a6201ca69ccda529b24a9a35bd09d096a4c1c34a8d6e8d1f366469c8379072a0d4c3478e111b3a1a5435b4d9d801e00840a995629b331a548af8379213a12d4983879f291e1bfa35bc4a90e061bfc2fc86b70b8a007c1df83c104ae34c408d828b1a7601a26b7d4e90dfd33ae09893eb0dfd339612e8dc6990733ac672825d190534ee6d48d3b1ade09746e24d6f9dca34ee135825f1b5d34e61a990d69a6f1314bcd4d35ac122a52482c9051cad34ce01f812c9a6312a423a4d01848e3b4a67dccfb1a0134beacb90e89a5b09f472143d9a9b234b41ec8e2904ce3672696ce231ca63662694c1a11a5134ae07695809a53091c71e426d9b4209b2693c16f1a41349612795371a47029c0ce4d218e8e34663ca82472a5a474a68bc48d2f9d344e2b784e29a1f1d6483283409a1b096c1338db29a0f341c74a49a98cc61bc4817426d935234341368e829a1b368c1318dac9a0334047484d0b941e0ac478a4d09803600340674d079dae09846dd4d059e5209b46dd4d03aa1a2062680cf1304c63b4a67fcdab1d2a09747454cfd82e259448704cfb99f63a9c12d8eea99f7097c7434cf9848a38aa67bc0472e41338608881051b1d337ea1a826904ce37220b0c5a702c133762fc978899b7051cabe4cd1867218146684cd98ec205941a097c9290e068a66bc0ef1f5933562d9901499a715c49664cd183ea07dc3b096d4999f1e548904ccb82de4c62664c56d0a4e434a662c0d924e12f5e2e88ff8827704ec53e4b37a2ce3e2a09dc13b1541196e8a0975082772a5c09d96d902e2056c59b905121c24d640a388251fba2f5c84388bd0cb52f5eb6c8bd68cb7157490d920b0e261454874413b952e29943d3865b027527de38989f68cb733246628a9515421e4c0b6856502b643848288825028e41a48a08629210e3624ba880ad05ae0d841bb904d061a2a7c389865b0f5e408c23e8677250133260b690ff155133160b6978b21c104ee54b8cc506fe0964532813b1541331e7c78fdd10da423209dca9902b64144870882522825d4409d90691b1200bc3c9816d06e23f74843856521be4d6485c87ad029a174432e88178d02239440b4cc594ca33145e98cc39f1e20948a0975105ae421c2b29053028e330c8304cc582da15940ad879321c2414441281472282421c1b782d71532417c661d5d92171330634c8ebb019a12d462a828b0fd202a46d84cbf8dfe1c0c35c971897d710a45f54cbb835241d23c8c79125f21eb265ac52b287932c61ce886d10ea32be85090d1227d32ae15d9780995321bc8654ca7ac620e5a652d0dd2c71328e1a48fca99433bcc1854c9f990e3f641a38aca993b14b43aa922a992f141c33691009913015423681211911325636894c6991f174c01983c699171b4494b4c89814603d2643ca991fb22a92642d0a50a5a0be43c04c7f94ea1abc5374c7d84c2330a63dc57108a531de1b1878898eb149c1ed4c738ada45a2638c571089d31be115948698cf1d048734c65aa764e9428b8b0698c7395c1d28f1097e705bc2b2960b243527d63d087a3216a4fda4f1d31100124fca4a8c0391ff923567888dff11a30a5c76548c7848e378218fc1e3063d22de34c88b5819a114a459c1ef0681177e29385de91470efc0398dfd01e61af423d45df8bbe1cd43c0487b9f5e161a43cc5fb0c9d17de1ad85f720d5177e2f085df21a521a62459342909f3f749a0484b8abe23e2417c55f0fcf278c865478b9d9212560f18ec523f238c4436819910c212546ec4457827600bc22b970a8e4306cc732471f8c0e27d233fc197071119063aa852b25a217de2ef87888bb3486499d97508b97060c765449585420dc2210ceb505463c3a193c2851d0a2aea190c86911910b16430886c84f3126421492a5245909c63ca839b212e4c4c43a420595661c6c55c40d38122200405d80bf01a605243f341d98baa3f9434041cbafe626f20dec79302de57c41b841bb8216030201bcd1d037a339c01b8279119500de1028037037625440ec8271039620e44728d391a6e1754b884271837633520ecc267037606f4673906d04b2081466896db064d06ee68e81bb037a339c138830305ea0b140ec88cb064234aa0ecc2c509f606ec181850705ea1e1c0de8ce704e2) (ReplayFast.packedGroup 6 0x20bebea88508f57421c834879324321eac66d816f17a20dca31ec16f2c7113a6b00830c840b081441784e90c7a3a4618a816f0abe2b5457e908d10da21bc43a8fb910c241a484390d11512115c47383872d6518f656a8afd2e762c0a274c205105e13a431e915f062a2c0462b8afe9a2f58ac65fd5911179315e4738c0d917a22fc5fac86120d22f6684384568c7b1d841c187d30f1a0d6cb73855f12ee2bf49a8863d0a062b8c2c288bd10c22f62274c55f0b062bf4581879523da13a448e892302ca0e048a090d117b231949054bd9aed20b5c7cc482f840a20bc5fa8bd898170e1c4fa90408ee317443c9816f2ea65d441b8970b04961dc25fac761105e0c542af858312ea2fd4632920b117a22fc4309069210e3ab4604c45716012fd656a897502de39e45808a9f1566256450f81b72c0e39a41c38a8897b32f043ac835717b1272e1ab87590ae236544e54bd982de157c56a8b032222482c28e90a515c520be4178bc107060d4c84b8e7b07064efc5594bc385ae5d425dfcbc3250e2efa5e0c55f1606428c57f482f86b620bc9c6835b15c62c0c3ca91e7151205941c096ed2ed2287c16b884b28f222f24e5d1e91c221ccc2818f3f1f9520be1c195892dce1af40399232840b08144e5816f0abe2b5457e908d105e21d47dc8a1f21a22a245988e9f0b15272e4e58bc10b0631940b7855f158a2bf45fa943f1602596c5ec8ab297eb157c9a28a8897832b1458193d315fd272e5628bc10abe2bf44e58b010f262f64559968b17cf4c5cbaa4bd98f2605bc2af83771e920e1454490e119fa20945e8c24520112f062af836116062bf48f68795123a41a48a090872eaa2acc1bb8e4516025d4485c82d70e264bb418649cb8ae21e6c1bc91aa939315c41bd86a12af108161028ac513922eb233ac8dd06fa404c395873d0f3615fc6ca86950ae23ab486a90b50a0e44f47b4842b0cea272c2ab4bad95fe449c56a49c993921ebc0b7858315aa2c0454f8ab312b2287c5d2c1b721e92a7eba982c52d3d2726562816f0abe2c0c56a879520f61d3c1389797123a34641a3817f22822acc54f80ad06e21a64a504959896a1a6475d80cd213e1c0c3f4947110c733ac14447af8e66404a102c16f0abe160c3d78a1f10c6319490588bd117e42848349087139225641028c0b0f263624b1c87ad015a2f9c33b8377304a3c4415b8bd0840b287c2c18c650abe482c45e8fdd21c222fc834816f15fe2c04544879320e258e41c2820506ee3d224e4d3cf181a4a1c60448638f5e287c2c1836110c61d544e490a51566345c5714863958a37bc50f8b030abe218c9848699091a27cc57149c986c23e84a8a838503611ebe2c187af18ca2eb44e48ac50d1e157c90588bd1fba21845d28385034e39a25d2d0e102de2f04ba98ba4975b1a3c5d68c0b181a5d246044bad8d1e05bc5808b030f26218c83d8699019a0ddc48e8cf90515272625a86991d760334c128377051632fc67547af8d1e157c1b08bd913921ebc6f38c5717ce2fd455949c9a3ce218c5d68be7034e091c4e48e4890c705bc3a78b0110c62aca62bcac517eb2a240b790e1104a5d845804bd986ee3a423d7c3610d1e315c3c9909d034e54545fa89c9048e5d5413e8e3510c20ab44858bd9096e1eba84ec68f18ae1e4c6068361072a0e4c5e183b31f4233f41238068a12f0ddc1d6506d8c76551c85a96eaa0d7038c930503d8d0a5ca2817c1e3068e5ad4436887510aa43448cb920aa05b178c2f68786a047443c62b5021a5fa405613d9428a01f11ec0395009a0d2421c0bf87ad015a560a7fccea711cd3f9625695da85870b0c1a58efa9fb35f843c14fcb9ff61e0a7d6c55520813e861bb96a49edf22fcb6b4f1786f219ca789c2bd2fad13a63568a892a1622f4b6b84eb09d249449924ef3818a4742775cdc72e264692772d6390a765a22761c43f051d2f067c78bc09d4f4f9c45e4e9f890a2b8c88f8aee9d371244b724e919d761a6462a89f30fd13a2e05981789d0f0d5c9194e83919221dc8a64e5386ae4d2a721c10f073938f60598dc69c631ab415e972c88af5d4490d921908ae3622715c6b313f938a65eb96b89c470e049064e2186ee4f5a197c3df0f1e3882196c32f065a4c8a710c0e324e137868f7890a88df15a48b440a580be14142ab846f01493766007801d06ee033a1e5cf17079536ce7428285152936c60e081c5254e0a1c4ab4dab920a4fd409a4da3885203aa47fc0ed095211dc47f85532dd136666d88e9e9a6b16ac71046b784322a52347c6b706f6368c9d681c10d2e0a2c3dc868f1a6a069c0948d9902361bfc17e89052eae491c35a83929a6b1adc1bd8da3275a1a5c3dc82fd2a0d1ade1bc86b7260d34c6b7c8f02879300b41e44905878234c235bc90503824dd435b94d72a0a18bc8fe909c8d6f1adc6d18ce59e221ca66728ee88d6f34d44828dab03824dd41ca80690e52256c35b4daba99a0ed411a8136920b368c3478dab1d0a378454a89051bc236cc6d1868f074e534c6ec4de19b66368c6d58d35045e08e409b83a71bb33c546e9cecd1b930a447764db39b4636ac742868f072a0ed4034895b0ade1ca410c8a951b66047c666829d9b923b5c6f8829d1d7937266ff8dc585263ba210ccdc5043233341008f0303fe3b0a100c2012b4d371674d8e95043e081c6ae8ccd1d01)))) (q (q (ReplayFast.packedGroup 6 0x3c0458751718c3e1bb2883c75502ca0e1c82c8b09160a0d5c19e82d7211a0b14ba84affafb60232003c0072396441c2b18aff072a06cc2b1816d0f361d543998e1106ae41943c18f3f20e64c647dc9170a63325fc7c89188800f472c2b1800715fe05b498c8b0526b22b2298ccf1323ff331c56340078ac6001c57fca8d1516145c8b3920a800f0c542b18007161e2c1428b96d7117a22fc4309069210e4c2c0a48793121a1dc43d64007966e05b418a856309822c244be89790f2638cc0a4814b15fe0f8cb1782bd211a3f4c436809101be218498f800706e219843f54aff903241a4410886110de245cba8839b073a2bfc85c4e3382da05f41db85d9103241a47ee886f210a0e6c1ce815715ff0b3c3e04ab3896646a2353c7130d4d25de2b592f10f361ccc9688e550f6e0d8c47b4975868a0e6a353c35725a1183e3078afe8d075d44ba192188c1f183c96c84650d4e2c0c544816d12ee25d45da96072a62287c06481b32c662bbca5580e3104a4ffc8349141210e0abc22b8ab316020df434146a78d4e2a225d6c69315c718ec381481789625a72307caff25b211945da860f102e2bec5d688e7158a30349138b00902f58cc57788171602489c90491ff158a287c5718349057603641ef8483072e21b444991192e8a119a40bd63315de1b3c40b8ac502ca0e1c3b08ba3208239a42a28555035244dc0d28a1f15c611c424185490b1e3d8a40bc56502de2a7c3c9973d10da21bc4309069210e362490c921b0f5a00bc38c8816978338cc72482911cad183e58192871782249457d887726322c04904860ea6332c0c3ca9287123a450484390692ef2115a980c5330c793e6694c8ebb0d323e625d6cbad15f546e61be93dea2eb0364be250bf82da5912273c1e3232e139a748c0e900c931e60b7964488cb119457e4bf5af724e4a3ffc23f04820bd463c44658ffe4b642328aff06921d2415e839910e222bc8918fa515c511963ff92d908ca2b1457f8bf51512489cc0a8b0297eb2fd47188b0297eb38440b7897712ea1e6caf0962f15de4ca43cd856b0e7a1a6c3db47ff95fa4b643ff8aff15f60d2485f88e68fff2ed45628afb1d222f0235fc79b06fa03b436086bf034a3e3492391b888cb2bfc96c8bf5158a11945808afd0f2605bc1a487490aca45d41cd886d10de21c44398861112641a484388af10124644ba883711b1202343d6912305b2024c056802f029a19dc57188130ad212ac3ff922d01762bbc15e811288cb4b645fa8ac5224e2bea089c6af0912036437584650226487e33b921ea5f359e41f3933926514bce850974c97b345045ec52e5830a06bc09c52df857a5b725facbf516014b665da8ad49c8f241c1c381650ec212ac2c79041174615547238548a2eb1594b4591752a894b3615e8f1497eb2ed457e831515aa2fd4846475d8eba0cf28d0c61d2341340e32281d52ac9196e32d891c98a7340c6c44c4585723c92621cc450d661ab46214c45988a314a95ec37703994ad60d69514a5570d84a8a52a587060d4c1d95297a1424ba278bc3811e2d150e2a185510f754a560d88e64a51b47b45bf527585be4fd2938c377034e5952901c8612ea94756155930093f74a0c35980d913f5425e6d086ff19ee10a484b51ab82da376698d8f9b24d130262fc8788977f60648ea4bbb8d56244a5dad1ab176a4e549018afc976b29c48d59203035606b450f927115fa3e942588569072a2efc2f58dd900d21a6467b86ff08521a946048bb51776120c7ab4c098f2a543491e87c71032242c48e91411811376612c80b3251a371caa99310977f46ac0d68a1f03563764901837915fa47ac93a80b3177e36245804bbf977e2062938cdd9160546c6186828b028e46c2339c3810ce5376690191ab24e2376493881ad15fa287c96484b12c6603dc946cf571bfe04247885271a72a2bf26eccafd035a0e947d28569096244641b285010fa61f5c2a887a10d7233dc81e800f1bb24bfa67bc703089a33dc22950d5848e33f24fac9f521a9480e938920306ee2aca93ac39506ee01a2320c52b26961d5432080170b6e070c00781c10f12193c042823aa347186c35591a3127949c6538920306f205bc8d5920324e24f1450f92251601244eb44891329cd49c61d281ad143e0b2c78a526d89025a62901ce65240646aa930c6ab13f92f9e3c98be72d1149461238ee9245750bcb7992eea44b1e4c8b0c5652d124584b1c52138f2a5e3c8f652058c361fbe1ef82bf0fdd480e78881ad2ee9477e1229582a3b319dcc1251d1891e56728d5d1ab15f5472e2b484b324e946d60b8912090f715743c9887aa357081453851a5858a55828cac67729453eb6162836e920f3eb44834bf590da2fd443750078f26437c430836f200e0dc2721c7951c85462e2af9390a29b02cc1639644a223174440bc37106de197440b970c9c8705bc2af909926125e5c492817f10ee390a87ed0e10f264ad4b44500782de0af484682492c8a21bc834808d005e401cb8650dd919221dcb4f50d78a8a154422750b78ec2404c46e867505f23cfa4e1c16f0abe3ee41ce909f02fe043c08089c2a13f20648348fdd117e5e1284ec37d11b92efe8508fdd2cf62efa84bc42b0d9940261588e569f331fa41444f698e9e346274fc37b1cc934b625a86991d7651c43814cdb848e34b25e8d533061d) (q (ReplayFast.packedGroup 6 0x26345478b07072a06cc1f584cd18ca158c90588bd117e23044648fdd20d2221c43b89c328ce42149a0808d07c60e74512815702b20344048814b015a1f74096813310ba019c23e84a909760d4457a8ae90442470a4a7c007129e0ee61f58007099a31941ca856317f20e1c583920b28ce22f445f88c9068a327c4309069210e21dc1f1969f015a0ee40ea868316260df49d84bf9800e13346328563160e482c5fc876102ca489c7808b1297f3001c2668c650ac62c1c90588c910ee22fc8439069117a21844c5898f07d60e54a33969f068a327c1dc81d50d062c4c3cd837d271d254e15e816d2bf5253e5838a8f29c62b2a345d67106aa0cf493a824287d7001c1f588c92c8e2c3226dc2e50685118e3b0838729e51096921868b227910862108de887d71334632856324162c1a0b1c16307d50ee61dc90ab17f100760e281c1001e007426d94f504d90f1636593eb1a4506fe3048da4800f001c8f581be83e7285c5138929142605bc3c983c5233906fe0f9960703e6001c0df87af06c60d141ca80fd036e4cf41ca80fd036e32749d0842516122bac15d848d0c4d10962128e832c29109607e808b15ca2a840358d52837f001c3aa90a527420e540f980fd036e118c2128cbf12a64b3c38987370e4e38cc4a781bf159a0d1c553494f92be0d1c4a74e338576392a4a9c96312a625fc1a39466997f001c1ca81f301fa06dc23184250c8a39941bf8d030d722cde34c86fa88c713344838cbe83e7001c0f984cd166e061445188ed0e4e1cdc39987130eaa0d5c85293a102da158c719890d1326289c575920f216a13fc97785512cd62bdc0718463295538ce1ab81851146133447687370e4e38cc399871316122a8415a95549c671d543228789137613fc85a92bf26712cde1ca818503662cda3bed365158d07ce00384cd03e61df465fc8a311da1c4c399878a91db0d5c18788ec91470f0445148ed86ae1e0c315863720de43bc94e478ba68a2a2c54888ed2c291df61ca8389129224ac99f923283e7001c0f984958eaa05941c3967117463a1c35e807283e7001c3d781f2884b1ebc00341f383e60d8c1a2892b084a1cdc39382f90efa39043c58993159a2a9c0b790b503c64bbc764878d09291e2e855897b158e2a8485a816f0f26078c3c5442592561d5464e84251612264c5538aeb23020ad43c0862709fe11fc9ad8af6884b42ac2668ac714422a840b791f910da2184ba9895915690f1616b831e83e71d54852892b259e1c4c39b8727269207cc5848a2713262b345538aeb216a483c15a834725de13fc313855108fe59ac57b41f392564b3c38987370e4e4d240df81c3129e257c0f18347056a3aca0dfc755214a4e842b190b5241e41bc97784ff197e1e342a890ef0be2182c0f994c9009e11ec84481bf2742158c2608aa1158e2b944be8af11c6647e416d82d902de15d40a5886d10de2184435862906e2025c21284d3078a494a9a4c92b0c8a26ec85a936f2692289a9b7d2ef0f1a1d5485293a10ac64dbc844d0892c294dbe3228a21269312d438052cf8eaa42942668783259e0c3c8c0492b9bfa24aa8c0c63727425cdc8c086bd05ae32fc5848acd154e2bdc57582b5068e11fc3134cbfa69232fcb0a5349958e4d249b2c34715414d26550816f0f260c7a187c1c7001e00840e08153061d4cfe1a2933ea68b145c545533fa1562a2a99ec2f91cc94cee2d987e0a67343bc9774bd1828e02b433b8bd0a25b0e74436912d10dd4b4e436886f03aa44b643090691f47421c3414e538a8e0672719c08d238e47e26ebd0730a9a4e8a447ce3301b6037c0ab814b22591ba609d8bde800f0e54003888f25a658b43748e531f4615a47d28fc30332065c6eb8977161d375eb168ac91f46288c4c389830a561d542bf943d1f4a2bcc57380d9072e1a943e8854d0f461e8438f8dd706c65a326ebcaa303c6375a1cbc0d92f8a225444e914110ee210cba88397062e0aa27d1cac9130e260c295934b06c62a8c7208fa28dd30e5437492d3835e4b4a479cfa512ed1ba6b1688f32a6a11f497886a50ad61e6c2958755073a21cc8c886e891e758b4479839d10e6464443790690a56158c996860d011a051c99d87132aaa50f47d2933915ed4cee29587550afe4b441b18cf51cae086c0cb85e11f7e5e3299ccd552ba523ceb16852b0eaa1f5c3e986a50a8a164423e932d0c1a1bb4b2388f2a65b14ac3aa8e550f120be478851078c1a5562729c52b0eaa05941c3981b2ce2394a671ca212c0e2a2a447c007111e58b428b85631f99223e5828a2105a60e540db8e568cbf223c32f4b37871239a2003d1cb000d222e152831706d51f862dc86c68fbf1a848c44007800e158c88387df0a2e482c45e88bf11922184834908710ee2cdc564808d07360e740a38345068e2a8cb3181d50d062c3c39994168fbf001c8838b050fbe2c249788b05057a1f841be8f108fc32ad4a1795748fbf2b1c4be897901fa133c996475181da5a42267c14b02922f9c15e879302de158c260908d18f255544368875099e1c5c38e886106e2092c12480bb0ffa1f7c3f0804f02ba079c2f8875107ca07ec671888aa65b2b1c2b1879302de023440c906910422184437891706e246f4b3687ad048a2a8455a867703aa033414451dd81da4772883c7550ac605941c39059220e145c9058b372633) (ReplayFast.packedGroup 6 0x9fc00381bd0c4e442c47c4ca79f1622f485085170e6615c46ca918f0f1a1e7484c895f2c463f2a47cc62713961dc6563873312fe25ec2b8918f0f3a3f2c1a290f68c4f05bc58587330d2a15c44cf899b0ac613348c785510f3a3f2c7fd83450c4e4c1ca088cf70df628a4576847d09361a9447c94f715f222f408092628c4f158c6538627015a5afa0dec00704fe1dc4885800704fe1dc41c88b090aee1b3c2b184c10f1e1f04437891d073a432c3e3947514421a9414a8af1037a12a4076842308ed1f062b190692282421c90c87c121711dc658b83910d9e158c58587930a2e585445e88bf10c241a4843921921721dc43d64391862a0e4483583150ac60e543c7908f25d21c4c84a891d12460d148349141210e43447c5877d1f3313a434181d506fd0e4658b8563161605bc3c985172c2a42ac7e688bd117e0d141c8886120d2421c1b88d890d0609740ea8abc99df0aec6584cbb895203b4b474391868e2aa213fc27f1f320e44652d0750a56444a1c8c00704fe3e641c88b111976158c1ca873325b62b241c58cef14450e4613f8f99000e32941c851b9857a1ab47954391872a4b6c1c892cc994b3e6413f8007057a604465d8ca514513e668dc80071f32442c58851d38e9e416e865905b23a546e67cc8b0489d305bc3ca84e9011945863a793569f33001cb9d8f98a25b15c49865113872a438e55981ae99df1e9c7a4837d06da0b1c6774ca5994a41e635096f0994b4b6c56787a701fa0db4399856b0a560b4c2b1899f133605bc6528345068e1e143c18aa90eae1d4c31f930c9aa705bc3ca8d529d93122476444e9828e13a2764c93b0d564a6c4024cef8ad603f43d391b906fa0e743dd886d0f1a444a65fc6ab300932361be94ec90a315c4871427f84fe2c3c13f8851000e158c5888a2305765554b70839d10da21bc4309069210e02343e0ce930ee305243b847aba0f25dbc3e08fd684ff09fc003973b162d09fe7198ec910a2001c967933d05a614ac2bd8563197e0594969816f0f26458457f8abd211a5554436886f09a22184aaa871302de591405687590a5615ec1ab912d0f0e1eac13f82eb067e470c6468ceea5a70b4c1ae92d2997f0b4c1ca838b159e4c9c65f8aa8a64f0d8c99343cf911e0f3a99ec52b000e0e540d7816f15264a7eb0f961b15f10f3e2288453079e4a7a993c2d325a705bc3c99161073a4b4c55e52cf90a2001c51452bf89a2221c1ff42798ad209e293ad14d06d947e624c8429290207dc1f6860524c9135e26b8308a3af126493251c38a26181cb9c51b986da0e748a6886d0a76444a745ce8b06d94606b9d8c5ca2130b4caaa4ec9800e3b248428b169d9321440038ec91c662c147c588c910ee432c5114ec99622158c51482d31d913f4e90b93451c953e8eb9791bc90a321447d18fd321235cec5874fd38a5603f42b18e331fa6424454690bfaf2a3f5ca87882f829605244174fd3a42e424454647c1abde05243e04851800e2c5c0038b111f463f4c18a80070a5626744cc909110a22a4a85ac4b32c493f4e0038b110a56001c5678cc721222a4a7d1cfa31fa642168858b08a0d72c247c588bd214241ec5664fd39c66442c5824fad90c2428443791089f47001c58880071f33158c15e8ec99616145c7e68b0a9d07070c0e0823a8a1b40a4040850c9cdf37ac5644e4b95162a4c5489353150138ce356878f1cdd37ae3568e6e9aa73eb41ce4d23a85e0bac136482f8f2605b42bc85630982450484388ad2ea20dc485c87ad012a5c2c132882e988f0df49f04c3f893212ac62383eb187d33b668e95b2997f33b40f195a91d6d2fe61a3906097eb075451cc825131b41a48a08fa2911f1a7ca4843978e7a1a6c8c440d3857a28e2033c5171f99001e003898b131e0e5c3b08067072a034c547888f16261e6c2b58e1117ea2ba44c68b0d23ae578a4c6d2430ad61e6c0b7898b131e262457a93290d821cf4b0b498981c60f7c2409326911f001c0698a8f0af2158c033839702de26244c6831509821e4c4288b0d2c662bd4a55882520d24504456856902fe5d4c21180ad102e2ae2428c563057a2f9cb8090bf1fa6555c44740d3800e0e5c033898b131e13340698b0d181641042d385ab0a8a154489b8e47207a33da069c007072e019c9138b130f2605941c3856302de26244c68761062a0af45f3839d2c8a5554436886f015a1c5c41f886120d2421c72385692ea202343d682d70292052c33b833d06860b74916835503c2214457a8aa501a65dfa267c1a9120d0e5e0338007072a2b2c267839717f211a45894bf9800e2b2c2678397151e3e3c412914120d205b4033963315ea15d41ca8563099a13043d3905302fe051c056894f097a1e4cba88cfd115a0b5c12284231f3215a494c844f15720dfc3f4954d28ed253e0d79394872f001c4c58395072e19d45894397800e019c42e8a252c662bd406c82bb09624a649ca911915d2140424183970d4a1f5c0cc8dea90bb06a49ca44cf800e2b2c58684cf198e2a3a267c007161a019c2b184cf162615ac3cd816f148628948a691b91571133e3c98007057a2b2c4c4898d00ce158c1ce8aff18f221bc26780ad210e15a43d6867710ba0ee457a485d8ad20af41ce88732322202443688930d5e044c1cb84ab15d10fae240906a8773126491640678772253c18a80071312))) (q (ReplayFast.packedGroup 6 0x1ee43db82f70f3e4404825489b9db215aca9a8a291252226c8df81470d52285a44dc39528e61cc470c9079087a24043db889b25651ac650f86b1244e47ac15d8b0330222bf2358d1eb11e62c0c50f95350d622b2416998050d56126460246b1a0f6249457e887714790d460f983510d6247ac84885b7162d24ae26290f28d6307cc1a882dd0d6223e68ae8ca88d6347ac35845b7b05a16da358d82d0b6e1ac43c7816f22ba3eb4a3146b194ba177ebe8908c8b6f159c3aa85df1f86131429585810e724acc72a97ef0b6e4e8c0cb8fb686a3001c58081f323d607cc295943d000e0b7450f83510f861e3c62188f886a3001c16e8a1f03e62c0c57e962d15de4cb484684890d5e441a0f9c2dd000e07cc3588351125646fc0a3877c925708141a8ca2106a224ac73c8ac692571e540b790cb1bd621b462588612e9632b21a8c31506a22bea358c1f305ba001c358892b13da390c6618cef159927b64f68bd9144d27b67498a268d630b740f98a21161225f44bc86b092b3149c39c979c9257081450f89f113da3134358c56502de45343ca82bb20b6432c6f59555300a1d343a5886f0d622f5cb9546a98d520e720f9c00703e6233c495855f1d1646fc0a3808d20d25b2c4ac492b9d162c2a19fc2bb2aa907ce4a381f3067e157c39c97a721ca051c8fd8d52867f251c58581f385ba07cc19f44bfaaaa1c4c3c041f3872a06dcba381f321ea285a0f9c3952e8e329c0f987550e7241349598c9d068a157ca33851d205e2a6a0f9cca71256329c3aa85270e724134959834503e50cfe19f82dd072a2e9219fca2105bb12fc16e8007119e0cfc8df81471cf2313c3be8ac6989f39e48df814706a21df62af87952f2e0232354c86d269a21ba1a8d473077a46fc0a387310ade149c3ca816f12f61d3c354907b068a1df448e8925246e450443b8b0506de59b416b8c8d15690cfe4678c4f067e2f646618acc867f1ce429384c50b022b1c3ac816506ae32c48e18aa106a20cfa5ecc78f0abe3034bcb913f17b22472627cc4f0abe3e647498aa7068e09c2749c55f0f1e5b8484792e92f2e2474850808d07c605bc8a0908721be00bc1b88e9304ba44427cccc4f0abe1ce41ca836302de1e5483d9797123a02348a0814709d20dbcbd7837e989f0c5458490f9189e1df20b5c54702d6456a73cc52723d132c63ac835d2091313e2b28739072a0d8c959874524ce24748348f98940743a417d8c5493df1d641ab878693d3466c8cb4959917e354a3b8c16f153e401a174c47500e50b7625f8007189e0ba46ca877105ba1cc48df96cb0a4e38648c7918d028e15448fe9133140627a4056855f0a3a4c540bc47719cf23a2c10289ee85d30ba416e84b52f4e1ce40a8814721ca100c661839507162c2c4cd877101da50023b8c55f15f22bb40468fb128d90ba63b885271bfa1d54bd3873920960bec17b82e918aa467440bc957038a50a23b8c81712b205bc54f8770989f001c65888cf237e5b2c7458147189e2c2a745c527237e1cc42b8879b23760bdc3dd4d538abe482c28e8aec99871d641ab904a9963251c4a58ca7af4e1ce40a390e5189f157c046906910de22fc905851d211a2b9a4a5cb0516120af42b2894b2aaa2fc60a387132d552986346945c938712bcb61494b8aca2bfa4a3c007119d243e7fb86a2919f081457d4817840a31323b8c20517e10b761028c4e837b15a440b4007837a001c3b882dc90a71a5cabb8a008f8303f44de8e8b238e58fa3b8c1bd23a6001a341c1af1cc906f600381bd0ac61a0c0b6910f0f2a5434863950f247a57bc4368819056a0abc3e082d7073605f45528ab916260d140a381d506fa0c22341c0070ee206f44298a8f144a55049048af516261acc3c797f70f8e0ad4157891d124a2a9455c90692282421c43b81d507360d143414853800e06f4b9d8b0c905f1a841dc47ab8a8e441226bc4d706151e2e0b687952a1e431c8a08371052a1f1c149892310564d023b8c7712216001a3b8c1bd160d001e00381bd16290e46b038a6086a30b5c15a8d52859b1a6425a8c551d761bf432187e884ff3e3c4129087228241a41ca905f19861a0c1a3837f03aa04ea0dec1bd04fe001c1ca82cd0f160d44c1a8357194e1dc21a8c357068a0e441a8478b95260d5c1b184b7959e2fe45544391aede2b34b078f8f104e0d8c881890f154d0d461a28a9121f20d5c54042cd84fe06f400382cd072a60d40d99602859b09fc8f584b7062a0d441c885630f562c243c58f89059a42fa3d5d4a521091e2e58487950f5512de13f81bd06a20e4400391eb20d652947e98ac687230d4413f800707220c548f58b170ac62c2c7c5909f138622fc90c882f1b110e4656791eb07210d4613f81bd000e12dc3ac8a9306a247ac53e8a910f1e158c3c5934515161c4c7c594672f2e32c48b292351182486410f822109e64afc5424351837a0c5413f81fd30160d4454544b784fe06f4003856315222a4c5408853096e423a429ca9121f21fae1a38a7c86a33e2c45f9087117a428428b85631522252c4a390ab22ca1e3c82b96b90e2e1c741a8874d0f8e196446742dd85761e540b785770ac6130482d90cb1aa66014b22874b10da21bc35886b3015e21ac83487eb011a214c0a482dc9f3345048438f98948b453c94148f985765fda313c2bb055e29120dec27f23d6) (q (ReplayFast.packedGroup 6 0x1e00380170c1e034c27488eb0723492439f934f087a5472069c017072203f427488eb0a464464069853b116d251e17682ef205523ae1c882bb002e0e7443788eb1625226e3a0961889e7036427943918722005c5128de309d10e4627483950fca251c00b889b07224e9c96f43918722005c5654947802e2a3a29bc2f70a6d08960a88224916f005c58a453785f240aa1c8c017000e183c00b83911626251c2748de3116e23e427480170bbe2962279c6b30576432c52297f710da13cc29b95ca928f0e4400b8947179a05b445b8c5f09d2252c52f931b1052226461f9248929713a42918ab2928f22dc27485df113523cebe8839c91d7457427448b79b9a13a2417d15d12390e4600b80070c1e13a4291882f116e13a455984e9002e0e540d79067072122de4178017244e2c52417c82f09d2148c88c8017116e226a417c01709d2148c88c8de301a614ee27491190ad61e9c00b8b0d144a42346f5886d0a7614cca97964524ea2bd4056882e916f38c4547489b802e2c32427c6b322e91df625a8fee8d531c4ca3b457d8afa1d8c962439187222f3a2dbc51d2c2913a62db8017160e2c542af80170f2a5e5c1f1877d028e09c41a2816f000e183c354856f0e7e439c28a920b1f9a22f443084e906e20df412e8ab88d53005c0038b131d262f62353c16f234a579a162d69f058a5d522dbc8f30b6e1d8418a86a70abe001c00b860f0d52228c0b7898b151e3ee41ce969f1572213c44d8b12909f157c84f800711d622dc22b8293109e242a479c395002e16dc3548165070e1d84353857f000e183c26288f3036e5f2482381a30d7a03d402f805d0a26118c28a962291e7489c0b283870ec20c542af857f000e005c30784c5162622dc606975124160b5c28a851d06862ba4a0991c28c731d840b283872ce241b22dbc6a70d5218e447982bb0abe001c00b860f1f9a05bc28e9645229a2ba40568ab9095a1a642db48f3802e289231cc6a70abe001c00b860f0d5223cc1ce8fcd10de14748348ae90c720232479c2af128e23cc3cd8007002e183c55c837d225d251e00b8acb11d60a4415782b50abe005c5528ab903aa251c1a2898d117e482c28e8ae9010257e24a3c39b13d2519a479c017162523ae0b7879306e222de2af8007002e183c433886121a2207c485920b243242e428a8020913715bc3cd8697248648a43db43518d260d4243cc16f0aca1e4c6c48371232a1eb23f3c3bf0782403a354c0170d521a9c2af8a250fce2c323b8c795218a41ea39ac37d1f1a45aa354c6a701fa1aa4003801708ca1cfc2b780170abe001c2328b0d057a2bfc7e681470a2a439a354c0170abe001c589877116191a9e00b8b068b6f0f3422841f384ca060200bc01723d607ca270c32b2f190d1e2b28cca83e70d1c00b81f30a560e54871911c868f005c0f98ca5000e07cc00b8347151205b427085b7204631422dbcafd057a3e2458144e18a560e542db86a71602592457e4347800e0d1c2708ac48b6f15642ca91c90b211386b6f82bd15f90d1e0f980071511005e0f98017128e149c8f4839503660e54b698b9484ff3efc43c416986fa323466981c723f9005e0f9800704fe005c0b48cc3040905a65458cc32c7500863899114802f07cc13f8007068e005c3e18021119e1ce40b490e513e105a63e1894a8043005c544873915121f0c54590e513d9005e27088cf0b6e157c00b8021181e414c0a397a680431ce487289b8802f1ce429384c519660e543aa92410e6a463444d8017004205a46b486bd25de1514873814720a6257a2dbcb0b0e72149c65983950eaa490439a918d12f6226a270c395036a2a2454987390a4e131465983950eaa327492087352566463404581f911d6226a1a3c27f000e16dc1a3816d2c1e44948644347919e1aa427088cf068e1aa22dbc007119e329c2db47358a4e1cd431b87808fd701cc2be982a896f12d445b427f928e330c4a381f304fe23cc4a987eb13e228f425b8acd17f22a9a25bd4a5096d28f661d92b293e326e458b8acd295e2baa4dcd4a51aa622f47ee8f8f159d1fae54889f111e626e43f58a8093e323cc9598c3b13db2a1428e8e4a93732a0487c8a9292a707cc4a3827f11e62a2c4a5cb09120305b456390ff161523ce1ca8dfd0eaa15fc29384c50e72330c3c0918d0c6e226c00b802102d235a435e83892e4923ae0e096751371226e87795f290371abcb1346b18dca49bc475853721f5162e28e8a8484ff1ac42af894703e60e540d9827f1986206c2708b17161e2b348b091390db6395a270ccc3294a2b3c6638b1084ff07cc358855f128e206c13f8953161d09fe4a3800703e61ac413f85270e7227bc18a881b072a06cc2af8f13213e30346c4808d2dae162c05681470a3a11f409b84e108262b9a13fc81b02da157c39c827f2c1e3ee49928b0f159a46f41cd8fdd154e0d1445e97a316622baa13fcf13159241841a2827e868f1ce47898ac91f1e41847ee8345068e22f455196d72f461474573481b95221ce454690e52f4e2a140a3881b16611ac64a589468d5347fc58245b783e62a2a1b6d30b20a241a42758f6e86a3077414442dda1824b1a0f9c00705ba07cc1a886b125b647ac2db91bf028e226c479836d0d52266c479ced90ad623cca9a46a98d52257a1b6c7a7058e41e41b648f3a8e646fc3988e19087a) (ReplayFast.packedGroup 6 0x2b14577834d154655c4b31417982f2166605280170c1e158c1d087a7000e05bc3ca928715de2474834914107c60dc4056824504ba26f434b95fe89b31db43ad83a10ad6136425c80170b32062431387a7173a3d6c1be89bd05923c923b6c5990c4e2a323adca930c4f290c26c459989b20e842b58395097a482495185010b321e6c6fe92432bea1ae435a8e111292491c88b87b68b3313641d092091525136626c84ce803b57249238d4d1376007226cc4d90b320e849138a108b33136400385992c5a285c511874906920e6443888af22463e9450d459989b20e841ca89290ce913660b780a5002e183c2b183a10f361e9c6239274899f0f2c514862707421e9c4de80a5002e183c05984ce87970f2c1d0837d014a1a847d287b90e7a09e43648f5f2d622c42267c56318f10f2e1d0837d014a17aa1d0c3a10f160f2c2678a431521133e1e58a27000e604c1d043cb8742001c05280172286183a1d0c3cb07421364267816d0ac6001c4ca89910b322c3c15e908d2bee58bc86493ff10de21c457b84f509ee055c0ac80d101b641a44578887011a052c3ed87f100da034c7d58aea81a7146c30d928b01a5166626784d902da2c5cb198af729563f7443683a1144e12f405280072d3e460c4de8aa703aa1cd2267c75b0b321db426c84cf152116663b6875b09b22a4426c8599159a136458780070e9206a426c83cb0a360af4651861b243a2baa2ccc1a90b3244a428085030a8a151c85687d1033a1b2c0c18bc08edb13641d08a268eb7136458b458f915e59f226cc3cb0b1e136239ac6991a5a033443145df859e1db22c7c16d000e1c6c2b187932c825554ba0890a89b30f2c1d0858f09b2001c38d85630a36177c267816f2c82242c48a891710c222a443b975309a629fc1e18ebb211a2a322efc761000e1c6c5088165070e59041a3891705ae21dc4ba833c89b3001c3ad84d9150222dc5db44d9800e136442e82bd0e691366aa080070e36158c28d885d0e6a177c561816f2c82596c2ba8915155622c4454842309b2134a3add64d142d177e38d851b0edd163e1e580070e360e842b1851b098228a4549954102de1e4cb208af9121624542ba886110d622a4ba9842309a62af426cc569096603349af43a1ac0e0e82238c42d25fd0e861e584d90bbe2a4415d84710742158c1c381650ec259c407e8997211a05bc43688732c8a49d44498809232202b42b48e4702262bdc916858f06aa118c19e81ef05c2223a2c7c3870ec205948fc8f0509b7136c23144718742001c28d857b159a1d248468ca31326265c43688730c361874449880923222bac55385290ad24874255811315ee4be47d483e709921d6c0ca851287430e8458783870ec20594b1989072b1241042a28555226e069423885490b1e2bdc57584831ec50e8607e8563000e2b341a483a1161e21b4b19816f18f2224c57b9275015a036494c81bd15d6108c93d47c1891248122efc5df07951db61a68fc90ed91cd6b268ac88cab40f422645df800e158c19fc71b067d13661e584d9162e158c003871b22122c4226cc3cb162e158c003851b0e3659045f98915015a02cc4548abd09a612c434c92808797029400b860e8723194c32a8f5a82d347f439a40a582d2177c052966f0f4e0f2c1be86a1072212cc06684d8879726f41648aee872337340b48179ac5a2bba0b4c0a502d20e44549816d1332267400385df2cde051c39f87a721ca2bb4290861b101e0f2cafb8aa92ae226f4164966d2a924324436886f10e213dc0ab815910c241a4457817923321dac04880b506de46dcb8543cb872a02940b48391152605b42ef8523035e4a7c5144169814a0e4400385df2cde051c39f8ed90f4e148c262889b21ca378c5768a290c360f2c1a2834d06922aa456781650f8215ec1be816927463d6a2efc0a52cde051c39f8dcd0bbe2a341c88b11000e05b43d3950d218e543c3ca8ac52eb620648a08345069a0b5c0bc83711546323412e89bc8bbf378c6e68a231b9a02941c885df16210f2e24783ca966301ac554447988e611e23bec0c50ef92c0e2e48c9496030e1c66c4aff872a327a57ec11b262117de3ac85f693a30c044e84afba276001a577d6ef000d2b168aa80069513449c00349df8232277a52fc11f1cfd2916a988006947b173c70a49f1976a2d524f6c8e7000d005e3b2801693d31ae435a86bd00e617124f2c6bd1a56154447f81a71fc50f861dd83e08bf7169c2fd49b98e6248524a9ce832d79252e1af956a92575cf400348f98be6322a407c80f000d23ce2b289e4814b029488e48eb9a8a353c0828d3e916f0d2454045dfb026001a29dd025083d0c16822830521c913a615d8a16814b373405243ff9bfe0a5c78843cb800e159c29195ea81a7186c29083fe814b001c05280d3161e2c44417928681a7001c05285df302a2c5a052c0d3014a23e458740a581a60e5407e81af09d20b4c00384cd014a2b343a483492e7a21bc4389069115e448c5759045079a43940a3830705fe1c4c18281791d2e1db479980b30795029629182251136265c4c985670af613143b0838702ca3f14052892b154e470c8c38f0505d60d0a274c8f901a502960b2876106aa118c7f981ef1f6643bc05080a481a7034c5878a23035205bc3c99463151a3f7443095fd11e5034e06981a90bbe289a069c5232225)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x448c29987990f2e0b6457280d3016a447c57840b5803a001c3a4912315ca25e44be82c90d5e0a9415381e901ba02d492d93a4816b001c3a482c90ede1dcc30b925311a602d441c818103a209ba069c1e70589029604680a5016343744f640a5811a00745858b05003a0abc0b7800727ca25ec1ca839910da2184ba986751611023600b8abd011a489c18a8017003a2ad44f688bf210e41a445e8861000e034c55d408d802e007455a8a89155501c60588071029a27b446488772cda05344f688bd1fba023400b80a514290536046801d19c501c603880b1800e47dc00e8017156a28841638aee80e3023403889ed119221dc00b80b12d3e2852058c9ed117e41a445e8fdd0abe18f4052c0172fb229fa038c08d00e2007400b8b0b160a2ad45108a8b0ec20b1c0b6814d248a2bc492180e30d4a5092046c071003a0e540db8017011a157c4f688bf20d202944838a28814b00741ca81b7002e241c31e8abc811b0e540db8b0b156a288491382c706fe3932038c0070162007400b8007156a28849f295e710de41a498086a6802f01c40039815002d01c6003801723ee001c00b801d160a05bc3ca9287158a24741a690692282421c550837103aa091443c8b0906fa4eb200bc0a50736001c00e839502de005c0d98a8b019245dc5104017802e0e8491380a50736005c00380a5003a4f94563801d000e1d244958871115e448c572886d10aa29145458259072a0af42738aa106fa075472681b7010235ac7828e8f00e206640288de8802f001c00e814d002e2a2c54889ed240e2a246064017803a0e5405286cf0742001c00b8165070e1d848208ba3120e15543d181b7034a046c076811f2d461b1c30285f908c60d0c6ab891b05ce0b946d94017814a055c00386cf003a005c58493e5158e1594b9e874910de21c447e9069115e11940469123028e411457243a1814a0074585839ba2ce27b2052c0a5029a061400e839507410536003801d072a06140d9813902da2c244f688bd01923f7498d8a26814b053400e8395073602941d0c1b32b5d029605283a1162227b445f90690abe0f8c0568761070e2e8c4c3898302ca232443b80070a3e519c1e5839d068a2a8cb168463067a07540f782e106fa1afc7de828487431a5c913837d13da22fc834855f07c602b41e5959b15510296052909d15122b221cdc14d003a2c2c5828a8b003a489c563879b000e005c4958871115e0df4a7d912f0e263194aeb414d800e053418a83a10736239c45e88bf10c241a4843846901a62a42234c00711ce1d841c3816526320e1c3b081652ce2001c47388c910ee147c234899728ce432c1e58345144e12f45534469800e3c0447343cb856a2bea1cdc761062a0074003897b12fe2c145458b09070e05941e584690736460c1a28aa1097b0cf40ea82e10c72124e7f981650d16090c92590ac88d3001c436886f10c241a4843964108ad0f2e1ca81b71c9e28821d0c14d062a00740038b1716160dbe9038c56829b055c00e800712fa25e458493e5158e05bc3c9973d0e9221b443788fd10aa2184834908706e20dbc90c8d8910f2024c16c802f03aa0534550880d03c61f6c162c15d064502c62af88e7119221dc058417982a215b47c94157800e239c4648877117e421c83488bd10c20e6c1a48acd01a7481c22b40b18a3e3f341cd834909d1029600e8b0b15122b3a00ec4d9003a38c40bc401d800e05e436780a5002e13641d0856b003a183c2b180fd02da1e9c2c182c5137a0b2452284b901a61e6c0c483cb2bc239ec352966d21925914439815702b202d4058919108d2186c4b7896d0fb658bc123889f092612cc77744699de2099437343cb830a0e54560861b07123d92069c3a10ad6007425c81790f4e0b144de82c9000e029400b84d90c1e158c28d80fd02da26644ce8aed2cda189c864964510de21c427a84f702ae056405a80b120d222bc44387dd011a1fcc03680d2858b0e843ad83ca82f3029400b84d90742183c2b187a7058a11a40bc89bc88d3029400b800709b20e8400e860f058a158c28d84692a1e5d6c562837d0c520b5c1a2834d09ae075455144698e8e12f434b86ff0e061a94306950b11f61dac38994fa858b029400b800709b20e842b5801d0c1e158c0b687a70d0626f45228469162226144c08ac90972598c73d8ae70312091c16293ff2192591477887990f2e037c06d8157016a184c30c925288d3136452283a10f4e26f41ca856b003a06148e6850308d20e5434a877d216e0e3c82a446988d22b3a341c3a1003a1a0c588875b8f36311a341c37d0ad612f4ae48a010d2e53ec4cf899b0f3e36a2267c2af1e2105e60b687952a1e2bbc834914107c609741b8401d82f213640c283a1072a00741be8682803b0e84267879b0eb6578435284d9030a0e544d1847d003a1b3c00b80a508ca158c0b687a7137a39ec164966d1dae59144398265281d1d6e26c8a450eb6285a13cd01104f1007626c8185074215ac2bd875b099e1e6c716876d0ec2578451184d9030a0e841ca89a30f3615acada86b90d6a1bd400e87b68edb13640c283a1072a268c0528a1f000e146c26085790eda2b243a48f8f02b6209c4488fa50932294c1ef8a548edb13640c283a1072a12c44d1475bac0e1362313c34d17f513660bc84d88b3312048d1417982f25cec2cc83a1000e) (ReplayFast.packedGroup 6 0x1bdc21e8f4f038217fc115913504ee0fcc24b83c700e6175c5ca8f611dd219a48604005837635f47888f5d0bb6371c013826b021603043fe8803109a23643fa88e50a123ba42e98f5708a21b842f7859f000a00a47ad85c90446526a014cdc704d6009c08580c1100623943fe87f50a123ba40148ecb00a6082403640298cde17e41158e8d04ad00167ab8f5d1e223d7c37f970f05322c0c2ce85d11d963d6c7b085ff04560bf418382f30c9e3cdc70e8f2f07e6087c00280288a1309ac32e8b951eb61b7c28445d384d6174c7af87f91eb6088c9f58eab1bfd1fe637a85f913da18966ff88d10bf2178c91c822b1f52193a2e9d71105322c0c2e985d11d963d6c7a78f610bfe08ac026840b2e0a1ce498145db9eba06ec78885db04b23be43048d7d11063d5c0888f5f0ff23f9c0fe86251eb617241fd8bd911b62284b8f8885aa6e37fa441c43f17f61fe67a785d31afa1fe47ad82232dfe3dacb408bd88ff3535c312c22b1309176e7ae8f110bb63d5c370862516821bfc38181bb11063c42312cf111afa176c7ab81111eba1b840dd80cd04e628d477486ff0e0612f40dd8c051e21176e7ae81bb1afa3c4421f8f4f0ba61fe42ed8f5b0dbe088cb7f86251ed5176e7888f5d0bb63d7c441d4d704563b2c440c60910ff0a4477447f9887e3d3c2e981bb1afa3c441398ee90cba1fe47ad86df10fe3daa3fcc1bb04e63ba40668f111afa176c7af85e30dea1fe451a888303fa087c16788811e6e0d84519488383763c44516822b18051fe678881bb1afa04146028dfe8bb710fc7a785d32e2223847f482991ed63b2c7ad85ff0456535c1398ee905262dda0ddcd7d1e223a9401582150376176c6e392fd0216030432bd4b50ff9176e7888ea5042a00ac22184491eae3d3c2ed83f703720f1c12c9429110a1fe483f8bf8837735f47888ea5042a00ac7ae8269139e20dc40086570376371a32bcf111eba3a942ea82691afa00ac10a89cf107223944418f570dc21a0432b865d27aa3ba2441cf111eba3a942ea82691afa00ac10a89cf10722394b888f5f110630ec6ff82930c123ba261dcf11251e0474612cc031dd1220e7888f5d1d4a1754134802b042a273c41c88e52e223d7c41b8883087e3d3c7b58f5b0bf230943fb828713da37fc08294b8984b1b3c37a86810cb23d7a60dc1df0452261252acee914aa3992607c2971bfd235e37a88d6980b31bc6014805900a3c42601c2911d952fee3048f5e97f35b6c6ff4bdb8076049c6364bd98da252525e7c293052237fc7658229290d2f06b8a8b9d972a3ba25b9c3f30ba6323c1358b7311062edc5d2810111c63d5c0498dff173a3ba25dbc033021e4cdc0604ba580665dcc1e34b9d882a32247ad8b031ebd2e561488ecb052617fc1158b779ffe37fa5b9c03304d6323c7f580c096ab04840434afb9d4a176c01981d295df08a4a4f48d78bf208dc908483184460a54774866907f21734a4b88d711b620c43fb8a3d2dea3a946ff8275204d2b960608fed2e1d2b1608d8e6495830a6c7af4a8988ba2dc252fc8051dd1295652f8f4894a70afc5c04a45881a3d3a50fcf5f191237fa500cc0303c62f4a4f6c46d1f7922de45b8a709347091c533499b9922495a4c2c2991d952606b7f8f5a92fb15acabc4979857e0af451948798d5a21e24bac8cb1eb925be0f383708ce319c4b51496d819229da495c2951dd124a650c8ad1123701ac54c48d3848e2ab245bca7714f65eec53c48b39ebe37fc1508ee89163237c765489fac9629da448cb890d562dca43ccb8d0d5e2dda431d23d1699079e1488293052a079a42ec669015240dc12b483d96b61c6c4f848278e36556a407c6ad14f5201e054900c900b0a547af45b984fa399a2d5c5ab0b721a8a3eec6710f491ede16591a28f332b5438d8ada8cb7196c83d479787be1e3c662414d829a41ea3c5c5652f251df613e8e628eeb00ecbf4477380764b5a3b7c2091d010eae1c083aa8edb4a5c48544dd89ba23ca37cd4e129551afe449884e8d4f5e64479468b890637e2341cd2715b518ee0598bf28c4f05b406b893b100a201c97190690a6258e230cc2bf056e2f6a30bcf370c2755ec7a445cb800e2b5a27acaed0f822be2274c1ad2a0d139e0b68cce89bb13c440c43998732309226dcf3b28c51366a86946285570aac35593311ac213dc44c8921255d12f61498dfe88e31ab43598c1e88d30adc7884401815a477a1f1cecb052e0a4414c8dff1dd20f4e9f58f5e879747bca3143a185723a621cdc61b0a42123c3a3926109ba0f7c8d18887020a10021ccc7c118350dae0d583b0858b06ac73242a58ec622ca0b4c3d30a4a48c40b4426fa06640720f7c1ef1aad092e0b283870ec2136a0f3cf5f0b9637fa0e8d5470c7627a43ec418189ee549a0abc07301da2414728414d931a247206ec1750349034e45f9069016b157c31e40b1848e0a92046c00b08e101c62478774803b1e641258370802f12d437c4007811a01c40038395003a06cc05a80c9002e02c453f40b5803a001c1ca808d036601c40648a8a814b1e3cb44408d800e02343a39791002e007400391f71569023600b808d014a0074058839516160e1c913837f055e3c12052c08d014a001c038801d01624f94563874902de091c5f39545161221b44378871107e21544309069107a22bc273975506d6)) (q (ReplayFast.packedGroup 6 0x20de02e81992b5520ce0cc96368a13012c2848d6a8bb717fca5f80630bb5002600497e690633b2c78882991001200e12c82529003309478847fd9b8a3c423fcd5470fa11fce2ab80a70d9514262848f088fe31e6c9f043d3946a001c5264299852e0a641e98dfe806b00ac01a8f5680b7015c02d4777a8365fc2204c7770ef2102404547d584b2033a3b9c54730051a06293852d0fd118962a290028c4715149604601800e29d22fdc547260917ce61380071701176e03090348baf178c47a45d38ba63d341fd8d768ba70fd41fb8d7a8b3f5bcc3e8459dade61f522cdc66f259514260838de888bb58d45ac403392f200ca20ac01300160222060c7252091020e060808287c720f45ae43c78f4a5654387830c866f535c0ef83610e6e1e0a18bc25904a108d62c097c6841349ac0d241eb8c021b320dcc6bd00e61ae435a857f13d244f487784c9066d0306088810b1b8102fe38585488097012c6bc81091a9102f611e86052ac902e63b98242816f475c27f943c812304ec59c4003817a000c060408f84be3d1a043c5070a9a1f42041cd43021e360a036c2b71469014e2ea947d1399012e08881051bf100d60888ffc806728d415d8b5880630e041d6402d8be635f422184491eae3d3cb7f86d70b9a455c7b540059e2200c401a802d000a00cc2f4803f04ea4a3c0414033979e3ba2018c02d20423a9478880b91eb6085c0198f57006200b201ac02d000a3c447af803504b2408401f85e9183500d67888f5f125600cc7af803500961c040168f571e221b6c13a8b40809700b40028bc11e2100d60198f57005a3c4475280351eb6085c018c0311b8e112476a8f4e806b3c4401a8dff0372234201acf111ebe261401a8004806700b40028f11088600cc01f85e900da096439481df04523b2c025805280db00b40198005007e110c6e3843d1e9e3c440258f5f00da3d6c2e680871dd2024c5d283f315de3b2c14b8dff02424ada043c0050066012c7af802d0bd200fc78882751912020e0ef8dff04522342025c02d006617a4002803f1e220a547748275183500ce016844325fa371c21e8f4f006600147888afb106e200405b80bf1bfe024c52a403584625c8a016c0051e223d7401a804b1eb61b7c0168f570e06020c6e3826b021e021c7af8aef1d960a5c6ff8a35023e3992043c5c916062b944718003100202f2041cf11006a00141048f5d1ebe00b402587031e223d6c36f8005006a023c08c8985007e08a4ac9402d9e2200d400280831ebe2bbc0168eca81073d7400280350096020c6e382351e2209ac7ad8b0311c620044c2803f00b208a40f580871bfe03f404880bc846b00147888b731489020e0418f1104132bbc76582911dd206ee139860881073c447af8985024e00fc02c82290105012e01a81c1000a178ca66823700960a2c0dd85f900da19bc22883bd28e25c642e287252f4e149c88082fb0f0906ee0258035000a08dc2f1803f1a3a347c0dd86ff08a251c4209864f0ca617eca2897a683773c440028035046e178c01f841503763b2c60781eb80aa2d520ddc41500b217fc04384b50c9d01b620a88d680973c4401a8005299a09cc77482372982300a01acf5d1e223a94134806d1eae02e47ad80351b8e00c60878031225628f201acea51e2202e47ad821700da1c0c7ae8f570dc2001401a8ecb052e37fc08c8a35166a0aec11e861316b100d67528f11017201b43818f5d1eae1b8400292a904d200d402582871681012e33793d70c1100d600280591e223d6c10b8f570dc209a42ea8f5f011e5c3c47c85f3023223841f983f5010e20cc46c8f4f045a273c3118f37006a4f040258e1c81733c440dc83e2811f3d7c7ab8dff2d1e2a22036cf5d1e223a94134806d1b8e0a3c01880b91d9606e47ad86df042e28f4a3f88370cb219744008f5f1dd202fc0478fe0817300c478882690baa00140ff89cf106e20e440088e5052202e20dcd7e5000902e605b9711143e3ba2036cf5d1e223a9413485d5000a00ec21f81271e9e00e40368f5b0dbe085c4e781b910720fcc4728b030d023d7c32e8ee9191237fc14b8ecb00b20212036cea500723d7478882690baa00a476581ff139e20e447297111ebe00b643f8c89181d00a602c823117b500167888d7d03760014014825904123d5c088802d1b8e1ca4334806d1eb6088c1fd80b9204e37fa05cc02701225bd496a80b880db35f478881bb000a00a412c82091eae00b4394806d1d960a64029cf5f251e303a016c1110892387c7a781fd07ee00b44818f5a805b00b40fe823504563cdc765805300de1fc43f9883b10fa0f1c2cd85d703d63d8418b82f31e5d082612c843d08863d3c6e38729005a042c1048f5f251e37fc04880b90ffa3fa47b58f5b08ba2342104c4431b8e10f47a788311eb62614036c5ff04563a3442d4029800a06ec6be8f1100523d5c088806d1b8e009c06087fd0fea08247ad822307f60002104c1bb1e2208245ce445d8de217e43318c6f045623dc7d486c6841300140dd8f111afa00a403682090de209d4947862484133c447af892b1ebe3c446be8f57022209d4b6d8dff02625a3c22e8a3e80db35f40148f5708920a0470f8f4f07ee01b420d8b3c80db08ac765829911023d7a014c43d08863d3c6e3802d021603043fe8fe91ed63d6c0148ecb05323d7c3fc8b9c8053) (q (ReplayFast.packedGroup 6 0x43b41e181472432207444383fd07ba0f7c569932923ad061e3c98ad9091e148430d816d0aca1d9423287992b9e2fcc26f890b122213dc7ee818722351c8e9098ab887ff2c441ff8a8c8ca305bc91245db904e02ea2e9c795073511c623898068863421c05d426f886209ba26ec61b203d1106220951c88d70c145684441848608ec20585ff01f10ffe51184dd156d0fee3c785770aca05bc83d891d20d2421c4568d89243e5ae21d8c2f705da0cf21adc6ab14dd0d6600382c905a628ba16accd7046906f60038a78818f10b406381bc852b279c0be429187be3312117ce2920ad014e00380528447001c531410f8212043c69e410d821a362a0fcc8bb190d07262b084de820b183c4f840bb8ac2573a029d14314e101460038a0e805b28940358ae8804f001c5b68b6916d6450c5b14005800a00047a4925f1cc900166ff8f1115823c446be8dff020a00040028007004e0ffc765802d1eae1ff491c827b0262292c7d48a46805b009c68e87fd2aba48e42358f49088212f2000cd7d1e22000410f861680570fcc3284001800200b4148802b1bfe0724a438f5f2e461c04091805110663d22028c92b1e2100ae000802d1e2235f40158ac0807309d47f3402b820a01443678005000e009c37986f11eae3d6c1fd802b0fee212416a829304b250bc774400180023d7c1178038800300e40fe802d0d9e3c441488d7d000a001c01386f30de2060c7ab8f5b06b24d8c08883fb04860ed439180530e520b5442387f5000100e60168f111afa37fc5608dff1e22041401c8f5b03fa1b3c0028007004e1bcc7ab83fb01763ba413d8dc72dea1fdc42485c705a902ee6ff806f85263c4201cc0270de202ea016cf11052235f401c8f5b044600b403794871ebe1b64551402d804e0a4403781f91ebe3c446be80391eb6088c14a810b005a371a14acf11004e07e47af86d90446001400382951dd25b6c391825906b63a920fcc18306b2174c1d6406f9e2237fc5608f111bfe0a4401386630c0a0a4c36281f91e9100e6148806f1ebe00e4117cf11004e3f4449540399ebe00e46ff406f9e22347c68e802700de08bc1d689a90706266c0f38ee883f33ba41c1899a80df17742ed81f88057009c77b806f1b8e00ac70f8ea4852323547658f11004e0a447e88ee883930ed40e483b08ba7198c30286c50706060a212c5d308491c8e13a96da84ef198c81c40b9a14a02e20fcd4d1003217fc13b85dd0c9e14b40e186632186524c88081f884d309a46a146f5ae4e4ce22eacc2f000e2e222e7cd0902ed172676f8e1709a23b9a25ec57f0f9a1fca212cf511af20fe47a543298116564c2968041082d09a66b382611ab10406134810106510d6e2e7802b1ff9057e0af970285d30efc1e082e884d309a46c642158bba0852194cde902063c22134cdb502123702131c0131045040608781011bf108c67588084844f081c1058f348107020c6b58db5021a3c2210ad13d0ff1084e6738c7d190100d639197dc80531a742124027906200147ae8007006a00a4788821303fa08ac1148f5b1afa1b7c10a81bb1b8e09ac08582d5108a1fec9f58dff004e3c440858f5d04d6369a10acf5d005220c4109822b1eb6172401a8f110dbe08a46be822703fa00140038f5f042a0ed41d6829b1bfe014c4198dc701fa048c13582d51eae211c1fd88d917b108560148831042608ac7ad8f5d0df63c4436f80bb1bfe07540028007155a35cc1358a4d158a371a109c831006a324c41880351ebe00e46ff8fff0b625a8a05dcf5f00730a6c7884029806a00a433793d4805300e40148f1110623d7c05d828f05363d246ff80532b6d02ee01a8f111ebe0a6c44240399d4a3d747888269006a00140038aad051e02743658005000e3a947ae8f1104d22ab414788311ebe0a6c7a48dff00a63992014cea51eba3c4413480351062324c7af802900722a54147829b1e9237fca64805306520ed201cc0291eba3a94788826919263d7c32c86d50426085410b8f371afa3d6c66685ff06b65c647a7803903b100a67528f5d1e2209a46498005000e2ab41478f5d1e2209a42ea8005000e3d7c36a80bb17aa1bec37f9723087e00a46ff8f4f1afa04144a840bb9e22085410b884c806b3d7468f8d1d106200d436780bb1e221b7c7ad822d8456220a05dc0350d9e3ba400280071eba20c475282631e220a1c37086df0daa2ab47ab8f5b1ebe02ec11783ad0ffa37fc80c83832f0502ee0028007155a2a5410982151e6e35f4666835b2b6100d67748005000e20c443f887d03fa00d411482271e223be46be83b5075a1ff46ff80531b8e024c085802705aa21143fd80ba80a7046c41b403590fa21fc7ae8ee9000a20c475282631e220a1c01a8bf70abe0a547af80530dea016411683ad24ae00c41c18ba7215e2ffa029cee903fa3d74131865d0462014c6be403590623d74774887f10fa3a941318f110baa201401a87030dea08b41da83ad02561ddc25e46f584861ff41ac81831bfd00d60fe8005000e08c437a80351af922863fe8dfe9107178c440c5db29a521fe7748005000e20c443e887f045608a47888ef91afa2ab43fe828b1bfe201408e87031eae04445628a4c90ff3d747748005000e3a941318287155921f677488311e2221f4a4384bc90fb297c788484d9eb653046be483ba99622ca41cc5ff2875) (ReplayFast.packedGroup 6 0x7665318a7b14de29b453a8a790d561e3c06b92dd13fa0aac48587450a6a5adc3c240f18ad2014c29585951f4a06bc07881d9143225dc7d28ad10a5650f456983df0aea47ac56c8a6b0ad216447238abf15ba09e456a84c10a320afc15442798a6e41320ecc05301e21d542b4852b0b2211f4a1e91eb1f4a001c5378a0f14da29d41ef82d318fe07644bb8a7883b30e7443688731126464423086ed0a62183425f40f18ad2014c295859108fa50f48f58fa501e21e9c96d9079137a07640038a1915a22b4c56c8adf157e1aac1ef87950e9e1f2c48e892120d22264b06863c83b329ac5378a7b14ea0d6465f40f18ad2014c295859108fa50f48f58fa501e2001c56e8a1915a22b4c3cb8ade830f1d641ab87f30f0903c65358a6f14f229ec5078a7505a61aac3c797f680a7014c078943d09fe3f042b484990b2e06ac92484291f4a0ddcaa98afd25fd03c60298fa5030e03c457a8ae9144a07641bc92c9151e120c5898377157209e447941d983b20de458941d9962a1e3c2b28fa515d2120c1bb8ab903b24e545dd8b0c83b306ac31e8279151d03c6029837903b2014c0c3828325922844078911d074a03dcb428e0481e307640298377142a061c14192c9142228747d28a1b00e603c426e8a22850728a41bc8a2705062ed488e81ab09b22842141d387145107660c3805303b244741d2837903564924258847d06ee0a0c48c8ab713d62a32141cb0f15ee2a4431389bc83b3014c0ec92c9030e2ed42b18073072a3e941bc837705061c6c07882911cee18ec9488ab7278e2aba078d39507520e940784279a4ba20620ecc18700a62ed42b18fa506f20ddc0ec82830e3609e45438af90d4e2ac213ccfa50ac60a0c38d839506320a4413c9143152509e60b680d704f10c661ca9395052318ec034428395d62bdc4de8a9102de120c059925d22c507665da8fa503564e540ec871b20fa2c445f38abc84f309e4141861b1ce24a4473b428396222adc059878a84f32bb45738ec92ff1076658b8b0f0ba62baa0e4c0b3059619f46dd84431e5103c62b48fa5223212c428080f0830f3e945368a7700a6283c537818714f607243e08a74839329bc50792c914c6035c7d28a6d09064e5425883a501ee38020c3c3791f4a29b42418a7714f21e3c1cd8a75272a12c41d28f6281e31f4c3eb85510f421ae467b85c12079014e2b48fa50af6014c0788187016e1264214943d0b2e49247c284fb09fe14047e08199032244c43d98278830f061c00380f100a615a47d28ad915b62b4430d81c90312001c5698ad914320df455682cb016636e406c89e31bd9072600387b727d1061e53580f11f4a061c23e8a75141e29b4537889f0fdd061e07880530ad23e9453b8a75141e29b45378d55113e0b4c7b991a3031229ea078c0530ad23e9488c86950962148c078842919ed03c602991190a023e94078896714322b6c5688ad31d5a2b7c3a389fa81e3001c02991190a0225045078a6f09e63ab453d40538ad23e9402980f1030e58cc24c8429249204141bf82830786072456d856314322b645688add0f320c6a0e4cb5116ba28cc5ad8b59107a158418d418781e23e940ec81c9035e44745358a1915b62b4456e8187150507260ec80f100a63e9418c829114322b6456d8add0e52072218ccfa516a228cc5ad8b530f822d620ecc0f100a63e949ca84b12232492428a837f018e2b6c1bf8699020a06bc56e8a6b14321c6c2b0825909821b3c039896715a22b4c050857509060f7c0b7879301b22afc452874902960cfc7058e0705f20bbc181958f1bea37cc6ea8257063207646f286610a790cfe03997f12a9627d46bf8bad123503c6029856901e258cc24c943d0b2e13fc0d78fc10332001c0198f1481e3001c53b80f1000e283c0038fa514ea29b43e08a6e85232e8c14f8eaf049503c600384b1249229dc00381bd14e2283c2b0833e8143302c5d1829f04962eb4a4340538ad215ec02980b7093250f42cb84fb09fe06bc7e080f1014211bc33685d519aa1e92029c0531f4a17541488c3314a20e6461a42918baa014c7d28add0f260f2c5278c2f182e3084247829087971e4c7d2874714d6163c08283cb07a6208c52443cb87961afa411c82f12791afe60a86bf183d163e2b295cf12222b642c78ad08bab014c2588add15b6492441140538ad215ec02985d5016e1264a1e859709f613fc0d78fc101e2028466a846f0cda1e922eac053000e29e441b878f0baa29d48a88a0e8bab001c2ea8a371122209a41bc00714f5014e2589249000e29e453d805314ed20ce0038a7690631e541b8482785a65fda411c7930eca041405d890b21424a1c56f46bf8d7e518a40ec1711bb1177e30d8b4889f30c14536431d8e36177a18dc61b091e2222154c0d90d5e5f1444a889d11324504421975105520c6c18e84f885071134141844e900b2c7c91e8b468ffb2ebc0038b248ff705c468c47f98f2613042b080bb0ff219dcb29890a8ff31e4c26085610e3602ec990936112291ede50c8adf15a22b4cb0987b683934f3456e8ad10f322afc56a87930c361d240e445d38ba62bda3fbc7930aca2b6c23287990982146cb1495ce8feb2a0c0648ada8b8316bc2e08743061d1fce3898de111dd1dde83d8abe8e53251c2b2896b12ce2afc23587930e92226c30d8521091e137c389951d2056)))) (q (q (ReplayFast.packedGroup 6 0x1d940578adc809f030c0278765015e001c09c8a6283cb439453640c3ac56232443b88bf210e013c3b280af00a65cf4b20837f02ba0e1c0b2824b0ec20ec40e980c32e8d074e0038a70818758ac464887703a6070c00380c3230629920e9c0071bfa42344d8415d800e29a2027c765015e013c53540c38ec20e1c0ea83551fe6124c96182df05c2030c5d19041053e4faca7485452b0e0a22027d62b117a22fc834908710c2481c22b85730aba58ac45e83bb117e41a490c816f02fe00bc430885523261c6438a879303e2481c3b280af091a2ab428f83150e920dd4ba8837105b21974049970d101a204c2d287db106a17c40f483e5009e05740f281d303f622ac54c81d519710eee1dd84c3063504e66ed8138864712d46ef41e58e920d2c0f2832289b313042b088ac897f50bc69285110b3d12a633e824705663b5c4658f28891b0964057837e88830614bdb43ff812a0f821ebc565097d0c062b28e032c5508561a58f3c81a757b4b4440af86ee02bc0698a6682f31c4c38d81791769034e06980af06ee298c1c28359277d06862ae95c7122a43442c38585092212145368a0f223e29ba069c0af00a629cc53b8a7902e258acbaf88bc815f0ddc02980af01a62aec55c81a114fe069c6f3890706be1fb455541a1891a2ad2097c41d154d034e06980af06ee04bc54881a7088104be069805316122c4c28f96d7117a3f748708acd0ec20e0c43087d30f1a5d52069c0af01a604bc10a830106ee0f5c54783851bce241c71c81a1048e0d7c56594c902aa2a921ebc7930aca0ffc1c2975510ce2184868890b096a02ec3d68bb50cee0c1437f8a850d7a51b45434301834e073c5474215825e0ddc10a8793091a262c1238cfd15960e0c1eb4215874a0d646fe848d131627d41238ed3055a2a9425a869115c504be1bb8053160e04bc54581a7070a379c4838e3903420d7c56394c9083a2a82097c0530f2605bc6fe83770602091c1b8886510ce440c415812f254a2b1a097c97b1bfa04bca728aa101a2038c57884a90d7a571438086ff085e0852180c0530f2605bc4bd8565074a27d41ac824706e23b4c433881f0d22386c0bf40d386ee034c1808be7151a11061c28e392a6e4efa180c05306021104246d62b240e116eb6c8c0c81a715940578053034e034c5478a8b08b62a32243c67d03e1034e029830106ee0e941ac80af01a611065f38b0c81a71e4c1d283a90aca0ddc90396d903e22ed433e80d315910c065f38b0483e33ebcb1540d38ada13142bf87612dce034c3e985550f421e8c487830104da04a408d80c501960ba481994b703e10c06181830105d634ba069c56d01a50ffe72b837707660d6417a914887af37f41bb835913ea1a442dc425591960952069c3d70e82434c27182ed2b2d02be1bb8053015e034c55d8565156a2ae450a895712b6239c9038793232622f445f8bb50e2641a484383050ada362490c87ad155e02b40a38677091a138cb4383d7156249744fa838514fd034e02980d3144e288451281cf8f2605bc2b2962b117a22fc4309069210e36243d6826506e1034e05780530166034c583816f0abe58e483488bf10962ba418281cf040a2bd424394f681a7034c2af851f088218f483488bf0b0e212c2438aeb039e2bda069c053161205bc0598d892ebe2062057c37701a62aec55b856506ee014c55a8ab9142a25542b9849111ce147c0b78793240e464c43d88bd117e23045da87190e2a19dc33c9069110e0c142b68d89155e02b4057861b2d2e0f0c1fe84ed07c221aa069c05307fe2c145868a2301a6239a220c0b308810ffe02984d907fe289a26cc0530ca24dec58444bfa31622fc83490871dc9116eb159763117d110697d962a87ff2884512965d2b8d0f4e1bb96771a464b0a1e5c36107065b9c9a8439b84b20dfa1ccc8b914c90e5e668967686b350bc2ce433fa41e41bc17c82e521d90cbe9248bb486371e4cbcf431990ce207c31e42ab94ca01ac536403798c200dc63542a9ab3e1102148c00715b90a0e7958dcb04ba3bd213cce131cd639da130c379171d072e0b6884f256252aa029c053278a2acc0d6852b039629dc0038ada8397014c559852b0a2a14049e281a9035a12cc92485691f4a09e414180071506259c568816d03961e6c8988ead072e2b641c492430f36259c4b58e112652262456941cb80a612cc9248ab30a560a0c30784c1278a06b47d285690352145413c80071506158c1be81cb09fe2b7c3ca874702da15e400392490ad23e949438f9f2a1a24740688819228222b47e0817f06e2108c56980ad04c2113c22d87e91d510a0e0298fa50ad212cc92493c5035a06a455984fb0a021454295827906fa140c2bd894114da0a0c3cd92431d5a3e5c0c48a750c36268c778428394d6298c0b88a7b22aa5d6cae8834505ae529c534427984f2001c5418add06fe03c406687f684f3298c5388a7906fe03343fc41d996ea001c61141c99862001c5c540f186fe3aec3f4873481af599c22940538ad23e94029852b23d61644a1e859508fa01cc078940903560de41d2864101ae287450d8a11144e0cbc51440d780e6190423e852b03b209e4141847d06ee0a442b281c915f22af406b863d235a24ea0e4c16d03920aac5584291962e475457b4283952207241bb8a7e84f314ac23e80730c820764587837707fd) (q (ReplayFast.packedGroup 6 0x28409788a301c20b6c1c182ef072d038604a80af014204bc1bb922b06c241345da81e901c202bc451837724560d840d2899303c22a9a0d2c37700a604ec3c981a5134629a467e8a62834b228c1b0904d06ee48ac0d281e1a4660e944e941a592920c3c354895e81c301a40708e491f16268c5558ea714fd04be1bb922b06c241343aa93cb070a379c2aa97250d7a01cc91981c12eee515471c81a500d2140c13686f125ed02c62ad867d1f5e3e2a050c095015e0d848268bb506ee07a42bf80a10706130cb3b924f049616842fc854d0aa21e8c73d83970d8e0bb417782eb2376343c27f8881290e178423a812f19b6014c0d8812904d90286050809501620ddc070805316122b1c545879321a903860298ab4816302540578361209a1d541bb81e927960e143d18359063e01a407080b1060649e467d40b1870a5c943aa93cb0aaa15442a291bb0f06419429685a111ea06942f0846d0899028604a80af06c241345da837703d215fc0508383098659dc927824b0bf21a942a685510f460e5c36382ed05de46ec68784ff03c22204a4385e108ea11f42ad85170b0e22f441f8861025e09e458782b3016109e617a84f3151904be0348278814304bc04a80af06c241345da851706ee07a40508993132e2b345488a79161e4d0c0ad8c1109162bdcaf28aea81432ed42ad851700a604ec2768ab701420ae4631412f812a02bc1b0904d176a1d541bb81e927960e14b79972529960c7c034833f05ea04bc566433f95461074564431f870a0eca17ad0812b8d03861c2972506ee1d549e596f30f4615541b086c70bf230f43c187890606140c87881a5034e278c13640a180d239a204ac05315ae03840f4804f06fe02540298adb12d6259c54c835705b6483c05083030ef206cc71242db998623b204acadd009e07a416d8adb0ae603842ae896514d62a6456c8a8302de0bd456a84c10a2e24347c587130e3a1c5c45e88bf11823f7498f9069210e221c21192191b121e442688095063e2b4429689ef0c1a0ae4b3d934107ba2864068927f15a50c7e245861f07c20ff217ac55d062a133439c8c0d0b0a51aa16dc0e103d2092e1258ba3290e0a7a070c05301c22b5a16cc643190903861f280e1157e29ac541816d05aa4d6456a42d5867e4132124c48b090a092456840e185aa0f943aa81e906fe096456e896912ca2afc5358a990aba038456c8c8515a2078c16c82db28da212c56989e514310b6e0b78793117a22fc43090872ea2007485c87ad05b62f5a16cc5f10c2a3b3a070ca6b02de2b743c9855d03d22a6455f837f05aa0f943aa849315aa145c1e9852d065222fc84390b90e261c5c3c3834505ea0bdc0f1831f05b20382194d18b0b0e28642428249a23e2b4a070c52d098205bc3c9855d153215cc45e88bf107e21844358629210e0dc400e842321721eb412485d101c22b4c7d4849707ce43ac194908a81c30ae428b896512d25dfc1ee80e101b218449298a190296033426a83c31b210f4e2608a9912ca2b4430f82b907a5124e39c85270f0e0cfe17b97a685cb28cc242911f16a50b561f2875503d20b944b5896715320b5431b862b067e41bc10c90ef0ef20bac38842d594d607a454c8abf12ca2b74172860d07ca014c56c82d515aa1304a6981e305720f4c56883dd15a610a487581b71c5d0f7624286af13f10f4e0b787930aba15cc24585852a5622f445f88c30cf619e4430831b210e4644ba883712172206c37687050492197a16acad903d22b743aa873905f22b4c18285270e72131456c8add0aba259c4b58ad10a3a122c2c288c1110e3864112849311ea0f7416a42f9a8d612142ae851d0b0a0f7c460888709250b961f281e90efe0b9417c896b12ce2afc54c919d15b2534c0f1821b85723af20f4c21b06aa07a405783d309870e0c3b093850f120bbcacb43d384361d840f48383015e1f4c3d187a106aa5b9c661972506ee18cc32285a125ce1b1c00883d30a8a014c1de83b317d606c21e9c37706aa241c14f8afd07a601a20f4c4c303d113ce0b8975289bb1c9c94e43e5809e2b6a10dc05307ca13740578b0904361c4c1af904d176a15841bb80530f2642e4485886114e65d5455a421b86be41341bb92c7061e1e0c83286330c7e086c0298a73156a2b1c58290fd151513760298ad707cb130c1af80af209a2ed426e871307ca13cc5489347159913ce1af904d21062ed21f2c4c3015e1374389835f209a1d541f293cb070a1e3427996f3277d13ce5da855b0a2e422455d44dd898602bc1af904d176a156c28b87551d620f94963878320ca0c3c319863f043613742768a7915d62a445668869161d13b6276817109e6596c53a44f3adae22f445f8fdd210e4384ae38ac889db298c5f38a8c89bb2ed428b8abb26f2585210dcbb50eaa4f2c1c2855521de06940118011077a54dc80c81531ba6086a261c3e506fd124e293922f19910f961bb8a6b06ee013c56e81d506ee0f9456d836315aa12367c58457931a22fa1f2c37715b61ce43aa8363205207541bb816f0f26157c1dd88bd117e218483490871b1248645e887ac8777585428e8ad086eb014c08e435180a629ca027c37500a6013c08ec00714e5028612580a117460a7c605811d27d60d42078c4b501e10dd63b280af009e07a60298ad681870d24855404f8186013c0de40c3809e) (ReplayFast.packedGroup 6 0x29fa194c17906ee013c1948abc86b30ddc55c4329805e05e419483772e922ae2194c1c906c20ddc1948bb5067f1ce429392c70f06274435b432986ee145c9a98aaa863f3494a1842d984b20b644658cdf1a0a50d216ccd071a1a33fa12ac4b50dfe1c04315903c82f305e41cd41f584b238d446583d882f305e4027802081bb54dc06e824e80431e4c53d975510ce2184868881f121658547c59219243614540108bb482f309640bc837e834b242c657891482f305e40fa82d902de52942ae8a8120f624748349141210e20c40d296b883eb00bc0bc825514d241ec48e90872d261c4c0fa824b14ed07d6534825906c241943c192c70c5607d453281e3083a3b341d28d24861f24245124301a7565e4212ac179005e1e4c2ae816f04aa0c04182d7970c790c067b48a1684ab05bc0d397551ed2450448e97c328ea1a9447f8ac282f305e42ae90af14c61e4c1828cc3176a0c047c54179805e09540bc81a7074a342a12ac16f02f2069c0b283a50f26157412a824b2f2e58e4512425586a6330cbb48bb505d612320bcc30f04aa05e42ae90af04962caa187c25502f20c16a5282ec8603480c45e42ed9a4e2a3a12ac38104b234a20bcc55d0392330c5da8179215e091c12a90091455095612c84b504aa392216cc55d215e298a0bcc5170f261574baa886722822184868891d1216161c3e396b908fa1a9433b86fe805f05e4029802f009e0b64615918118b10b66029802f02f22e141bb8abb18b2013c9098c5c82f305e4029804f005e2c2a148c0530b9505e60bc802f0522014c5ab8e330be50a46029802f0b9605e6017805302f22c120e4c361303d05e61bb802f00a62ad4029802f242629ca017c04f02f200bc0e48c37000e2e4a0e4c179005e0724017817905221e546f58b5c84c347c48c541878e8e1fea0bcc02f161e013c0bc802f162e0ddc55d818704c2092e3a38d190a6a428a0c3c37724262aea0bcc02f009e2c5c017818706ee05e455d418799860b620bcd1ed0d5a091c1599213123a2484ba78b4f22822104445402f830e00bc069c60115b100be0c380d30aba42bc546802f01a6061c1bb824b02f25d245fe4179805e034c0c3837704961e3c1a983812dce29d44c38b0d02de41c418081791446069c711424b8aba42bc6618a8d176a3e2c45f9069072a15741c0824b00d2069c172ca750c7a288a125c75906a615740b2853f0346411c1a0953700ba092c5da8f8b117e421cb5c827d156d06862358ad4830f00bc0d083570eb2034c0c3800723da157448e8923210e434482b85850e2640ec53642dba3e216120c3c1a101a61574857818715060ddc531826584ca2ed417a8a7e84cb1ce453f95c7122a207c97696aa830f00bc0d083570eb2034c3c78165030e0e041a082650a7e068c823805d04960b669978bb484cb0ddc661806901622ed2125c3570eb23cfc3f58958830f00bc0d080d31986061c99789f0830f330c1ab878f0aba15cc0b787f312ca061c56a87830a2a14b42608f8b0c1a42ec2c48ad1117a22fc460871d0e2e1344245886b210e221c1fe94f70f220ffa0d0c0d30f1e37ac069824b06ee1e3c2ae90af03422a3c2438a7e834309945338a770a3e0682132d7490e45092e069816bae922b6a069c0d3009e2c42069c04f106e034c017804f02b20ddc55e95c7122a207c125816b028e29ec9858a9284970ddc55e875902ca0e041d8816b85ea5e9c5da4159809e2b7a069c04f0f26157456f8377157a121c58a402f805e1804017804f106e001c3b88a68805f05642ae824b01a605ac017826504f342bc5944265a3ce2a32017c16b06ee15740178265215e2c72132d1e7150100be83d891d210e571c91e802f163505ae0b58ac914ea157483d891d210e5ae48a0906906ee05bc4188ab7034b09946c4416b86c20ddc0b58a6906ee0d840b59213034905ae3c9855d0e9e41eca32891d210e415cae3871314ce41ec49190d123162abc50a84af0a1a1fb2069c04f02d62c441bb8a7b0f262a4c55e80d3159d05ae0278b11009e29ec1bb804f0b021e4c2ae8abd07ae5a2433e82f5145224545da81a7103e131439c852702d638642b6890f1ce5092e027824b15be0b6413c8b5923ce2ec216ccbab23ce2d1a13cc02f1009092e0278ad915be1e4c2ae824b168e4ba43a7892328ca43445a8830513e24d7424882e4849700bc55f409386522b42017c55d20f6247484396b902de4504418865d12464344834865b0f2615cc9a9930902fe05f47c584e5090a024c017970d115a204444641e99752479c5a141e1836639a20acc04f02b22b2455f8acf034a3784ae341a586ee2aaa0acc04f02b20694588874f06ee2adcbc88a74834b0ddc3c9855d034a1d3c83d9465123a421cae383771572573c5da8305155d06962548abc82b3013c56f93530a3e2b6a04ac5350a665582027c04f06ea0252078c3630e6e4d52033c3571601013e04a80f1009e001c53c855d000e0b545078a710576019a078c095000e29e40278095072a05643aa82d905aa03c2070c363258e483c38980e082b315740038a75057a3f34097c5170a3a13e4538404f812a001c0278a76812f05bc3c9857306da5b5c85d88bd117e30347ee886109b2052c0a4932506e25d4404b970b02b246da070c515217502be51c90e0814307149bf8fb2812b07a404a80af06c2))) (q (ReplayFast.packedGroup 6 0x78c1d080d104c2161c28a82c118c9098623e80cd0265045e15f811682bb0574587815d052205fc564801d16221e3c17b92e882bb0a440ae82e5157609842af801d034e0ed4955835f05722f8c8518be485cb0a440ae80f105d6157c0bf82e505720afc50b8a131fe20d7c181c91d05ab41a48a0908705a90bde48e914105df05bc4b742eb857e28a2172c2bf14290b563c7801d02de5d4482b96b906e20b5c3898677048a46c2160c4c52b523ad2130cb1704c2289a153d74914490a4600e8f108487034483195ba822f1bb4375860d0cee090c08b828e822b045459896a884e3285474d8aaa84ab45ec1d04251803a5ec20bfc01d0ce50576078855f02ba2c3c58882e50f265e5a0aed37b242628a2078c1a7012b0074732402f9d460076029802f003a29ca027c571119a232c027401d80a600bc00e83790b95013e128824f29b2029c22a85a9001634dc1ed402f803a00bc027809502fe0954419815d10ea4344078873f20250576b9e815c84ab007404a87af009d06d628b8a7082ff007404a802f000e0df41bc8053244e39ec0d989a31c91025604a801d005e001c1be8a67049629ea04ac09502fe00bc003801d06fa0abc5a1409582fe00bc00e837d000e025453b417f803a00bc0da804f2ef60df4003817f043e0b04533421f800e29920bfc0070f4e0e74436817f214213348df983305ee20dca19907b134906d600e89cb009d05fe4368875214243447c58b7f20f62d2a0b5d50d14c5013e00e802f000e0df4b31804f073a21b4430887521a203c416a88330a3e3f34299853513460dc2078cf8b03a5013e00e837d005e598c003839d10da013c850809501e2330c1ce886d214220dc3ca907b1cdd0256003839d10da218428f93a91f9a02545a240f1971247b45c8404f90da21d485090d11f164a345bc402f803a0de453580f1003a00bc1bc89670ce900be017801d00a60de402781b502de03c41be8a8302fe05ac556417f803a1a541bc837d155a1ccc4e5918f071a05fc3c68e67104a33e413e417fa1c22afa078c01d06f2013c1be80f11559013e00e8571005e014c1bc81b306fa1fd45568a8323ce2b7c2bf879b25e232dc7cb9430805f013c017801d06f2259c33a8ade82d7157c50c816b15b5013e00e837906fa2ab4027802f02de00741bc837d155a3da44e58abe805f00741bc837d155a03c4017801d06f20df40b7855f155a034c56d82470566239c45f88c320d246440bf80ad0ae20954568821f2b5a2b4c33b964284ab092455682b3095e4a2456986af28b219dc22988cd1ddd03c650c937b01a500be00e837d01e20de40178053036e2ab412a8ade81e300bc00e837906fa2b7c82c92f1070e50bc078402f803a0de41be802f1559095625f9430845f0a9cbdf8466843f0acc357909282ab10a424e964301d63bca078c01d06f20df4556824725e2259c4b5873302aa0d8c07891bb0f0613fc31991dd0fc244b20aacabf155a38ec0aa8a98809f1a0c535402f81a6484c535401d803a014c584804f005e007458b414d8f2a5d52017c02f000e007453c402f803a053456e801d06ee2aec0178a91159a1e5486a402f803a0ddc55d802f03eb2b3453c87950e9e5d542af88672282207c48e92830f962bdc352863d1976289a0c3ca7902f3473c589416b8a3e4c5431e414d803a05340b58add003a0ddc1258aba82d70074589414d803a053455d837715b9053600e8add02d6053400e824715221e540b8883110ce4504415891d268242f414d8dd082d700bc0b583a5048e096471a81f506064b1c634416b805e053412c83570eb2007402996e7076606c40b5833d05c2265c12a942f1a0105ae1ab850302ce4194c0497e305de07dc19c414d84b20d5c3ac802f02ca0dfc1c0976906820bbc17596ed258e1e0ca5f800905b100760a68053009e0074585414d829a05aa0acc699019a12d42fd414d829a0074148414d82b2053400e837700a62ad40298a7302de15943c780531a4205e452b415986ee00740298ab502b2053400e8053043e2e0c0c38b26843f014c0b78d21160d05661bb801d00a62ad400e805314e600bc00e81c9034e1e3c0ac41c986a660820d0c9af000e27520bcc3192ea905360a6816b803a0d420a6c007003a014c0a6816b15ad053612c837f029a1594a86881912163624b5c826b02f105ae02983771569053600e802f00a609641bf816b151606841b08053029a4b1c3c181c90c860e940458f391e2a360410f8aa0829b0d840298303029a2b1a0e4c36104b2419418f41a186c2014c0b28381271a5da417782eb258e022c6ba8aa082d709641bf801d005e014c0b58a8a82f3318c78a416b8f1e069c0e4815980a605bcbaa8f6922822474a3a87c7180e1a9447f412f965a001c5d9401d803a013c41b801d0652056200ec01d0aba04bc8518832825f0ca40b5801d82f200bc00e855d04e2001c3c9822f14d204bc9a9401d865205e401781a114d60c543ac835702de25a44b2855d0d9e0694b4996b9214a2b441dd851d117a30348b288610e2e1d3400e8bd6845f001c49f89430aba0694b5c83450d9e1d648528a6d0a3a58548b288bd0e961d3485087c70cb208ba0d0cabf26a6145c28e81a0865305e41bb804f157a5d2419483a9005e05e41ca837700d20d641bb8cc3067d0ca60bc8377009e0ca455e855d215e) (q (ReplayFast.packedGroup 6 0x51c45e954f0619019e003802115ba2b641ab8165003a160c0ee838708c64b0c16b82c3036e286403397c90346411c24881ed01ea11b472f42c38042001c05c801d0abe0924b6788bd117e2184834908706e50776003802115b2157c56f91ed1986248c56a90d10a2e024e2c280928173077405c801d11ba001c0108aad05862b7400381cf15b50b0e00e8021000e2ab492881dc85330d5c1c38cc3075248ca0facf11015a09ac4ba8ce483bb001c0108aad0abe2b7c0a6886726265e420bcc73901821e0ca6683d881730084069801d0b0600840038aad000a39940db812502560b647ab8f1119ca533436d86e3285e3dfa05ac79b202d01ee41d829c805b1e6c1ba4021805a07d40ea8115005a00741af815d00422c5c05a8021005a07d40ee817903aa0d7c00e97b10c8a340ca78807b0b621d5c11880b90016095c19341f5803a02d4016835f02ba07d4347977b02fe157c187829927b22af214cc55f21460c120fac0211576007405a802d06be057458b81f503bb0074016835f02ba008458b8381073a05e2035c2e10eb900b605a8299005a01aca1f817f0d2e0e8cba5868f155228a458a8acf056e078c1a58e2f03ba0e9c75941dda9f60074bab8eb705fa237c9d6406b805a02d414c802100d60772128c01d06c25ec20eecb171326265c1c289f480d700742d481dd0d264f5a016c0b5053201ac0bf974b04a21f0c2c0855f061e5d2c2c194fb0e7e1cac3e1801d0abe428c25f898b131e2a940f182b7005a4f84a08879f0c5900b6045852f005a31acad48d5e80d70b0c1c082510532008405a8aa7144e05e456682b703c6289c553869913e62bac045806b1abe0e8ea6594d30df50b0e14c80211f4205e2128c29924e202d434780210abe2b345538251068a0d84589851f1c1245cc23e860d0e02532c1d1429980420b0c1fd82c3004202d400e8583083a100414c83e4880355cc5f242c385860d8420091cf1571100605a84010d1e00741f2440185860d4c01081f501690f962c1840086df4f0479b42c386de008405a83e5058511ae15b8f02883b1a3c200c24700023ba4b89824e85870b0c1fdcabb287e2af2161c01d07f650fc3478031155228a41618ace87f700742338b1687cb473c1b7c36f004202d41f28385003a2c5458b8e372a721ccc8d98199119622ca1f2c021016a0f9455d8def15710f961b78381004202d400e858303ea1a3c1f2957314250f960598eeb00010c163e1879506090dbe00e83ac860311c490d42a78e2611aa14cc38507c90086010835306be00742c180011e22530c0f38ecb05323ba2010c01d004205761c283ac80430a9c0ae80b506020fec010836e87f71e4c00e92c71e221c4c177931724350c06153815d0abe100425f802187f6157c180890900422af2180cb1506022ae2200c0b502ba007496397b10e2628a40d2921a861f285c1878a28854f057400e831507020eac1ce82a706df0dbc1fdc1d5083a1e4c2af8b15034a5e5c200436f8f260dbc182c55f162a0c1455c415d803a119c05a801d02fe1234254855f097e185c0ae8aa906962c520aec55f0b064f4c9a9815d09ca319423e856d07f512fe56790a3159512a607e801d0b063cdc000808b2986190c76587831eb61c4c107921b034a2aa2249c79306064a12246c17f003a1604bd88a291426285c9a981e30a2a33b2243c51f003a157c8c9858908e30dcc389814708d70b5c18642a7854e28a2233c3851e9102d605a838508af00747a444019b121e4c3d680ad23b10dce0b78d890f261eb42008372883b115c47343ff811600021f2c1a71cb902d62c180b48637159418d41f18aba07c21f0c6cf08e10f7604d85ce866f011419b42eb8a0e0baa1ecc01d289d0f5e00e870887a7014c79b43b385d250021d8c52d13850ea600e8d9c874b160c99940099b4600221d0c01d03990e7600e96a4872f014c1da438d803a52121bfcbb50ff903063a980c086fb00748b5437780a617aa1bac01d225d0c4600e8310861b00741864313803a0c4a185c01d06150c2600e830886db014c8664359803a347a089c2bf02250d4600e916e86830074501433f80ee492a19cd39f0e3d0ca600e89c0863f007426b431980a6214a175c4fb18ed0b062858c9685470074a91427180a63d22130c48f0fdd090e1ca92e4808700740ed831300860a120aed3091595045600e86a12aee311a05ac0b51622057478b8ac90e9e04549e98e451619045e38986a10f710456bc88ab6816b05742af801d04c209c416082eb145212448c588c91186202c8c880b5159e47d4554835f063e075408b82430d5e37c418c8af905420a8c00a8ed71d7a02a4ae140b5a316230c8c888c9101622fc8348491003a0e040b280b5157a54f4554861d20161bbc35286af0cee2be4a7c92b902290b068f888e684e309840ae8f1704e22c541758a291b5e54e4248918b0c1a19dca9442718abe0b046d7953913523914356827105663caa130c15d0abe00740d38ea3303a09849cd91cf063e545417b834506be4e7430e8aa8863f2af41238ee90ae235ba130c01d034e3a8c2c0855f162a484c55c825106be098415c8aa482d313147088168822f124408b431983aa0d7c00e816f0e12051c6ad80ad0d420a3a17bc48505cb164c57c42c18abe289474d8aca84c32b2c8f6892321a2248442086ad154a) (ReplayFast.packedGroup 6 0x3aec493807b03aa1c0c6d083cd2e090306a5484c50a4e386439c836121ca1e0c06090652746271c1ec40df86a60c3206bc0d701be1d94010814d1522061c4738b17117a3f749a080d101c64d9c57b414d81be147c04b84cd029a116cb6b414d81ae037c04b8021142200740e7809314fd035e0bc814d01be035c28f96d7117a3f7487083a1159905e60a680df0a3e5b5c45e8fdd21c2025c2668c0c829b0084548801d01be147c3b280970042117c8c985890e26051c68b82d7061a0d7c1c840d781be05348f38b170b06008400e80d72529053606f802105322a4406bc79302de160c04b856d0abe15cc00e80011a36239c0f88e65117a19dc095812501ad037e04b80df029a5eac01080970b0600747328001036204946e3809303ea2ae20a6c0df02f20bdc1828b1302de025c22f855f161a053457490b30b090c165898315012e133422f855f161a30342c28ae885ef00845474179af56025a06fc0df02f22c5406f81790042479c5474179860a479c0108a11012e100c2c1801d19861ce41b080011a3e092403d817881bf0bdc58a82f723ce008404b855f179a117c06f42f785ee0c1658b809708be2bb428e858917e242ea17bd1e700420bdc5484301879a43941d884af0e4a0f3a17bc09700421ce4bd390e5028e162c2c442ef81fa085216dc7492cf90b0e1a5846a812f025c00e8583004203f494a428d85ee4d0a0a6d1af1595052e01f803d0625036e85286431fb102c63998248812f02c404b858300421a3c10a40978296036c5da814d012d08560d88094829b2ed41d08f8b117a3f748708304829702c40a5868f0531052e16180db86c2036c0588bb50042160c1d48215029a228c919816f0a2e4d640a5414d8162036c5da85830042085404bc16f0a2e4d648f38b171332267404b40db816200845da814d11460d8400e8583075248cc1c1828d042a036a146cf8b117a21843c982ef1e2105360108583029a085634781b11c6d05361b0851700423e2c45e88bf10c241a4843814d051a2a420a6c02114fe053454940db80422a42058c0b101b600745da8f8b117a3f7413290e1039a2b220a4c61d0429036e16d8bb51f1622f47ee90e1016205248af895d12c2036a0a4c2db176a3e2c45e8fdd21c205241808305959a481c565430185b605245da8f8b117e41a445e8861210e0d4c1808991132a036a180c517240e0bd41468ab885b7052405880211422007401082c305b60d7c98e8a8f14fa0be630e8c4485b7457c00e8021151e2a042c180011e6e0d2c53e8081076a2a14095848b1ead0b0e5da8021152200849038a8e829302c41b0801d176a145c05a81491f1622f47ee90e1075a052e1c1895d12c2025c56640b5803a1ccc05a4149803a2ed40108a910f26052478882ef06423e2a0a4c361003a55b206fcbc905b62ee2058c0b1176a479c588899d1332036e7c588bf20d222f47ee80072616052c0a490e1003a4d0406d80df1e22185c3f182b910be0d3a058c021152602c45da80211f1622f485091ed250e2f2214cc021142109960108a8c816302c45da802102de099414c8f8b117a3f7400e87330a8654e46d78a9321c22b3c8f484ff1352559c0c54299a3ce00849978a8c84cb54e433b8daf0c1a2ed41328f8b1186464457c8b11090a4b82132d5390cee36bc306802123ce2a1c54684850d564d74a2d86e481632ed40588299162d02c61b085170f2609945888f8b01620b0c55e426586c2145c01091e7151a3e2c13282c3917a22fc4309069210e0a3214ccf8b117a428401091e723da2f2a146c01d0abe0c042c4416982d20fbc8f0427f8b6a16ec362847284ab09547f84249838e070418541dd803a0ed20d2c6d11e3905f62d9816107b105a62628c7282b315c48ee850522d102e600e8699019a3aec25a87031b420a2c033971919d501ee2938739098a05641918e190ada0d04160866d2919019e00e959a804300840b4875b017100860338021000e2b743c9807b15b602e400e962b03e222f445f867710c241a48438d89090e02b4acd836680f701ec913816980ce00842af800715b6428c56f40939d760f34660407b80ce00840038add00f62b6c00e8583012605a4a0e80b9004200742c190e519825d1a0b4c005120e0a7c08f81b68127001c010806715ba2b6c28f927d15bd01ee010800715b61e648c9406780f6019c39980b92e9600842af800715b205a404985850a2e51ac56a41698e66007445e90a10eee2b7c3cd8cd280f701ec03340e18bc209fa03dc0b92e960d5cc1881650eb23cfc0b280b9004216042af800712d62b6456f91ed1246434404985850a2e2b440b48ad480cf00840038add00ce05f40038021157e25ac4b3801d034a2b7c0708e651e922a640cc81e3116201ea0d2c55f000e50ac0d285170a3a486c56a871328d505f6003802115b2019c00e858302fa07740db8a19057e39320eec00700422b7401080070f2605bc05c855f019a09240ee824501520dc443390d10b0a4d745688a0715a9077605c80cd0eaa1e4c010801d0abe001c0ee8ad50e7215b4bd3946b0b0a22fc84387ad0cee0a34b2182fb05f22b4a0eec021000e092405c80cd0f2600742af935d117e421cac187ac82fb0e2c7a440678042001c56e8067000e00844b5829915be1d641ab879302de157c0d29797243642940be87130776))))) (q (q (q (ReplayFast.packedGroup 6 0xc41bd830d02ba0e4c1d641678362050a0aec9c9006100a601490730179054618683932ead05260fe931d0291050e74f8030818313d4588403d870611aa018c30d0062030413c803d02860574131980b2a7a0e0c1544143807a00c4186815d072e06aca9e839303aa0c34bd5823107ae512c17b403d806205740a1953d070600f46e68298807b00c40a1801d2a7a05740ea830d02ce087401e414382ba050c6e6817c828705740be815d006252a4291856702a20c8c63381428553289c2388b1684f3030453c415d81820d3c53c413f81ae29e2060c031061a0574060813f0a4644640b3d2491986075429184c50af60c8c7d2889b25ae0aa413c95bd02ce4a4a13cc4c506264114acf92d7010a059cade426380a606ac1d7417f900e095a09fc0c102ba04fc95e8298827f00c40ae80c1061e0754029830d075a0e0c01e83a9039e0874295817f0e4e098c184944d027e223c01881d500a615ecc1282871d121f7405489ac84c70c34018815d00a603040ea83ad007a087439383a9061e0e0c0e7852b02fe5f342bd833105be355c13181772b72223c14387dd015215a42ab8c9b0b4633d210ec30d00620754ac78e210546512c7d2821c80870754186831302825134650966900865664c12421da526567a01ec3130616328419a8333066200f46b140c182ba00c413c924906063734060815182a20c3401895150356492429184c503aa014c2bd8fa511360874178951c86070754029821d29d50bc60ea830d129656f49d7959e828713140ea830d06120f5c82281432b7a252a13cc03103aa0574029830d2a2a0eb40d5827905e2512c1c982f7861a1d548678eb125250bc618695150356014c1d681d507ae0e4c118c00d002a0c343aa8231219d09e60ae817d80620754186817d2aca0ca4a2590cf1f4a4a4a10cc6dd1e150856ab2864b2baa562a0bfc6332d8105760ae803103aa0c3410a814702fd08562ec83b705ae1c4c185417f86120c4c38982d7068d0576018830d042a00740ea815d0c8a5b8ca78823d00b2086492b817f036108663228b3682bb29cc1a0830d003a54540ae81b082830c4c0a0830a842b0bc410a82790702283c10c891917010866507821514ea29ec8f8821884f3283c13c8b2717020c845c342798aba0bdc13c8b8c85ef1244b6788bd21423cec23642f194e6283c10a840114d108560188215070a54f210ac215165228ac15f82f0842b06c472b8a0f2cf63f7445e821914a500c60188aa7042a0c548f58095062a06ac18192bd00620bda18ac4090062116c2048303042a00c418a938d01ae007451d8b9901aa0f64000431588120c0c95e803101ae0e8c5ee4215861a0c0c1c88759042a14ac3c48095006206ac204831508ce29f455190311551119e0188a12872300c404a8303042a0e440d582f68723014c0e642158062102410a80211476007401084688607119c0188095072206ac532830300a658cc07b8a13172e37fa1ecc3d91bfd11a630c8f1088cf00c404a83910356284c53e8aa3152e4cac7d288291536226424783eb153a32d424c8aa50ca654fc7b943918062102422d80310721116e0108aa088132994018c01d00610f2e9c0967a862b14ac2fb924f2cee0f2c2a888f500e603cc7d3403188d200c2153c16d0e8e2efa018c095062a06ac018830d081228a45088a271fae54340a3890b2eb60a9c90d4409839a102220ec73920961e0c3ab97ee88130c541868469083a285a18ac031042a008478882b7144101b6582845b158d00c604a806d006210248f581ab062a283a204c09500da00c40d58a0f14f229ec5318a7506431e3c8da431594f229ec531881d14ed0866b67849114e900c604a830d043200c40d84305a14629da10cca69060a283a036d2bd061a119c964806d064258cc45182190a56483a10cc315091a0b0c534406da59215fc03684930a561d5496887891c823c0c67a8219209e35c401f97eb0811124e0368f03091a124c1a58a6888cf025423381b089270c145a6448d945628c451b834b1c7d121e356910d233e4aba238cb0f09ce2a421b9c373160d0ebe1c083ae88db47b4596446b80a60eba181c30d154e2a5c554856506064ba222dc34b03c63fc49c197bd123d1076029857b03c63cdc7658d1d069656a42958a2484ab1ab412a440194f629d4248855d26110fee585837316110fbe06b8b0687cb0c341da43a3861a0f9406b8bdf14760e8c8d58be087cb2ccc59c974916750f66b8b95b887772e0c5c783b1965652c45c843a3973e2c641b98ba087231ba406b809086e71594249436b82da1d2442c430583c60c12150c1e305720a821a7c0d71611024e04988b6868329ecba48a76864f218c5c843238a460892187c053061d0c860e081c50d320a1a18ac0f7146e2cac06a9584861f0e041b5430d803a184a182c2b705430a8475e42f18362395a150c8df2996532476b8f2b054237c2036c2b900d90a062a98547089e0a0422642ef88ea11dc1f6904284070bc417782030edd0bde5328a13154a2aa453e91ab154d0bc61778d5d03fe3592177cd7104063a5214ccfa509621a642b49096843b10f47614207a76629a20fad4c3043907c686c975c839f03cc728418785e243a20bcc44d04f6113a0a6c2071d95030666180c081af160c01082ef01ad01ee25a801d019a52a4ad18c550d32) (q (ReplayFast.packedGroup 6 0x2441868a8b158e2c1c1b58f8f17ea04ea049c30d0052007401883b503aa191405e94f081230a9c5398043806200a408b804300620c340148de7034e00bc01082a70d1e0074128826314ee29941a58092808700c4014868f01ae024402140bd817a52f2048c55d027e024495e8cc30293025c16a4091805200c434780d70aba29a416a813f2f5602445da413f829200c4014868f027d052601880290d1e035c0a492bd07625d2401880290d1e4af40a8c0d714f5052601880290d1e035c53481f114ed045e00e81d518a9010e01880290d1e29e2014c0431c8a010c0a88117160e00a40189571008500a60218151022e2c1408b804302a200a48af81491542059c018804306f60c3401483ab02a2045c545861d008615bc018950d11d21ab415c91a10dce11f433b837d0aa222d20b3c0430052457c018837b061a0eac0a881170292059c5da8aa1151618742b184c10aee05b43ca81db2a1a1ab415c91a1123a23a423e88ad0dce108c33b80cd18f505260218151022e2c2a014c04302a2045c583804300520dec018830d2a0e0eb40d383928053010c0a8811706f60c340148149160900a61868043005a0ea401895070f360dec0ea81ad219e04ac08f812501020ba4c128029042906b600a944b07ad052656381491541059e0218151022e29ca0a8c031061a13a208bc15100860dec018830d022e0eac0b380972d8e2a3c0218151022e059c8f380972d8e457c58a416782ce3914021416bad8e05aa08bc1510086045c04b80210abe06b40f290af151d0796186873f049215bc1bd953928e6149c34e83bd2e6106b604b802d162a00b4186873f049213341bd87a72a72283434e89b8822f010c018811702ce6074531416782a229da08bc1170f8605440218e45064d045e0a880430062059c08b8b2d303a2e4208bc15100860deca1f879b06ea2cac39995391b5e4bc408b97a882cf29ec0c280430f360dd40b38bb482a305448e781ac82a30c34018804306f605448af83ab152606b4018804302a2457c47388bd1fba05b40c580e305c906b6018804306f60c340a883ab14c606b401880430a3e29d4943950d124222f444c95710b262994537861d090a1aacb2f97c126ba1c4ca9281e5176906b60a881ad00850546018804305ee05448e78021051a2a4a0a8ca7502a200c40218301090a468417c43018b2629ba0a8c2f702a209e453d42f9aae2299217bc0430f360dd404b8bb5287e059e7c588bd1fba059a178c55f27362c443da8aec851b2c44567851f0519059e8af816714d109e68be8a62835b457c53d417d819a15b41804043803a00c418697b1008502be15c9170812305f47c5404380620f940d68091161202bc01883e5035a010c04882f105ee00c40d68cc3061a2ed413c8b0a85ef00c40d682a085e300c4066830d2f560eb41c182f103aa0532178c2c3003651341eb414d861a1ba479b80011e22530c0a642a192022a2a048c0d7008700c41f281ad14e60bc405797ab176a156c018830d075a0e0c1f281b5035a3e2c45f862914ea010c0488a6880875eac5da8031061a0eb406681d500860b0c18f8727003653ba048c2a1012105ae0b58bb485e30b542ae8a7885ab298c8578a7a82d73e2c53d816b11790b0e530828e856f157c8f242798ac60b5448e81dba3da2c12057c03104f202bc1f781ad2f660adc066921d096604cc09b93b900aa076c04442b780620c3415b40af854e09e4057830d01ae0fea13cc0af04f20a9c1dd42b783aa010cac793d705465134066945c84f300c418692b514e602bc53c974914f502be1538279015e0fba0e6c7a10e5902be0e682b7054e2a2c15b82a704f20c3416181d5158e02bc58442c3856e0a9c13c86e906d62b1a15bc2a701ae09e2153c031061a4ad213cca7714e60c341d6838314f229a40f8d62b02fb22f47ee8167a1c2298a0a1c7571811045e021869d19b9030606a80d9164501b64db8097140900c60188e45028600c4036915f02ce06ac060817d151e29dc58a80d502da4c6c3ca8f9f105a448427b8925161a49dc3e38697022e2bd20bec0c11449045e3529766818300c40a1806d22be059c0d5817d03e2045c0609373151a47447d28a8481832c4415f8fa501822bb424c848f1e3d07c60ea8318822f00c40368167028606ac2b5915f142228a40b887470df2287424f8a1b022e183430d8a230d2e129438141178062059c036915f1452050c0d58a1106f61d1c91f84eb2a1a23ec08b876a82fb00c41bd830d00da059c0a181ab22be05f413c81f1040337341bb41f183e229f455182a7155107c615b8f0303e23c9430e8767151a4db458841f199ea15eca1d88390ca61d8c100904f0a523a540f88d7084f3298c9b98a7a82fb15ac5088a29142648fc3a384eb1f3e5a1424f8a1b0c42597c38994fb1446194c17c416780da059c018830d07025d5a036c14302fa01b413c81ab150109e6036816704c729a40108ac682bb2c2c0a8c02114f501b60ae806d0062050c0d5815080db050c0d8806d022b2c1c0108a7680db050c0d8817d04c60574018837b061a01b415486970f720b0c13c8115154109e60108a7b060a156c39f8bb480db050c0d880310d9e09e45858a7300da116c08ac1d502290aa6582802114e909e628f9695004222f4ad28a7a84c72844118ca21043b0084507417d830a) (ReplayFast.packedGroup 6 0x6fe1af81dc834b16bcb2c41a1805234e4017417b87e6193a0bbcae1182630742408c2682d7004461e86a30b7a198c99c40fb81f601d603a896682af1a5c01740fb800e2502067c7610386071c1c38165068503260e281c12b463a1401740ad850e4a9c0174075803a00a440b40738b4e5052011c54527d9007e01488ca803300443dc97270ad614acb984011928a008c010894d002207c4011803100ea147c9b489628023004400c83bd00e6051c689871306d2008c0f880310ade17d400f82f100e901ce00c801103e215bc2fa80ad00e6267a056c02300422532039c1f1004600c403a851f005200bc0088073077a05ec9b480ad01662144497402380ea0064008856f03e217d40118a050e8e01b60149791005d007e6ca801183e200a4008801f00da033c0bb809480db006403983bd078216ec2d6856d037d008e76c80198192055c00385bf01f616b403687430b6a00644d980230c9651847c0402382ae01b4064800701f6006401185bf0b5a1d0ca8c816b1e590326064802282af008c064815700da276c01480230b7616b43518be882af068407d81050e36263a064c1a5272a05dc1b2407581f6263a011c1a10032055c064806d01f6001c10289db0e36276200cc06d01f60044011801f003226d44d9871b00e9068607d806d0b7e16b43a1818b803a3d820abc0c9034103ce00e8f5c8193251400e806d012e03ec4ff89390b7e16b43a18f6080db03ec0ab80c9000e01b44ff809713b101b6064800702ae01b40f480f3034226fc4ee88e702da22f47ee973309e2062c4eb81e501a22412079c06d03d203cc347827f093a01ca079c029002216ec00f80cf01e6073a064c15700da07a407d80110046007c00c89b7136601d44d089af019200c47ce89a68193400449680fb1366032484d86a508e6048c3f3415783d2055c713806d039d055e2b581db00db07a4008801f03e200a45da821500da055c06782490042007449980291c7a00ba124c0290022007c06789af0062269c12491f326b909261de83c108fa31c210ac1f100e615ac0d581fb8932165a0f4c42703e103ce12980f283b701cc2528c39247607c2079c07307820efc07941778252046c17440fb81f600a40f4817700e60ef42dd83bf0b6a16b424e91dd05d211cc36284270d46114408d81da81f707a40bb8073093a07eca9a80fa83f725ac0bb807303d20efc8ee800713620af446241e982ee07a436181f083d325fc0f4894512d6100c04b417782ee07c64b581e9800e25120f2c92d000e24c20bbc1e50b7600a400f82530b5a05dc35181e882ef00440bb81e504fe073c03980192eb2125c042801d000107a60148011003e033c0e441e58052004400f80cf00e60f042dd83bf04a60794079cc3901e607a423d41e5873a16ec014801f04a60044067802f0b6a16b400c838103f607940f482e926e20664042950903be365a0f4c6f303910796039849b08e505de2df85c30b5a05dc4f488a3070a5c920bbc073098e008c00f81e5287e1e6c0bb8e5a83cb007c014824f0022033c2dd85ad0d4607220edc029005e0064011801f0022537413e85bb0b5a228c3518e72839300740d641bfad76113c24d86a2835b34ec145802e834b01cc1de83c12f4905ae5208029005e0ac4159893682cf110c8d44069a152585201ec01d17dd00be01e8a67000e2ab401780970a4e131403483bd01ae1cc42b7801d06c2469ca9c94530f5609242858ff7220101a60178a67000e2ab401e809728e6035a01ec03d156900be55c803d156a299c01780211ff229fa017c02f155500f600e8a67000e05ac0348e64805f299c0d6803d000e059c556802f14fd00f60d68a67000e00f40b3c16b00d100f653381ad137a001c5568353007a06944de81670e36486c485950d157906960038aad180254347eb975b121606920d6ca67000e2ab40188ab4834b486c0a382d70e26037a0c6cdff03323d220c3cf9b0319059e0b3816b82d6061c55697b3142905ae0b58a7f030e60045564187800e299a0b5ca6709b626f20b3cbb5155a001c59f40bd817a03720aec0c5085a31ea0a6d6f71e563dfc3718f788293052478c8f210da63c8a0a4c1490dba1b5c7934149834a3c6a06ecf6d0db61b847bd40bd8db21b8c7ba40318062457c06e8149017a025cb63814d0d1e0de4788815d23ce0bb20aec2b31621053606e814c817b00c48af8a7b0292092c06e8031017a29da0a4c02914ce00a4018915f157a037401880972d8e157c014915f2146052206ec1650702008401489a301ba3bb20a6c01d0b064a520a4c1e9180102f68af816a8063035c53c80bd039200c205ec3a1029100c60a68031012e02f20a6c793029a00c45da8f8b117e421c00e8097017605720a6c01d02ce160c0a68381271a51041ff41678062025c5da801d27b2059a0a4c0310aba05220b3c2f5146905769ec8a3680630e846618031068105360188353003a15742c181b12ad20b5209fc0a327f104ee6d2903f254d045e07b8e0e817b00a4533409385e6061a048c1bf254d010e28e8a6c80631e9c06b4029808600c4014868f054e2c2400e80310052024c048938d1981024601880290d1e0a9c0218093257a024418683fb160d024e0148031017a094400e8043054e1a3c049814c817b024402182a700620c3405e8de706e6057205ec043054e))) (q (ReplayFast.packedGroup 6 0xc2c0728025009a0ddc228801d01ca0992000c0e901ca00040ea81d7038200940b98581099604fc0ea801d035a046c3be42598c5e5702000c0e501d20704000864503ae0d8c01282410f05000607280e90382075c012824100020aa4224811b276e096427193950a5d09660a782588553039400e831f04cb0dec67242639e0a36f412e8edc84b344a4297400181ca0c7c1bd80e9096a00040dc843904a300746724241860e0bcc92c41b98b024f6c05fc1c1004a0c2c12040018d0a17a40e08551000243ac9db864714160fa40f286cd2d99000625a82510aa20c7c0e080010de20d943178d2b017e0b9406280e50261000625a8251003a070400082e5018a03940988d9311a9000618f85e9096a094400e85550aa207042c081b903ca02fc0768d2b076606741b981a707160d540008ce4837312d412885550aa215342a285810c0e06e406280e5089e02ac2e396cc84a315442a280450483013422741b98aaa15442a281c1004a04f412080930fd24bfca2f83930339024e0e082070126496209ec2fb05ce496205fc30507e202fa000c01d0002026404e88a0800311242258419008a1a1434886f1137607f422191a90a9a10e434a831f0d9e0e5c07e811b024a4edc12081b90c0a0c14383870f0e160f1c0a98015027a4c8cae1833d00020e3c1b7818d1e9e3d6c1e48d7c81a7035c54682511622034c96482a881af034c1318a23302e29d412c80d71609098e12c8b0f01a627ac014425981a600741288b11130600b453a8097160a0db42b5873d2af20964921868903d109661288b11005a29d404b8b0506da1cac39e915f1592056c0b889830d4a092c7d2981715e62b9c40a8a2280bf017c01242518f8600c653a825103e6025c0188ac904b22c4490b8f9d13c22c3c8e08b0c84b3094413281f284a318045ac825104b22ec48f3826284b318045ac802104c5036e12c936a805f036c017440184b2406a0b5c25902d5069612c81a4827f096409f43ff84b24eea008c011005d05f60be802e85870b0c017413b84b204ea048c25901210fee85a802e85030a0401743efa77200ba14cc299005d0f9625b802e80f701ec0174029805200ba033c067005d0f7612c922a809f096402740b9817200ba1ecc2590ee90f3e12c8c3c818f031c01743c184b233ca1dfc25907b90ef63f8802e877709642d543b784b2234a19bc259066d0ec612c92a0875f311c0174315862a00ba1d6c259121d0b36166802e875709646d643a98fbe00ba1d1d3e1005d002612c8008874334b4017439d84b235ba1cbc25925e90e4e12c89de8723164c017438584b2436a1c1c25929b10e0665e802e86f7096442d42f585ea00ba1bcc2592db50dde75d802e854f0a9c017437384b25bca1b5cc55005d0da612c88ca86cb0964a66435f84b2535a1a9c259251d0d4612c9310869f0964a9b434b84b218221a0c2591fcd0cfe12c88cc866b09647dd43338d1a00ba139c273005d09d613a802e849b093401741d583aa00ba0efc25903bd0c7e34c802e851f0a3c0174289851200ba187c69f005d0a16142802e8613096435142c5805e075418f42a18d4200ba0f7c1ef005d0336066802e84c707cc06942519866001c5c641f394ea2c140f99817005200bc1288a5b126a297416a816f1a422962128d817005200bc02980b304a2371ca2a8b0f05aa5df430785630c7a2064a868b1084a3014c1628a8c83e72c140f98251162200a401780b318a62a32128d817144507ce58281f3061e2b240b78029005e605c7b48a5c83e72c14014802f00a64f620e3c34d2401054617c878681e311945bc8b7b0c362d8a024c379005201242f681df0016535401780f110b63392078c379005201242f694d501e1012601481510bd2077c005885b1fce01246898379176a00a401782470b9105461bc87b881e331a40d640df8196093a06dc1d506aa0c22052c66f039d00f601e9817164e605c1288b82807b605c01e8c5b04a22f1a01ec01d302e029425a80db034e605c01e8b0681b700a40178bc5138a0d8406d803d1e220004092811f25fa37fc6c988d0814b0074c0b8029005e2c1c5848a8b160a0d841d580a50eda098a036c1c701e201b4199815103e6051c3c787470f8a41f448e871322822f0c06f41f382a201b41998029005e15943c787470f8a24748349141210e1eb40b781f3106103c6036833301e2605c1504333b02e29ca036c1510e8e605c0368b84802300441e7417d802205f20b4c01102d10ca6008942081b7004406d40a1802202820aac01102a909be008826e864f004437a4235802208d2104c01104110c8e008933885bb004416e41d180220742190c0110c710c660088654862b0044447430d80222562185c0111de50c16008903c8607004419f430180223a1a17cc01122010b0600882c085ef00444fa42f580221a1a178c01127e90bb60088fb685d3004492342e5802249aa16ac0112ec90a9e008973e851b004475c428b8022254a143c0112a8d09fe008937c84fb0044973427980221cba129c0112695093e008920c849700449944249802247f210ac0112181081e008916c840b00441a841f1802241ba0f4c0112279079600890ee83bb00447d941db80223e420e7c0110b8900960088024838f071c0a8802114f200c40108206838f035c0a8803104f105460a898171615) (q (ReplayFast.packedGroup 6 0x4fe19f845282230de4098410d8f360ea2084c57f0cda4bba083c1070db61b847c141079eee040e36a8f7881130fcc04440ff87ea17345db40eb8212040c6a04043820e010a06fcd8f0222043206ec1e50aad02fe2bf8325065643b46eb8314817b1d841a1401782ee001c00b40938de2166a021cce11b1e03fc6db403d8bd20c22000c043004e00040e080bd0bd2198c04785710f3600f4363801d0b8e180c30287bb01260c1c1799259017e0bc41e040bf838202fc0228ce4817f0b947488024817b010c00e85c71df1024e07282f680870754021406d96a60af45b8404380da024c0108a6b0126008453c81c101260084021800114ca02f422e961c817b024c0e0802100860b3cb0e40438a3e03740214093803a009c049800114860ef458282b31e21024e0498001017a39b433186c70c0a200205eca43000202fc05e819b03320f140028119035902fe0008a4311aa18142a78004817b039436580bd023606b205ec1c101be06b2049c027093a10a407580ed053e570c46a403d8852127407580270ae21e6c0ac81750371009e000801d004e00f424e80ed0852477407590eb07da0bbc36282f70cc619ac0dc856d0fd2114477c80cc807b009c00086c8804f009c5218001006200f40038021185a024c05cc01d1ebd024e35286ab0ea2307201ec001006200f4352875110f1023e2f48400807b00040188a43004e00f45c38b5f057a023c24e842921d62db42458f1e811f00c415e980e807b023c00080311486009c01e81c1017202fc5ab80930d922d4c24280bd1ef214742578b508127290c5ab8031093a03b4b47842921d6024c5a880cd09160e6c7ab40bd8aba1e3c24280bd0b0d02fe0478001038202fc01892f3117a21b42ae858514da5854a16966d01bb06d40be8a76817302e405fca4314e5019e0668066817315b405c8030817b522c45e40b9836a3b04ba6408f800200c45218027007a02e45c28b93011e15b49978b7c811f290c01e8001004e02e45c9803103821ab405e80cd018a0e6c05f8f5f0d92127421491dd01d643ac5f5815509fe023a05fc5e908023d7a05eca43007a000401380b9006207040498b9323722d72049c6c9202233548ee964307da100418a403d9486024c1c8803d000e000401882bd0d9221e47954093800200c401e82c9052101b600e8092807b01b4013801d0ae200040e0803d0f761ee43ce879f0bd20a840028365078208cc024836f185100f60368027185a000401880bd019a00f41d740bda4262d5a049c2a1019a0e8c01e87b880db0084036408f81261fa2036c02714d501261b1827d0f0500f62a885710f621cfc22a90a70fd1009e0148049011e009c00e839c804f00f40008185004e008436481a700da00c2047c001007a1b240d381850ae200c4013802100db21e473a404980da03a40d381c100920c2c00e813d076901260d3808f28160122047c001007a00a40c2802700421b240188879050501ee228844f0bd210ac184406d834e01b40228d3280db069c0df802903be00742f48ef8807b069c000849d01da10a48ee80eb05de057c17b80bf0a1e394a013c06d0079005e00b8b6f09022d9200bc48b090a2d8200ac6ef28b61632006c149017a1b7c06e4001801a0ddc000807b0fd1000600680cd06ee000425a8131079a0e82006c001096a003434a801502625734312834106fa0aa200ac00d038212d434a815d00020a1c17280270d1e049403281ed0bde007446e80150aaa0924104862f002e09641aa838a802b00340f6801d11ba12d434a8001050e019421b81c102ba0b9401381250ae206e41be87bf002a1fa409f81631fca191c29d866f09fa064c04741ed896a003434a8001050e01940e0815d05ca009c0928571089a008c215813f033b00743df413f83820bf4174862f04b2005a032c5710682077c00e80232abd015e0108ad6801b000425a81c1001a069c0af8133026a015c013c4b500020a1c0e08065033a0d041328772801b000417c82cd0b8e0bdc25a81c10c0a0e6c143800d0a9e04c4047838b10ae0cc409f868504ca1bc47e78439089207b44c082dd1dd243ac1028027076d04fe16685c7027d023e1d98edd1e0a3f3c04742f980020e6c16685c705390bde06281752d41015e02b830a80cb12d409980c500c90b3600082cd018a0074b8e88b2859b12d4000813106ca1c02143c045007e04c2032c15f1b5500360e08001001a0314065828d00ca5c741cd88b280cb003403281c101960a3406286b5100604fe1cd8ef880cb032c0628001096a07042c085e90896099421c80650d7227a417b81e5099206e42ab8015032636aa032c1c104ca0b9425a813f00ca0a1c3804065800212d40e081b9002a01dc03292eb1b5504fe25a822b0e01003600084b50262003409f83692b9a0d04154c0810fd104fe19f856d06d2114a006c4b5000204cc0d3839b026200fc0d6826504520e6c14e400181ca003418f837b0002112c128400d800215b4006801d027e046cae681ad06821fa41a98fe4827f12d4006801d0dfe0d4c3be40b9800e0084615400d81ca03a40e08377009a0094000856d0fd217bc066801d027a09040d680b9246a0b3433782f88003000409f800d04ca0aa41f280cd08560074b5181ac8553000409f800d04ca12d40ef85e30e0509962f481df063d04fe25a81c101d2) (ReplayFast.packedGroup 6 0x32640a182fd010e14ac04b80fb1932050c8e585411f86181486180470a5615042c88fa505d60bfc39d80371172087c494408d8a561d54a378097001e1ccc0b5404781f6003c3aa852b005209e4023946f02d5011e01480fb0a560f7496491cb012e1d54029857f034206b404680470bda0bf408083bf013e1e24319856901b9066e05f8104812f4b441b18096817f19bc33180ac812f3e9472a81a71f4a395400780530f46025c29585450b223f0c3d185550a9a3e949688e5506da03ec00780530afe1f341d380bf0162066a05fc3a70afe17741d69135017e19fc9d141a7801e014c97788f511ee175c2d48104833704141c485e309c102c62bf8197020a4e8c2f18322812f5c9447b85d7020900b60cd802d144200a404b801d1e220acc00781f2805b025c514802d144e1e3c10e8a11056e283a04bc09700a228649648230812f069c5088291055e0acc1568a1901a6284c0078a21074a06fa016c19b016228a43cd801d005a28842b5801f0f7900b60588a29005a025c50740b18162283c0d58a11034e479c5109075036902c65078007143206ac0d381b1016206d66938a2483571f0c0d3821d1442014450c800f141e484c0f941a78052066e0288a1881630b541b080b0831b06bc9e481b2830f0ae422e4185803a34720becce7190209746744171976a074c56a401f803e00a400e817119c905e61ad8a7a82e300a400e901482a316c42d3852702a105b66d28383254d058e19f8373206e5c720aec6c91ecd055603e8303049d04263d1810882a303ec0a84105a7aa02b2080c337005101c60e2807081d709b414440c790f200c2052cce50509012e0038a6e80473694147400f804647ac1008053014a012c00380c7001e0dac53c8a7714f649a44928877230658f2063c0a50096008c8f58201000e29e453d89ab14ed003e052804b000e003c50740a5801e008c8f584b10402605c1978a29141e289c9c38a248097003c2b4804b004647ac1008a8315be2b7456d878f14d605b42b2926920fa247438d9069210e0a54082404ba2522862007d395009612c40078fa500a60292060c1f915fe2b6a052c0fd02020f64284408d99ce33a412f8d14801f003c025d1190046148c14c400f8096029407e85690962014c6e6800f06a203048a980c71f4a03f41a892ff011a10ac075813b81fa24a400382aa81d7200c13440c78682099422840c181fa003c1a88053018204ec1bc8e84818303f4025800f06a206642588053010608dc06080a306a6055437d40c181fa0d44131400f8096064400780fd1cb1011e0d683970159003e2589249009603bc25884290d7603f42b480c1001e031c1cb83b1008e0c6426491690e1e1c1c18840c7885215a42588053245a113c1bd83d10fd23a12060c4290ad212c41a88fa525fd02960d59394809703f42b484b1009610a47d280c10052446492484ff1f82554c05240c181fa253a052c35125fd01a65b580071831012e100804b177a03f407b8069004615a42588201189244dc7068483188101a6100804b177a47ac05280690e8e2c4a052c04b04022a42034c20115ee1acc0c387c88097008c8f58fa500962c5457a8ae914ee072c547404b81fa01a42588fa501ee008c0258fb5014a0cbc38d8e0d0182120c5368aed0d4e2a12060ca6f15f21a9c54340a595be2b4c568878f0e8e38aa034d395005206ba025d39501fa5fea011c0230402012c003806914f1012e011800723d629da011c0eb23d608040118adb144a2c4c01492c913d62a3a011c0eb2c66014c0118a19143a00a496480f7014a284407188c6804747ac88c84b12492030430780eb0a024e542b491372c660804029804b00520c7c0638ad315a22b744b984830e3603647aa8df9033203d43e98b9b0045012e06080eb0ad244dcb1984b100a6012c5698ad10906029476d404bac664b240ae8a8701b2012a0aec0d5009758cc07592c901ee02cc2588569226e014c6c683d9009637a2060c0eb040229ac53c8a0f005227ac0758569226e58cc258805325922c845158b2301ee030434540eb8ad248ec0ae8a6b040215a489b923b2252014c258924901d6057456e963315a62a0c07184f3244219320aec0530ad244dc2589249099e03ae1bb87e906d502962b484b1067e05e4052809d008e1f52052c33f0ad212c4229837b223214a4291808c8087010c6c180a501d505661a68a7681d703ac6a340df92da298a021c04301bd05561bd827482930a84228413980422cba052c0a519c2360a087cb5b004230a206bcd9f1ce609ac72b40a599c2043a038c5f9014901be39c8c9c80d3001c0378a63003a1e4c4a0807114ea035c534813914e6147c2ae907121465874034871b0ed229ec15a8a71039a0e1c3b08a6503a23d1209cc00701ae29a40388a7500de298c00e917914f632ac8a18a0f1bba29c206bc00700e229d40378a63003a1e4c1a487492e7a5de447e887514f629c4868962b14e63774b198a0f14de399406c818c80e3001c0378a630f2637ac8468a7b10de21c443a908721a25904b158a7114e6159c2918de3141e035c534834900e229b4b3283d281af0e1c138406f803a1e4c0b88a9f0272035c846806f10d904e60038171072a04e4539818502aa4ab438d814882ab001c121801d069a58f41b541498fca29c2037c1711fba21849a0806f06e1)))) (q (q (ReplayFast.packedGroup 6 0x600f879b0396021c3d38015021e060c9778001003e1e6c820833f1c76014c10d4087948602a401b836d010e17940e5856b03121e6c2bf807505da1a2402781b103d21cac92181db0c0a094470f83d90ffd047600f8a6a8153072c01b80170ad606241a1817d0c36034a050c48f2b4100763e080d2802f20cc08e801700020cfc15a8290802f20cc00b801d006e00540038a730686012c2ae92ef0f421e34a3688bf210e1eb433b86fb060e07c200bc601106600dc00e8017002a0d0c15b80a11065007608e89e5023a03b44198755061625c430082bd04f20814054860108f60af427f850f0a0a0ce400e430b9066001c08e82910002061e00f8186856f1474504411d867a20ca00ac007002a29dc050c0370239005600a8832806702840058076802b0d0c28e8351037a00cc1a280d30e660c2c24582bd0f0619dc30680148067007c978879b000e1ccc15b85592416232443b839f006600040c3c187067d0d4600387af14f10c061c38300869b007c1c543438686007c56840198e660d8c00c4343800e29b20dbc01f036d0cfe00f8a65000e2a62164c01f06cd0a6637b81a0842f095c11e83f7051d060e00f81828217077c12c821705910406148810b0201068614c81a107ee06d219ec037037f007c0df4311803e0c4219bc0a903910cc664e86b90d6a08520bbc2011fea5a3a00bc01f02ee005c0038b6716e211fc582432f803e0e3a196c25106d2066a0e2c1c1038a06c2195c01f07110c9e0f6816c864b0da412843198aae1ec41d6401d803a108218ac01d0849024e00e8092806b007401a4311803a1c82185c01d2a410c1e00e8db0816300740584305803a1422181c01d23090bfe00e89808033007400c40c9803a032217cc01d07fd0b0e00e82c285ef00741f742ef803a0dba113c01d044d020e00e808285db00741de41e7803a079a175c01d19410ba600e838085bb00746cc42d5803a370a082c01d02090b3600e9374814b007405242c9803a39f215cc01d1d8d0ade00e87ba855f00747a242ad803a36f2155c01d1d890aa600e8dbe854f00746fb429d803a3d0214cc01d1e9d0a5600e8ede851f0074783428d803a1ef2145c01d1bf10a2600e8f52850f00747874285803a3a72141c01d1ab109e600e8f0484db00746884269803a3d0a131c01d1e15097e00e8f5884bb007479a4259803a3ad212bc01d1e11094e00e8d42849f00746cd4243803a3afa11ec01d1ad508ee00e8dfa84630074770421f803a3b8a10ec01d1acd086600e8efa84270074798417d803a3d6a05fc01d1bfd00f600e803d1cda19943338c8302fa155a014c01d1e6d007e00e801f00523be41c180be840b007445941db803a09240ed9184840310a4b5640ad803a029422180ac83e7007410941b1836207ca0ffc46307ad0566535800702b107e600e80ac83eb007477441f3803a0a840564005803a00120f6c01d2041078e00e9021063d06ee00e80bf03763be20efc01d28923c2c0ff8ea083b3007476541d7803a3a92011c01d0045074e7d280b7196a40447ed41d18cfa073600e824705663b441b48f0c8397007446e41bf836e02520dcc01d287106d600e8f5683630074a1441ad803a39820d5c01d1aa1069e00e8ef8834b00743dc416d803a05b20d0c01d1af9066e00e80be83072c140108b5882d305a47bf8f7d0daa3c920b5c1b3004e06da0b4d6fb1e521b4436f8f2a828713740e7409786ba025a08dc5690b2d041e3348308817f041c78840498bbe2b2201ac689006a1ccc02440b581320d4407480248127024c370821881273d4436f8f08812348743f4407784ae1b2c9de40018002007403b80bf01225a8c04940918052007414280930236050a03bc363016a007405f816901220eec1e78385034a0a2c858823d00ee01f4076816682d30d8c32286b913760b72049c001003a066c05f8363019a032405282c30026002c00d816708c608f415383d701261e84a26816923b900060e081d7051a00020b3d257070e05940ee4155803a0a720a1c14327d6060c0008363003a08ec08c80a48287033c1ae838725860594127801d060205540d180ed0e1a075c05f828a82131b247bc405780ae29aa029c0531402008408440bd870e02f209cc1e90fb102f60b280bc8213078c5a34107820209ac0794101803a371a02fd2590412017c11a40a7814e3f5206ec1071e523cac3698f1e81630a1442e802280c3018c03097ed2b51027e2b0914680d307642408068813b1d64bc38541093d025e3ac852b0f1102360f487d080cb14b43c0956f04290116022806480a704e45e9404786c64cd201bc569006e014c023819b006e014c02380ad0046027497787a304ad011e29580970eaa011c17e8788808f025c07d85ed0e4e014c29591cb008e00dc7e18185011a073c17685f9016206ba046c2ed0212064c0d7408780a625f201bccb5006e14ac0b340378a56025c01b80871f4a02343bd80472396037404f800701161dec1ab8e41073103761b1808c813f15fc0458a9911720cb40fa408d80a602340438285006e14ac2b485911f861d5402391cb01f615fc3c48253086612f406e8326810f00dc29585691f861d54a378047239603ec2bf80870f12094c04f81e501bb4e8c0cb81ae813f021c29587550f12003c97790732161021e17e8096806f14ac04b80fb010e) (q (ReplayFast.packedGroup 6 0x43206bc02705d9031606280cb800e0462062c06922fe02d6003810e813712ac1a14069800e06f2021c09301e500ee0218035826200b2014c0690061009e013857100520cb2013c32504f6002401d8027005a15c40e2869503621a6c21c83651c3e04441ac81850faa026c7c3803506321e6c0288031059634c2014c28d0f3e036c0d34027804e00a4092800881670aa41428267051d00a61928028808b063c0d040298336069c2b880c50339009e06f8029018a05b402284b3095e12d401380b302bd01160af8045026a037c18380290196058c05a80c5016702cc39980d682c7037c0b6802906b215c40b1815f81be336a022c0df02da00a40628307024e01141788cdb02da0d642b8816281bf00a4062837b005203140048393038a06c470f82f102be4f1418840d781be001c0fa402981ae0da4bef40278052009a0d0c191032607720cec335051906260ec8485037504be1b28008809f29e4003804e820304047d1812e82af082c107821904c5021602a803f1f4a021208ac733034a055c193818904a204540d24189aef6387a088c2331c3d01960328000820711dc23c842f042a0502080cb1d000e068a07cc10521ad031e19587d68107089c6a54069818e001c0f840098106002422480f900d2001204cc1cb000e2dba034c0f901320024041810100d205642ee8111020e112c08184b9068504460808009010609ec0d841018012020c22180830012387c07c80d302b2044431a85f90686040410b411182b203e400481110a5214acaea411195660262081c21703120b7408883f704b60a1207cc0990012020c12f8343097606bc19340998012020c0168069060a02641cb81ec80d3002422180828013002401682b1052100260798083033a08c411e80d30206024c2fc80cb018a06842f09721088e03e40798093020617e433e8307061a1ce4004824300d2094e15982568343067411e81a1068508f6118823c8493005408c42438492462211ecfa5000908c60ce8083020a06841938343035f05649db835e833b12d40ce4111852a0fdc1184083833609440418111035e067404141af835e020c12c813106a61c020d7c08306f204c437b819d89660012080c1b50db602e2041c02d0202020a059c571066a0672041c083047a094c12182c7059602cc07981af04b310f437b84ad05fe0d0a0d5cdcf0355077e11e81df04c5090e11e826b04a5089e11d83f9054d08860118fd1014904b609688eb0059040e08186e10da60a1a081c10304ad086611382b8841f088410782588417097410c820b0485077e1fc828e8217077c08582b884df095c13183f5051d097e14c82fe82b3106c0ac424d81fa0072123cfdf012108fe1f3834280ef0d3c03b824d2d4508ae2948342843b49341a140658c8632743aa852d1c820cc439b80650b620c8a10dcfc70001056618a8342803f007c0ac416b803e05aa034c01f00d1063600f818c8277007c09d40c1803e030206fc01f01bd01b600f806c840b007c1f141e1803e0782097c01f025d080e00f844083eb007c3fa41f1803e0f820f3c01f24bd076e00f946a8367007c0d941d9803e2d4a0e7c01f15a5072e00f8c1c837f007c56b41bd803e2afa0ddc01f16ad06be00f8b588347007c5d541638996058c1394189847a0a0c12d821c830722e411f833e8233007c541411586d2055a087c01f15bd0416082868508920c5c1284105833604140fc843f06961bfa082c43f03761bfa078c52d18e9030e10a89ee8153106c1a1408b84a2066c73682d8810f1d840b2922280ff075419f405190660142035d21d0685015e25183e700ae1d8413740578a4a01fc1ea40539f4a0d0a028c01f15b50126214930f0685007600f81ae802f12041ef861b0a420fac80f86af112e224c44388e907fa49b41e1867707f5000600f801714d6007c000801715ba007c0288017009200dc0008343003a2b6c00f803708ca146426085650f26456438d80bb028e034c48589151222186c45488af0bb6137c26982db0ad20d1427783c3157e118c961831b1c8e0b84211844d089e55fc1518e1f0456097a00ec01f0092148c0288017006e0d0c88e81a9005a50f4569801d15b501460078048809f007c56e4017802e001c534838708ad005e00b80010379005e02480170352014415d8290802f005c1a48749009223f488e81708093012422b80bf03320252024c0490522079c14d829703ea02e44cd81d8809300a40b280cf070e0c0408a8053009e0d540244053867e1d841c3816500ae014c101808b082a01dc0528119024a068a029c0570052033c1808053286e17fc29c810480a7014c1c382ae80af014c01480cf06020e1c02b82af286e34d42ff85e3039d015e23182e70179014e1a18029019e0c0408a860d0c420cfc027c3552586013c17982ee809f033c0b2838706aa01ac1528761272e4b0c16f8033064e075417a81f8809301ac1904029800a00a414f8907023e06fa014c015002e1d94002834300920d24014976d02fa186c300404995920af41484015803e015a000c79b06ea072c043879b0f4e15fc02480150002060c01682bf05da013caba40498f3641040e5808706861d94054800700a6186c02480f101862c12029c76500a605f2054c1cb0eca014c043879b0afe0d0c0c1861b06060a8402782471de1014e3cd82cd114d) (ReplayFast.packedGroup 6 0x49619480fc814300bc05041238bd2034413a412182d21bec069411f83f21124052401f8002007a02dc05b0111003600686fd01a50196032809c81f3189407c831e8233026c10e40fd885203f208bc6770cfa045a062c0bb066e031208bc0cd08a10276017809c81fb08fc23a40f581fa03d208ac0fd2295044e07e81b6805b04dc0164111826600b2040c0810059019e033802c806300c401640cd819a00b2087c4b500590436259802c820f12740164103824600b207dc129005903de090802c81df04ac01640ed824e00b203ec07d005903a60d4802c81cf03a401640e581da00b2071c0e50059037e092802c81af039c01640d5823e00b201ec0270079033e0e1816680f7033c03d408b804e022a023c495008d03460138106819f009c0a4408f804e023a065c0270801031605d8c7a8187009c1c240c1804e0c2205fc027079d02ee01382a0816b0fcc1ed40af87e6194a050c41f0685027620b8342812f12841a1409388160d0a043c40d068502161e68342810312bc1a14079881e0d0a03ac407068501be202834280cf02041a140658c620d0a02bc4130685012e2088342806301e41a1402f87d20d0a010c52d0685007611181188033012c0e74017906e043a00ad49924a9001e17c82c28003001c0008310800f001c000832f08ad0046014815c800f01a400b8007039e00dc02880d7009e1e4c2b286cf0002001c008860d002a119438d851b0176046426f8181121500560008021003a004401b80d7009e1e4c2b286cf002a1c4c81581472432208448b968b0f5a19dc22f80670ca500560008021003a0044306803700a2035c02780190029008601b80d7009e008430785232c3500860288001000e00c2008c03700a2035c02786cf0002001c010802f00221194018c71b023207d41e5802c8023159c7ef9543094e0d0c30d8010805f01443c98565003a129c0c5871b0c1e40ac0a392191042245c04987ac804300dc02880d7009e1e4c2b286cf02de000400a80070e26486c485891510c222a4010846502c2130428d915909a604640a383c30796598498f802d068e0dc421184a72bbe07d416b824502b200bc08f81f702a9008601b80510002159c010861d0c360cfc1a183e7031a550a010c03700a2035c0278001002a004400cc0fb0032015c1a14019a436242c7ee87930aca0004003852109be13dc9928118802300740d64001802e000400381ce8003037c00885690001004624c80de8003037c0078001006e00c4aa0802d002a00441a1848f057e05941ab87591e7e14ac00c8581004201948168cf10afa01bca13847680df154421781428043037c010859680cb00c41a1848f02ca0d5c3ac8f3f0b0233c42be942706ae11dc0818551085e1374061821504fa052c09d8d828043037c0078001006e00c4aa0802d002a00441a1848f033209a2008c1650139000600a80df2a8215a424c80650ec2033c0008387004214a47d49679010e01dc04286c1099241dc0f9801080cb037c028800f00623e9424c9541005a003c1a181d3014100860b28761019e000429483e720ba57a404385490bc2132412592ba8033037c2a381fb01be064c1384017802e043400b80210621005e22c8007001e005c01881f10d92006403280fd01b2045a032c00f002e00c422c800703e21b2401684b300c9018603081f680cb3e947bc84810685006600c8a43005900660078017006200547d283430f820984028860d0c3e025c19f4017801e034c22c857b001e15a435780150ec2005c0b280010436391c294921d005a122406c826d05120a2c0c8969a802f001c08c80e3006e014406b804f001e11643c980bf01ee005c1a1864d08be20942188464802b006400a80d2808f000403287550a5a011a00ac06f000e003c00a406f80de01d400c8037001e00c2037c0750032001c057804f01a606f412481bf242e3e3ca71810f1fba05c445e806f0b6e0d0a057c11501a501d600c80d3001e001c0de8075005a032c06a8051000e056c93981be80eb014400380750406092203ac01900d3003c069401980320cac13880c4803303140348111005a03040278fa5000e0d0c24780b51fe21ab48e8892100a24644057833f00ea006205ac0010169030606286cf01820344000803708be1192068c0c1022200b415f80c50d9e001c068805108ca148c7d2943d021e0d0c2cc81ce81a3031429580c1022200b4034800702e2043c03a97fd0e7208947f8814f03b6248444c884f039e1264194834d07650306088802d018a01a436780070182014401b852b02620d0c2b4921d0956043c03a8ff11242226440491910226073c7d4967901de03440ca819120220954160833f24461924265827e8263044401680c501820144266806902621c4c2b4848f006e0afc003810f0e9e3fc435684870f1e248430f89131132464419f81d5109e1bac1b183130282073c33b9669077104c628c80c50182014401b8565022200b40348007021e3fc43c7891d124218a4843889909a61ea442783c30cee2fb40e740c18e3601a428d87490eca159490d81d1068e0cec48a82d7068a030445482c48223290c062c0c501bf008408640c580d2032c06280df119e538c086c007037d037e06b804f13ee037c02880d7009e1594b55814720a5037e0038f8f1fba22f447381be81b71c4c38d804f004e))) (q (ReplayFast.packedGroup 6 0x12f421a8429008701941378f73090201b2017c03700fa03140648059061e0ccc0f48001008e031c057945700de07ba010c2530916120404c4015839204fc02c400da9b600d2000c07d001a01640008445023200340008017023e005403e8059061e0ccc06480210afe07a4024854d0ce2079401a8043005e015c02585130622182c0b294c28093008403e800d00b200541878333006303240464021801a0054024807d00b20c7c0184001802a0124006807d00b20c7c069830f0666032486b8053011a00a40108109057a0002033c035033200b2010c0150092003403e8059063e007e0148f2a802b003403e8059063e00842b4822b003e01d4227855308520054032809c803f008403580e90456003403e8059063e0f0c042807321621b2403280370142019c00f407380fa003400b82f701f90086006807d00b20c7c01080fd01ca0c42010c00d00fa019401080670152005ca59811e804301f4006806501a604dc19f8073002e11448588021238a0142039c07d001a01940529239021501c62fc90b080cb01cc99d85f900e242c40328450801b01f4006810508a2078c006807d020a1144342869104a20de402183aa801b01f40698087029a01f4043800d017e42c4047866301fa029406b8802801b01f42288023039200341a083530085021e0698027009e19f407985dd01a204bc052407d819a025406f800880f30a440be86e3036901d62a0854b089d01be2b492490b22046429580af28ae01f411c816105d60c4a02cc05908a1019600b80ea80c7120424582bd039501862fc823702f5017e0cd808f05b101760dc80b307ea0b52010c02100c9016e068825080b3005c01140038cae000a023c701028101167b38f150db63d8a021c067006900ee2f385e1001900ae015809b005600ec04b8087000900ee01580870076024c00b8043087e029405180f500ba060a021c113283d00ee040802b802e025401580fb087a008a015c095022601a408e802b021900e6367802303f205a40769239030500ae00b843d087e03ac122849908fa00aa018c6c9005202e2015c2d30d9e04ac00c83df01b208ba00ec17d0dbe0a4200bc1d5009a17bc0c283c3005604a400e82fb029202d4048809b0072005c018801f803e0cfa00bc1d50592026c17382fd001e034c1ac81c1067e093402882d1024a059430e91db02e2047400c81c70912005c06d8f70807300ac0ea801d001e00dc1ab813b001e034c018833f023a0b3c0218100803b00ac00780d30bde013409481d5078600e4042809b007600c419f801f006e0474167801d0087431c00b401f801e034c028801f0c3a4a8c02780432bee0c741bf403b805600e42f7804d025200ec04d92a2807700ac01c8085001e034c0ea833f009e1e4c01d8051003e18742ed81708087014402792d90266027a01dc02b001e034c08e80370f26075419f82d1002e04c4bfb40398056003c2f7804d03aa02d401c841d015d00e62f7804d016a00ac00780d303aa00e439c833f0c3e007c12e40398056003c06981d5067e187c01c81151b0900e601c802b03aa0134066810d067e00ec044805902ad00e6015800f01a607542f7804d016a0cfc30f812906b206140a581371dfe084400f815100c100c608680e9048d00ae0ea804d0bde07040938095067e06cc01880b5007203540c880e701c6081c012813d0482051487494c90056084201cc031012a06cc0b581d5067e00e43408051003e18840158f3d053e0b22015c6810a0614042f7804d0062049c0ea835901c200ac2fc8265021e1bfa01cc5ef009a00c405a809502d6075419f814900721d543af8051003e00ac310825c807317bc02681d5006202d40a4856d012a06cc19f8127019a0d640c2805b007210b40ba80ab0aae03e409b804302ca065c46f8d6d1dfa083475b4043830a470c0214039809a06140ea83590062016c2f780b5029202540d9833f024e03340e082e5046a00e40228063008700d4108810f01c100e6026818503aa0d64018805b0bde02d42b68127019a05fc0a38034806307040c2804d024e02542f781d500de0bec173807501e205ac3aa805f0366011c069813d01020214066803528e200c40228025085a02ac01c804280bf06cc0f3819101c6017a03ac09502d601340ea806f05ce049c04081b3019a0d640c282c902ca02f43b091c300f2012c01d91e3028501be0938095036605ac0ea833f00de007c03a81e7042501d60408085067e033402685ef030a070401a80fd28e2012c0188075008a048421680ab00720034a4e81568243070411a8209029e1f3c090406f83aa049c04a81b302d61d5403781c1009a17bc0788081010a0cfc0668359030a00d4a38803100ea0574022823502ca10b405588df02ad01be02685ef01e20d640c281c101ce038c0ca8025048201ba0aec04d030a144c02d807481c301340c280e082b707241e2817f087615b40169471001901be3c3806f0a25053e0e0831f0666034c0f481eb0299052e02a808882930bf417d90e881f3033408780f8828f10f40e44143801a09940a0c14d01a504ee06982bf069a3c52000c001031104de0008186826b00040bc40ff800203fa036c00100d904ce000820482630004407412b800231fa001c00100050476000811c8183179c06041298456148c05a4125a4b20492093c1130129) (q (ReplayFast.packedGroup 5 0x1ac2000c07d000a002c00780010ad2165c00a85e7000e1b240658277135205dc00b80d50305001e007807d000215a400a85e7001246a492480b7008e04a4a38800c8003003c002807d0016034c000801101ba00ec00d805b2d1e035c00b80068023002c007807d00be005c0108310801f001403e800b08a2003c19980130022009436486c5040203940f040258016004c02280d28023004c002807d001615a422784290021004e03e807521ae114400980a5004a15ec2b4885c804b004c0078005065e0086005800500fa008436482e901ca0802010c00b000a000400d80e52d1d006e06980291e56018c7bc401380fa1144007830f00160014000804313520cbc0338237026e05ec79585fd24ca00a2007c07d08a2002c0298000800b0014005c07d009204141928450800b01f4007857f019200140058111005a039c0718041004a0b94265817302b60884222803d002d002e03e80c5001e0014069804f0002002c1c3806703260744020857f00b20c3c00b8021016a001c3e687a10026006c1718047011208e41c6400b80fa003c00280d30afe0324000800b01160164199830f002e111405a81e9014a0bdc00384c5006a3e5400980a7006602243d0816505c60e3411c8363228a0142010c059061e401426280b4801701f4002800b009a001a004c0e90235001603e90d70192114400280a50cd20004025830f03d21f4c03e800108a20014052804b00ea435c069800f0afe019c17b80070162004c005801b0ada054c0448009019e07fc11c8078801301f4000800508a2029402590d7061e19a4018400580fa031402780d3022e1144007800102460024033802f01aa039408d802100fa003c03380d502360012017c00f01a601f408880e9039a0012004c07d00ae1144091800f0192002401f802f00a9015e2a3807b05010156b508208805f015406a80e3033e0092004c00f00fa00b400480e90009003e03e8001001e00bc02b805d006a032402c830f066607a42bf807705ee005c03a821702b2372411682aa80bb01f4064805700b20c3c199800f005e000402e80a5002e435c09c806104de0ab4157826901fe0a7202ec00f00fa015c02c812301920c3c19981e9005e00043e98077000e435c088800b016a49240d94057801e01f4045405384a2012e33481230186030402e400f801e0c42024c31f00b100be0178310800b01f402c830f0666032400080a5002e435c046804300c20012021c07901a500be03e808b00b20c3c19980d3019200048d4803709f6014430d802f014a005c14090d708de010c046402f8002034c01b80510c3646a427d807d0ad2022c02c8123005e) (ReplayFast.packedGroup 4 0x50ad2046403480030002123c78f82d30239000e0038051000a01a404d849900060002003c00500d2126401b8135291202e2002c1270001000e3e0801880030014000810f01a6041c00480ad00720da40058001021e00140038009020e034c01c844303fa075c001824e80170014000810f01a6020419f861f02f900260028001021e034c0408009026e0cfc30f826280130024000810f01a6001400e80f28013001c000810f0886048c004812d04520552004c00101ee10f4003800503560202003c001021e034c040800b000e002430f807e8013001c00580010056040c0778005021e041c04081df04760024149821e8013034c13a816924720a5c15c400780020434040810f01a600140778103001600ac0568107030648e407d80230176002433b847d01a6001c041829b1b0d002e00080fb021e022a004c1df0db2361a002c001020e043c002867701a61834086847d010202ec0278071000e0024a0688c323221b94357806c80130af40df4007809e1bbc47890d1281a02643578286800b0004002802b019a188c083810f0102008c0e4859b03aa04dc05792ef003d00163068001021e034c0838081021a11f4013804f056619f437788e911e2224c868940d01320f7c35784610a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38974 : (runProg 6 (evenMask 217) (s38974,get4 s38974 0) p38974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h31 h64 h76 h78 h87 h88 h90 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,Z4704,Z991,Z991⟩,⟨Z1862,Z5507,Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7146 u31 31),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z3637,Z186,Z186⟩,⟨Z1140,(R (R Z4925 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2055,(R Z6066 u30 30),Z2055,Z2055⟩,⟨(R Z2757 u38 38),(R (R Z7410 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨(R u90 Z1350 90),(R (R Z5045 u12 12) u76 76),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2229 107),(R Z6538 u31 31),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7649 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4105 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1604,(R Z5183 u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3099 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R (R Z4746 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1889,Z5771,Z1889,Z1889⟩,⟨Z2648,(R Z7294 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z3694,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1164 23),(R (R Z4947 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2081,(R Z6198 u30 30),Z2081,Z2081⟩,⟨(R u102 Z2780 102),(R Z7456 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨(R Z1382 u31 31),(R Z5064 u78 78),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2250 43),(R Z6618 u31 31),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2971 u26 26),(R Z7678 u88 88),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z774,(R Z4124 u78 78),Z774,Z774⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5207,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6933,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z4809,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1983 102),Z5816,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2670,(R Z7327 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z273 u38 38),Z3760,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1212,(R (R Z4993 u12 12) u76 76),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6310,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,Z7526,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5098 u78 78),Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6719 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2992 90),(R (R Z7769 u30 30) u31 31),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4220,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5301,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7003 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,Z4902,Z1101,Z1101⟩,⟨Z2017,Z5954,Z2017,Z2017⟩,⟨(R u49 Z2700 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u23 Z319 23),Z3813,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u90 Z1284 90),(R (R Z5022 u12 12) u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,(R (R Z6398 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2856,(R Z7599 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4075 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1452 90),(R Z5158 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2335 45),Z6796,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨(R u43 Z1792 43),Z5411,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R Z7098 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z4716,Z995,Z995⟩,⟨Z1873,Z5695,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z7160,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3656,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1144 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2059,Z6114,Z2059,Z2059⟩,⟨(R u102 Z2768 102),Z7419,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z363,Z3868,Z363,Z363⟩,⟨(R u90 Z1354 90),(R (R Z5049 u12 12) u76 76),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2234 107),Z6558,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4109 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5187 u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6885 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4750 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5780,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2654,(R Z7303 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u23 Z1173 23) u31 31),(R (R Z4951 u12 12) u76 76),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2085,Z6222,Z2085,Z2085⟩,⟨(R u23 Z2794 23),(R (R Z7478 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z394,(R (R Z3974 u12 12) u76 76),Z394,Z394⟩,⟨Z1391,(R Z5069 u78 78),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2978,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z812,(R Z4156 u78 78),Z812,Z812⟩,⟨Z1663,Z5219,Z1663,Z1663⟩,⟨(R u113 Z2507 113),Z6942,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4861,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u102 Z1988 102),Z5852,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2674,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨Z1216,(R (R Z4998 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6326,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7536 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z466,(R (R Z4054 u12 12) u76 76),Z466,Z466⟩,⟨Z1420,(R Z5129 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2320 109),(R Z6739 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3009 43),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z883,Z4304,Z883,Z883⟩,⟨Z1755,Z5307,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨⟨Z148,Z3596,Z148,Z148⟩,⟨Z1108,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1108,Z1108⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,⟨(R u90 Z1336 90),(R (R Z5026 u12 12) u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2213 43),(R (R Z6458 u30 30) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2863,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4083 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1484 29),(R Z5162 u78 78),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6819 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3067,(R (R Z7826 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u23 Z954 23),Z4618,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1818 107),Z5451,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R (R Z4734 u12 12) u76 76),Z999,Z999⟩,⟨Z1878,Z5754,Z1878,Z1878⟩,⟨Z2635,(R Z7175 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z195 1),Z3670,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1149 23),(R (R Z4935 u12 12) u76 76),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2069,(R Z6138 u31 31),Z2069,Z2069⟩,⟨(R u102 Z2772 102),(R (R Z7426 u31 31) u88 88),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z372,Z3876,Z372,Z372⟩,⟨(R u90 Z1358 90),(R (R Z5053 u12 12) u76 76),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2240 107),(R Z6578 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z752,(R (R Z4113 u12 12) u76 76),Z752,Z752⟩,⟨(R Z1623 u87 87),(R Z5191 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2482 u128 128),Z6902,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R Z4756 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1931 109),Z5784,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R (R Z7311 u16 16) u30 30),Z2662,Z2662⟩⟩,⟨⟨Z255,Z3722,Z255,Z255⟩,⟨(R u23 Z1204 23),(R (R Z4959 u12 12) u76 76),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u102 Z2089 102),(R Z6254 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u23 Z2802 23),Z7498,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z402 u88 88),Z4012,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1397,(R Z5079 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R (R Z7733 u30 30) u31 31),Z2984,Z2984⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4176 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5273,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6967,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4867,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u102 Z1992 102),Z5858,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2678,(R (R Z7338 u16 16) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1220,(R (R Z5012 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2175,Z6338,Z2175,Z2175⟩,⟨Z2841,(R (R Z7569 u30 30) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4059 u12 12) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5148 u78 78),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u109 Z2325 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3019 43),(R Z7782 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z907 u26 26),Z4360,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u102 Z1770 102),Z5357,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2527 49),(R Z7065 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3616,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1126,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1126,Z1126⟩,⟨Z2041,(R Z5994 u30 30),Z2041,Z2041⟩,⟨(R u113 Z2725 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,⟨(R u90 Z1341 90),(R (R Z5037 u12 12) u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),(R Z6470 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,(R (R Z7626 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4088 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R Z5174 u78 78),(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3076,Z7835,Z3076,Z3076⟩⟩,⟨⟨Z982,Z4675,Z982,Z982⟩,⟨Z1833,Z5494,Z1833,Z1833⟩,⟨Z2575,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2575,Z2575⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R Z4741 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2642,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1155 23),(R (R Z4942 u12 12) u76 76),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u102 Z2077 102),Z6162,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u102 Z2776 102),Z7448,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨Z1363,(R Z5057 u78 78),Z1363,Z1363⟩,⟨(R u43 Z2244 43),(R Z6594 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,(R Z7673 u88 88),Z2957,Z2957⟩⟩,⟨⟨Z758,(R (R Z4117 u12 12) u76 76),Z758,Z758⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5203,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R Z2486 u128 128),(R (R Z6920 u16 16) u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z4789,Z1035,Z1035⟩,⟨(R u102 Z1979 102),Z5796,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2666,(R Z7322 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z269 u38 38),Z3739,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u23 Z1208 23),(R (R Z4963 u12 12) u76 76),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2093,Z6293,Z2093,Z2093⟩,⟨Z2818,(R Z7507 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5086 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2310 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2988 90),(R (R (R Z7747 u31 31) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4190,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5282,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6977 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z4898,Z1095,Z1095⟩,⟨Z1996,Z5864,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R Z7357 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3795,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u29 Z1266 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2201,(R Z6366 u30 30),Z2201,Z2201⟩,⟨Z2847,Z7585,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4063 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1444,(R Z5153 u78 78),Z1444,Z1444⟩,⟨Z2329,(R Z6784 u30 30),Z2329,Z2329⟩,⟨(R u107 Z3035 107),(R Z7789 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4580,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u102 Z1775 102),Z5407,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2531 49),(R Z7086 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3263⟩⟩,⟨⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z1130,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1130,Z1130⟩,⟨Z2047,Z6012,Z2047,Z2047⟩,⟨Z2736,(R Z7399 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R Z351 u87 87),Z3854,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1346 90),(R (R Z5041 u12 12) u76 76),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2225 43),Z6514,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2887 u128 128),(R Z7640 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4101 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u90 Z1558 90),(R Z5179 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3092,(R (R Z7841 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z986,Z4688,Z986,Z986⟩,⟨Z1853,Z5500,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z7139 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z4706,Z992,Z992⟩,⟨Z1863,Z5667,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z7149 u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3639,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1141,(R (R Z4927 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2056,(R Z6068 u30 30),Z2056,Z2056⟩,⟨Z2762,(R Z7411 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z357,Z3863,Z357,Z357⟩,⟨(R u90 Z1351 90),(R (R Z5046 u12 12) u76 76),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2230 107),Z6542,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7651 u64 64) u88 88) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4106 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1605,(R Z5184 u78 78),Z1605,Z1605⟩,⟨Z2435,(R (R Z6873 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3100 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R (R Z4747 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1890,Z5772,Z1890,Z1890⟩,⟨Z2650,(R (R Z7295 u16 16) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1167 23),(R (R Z4948 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2082,Z6206,Z2082,Z2082⟩,⟨Z2782,(R Z7457 u30 30),Z2782,Z2782⟩⟩,⟨⟨Z388,Z3885,Z388,Z388⟩,⟨(R Z1385 u31 31),(R Z5066 u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2269 107),(R Z6622 u31 31),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7679 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z775,(R Z4132 u78 78),Z775,Z775⟩,⟨Z1652,Z5213,Z1652,Z1652⟩,⟨(R u49 Z2499 49),(R Z6934 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z4810,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1985 102),Z5839,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2671,(R Z7328 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨Z1213,(R (R Z4995 u12 12) u76 76),Z1213,Z1213⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6314 u30 30),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2834,(R (R Z7530 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5099 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z6722 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2993,(R (R Z7770 u30 30) u31 31),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4232,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z5302,Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z7004 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1102,Z1102⟩,⟨Z2018,Z5958,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3816,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1306 u93 93),(R (R Z5023 u12 12) u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2206,(R (R Z6399 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2859,(R Z7600 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4076 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1454 90),(R Z5159 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2336 45),Z6801,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3045 107),(R (R (R Z7807 u31 31) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u23 Z941 23),Z4608,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1793 43),Z5415,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R Z7099 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,Z4724,Z996,Z996⟩,⟨Z1875,Z5696,Z1875,Z1875⟩,⟨Z2626,Z7161,Z2626,Z2626⟩⟩,⟨⟨(R Z192 u76 76),Z3661,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1145 u88 88),(R (R Z4932 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2066,Z6126,Z2066,Z2066⟩,⟨Z2769,(R (R Z7422 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z365,Z3873,Z365,Z365⟩,⟨(R u90 Z1355 90),(R (R Z5050 u12 12) u76 76),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2236 107),Z6562,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4110 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5188 u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6889 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5781,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2659,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨(R (R u23 Z1174 23) u31 31),(R (R Z4954 u12 12) u76 76),(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨(R u102 Z2086 102),(R (R Z6230 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2795,(R (R Z7485 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z397,(R (R Z3976 u12 12) u76 76),Z397,Z397⟩,⟨Z1392,(R Z5070 u78 78),Z1392,Z1392⟩,⟨(R u107 Z2274 107),Z6674,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z813,(R Z4166 u78 78),Z813,Z813⟩,⟨(R Z1672 u88 88),Z5248,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4863,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u102 Z1989 102),Z5853,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2675,(R (R Z7333 u16 16) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u102 Z286 102),Z3765,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1217,(R (R Z4999 u12 12) u76 76),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6330,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2838 u87 87),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z477,(R (R Z4055 u12 12) u76 76),Z477,Z477⟩,⟨Z1422,(R Z5132 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2322 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3011 43),(R Z7776 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z904 u26 26),Z4308,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1756 u38 38),Z5308,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2524 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z1111,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1111,Z1111⟩,⟨Z2025,(R Z5982 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,⟨(R u90 Z1338 90),(R (R Z5027 u12 12) u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2214 43),(R (R Z6460 u30 30) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),(R Z7608 u31 31),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4084 u12 12) u76 76),Z618,Z618⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),(R Z5163 u78 78),(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R u109 Z2358 109),(R (R Z6820 u30 30) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z960,Z4620,Z960,Z960⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7112 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R (R Z4735 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨Z2636,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1151 23),(R (R Z4936 u12 12) u76 76),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2071 u38 38),Z6150,(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨Z2773,(R Z7429 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z377 u16 16),Z3877,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1359 90),(R (R Z5054 u12 12) u76 76),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2241 107),(R Z6582 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R Z7663 u31 31) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z753,(R (R Z4114 u12 12) u76 76),Z753,Z753⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5192 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2483,Z6910,Z2483,Z2483⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R Z4758 u78 78),Z1029,Z1029⟩,⟨(R u102 Z1972 102),Z5785,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2663,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨(R u23 Z1205 23),(R (R Z4960 u12 12) u76 76),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u102 Z2090 102),(R (R Z6264 u16 16) u31 31),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u23 Z2807 23),(R Z7502 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z403 u88 88),Z4032,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,(R Z5083 u78 78),Z1398,Z1398⟩,⟨(R u45 Z2300 45),Z6690,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2985 90),(R Z7734 u30 30),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4180 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5276,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u87 87),Z4872,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1993 102),Z5859,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2679,(R (R Z7339 u16 16) u88 88),Z2679,Z2679⟩⟩,⟨⟨Z307,Z3774,Z307,Z307⟩,⟨Z1221,(R (R Z5014 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2176,Z6342,Z2176,Z2176⟩,⟨Z2843,(R (R Z7570 u31 31) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4060 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u90 Z1440 90),(R Z5150 u78 78),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2326 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),(R Z7784 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z908 u26 26),Z4480,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1771,Z5377,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3617,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1127,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1127,Z1127⟩,⟨Z2043,(R Z5998 u31 31),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3832,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1342 90),(R (R Z5038 u12 12) u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R Z6476 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R (R Z7629 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4096 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5175 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6843,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4676,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,Z5495,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7122,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R (R Z4742 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨Z2645,(R (R Z7256 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),(R (R Z4943 u12 12) u76 76),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u102 Z2078 102),(R (R Z6166 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u102 Z2777 102),(R (R Z7452 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z381,Z3881,Z381,Z381⟩,⟨Z1374,(R Z5058 u78 78),Z1374,Z1374⟩,⟨(R u43 Z2245 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R Z7674 u88 88),Z2958,Z2958⟩⟩,⟨⟨Z767,(R (R Z4118 u12 12) u76 76),Z767,Z767⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z5204,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4794,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1980 102),Z5802,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2667,(R (R Z7323 u16 16) u30 30),Z2667,Z2667⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u23 Z1209 23),(R (R Z4964 u12 12) u76 76),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2094,Z6294,Z2094,Z2094⟩,⟨Z2819,(R Z7509 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R Z5087 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2989,(R (R Z7753 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5292,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,Z4899,Z1096,Z1096⟩,⟨Z2000,Z5867,Z2000,Z2000⟩,⟨(R u49 Z2687 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3799,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u29 Z1267 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2202,(R Z6370 u31 31),Z2202,Z2202⟩,⟨Z2850,Z7594,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4064 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,(R Z5154 u78 78),Z1446,Z1446⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4584,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1781,Z5408,Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z7089,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3317⟩⟩,⟨⟨⟨Z177,Z3632,Z177,Z177⟩,⟨Z1131,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1131,Z1131⟩,⟨Z2048,Z6014,Z2048,Z2048⟩,⟨Z2745,Z7401,Z2745,Z2745⟩⟩,⟨⟨(R Z352 u87 87),Z3858,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1347 90),(R (R Z5042 u12 12) u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7643 u30 30) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4102 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1560,(R Z5180 u78 78),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3093,Z7843,Z3093,Z3093⟩⟩,⟨⟨(R Z988 u87 87),Z4692,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,Z5502,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z7140 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨Z1866,Z5687,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1142 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2057,Z6102,Z2057,Z2057⟩,⟨(R u102 Z2763 102),(R Z7414 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z359,Z3864,Z359,Z359⟩,⟨(R u90 Z1352 90),(R (R Z5047 u12 12) u76 76),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2232 107),Z6550,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z7652 u30 30) u31 31) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,(R (R Z4107 u12 12) u76 76),Z724,Z724⟩,⟨Z1608,(R Z5185 u78 78),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R (R Z6877 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R Z4748 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u45 Z1904 45),Z5773,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2651,(R Z7297 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u23 Z1170 23) u31 31),(R (R Z4949 u12 12) u76 76),(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨Z2787,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨Z1387,(R Z5067 u78 78),Z1387,Z1387⟩,⟨(R u107 Z2270 107),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z776,(R Z4142 u78 78),Z776,Z776⟩,⟨Z1654,Z5216,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6937 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨(R u102 Z1986 102),Z5842,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2672,(R Z7329 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u102 Z277 102),Z3762,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1214,(R (R Z4996 u12 12) u76 76),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6318 u31 31),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2835 u87 87),(R (R Z7531 u30 30) u31 31),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z455,(R (R (R Z4052 u12 12) u76 76) u78 78),Z455,Z455⟩,⟨Z1413,(R Z5101 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6732 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z7771 u30 30) u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4234,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1745,Z5304,Z1745,Z1745⟩,⟨(R u113 Z2521 113),(R Z7005 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨⟨Z139,Z3593,Z139,Z139⟩,⟨Z1105,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1105,Z1105⟩,⟨Z2020,Z5962,Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z3817,Z328,Z328⟩,⟨(R u90 Z1334 90),(R (R Z5024 u12 12) u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2210 43),(R Z6416 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R Z7601 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4081 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1457,(R Z5160 u78 78),Z1457,Z1457⟩,⟨(R u45 Z2339 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,(R (R (R Z7811 u31 31) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z944,Z4612,Z944,Z944⟩,⟨(R u43 Z1804 43),Z5417,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2553 113),Z7101,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z4732,Z997,Z997⟩,⟨Z1876,Z5697,Z1876,Z1876⟩,⟨Z2628,(R (R Z7162 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u76 76),Z3665,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1146,(R (R Z4933 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2067,Z6130,Z2067,Z2067⟩,⟨(R u102 Z2770 102),(R Z7424 u88 88),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,⟨(R u90 Z1356 90),(R (R Z5051 u12 12) u76 76),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2238 107),(R (R Z6570 u30 30) u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4111 u12 12) u76 76),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1621 u93 93),(R Z5189 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6892 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z4752 u78 78),Z1023,Z1023⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5782,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2660,(R Z7307 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u23 Z1202 23),(R (R Z4956 u12 12) u76 76),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u102 Z2087 102),(R Z6233 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u23 Z2796 23),(R (R Z7487 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z400 u88 88),(R Z3980 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5072 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2276 107),Z6678,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z823,(R Z4168 u78 78),Z823,Z823⟩,⟨(R (R Z1673 u88 88) u128 128),Z5252,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6959 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,Z4864,Z1078,Z1078⟩,⟨(R u102 Z1990 102),Z5855,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2676,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u102 Z289 102),Z3769,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1218,(R (R Z5000 u12 12) u76 76),Z1218,Z1218⟩,⟨Z2155,Z6332,Z2155,Z2155⟩,⟨(R Z2839 u87 87),(R (R (R Z7545 u31 31) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4056 u12 12) u76 76),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1431,(R Z5135 u78 78),Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3016 43),(R Z7777 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z905 u26 26),Z4348,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u102 Z1768 102),Z5310,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2525 49),(R Z7055 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3252⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3614,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1114,Z1114⟩,⟨Z2032,(R Z5984 u88 88),Z2032,Z2032⟩,⟨(R u113 Z2719 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨(R u90 Z1339 90),(R (R Z5028 u12 12) u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2216 43),(R (R Z6462 u31 31) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7611 u31 31) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4085 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R Z5164 u78 78),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6821 u31 31) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3074 u64 64),Z7833,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z970,Z4673,Z970,Z970⟩,⟨(R u107 Z1827 107),Z5478,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7113 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z4736 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1882,Z5757,Z1882,Z1882⟩,⟨Z2638,Z7195,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z201 1),Z3682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1152 23),(R (R Z4937 u12 12) u76 76),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2072 u38 38),Z6154,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u102 Z2774 102),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z378 u16 16),Z3878,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,(R (R Z5055 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2242,(R Z6586 u30 30),Z2242,Z2242⟩,⟨Z2947,(R (R (R (R Z7666 u31 31) u64 64) u88 88) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z755,(R (R Z4115 u12 12) u76 76),Z755,Z755⟩,⟨Z1625,Z5199,Z1625,Z1625⟩,⟨(R Z2484 u128 128),(R Z6917 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R Z4764 u78 78),Z1030,Z1030⟩,⟨(R u102 Z1975 102),Z5787,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2664,(R (R Z7320 u16 16) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z264,Z3735,Z264,Z264⟩,⟨(R u23 Z1206 23),(R (R Z4961 u12 12) u76 76),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u102 Z2091 102),(R Z6282 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2815,(R (R Z7503 u30 30) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z404 u88 88),Z4034,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,(R Z5084 u78 78),Z1399,Z1399⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,(R Z7736 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z827 u78 78),(R Z4184 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5279,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6973 u30 30) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1093 u93 93),Z4885,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1994 102),Z5860,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2680,(R (R Z7340 u16 16) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u23 Z308 23),Z3793,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1227,(R (R Z5015 u12 12) u76 76),Z1227,Z1227⟩,⟨Z2177,(R (R Z6346 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2844,(R Z7573 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z512,(R (R Z4061 u12 12) u76 76),Z512,Z512⟩,⟨(R u90 Z1441 90),(R Z5151 u78 78),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2327 109),Z6779,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3031 107),(R Z7785 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u90 Z920 90),Z4572,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1772,Z5378,Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7076,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3618,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1128,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1128,Z1128⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨Z2731,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u87 87),Z3847,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1344 90),(R (R Z5039 u12 12) u76 76),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2223 43),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,(R (R Z7631 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4098 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u29 Z1492 29) u31 31),(R Z5176 u78 78),(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6847 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3078 u64 64),Z7837,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4680,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z7131,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R (R Z4744 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1887,Z5769,Z1887,Z1887⟩,⟨Z2646,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R (R Z4945 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2079 102),Z6174,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2778,(R Z7454 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z383,Z3882,Z383,Z383⟩,⟨Z1375,(R Z5061 u78 78),Z1375,Z1375⟩,⟨(R u43 Z2247 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,(R Z7675 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z772,(R (R Z4119 u12 12) u76 76),Z772,Z772⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5205,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6928 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z4795,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1981 102),Z5803,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2668,(R (R Z7324 u16 16) u31 31),Z2668,Z2668⟩⟩,⟨⟨(R Z271 u38 38),Z3758,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u23 Z1210 23),(R (R Z4965 u12 12) u76 76),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2095,(R Z6304 u88 88),Z2095,Z2095⟩,⟨Z2821,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R Z5093 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6713,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2990 90),(R (R Z7762 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5296,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7001 u30 30) u31 31),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z4900,Z1098,Z1098⟩,⟨Z2006,Z5868,Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R (R (R Z7362 u16 16) u30 30) u31 31),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z316 23),Z3810,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R Z1278 u26 26),(R (R Z5019 u12 12) u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨Z2852,(R (R Z7597 u30 30) u31 31),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4073 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1448,(R Z5155 u78 78),Z1448,Z1448⟩,⟨(R u45 Z2332 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z927 90),Z4588,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1784,Z5409,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z7092,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3319⟩⟩,⟨⟨⟨Z179,Z3633,Z179,Z179⟩,⟨Z1138,(R (R Z4921 u12 12) u76 76),Z1138,Z1138⟩,⟨Z2049,Z6018,Z2049,Z2049⟩,⟨Z2749,(R Z7402 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,⟨(R u90 Z1348 90),(R (R Z5043 u12 12) u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2889 u88 88),(R (R Z7644 u31 31) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4103 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u90 Z1563 90),(R Z5181 u78 78),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3094,(R (R Z7845 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z989,Z4696,Z989,Z989⟩,⟨Z1858,Z5503,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z7142 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,Z4712,Z994,Z994⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7159,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R Z1143 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2058,Z6110,Z2058,Z2058⟩,⟨Z2764,(R Z7415 u31 31),Z2764,Z2764⟩⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,⟨(R u90 Z1353 90),(R (R Z5048 u12 12) u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2233 107),Z6554,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4108 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,(R Z5186 u78 78),Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R (R Z6882 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R (R Z4749 u12 12) u76 76),Z1017,Z1017⟩,⟨(R Z1913 u38 38),Z5779,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2653,(R Z7302 u16 16),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z237 65),Z3712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u23 Z1172 23) u31 31),(R (R Z4950 u12 12) u76 76),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z2084,Z6218,Z2084,Z2084⟩,⟨(R u23 Z2791 23),(R Z7464 u31 31),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z392,Z3962,Z392,Z392⟩,⟨Z1388,(R Z5068 u78 78),Z1388,Z1388⟩,⟨(R u107 Z2271 107),Z6638,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),(R Z7682 u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z811,(R Z4144 u78 78),Z811,Z811⟩,⟨Z1657,Z5218,Z1657,Z1657⟩,⟨(R u113 Z2506 113),Z6939,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4859,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u102 Z1987 102),Z5850,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2673,(R Z7330 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z283 102),Z3763,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1215,(R (R Z4997 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6322,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R Z7534 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4053 u12 12) u76 76),Z459,Z459⟩,⟨Z1418,(R Z5128 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R Z6736 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3005 43),(R (R Z7772 u30 30) u31 31),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4292,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1754 u38 38),Z5306,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2522,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2522,Z2522⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1107,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1107,Z1107⟩,⟨Z2021,Z5970,Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R Z7373 u16 16) u31 31),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨(R u90 Z1335 90),(R (R Z5025 u12 12) u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2212 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2862 u64 64),(R Z7603 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4082 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1464 u76 76),(R Z5161 u78 78),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2356 109),(R Z6809 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3061,(R (R (R Z7816 u31 31) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u23 Z953 23),Z4616,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1815 107),Z5448,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z7104,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R (R (R Z4733 u12 12) u76 76) u78 78),Z998,Z998⟩,⟨Z1877,Z5707,Z1877,Z1877⟩,⟨Z2634,(R (R Z7171 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z194,Z3668,Z194,Z194⟩,⟨(R Z1147 u88 88),(R (R Z4934 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2068,(R Z6134 u30 30),Z2068,Z2068⟩,⟨Z2771,(R (R Z7425 u30 30) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z369,Z3875,Z369,Z369⟩,⟨(R u90 Z1357 90),(R (R Z5052 u12 12) u76 76),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2239 107),(R Z6574 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R (R Z7657 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z751,(R (R Z4112 u12 12) u76 76),Z751,Z751⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5190 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2479,Z6895,Z2479,Z2479⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R Z4753 u78 78),Z1024,Z1024⟩,⟨(R u109 Z1930 109),Z5783,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,(R (R Z7308 u16 16) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z249,Z3721,Z249,Z249⟩,⟨(R u23 Z1203 23),(R (R Z4957 u12 12) u76 76),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2088 102),(R Z6238 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u23 Z2797 23),(R Z7489 u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,⟨Z1395,(R Z5078 u78 78),Z1395,Z1395⟩,⟨(R Z2294 u76 76),Z6682,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2983,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4172 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1674 u128 128),Z5271,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2510 113),(R Z6962 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z88,Z3559,Z88,Z88⟩,⟨(R (R Z1089 u87 87) u93 93),Z4865,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u102 Z1991 102),Z5856,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2677,(R (R (R Z7335 u16 16) u31 31) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R Z294 u78 78),Z3771,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1219,(R (R Z5001 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2171,Z6334,Z2171,Z2171⟩,⟨Z2840,(R (R Z7560 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4058 u12 12) u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5136 u78 78),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z906,Z4356,Z906,Z906⟩,⟨(R u102 Z1769 102),Z5311,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2526 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3255⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨(R Z1116 u30 30),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2035,Z5990,Z2035,Z2035⟩,⟨(R u113 Z2720 113),(R Z7389 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z3830,Z341,Z341⟩,⟨(R u90 Z1340 90),(R (R Z5036 u12 12) u76 76),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2220 43),(R Z6466 u88 88),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨(R Z2866 u64 64),(R (R Z7622 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4087 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R Z5173 u78 78),(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R u109 Z2361 109),(R Z6824 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3075 u64 64),Z7834,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z971,Z4674,Z971,Z971⟩,⟨(R u107 Z1828 107),Z5491,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7115 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R (R Z4739 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1884,Z5758,Z1884,Z1884⟩,⟨Z2639,(R Z7218 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1154 23),(R (R Z4940 u12 12) u76 76),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u102 Z2076 102),Z6158,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2775,(R Z7444 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R Z379 u16 16),Z3879,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R (R Z5056 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u43 Z2243 43),(R Z6590 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z756,(R (R Z4116 u12 12) u76 76),Z756,Z756⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z5201,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R Z2485 u128 128),(R Z6919 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R Z4765 u78 78),Z1031,Z1031⟩,⟨(R u102 Z1976 102),Z5788,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2665,(R Z7321 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z268,Z3737,Z268,Z268⟩,⟨(R u23 Z1207 23),(R (R Z4962 u12 12) u76 76),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2092,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2092,Z2092⟩,⟨Z2816,(R (R Z7504 u31 31) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R Z405 u88 88),Z4036,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1403,(R Z5085 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2309 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2987 90),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4188 u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1678,Z5281,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R Z6976 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4895,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z1995 102),Z5862,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2681,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z309,Z3794,Z309,Z309⟩,⟨Z1254,(R (R Z5016 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2178,Z6362,Z2178,Z2178⟩,⟨Z2846,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4062 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1443 90),(R Z5152 u78 78),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2328 109),(R Z6781 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 Z923 90),Z4576,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u102 Z1774 102),Z5405,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2530 49),(R Z7083 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z1129,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1129,Z1129⟩,⟨Z2046,Z6010,Z2046,Z2046⟩,⟨Z2734,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u87 87),Z3849,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1345 90),(R (R Z5040 u12 12) u76 76),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2224 43),(R Z6498 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z7638 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4100 u12 12) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u90 Z1556 90),(R Z5177 u78 78),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3080,(R (R Z7839 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z985 u87 87),Z4684,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,Z5499,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z7138 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R (R Z4745 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨Z2647,(R (R Z7286 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R (R Z4946 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2080,Z6194,Z2080,Z2080⟩,⟨(R u102 Z2779 102),(R Z7455 u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z384,Z3883,Z384,Z384⟩,⟨(R Z1381 u31 31),(R Z5063 u78 78),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2248 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z773,(R (R Z4120 u12 12) u76 76),Z773,Z773⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5206,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4806,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1982 102),Z5814,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2669,(R Z7325 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u23 Z1211 23),(R (R Z4992 u12 12) u76 76),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2100,Z6306,Z2100,Z2100⟩,⟨Z2827,(R Z7522 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4049 u12 12) u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z5096 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R Z6715 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2991 90),(R (R Z7768 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5300,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7002 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,Z4901,Z1099,Z1099⟩,⟨Z2012,Z5869,Z2012,Z2012⟩,⟨(R u49 Z2693 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3811,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1283 90),(R (R Z5020 u12 12) u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨Z2853,(R Z7598 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4074 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1450 90),(R Z5156 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2333 45),(R Z6794 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z932,Z4600,Z932,Z932⟩,⟨(R u43 Z1789 43),Z5410,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3321⟩⟩,⟨⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z1139,(R (R Z4922 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2054,(R (R Z6026 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2756,Z7406,Z2756,Z2756⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨(R u90 Z1349 90),(R (R Z5044 u12 12) u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),(R Z6534 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7647 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4104 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5182 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6857 u31 31),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3098,(R (R Z7847 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z990,Z4700,Z990,Z990⟩,⟨Z1861,Z5505,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38974 ok38974)
