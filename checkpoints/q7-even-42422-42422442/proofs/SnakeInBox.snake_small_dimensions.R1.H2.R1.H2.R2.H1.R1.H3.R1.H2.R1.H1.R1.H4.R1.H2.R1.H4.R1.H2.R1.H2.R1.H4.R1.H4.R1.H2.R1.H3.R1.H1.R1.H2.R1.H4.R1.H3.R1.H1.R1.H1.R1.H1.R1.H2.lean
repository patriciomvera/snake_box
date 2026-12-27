import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 138555109113976) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 792724803009429512) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 127557308317756) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 14228676692) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 136347495284776) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 1062946278613024782) (lf 1630359) (lf 1630359)) (lf 16712130791)) (node (node (lf 2080563207) (lf 1080971125838446656) (lf 2080563207) (lf 2080563207)) (node (lf 106115691372703) (lf 9298023804341949300790) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013430876934635680) (lf 1098982773421408318) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 1974465)) (node (node (lf 1466531) (lf 12482723886) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123517960) (lf 116011228725310) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500509225) (lf 8707718980185845383210) (lf 66527500509225) (lf 66527500509225)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 32439284424723) (lf 819741997224280094) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595529) (lf 8560090965708674318344) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074449)) (node (node (lf 11610988683) (lf 954870333990141982) (lf 11610988683) (lf 11610988683)) (node (lf 11511308769138242404392) (lf 1008911876090232872) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1117015867454554312) (lf 792724803814735892) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 16712130745)) (node (node (lf 1269907) (lf 1008922877850550356) (lf 1269907) (lf 1269907)) (node (lf 106115691389089) (lf 9298276008120105762874) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 792727003911766052) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 116010826203192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 104465416306748) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 12013838485) (lf 8855274911780210950174) (lf 12013838485) (lf 12013838485)) (node (lf 1728659) (lf 114359947853836) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 86871016292486) (lf 112161730093132) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015911276715) (lf 918834391085056054) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 855777398426681386) (lf 1728667) (lf 1728667)) (lf 2056379)) (node (node (lf 990879889287708812) (lf 109961766567966) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 46734412161093) (lf 9298276022413756923988) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 801737501835673638) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 57728185999369) (lf 116561118134336) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 127557509644348) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 129756332163180) (lf 68727060930661) (lf 68727060930661)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 1597486) (lf 13355835527) (lf 13355835527)) (node (lf 34638307680295) (lf 8855446048566051340318) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 96767761825806) (lf 729111) (lf 729111)) (lf 16443662549)) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 12013707411) (lf 12013707411)) (node (lf 173731159187514) (lf 1135012667535654958) (lf 173731159187514) (lf 173731159187514)) (node (lf 16980353237) (lf 1062947379332612146) (lf 16980353237) (lf 16980353237)) (lf 2056383)) (node (node (lf 720663361889681550) (lf 15033172008) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 1044951121422778380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 936853187238281254) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 97318390292621) (lf 136353133035596) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 936830095480487944) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855504637150434525356) (lf 114361557811256) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 900806791724859422) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 936839991085285384) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1071984262045827132) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 1135007169977434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 9002839848374808018958) (lf 6510288981) (lf 6510288981)) (lf 2023655)) (node (node (lf 12282159251) (lf 954873085252239432) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 9150593966940080570422) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 129756332032108) (lf 876647) (lf 876647)) (lf 1135043461647171776)) (node (node (lf 10773348921001831055364) (lf 13825065006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 134154579869812) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 9003074050948594499626) (lf 136905372803303) (lf 136905372803303)) (lf 3195197))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357025861650) (lf 954849988058660894) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 1044909887320457224) (lf 132506252353737) (lf 132506252353737)) (lf 16175177961)) (node (node (lf 112711552835717) (lf 1135014319085289502) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711688377) (lf 1135017065582231592) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 96768030408740) (lf 680011) (lf 680011)) (lf 16712016057)) (node (node (lf 10671579275) (lf 1080987068958376032) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 8265096213702441074752) (lf 12953575585) (lf 12953575585)) (node (lf 1990819) (lf 96768029589540) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 126455045701766) (lf 105565599039546) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 127557510234216) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 129754184122428) (lf 16040960235) (lf 16040960235)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 16443187365) (lf 7822284265248361283614) (lf 16443187365) (lf 16443187365)) (node (lf 102762089264516544363790356) (lf 855780695619387404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 113260302033030) (lf 107215269134382) (lf 113260302033030) (lf 113260302033030)) (node (lf 102816351084699) (lf 927853684967718988) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020867216195738) (lf 11812470844) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 68727329366077)) (node (node (lf 120957017686156) (lf 123155906297886) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681115941660810297348) (lf 116012436488200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 882802295128490022) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 10994736881380318601250) (lf 138551351017536) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12249052438445024641036) (lf 116012436930622) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788191944845590604) (lf 1099008063262589036) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539279))) (node (node (node (lf 1122313) (lf 12482723875) (lf 1122313) (lf 1122313)) (node (lf 93696104703966975552176150) (lf 9298239963929923944478) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 1044923084010487822) (lf 974919) (lf 974919)) (lf 16712114389)) (node (node (lf 151734014066692) (lf 900822190994817082) (lf 151734014066692) (lf 151734014066692)) (node (lf 35738356244527) (lf 1117005965339246638) (lf 35738356244527) (lf 35738356244527)) (node (lf 2072797) (lf 114361558630456) (lf 2072797) (lf 2072797)) (lf 16846348479)) (node (node (lf 855771350710796430) (lf 1409070) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302198343) (lf 116010289053710) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 855780697632653354) (lf 16040911047) (lf 16040911047)) (lf 3195179)) (node (node (lf 130303739125901) (lf 131955220676686) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 114359947821064) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856929839) (lf 1098979471933276216) (lf 62129856929839) (lf 62129856929839)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 11142112669538808283150) (lf 1080950779504033822) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 936862535504150670) (lf 828759097586679816) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 202317723713644) (lf 1044949475510779966) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 954865381221548072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 1044949472289554446) (lf 8120967257) (lf 8120967257)) (lf 66528306077753)) (node (node (lf 819742003734659206) (lf 1135017070347386952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 7527172404258653405242) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1099008062188847212) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 16643981358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 96768164093990) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 1062947380406353970) (lf 136904835899593) (lf 136904835899593)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 12550824083) (lf 7084369466302363254814) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670284) (lf 936856483759947784) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175177905)) (node (node (lf 2080497675) (lf 105564055535656) (lf 2080497675) (lf 2080497675)) (node (lf 34638710399019) (lf 1135019264605519912) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 96768164626470) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 10805797013) (lf 1135039060579942512) (lf 10805797013) (lf 10805797013)) (node (lf 12953460897) (lf 9298167925027583557696) (lf 12953460897) (lf 12953460897)) (node (lf 7852597349) (lf 1062946280089419812) (lf 7852597349) (lf 7852597349)) (lf 3375377)) (node (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 950367285460631602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 114361961414718) (lf 16846282987) (lf 16846282987)) (lf 3457353))) (node (node (node (lf 2617368583) (lf 1597480) (lf 2617368583) (lf 2617368583)) (node (lf 134152768077988) (lf 8265042151815214858270) (lf 134152768077988) (lf 134152768077988)) (node (lf 134704470204565) (lf 936849886958518284) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867093)) (node (node (lf 18253725708) (lf 123158389325870) (lf 18253725708) (lf 18253725708)) (node (lf 1126004372998078618) (lf 1008906378532012078) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402717) (lf 127555161292904) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 10551960982613777399822) (lf 1409064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 1098994316682887176) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1098975077242667046) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 129756533751916) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 8707691962986127622194) (lf 132507057823917) (lf 132507057823917)) (lf 3473749))) (node (node (node (lf 9740205152082650513412) (lf 12885426211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 102258474074152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 936838891976294414) (lf 1777875) (lf 1777875)) (lf 16443547861)) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 14295408787) (lf 14295408787)) (node (lf 35738356146207) (lf 1135030259721961518) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 107762877497404) (lf 1843297) (lf 1843297)) (lf 2072825)) (node (node (lf 123158188531870) (lf 13423181896) (lf 123158188531870) (lf 123158188531870)) (node (lf 13490512007) (lf 1062965520066510862) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 8560090984400371990570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023)) (node (node (lf 130303739076749) (lf 131955623329876) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 6272631650169745866760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995278) (lf 1044949475108126776) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 16107577516) (lf 819749700785061918) (lf 16107577516) (lf 16107577516)) (node (lf 114912858317001) (lf 1044931879700856840) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194349) (lf 1098992671441977412) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 107212987285534) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 1135009369000722472) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 96767761874964) (lf 16711885013) (lf 16711885013)) (lf 13872496543862660726840)) (node (node (lf 3959676955) (lf 1117004870861127756) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028284) (lf 9298077849736501100602) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 6567788577942053109796) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 109963377180726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 1098994318696153126) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 1044936280431722552) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 7379535385880762466334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 679955) (lf 1098992667415445512) (lf 679955) (lf 679955)) (lf 16174948529)) (node (node (lf 5301985295) (lf 136352529055784) (lf 5301985295) (lf 5301985295)) (node (lf 34638576115755) (lf 1135030259721961512) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 1098969579281874982) (lf 2056413) (lf 2056413)) (lf 2072827)) (node (node (lf 14832378005) (lf 10603577374) (lf 14832378005) (lf 14832378005)) (node (lf 1614019) (lf 9298113886230101524552) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 114360215633956) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 950367285863284792) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 114362364067908) (lf 15772246187) (lf 15772246187)) (lf 3375437))) (node (node (node (lf 11208302727) (lf 1597612) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 8265060166213724373022) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1044949472155336716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101522781798484)) (node (node (lf 1812111379) (lf 900827140072210486) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311931) (lf 927847081589604398) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305045) (lf 828760198708920370) (lf 15101305045) (lf 15101305045)) (lf 16980484317)) (node (node (lf 105014166282391) (lf 12885426216) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377247941) (lf 950360685840629772) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 1053936882281627786) (lf 113263388508236) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 1099008065611399276) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1062963873214988338) (lf 130307497500845) (lf 130307497500845)) (lf 3473751))) (node (node (node (lf 13422895238) (lf 13423370312) (lf 13422895238) (lf 13422895238)) (node (lf 135802102669479) (lf 113254932529192) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 96766553194510) (lf 1728711) (lf 1728711)) (lf 8121147495)) (node (node (lf 14295408773) (lf 900827140743299136) (lf 14295408773) (lf 14295408773)) (node (lf 34638307647519) (lf 9297996782744185028662) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520556818520) (lf 114361961283646) (lf 193520556818520) (lf 193520556818520)) (lf 2040049)) (node (node (lf 417827) (lf 16107536496) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 116009886548010) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227497) (lf 936849888971784234) (lf 62129454227497) (lf 62129454227497)) (lf 3309875)) (node (node (lf 1062946280693907596) (lf 136354475212896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339946054) (lf 738665109706276872) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194347) (lf 114362363183164) (lf 16175194347) (lf 16175194347)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 86864505929758) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 6567788562548890320904) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 129756331606076) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (node (lf 135801968418983) (lf 138546786975784) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 6789203537927871021070) (lf 2023575) (lf 2023575)) (lf 16712130743)) (node (node (lf 3691241495) (lf 1116999922857476160) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 9298059833138968330294) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 114362363936836) (lf 843877) (lf 843877)) (lf 1843393)) (node (node (lf 1351717) (lf 12885426222) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 14161674400) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 936856486041649194) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326265))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289668611578869858322) (lf 837756396002197534) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353743) (lf 936849886690082824) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074417)) (node (node (lf 13758472331) (lf 1008913529518686238) (lf 13758472331) (lf 13758472331)) (node (lf 12953526455) (lf 1116998268757737512) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 96766955847700) (lf 761931) (lf 761931)) (lf 16712114409)) (node (node (lf 1269899) (lf 1080980471888609364) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 7822320312737077985344) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 8560054952304818077732) (lf 1925315) (lf 1925315)) (lf 3178761)) (node (node (lf 127005875298439) (lf 131953610063926) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 14161412156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 107763951239228) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 16443138213) (lf 9297996769550045495326) (lf 16443138213) (lf 16443138213)) (node (lf 1744981) (lf 936842190377009164) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 927828394254614662) (lf 123158389948512) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911276699) (lf 1080963977670688822) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 114360619106346) (lf 2056395) (lf 2056395)) (lf 16846315707)) (node (node (lf 120957017735316) (lf 112160789856286) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734143692805) (lf 9298276029010826690656) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 828759099599945766) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 10920940896786378440712) (lf 123158187999296) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 42336231399437) (lf 129756532932668) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 130855843790958) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 9150593953745941037086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680007) (lf 87970460172302) (lf 680007) (lf 680007)) (lf 139104933028053)) (node (node (lf 12013723795) (lf 1080971125167358006) (lf 12013723795) (lf 12013723795)) (node (lf 173731159212093) (lf 1117002666804314158) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810645) (lf 101165807665208) (lf 1810645) (lf 1810645)) (lf 2023663)) (node (node (lf 855771900802187414) (lf 16107044904) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412670170696942895236) (lf 1062965519932293132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1071971071664439334) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 130304007577771) (lf 138552156323916) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 96767761776648) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 1044936275599523896) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 61027123585063) (lf 918821190502776862) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 8560036922513145774088) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 1099005860212703292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 900822184887795752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 114358739238926) (lf 5973385289) (lf 5973385289)) (lf 2023607)) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 9298167919530025418806) (lf 12819325087) (lf 12819325087)) (node (lf 942187) (lf 130855843659886) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 1315106069256880132) (lf 14227767342) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311039013061) (lf 116010289233956) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 828760199782662194) (lf 132506789404873) (lf 132506789404873)) (lf 3244349))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 12550856883) (lf 1116979577059917854) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966728) (lf 1071931485487333384) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507057856721)) (node (node (lf 13758734477) (lf 10939121704) (lf 13758734477) (lf 13758734477)) (node (lf 136352328261814) (lf 1008918473160097832) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007699) (lf 855774099891798052) (lf 1007699) (lf 1007699)) (lf 16711884985)) (node (node (lf 12550660251) (lf 1117015865977405536) (lf 12550660251) (lf 12550660251)) (node (lf 106115288670369) (lf 9150539929242110165056) (lf 106115288670369) (lf 106115288670369)) (node (lf 8929278100447367282850) (lf 855780697230000164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 129756533489772) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 130853695766588) (lf 16846266603) (lf 16846266603)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 16443187349) (lf 8265006123018195828766) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632852) (lf 114361021595660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 1006739465) (lf 109964249595950) (lf 1006739465) (lf 1006739465)) (node (lf 138001260109995) (lf 954875282731991116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 104465417109566) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1044951121154342920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 114361021808678) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 10994736874783047434250) (lf 112163608428616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124496039062568972) (lf 116012436979780) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057873069) (lf 828760191998033970) (lf 132507057873069) (lf 132507057873069)) (lf 3375445))) (node (node (node (lf 2751537159) (lf 12483584058) (lf 2751537159) (lf 2751537159)) (node (lf 93696104730989123407757334) (lf 105564659515432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 1062937482520002574) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 1243039678052057092) (lf 900827140340645946) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244511) (lf 1135020364117164078) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1062950677867495480) (lf 794719) (lf 794719)) (lf 16846282943)) (node (node (lf 12953329823) (lf 12215222326) (lf 12953329823) (lf 12953329823)) (node (lf 98531217785703672605851654) (lf 116008006680590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 114361021841450) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 97318390243469) (lf 136353267253326) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1062937482117349384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897103) (lf 7231979461982978293816) (lf 62129856897103) (lf 62129856897103)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1116979577059868702) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071971074416656526) (lf 96766150541320) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 202317723713640) (lf 1071971073275052094) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 1008908577555300392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1062963870799069198) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 35738356260921) (lf 7822320309438543102010) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 1099009161700474990) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1368103) (lf 16912449582) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 116009617293350) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 101166881407032) (lf 136905372803273) (lf 136905372803273)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 16308986035) (lf 7379517371482252951582) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898670280) (lf 1044949471886901256) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16175145169)) (node (node (lf 2080497671) (lf 123158389325864) (lf 2080497671) (lf 2080497671)) (node (lf 33539064487979) (lf 1008919572671741992) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 855775199403425830) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615731)) (node (node (lf 10805797005) (lf 1135043458626453624) (lf 10805797005) (lf 10805797005)) (node (lf 869299194036617376) (lf 9298276011418640646208) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258149) (lf 8560090981101837107236) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 57727112241189) (lf 123157785346106) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 1062965522482430002) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 1062953977476120638) (lf 16040943819) (lf 16040943819)) (lf 3490121))) (node (node (node (lf 4764852231) (lf 1409059) (lf 4764852231) (lf 4764852231)) (node (lf 134152768077972) (lf 8855337962174994251806) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406084) (lf 114358605021196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329300565)) (node (node (lf 18253725704) (lf 136352529055790) (lf 18253725704) (lf 18253725704)) (node (lf 1126004372998013082) (lf 1116992771199516718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 129754184548460) (lf 6241820749) (lf 6241820749)) (lf 14020088509751603462204)) (node (node (lf 10551960982613777367054) (lf 376872) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 950350790235832332) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 8560090982201348735014) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 129204227498123) (lf 131954818023496) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323595) (lf 1062977069569114216) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 1062947375842558002) (lf 139104396091565) (lf 139104396091565)) (lf 3490133))) (node (node (node (lf 9195012228) (lf 12886237248) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091735) (lf 105557411610664) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 936839991487938574) (lf 1777863) (lf 1777863)) (lf 9298276040563618513108)) (node (node (lf 1220741) (lf 1080971125435793466) (lf 1220741) (lf 1220741)) (node (lf 34638576148527) (lf 1135039055815114798) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348696) (lf 13959954492) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072817)) (node (node (lf 303139) (lf 13691617356) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 1071972719321268238) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 8707664936990316838954) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 792728653582860428) (lf 136353669906516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 792723703497785352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 1098992670636671032) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 131954281685164) (lf 900814494077878302) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085573325) (lf 1062946278210371592) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107217) (lf 9003074065242245660740) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5167489035) (lf 878304192522305566) (lf 5167489035) (lf 5167489035)) (node (lf 66524279136297) (lf 900825483422728232) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 855771900063236116) (lf 15101272265) (lf 15101272265)) (lf 13872496542763149099064)) (node (node (lf 3959644179) (lf 1135019269370642508) (lf 3959644179) (lf 3959644179)) (node (lf 175926223028280) (lf 8855392020763685584954) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 88859811120685952419553314) (lf 112162400469046) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 116010289283114) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 1062950678941237304) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 12416606373) (lf 7527109338470707314718) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 936826797213990924) (lf 1745107) (lf 1745107)) (lf 8892402629997261095088)) (node (node (lf 43433863667727) (lf 138549404860456) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 1135043453861691432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 96768433061930) (lf 1810587) (lf 1810587)) (lf 16980598971)) (node (node (lf 14832377997) (lf 100066161770526) (lf 14832377997) (lf 14832377997)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1044925280483246116) (lf 7852564549) (lf 7852564549)) (lf 3424531)) (node (node (lf 31338833158153) (lf 109964048269376) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 1062965522885083192) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1062957276011003972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 376867) (lf 13355786375) (lf 13355786375)) (node (lf 34638441930803) (lf 9150512888952648220702) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 1071971069919608844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936103172250566740)) (node (node (lf 3422724115) (lf 918841538581725238) (lf 3422724115) (lf 3422724115)) (node (lf 173727132655674) (lf 954868679756480558) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101305037) (lf 97867272781874) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 105014166282383) (lf 13422362664) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747289221) (lf 116007872462860) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 882796790993616934) (lf 7986864231) (lf 7986864231)) (lf 3326245)) (node (node (lf 8633913990596238000266) (lf 116561923440716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301381) (lf 630578718649188360) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 1071971072469745714) (lf 139104127393965) (lf 139104127393965)) (lf 3359067))) (node (node (node (lf 13422895236) (lf 13691543628) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841255) (lf 116553870065704) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 855780695753605134) (lf 2023635) (lf 2023635)) (lf 8121147447)) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 1044939577892864062) (lf 15101272273) (lf 15101272273)) (lf 2040033)) (node (node (lf 1351843) (lf 16644407416) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123534404) (lf 14161412256) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642313) (lf 8707691958588081111082) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 1062944631225090188) (lf 138553498501216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 936838891573641224) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192090831) (lf 1062957271447273532) (lf 132507192090831) (lf 132507192090831)) (lf 3195245))))) (node (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 34637770743823) (lf 837756396002148382) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 6789149491433807593480) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 130855843250236) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 105015642742935) (lf 837769590141796392) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 828740400788733966) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2023667)) (node (node (lf 3691175943) (lf 1135014321366990912) (lf 3691175943) (lf 3691175943)) (node (lf 12953575583) (lf 8265060179407863906358) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 1044942876427747396) (lf 876645) (lf 876645)) (lf 16980582625)) (node (node (lf 1315073083908046852) (lf 13422362670) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 128106595147973) (lf 129756533358700) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1044949474168602666) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 11289920815357227327522) (lf 864777994169073694) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085556937) (lf 8560117987306438590472) (lf 123709085556937) (lf 123709085556937)) (lf 16175194321)) (node (node (lf 11610988677) (lf 1080971123556745246) (lf 11610988677) (lf 11610988677)) (node (lf 16711622839) (lf 1135012667535654952) (lf 16711622839) (lf 16711622839)) (node (lf 1007709) (lf 114361021661204) (lf 1007709) (lf 1007709)) (lf 136905641238713)) (node (node (lf 1532059) (lf 1117009268907638868) (lf 1532059) (lf 1532059)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 801737501701455908) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 100066766635142) (lf 136351656640566) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262142083443769480) (lf 116011631509572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 13960085564) (lf 7315742763) (lf 7315742763)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 16443138197) (lf 7527136360068471586846) (lf 16443138197) (lf 16443138197)) (node (lf 64327135043605) (lf 828759097855115276) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 113259295359110) (lf 136352529481848) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528610995) (lf 864793394579767354) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 97868347342898) (lf 1663131) (lf 1663131)) (lf 16846250171)) (node (node (lf 120957017735308) (lf 113260301500446) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734412128261) (lf 116010289004552) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 96768163807270) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 130856044576828) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 134154378674292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 9298167906335885885470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974931) (lf 855771899660582926) (lf 974931) (lf 974931)) (lf 16980582645)) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1135017065582231598) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 855785095008075832) (lf 16980353229) (lf 16980353229)) (lf 2023615)) (node (node (lf 855771900802187406) (lf 16643981352) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670172895966150788) (lf 1071972719187050508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 828759099868381226) (lf 15638257831) (lf 15638257831)) (lf 3457321)) (node (node (lf 95119232770189) (lf 116562057658446) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 87970057519112) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1062950674377441336) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 927828389891735582) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 936842190108573704) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 1099008059235991612) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925142) (lf 918836583665713192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 936853185627668494) (lf 8120901717) (lf 8120901717)) (lf 16577781943)) (node (node (lf 12282224791) (lf 1080973874818842696) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 9298276005921082507318) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 134154378543220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 11611185285) (lf 15033172014) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 116012436717604) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 855781797546934322) (lf 136904835915977) (lf 136904835915977)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1134993975837835294) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 936853185225015304) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507057856689)) (node (node (lf 918828891447050372) (lf 102265520603176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1531963) (lf 1080976068271767592) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 114360216453156) (lf 1007691) (lf 1007691)) (lf 136904835801273)) (node (node (lf 12550627475) (lf 1135030264486920288) (lf 12550627475) (lf 12550627475)) (node (lf 12953526449) (lf 9298113881832055013440) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 114361021792292) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 1035927981061849222) (lf 112162668904506) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 134154580000884) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 134152230699068) (lf 15906726091) (lf 15906726091)) (lf 3408201))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (node (lf 16443023509) (lf 9298023791147809767454) (lf 16443023509) (lf 16443023509)) (node (lf 134704738771141) (lf 6789203536828359393292) (lf 134704738771141) (lf 134704738771141)) (lf 68727597867123)) (node (node (lf 149534520999944) (lf 112163272884270) (lf 149534520999944) (lf 149534520999944)) (node (lf 855786745484361882) (lf 837769590141796398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 107763951992900) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675347516)) (node (node (lf 10551960965571011592206) (lf 136350046027806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 1062965519663857672) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1044931881714122790) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 10994736881380117200906) (lf 113263120072776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285601153036) (lf 1044951125180874820) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 7010591508201761865778) (lf 139104127639725) (lf 139104127639725)) (lf 3391829))) (node (node (node (lf 4899020805) (lf 12482797626) (lf 4899020805) (lf 4899020805)) (node (lf 105015777091763) (lf 112161729380392) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 1071944681774759950) (lf 974871) (lf 974871)) (lf 16980549861)) (node (node (lf 151738241949700) (lf 918841538850160698) (lf 151738241949700) (lf 151738241949700)) (node (lf 35738356211759) (lf 1117009263874179118) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 1098979474886524984) (lf 778319) (lf 778319)) (lf 16577847487)) (node (node (lf 15100813471) (lf 12483657786) (lf 15100813471) (lf 15100813471)) (node (lf 13893181639) (lf 116012436537358) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 1062946280492073002) (lf 16577781927) (lf 16577781927)) (lf 3260715)) (node (node (lf 130304007577765) (lf 138552290541646) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1098966279136378888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 936853188446240824) (lf 62129856897071) (lf 62129856897071)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 132504104607917) (lf 1134993975837786142) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074416623758) (lf 855780695350951944) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 202317723697256) (lf 9003074061943710777406) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 13624500363) (lf 107212987236382) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 1080966172666970152) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1071971070053826574) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164280)) (node (node (lf 2080595987) (lf 1008918479804039244) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702584) (lf 9298059835337991585850) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 6272640672762163413028) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 950367284655325222) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 855785096081817656) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 8264961087021922041886) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898653896) (lf 1062963870396416008) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175145137)) (node (node (lf 3154370575) (lf 131954482479144) (lf 3154370575) (lf 3154370575)) (node (lf 33539064422427) (lf 1008922871206674472) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810643) (lf 114360350670886) (lf 1810643) (lf 1810643)) (lf 8389615723)) (node (node (lf 10403094669) (lf 10603528222) (lf 10403094669) (lf 10403094669)) (node (lf 565315) (lf 9150503904843137646664) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 828752495416639524) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 31338833174537) (lf 131953878499386) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 1098994319501459506) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1071961176730878014) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 1409187) (lf 9597689991) (lf 9597689991)) (node (lf 134152365310100) (lf 9150485867354883948574) (lf 134152365310100) (lf 134152365310100)) (node (lf 8117540287063797563540) (lf 936853185493450764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936103172250681444)) (node (node (lf 18253709320) (lf 138549404860462) (lf 18253709320) (lf 18253709320)) (node (lf 1126002723126591642) (lf 1135007169977434158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 130853696176238) (lf 8389369941) (lf 8389369941)) (lf 16980599021)) (node (node (lf 88521357615255) (lf 12214255656) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111478853765) (lf 116010289037324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 828753594928267302) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 837764100167843978) (lf 136352864600136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 1099005866588143720) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 8707718984583891894322) (lf 132507057627309) (lf 132507057627309)) (lf 3359063))) (node (node (node (lf 109960357789828) (lf 12885450816) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505339063) (lf 109955994992680) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 792727002435371022) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 14295408773) (lf 1116999922454822970) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148511) (lf 7084387493895012302902) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 129753110380604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072801)) (node (node (lf 319523) (lf 14228488276) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 116010289102868) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 828755793951522858) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 1062946280693907620) (lf 138552693194836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 6567779555349635563528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 114361960480828) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 16107700401) (lf 918828892587393054) (lf 16107700401) (lf 16107700401)) (node (lf 132505178595533) (lf 6789203534629336137736) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107185) (lf 1071984268622545000) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5167489029) (lf 900827138461597726) (lf 5167489029) (lf 5167489029)) (node (lf 66524816023593) (lf 918839882200645672) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 114359947919380) (lf 16711950553) (lf 16711950553)) (lf 136905775554793)) (node (node (lf 3959644171) (lf 1008919579315667022) (lf 3959644171) (lf 3959644171)) (node (lf 175926223011896) (lf 9298113878533520130106) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 747687702123823140) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 113261912113206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 116012436766762) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621465800) (lf 1071957878195994680) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 12416606357) (lf 7822257243650597011486) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 96767761809420) (lf 1728707) (lf 1728707)) (lf 1990771)) (node (node (lf 113810124955787) (lf 13087637550) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124558541550600218) (lf 112161729380398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 801734202898137130) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 14832279693) (lf 102265185058846) (lf 14832279693) (lf 14832279693)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 792727004045983782) (lf 7852564517) (lf 7852564517)) (lf 3178773)) (node (node (lf 57728185999397) (lf 112163071557696) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 116011630624828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1098986073030033476) (lf 1941613) (lf 1941613)) (lf 3440973))) (node (node (node (lf 10134610055) (lf 1335342) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 9298086841542593069086) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 9003074034455920082956) (lf 729159) (lf 729159)) (lf 16712114419)) (node (node (lf 82814444134824463330082835) (lf 954870335600754742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1423205656265465914) (lf 1008911876090232878) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843421) (lf 855781796473192498) (lf 1843421) (lf 1843421)) (lf 2056439)) (node (node (lf 105014032031887) (lf 13690830888) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 950367282910494732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 114360349851686) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 1053944578863022218) (lf 123158993305676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323589) (lf 936825697433911304) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 855785088431390776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391835))) (node (node (node (lf 1138699) (lf 13691805772) (lf 1138699) (lf 1138699)) (node (lf 105015642841239) (lf 123151745138728) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 882802293517877262) (lf 1728663) (lf 1728663)) (lf 16712130803)) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 7822284278442500816950) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272225) (lf 1062953976402378814) (lf 15101272225) (lf 15101272225)) (lf 2040001)) (node (node (lf 1368227) (lf 16912842876) (lf 1368227) (lf 1368227)) (node (lf 12101532526851584983048) (lf 10738098236) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642281) (lf 114360618287146) (lf 66528037642281) (lf 66528037642281)) (lf 3506487)) (node (node (lf 1062946280693858444) (lf 136355548954736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322920488879339945998) (lf 8560027915313891016712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 1071964470836232252) (lf 16175194343) (lf 16175194343)) (lf 3244397))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585067) (lf 864777994169024542) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858267791) (lf 747672308961034248) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 1062977062656868412) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403029131) (lf 15033983072) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322663) (lf 1116992771199516712) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7231952417295469838350) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 9298077847537477845046) (lf 105015911309471) (lf 105015911309471)) (node (lf 942181) (lf 127557308776552) (lf 942181) (lf 942181)) (lf 16175079617)) (node (node (lf 1315106069458231330) (lf 13690830894) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 110514274869385) (lf 130856044986478) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 1071971071932874794) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178813))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 11289920813158002606098) (lf 900806791724908574) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178579145) (lf 114358336585736) (lf 132505178579145) (lf 132505178579145)) (lf 16175194289)) (node (node (lf 13758472325) (lf 1116999920575774750) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184567) (lf 1008916274136809512) (lf 136902151184567) (lf 136902151184567)) (node (lf 761883) (lf 1062946279015677972) (lf 761883) (lf 761883)) (lf 16712016089)) (node (node (lf 10671579283) (lf 1135023667417153620) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 9150512907644345892928) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 828759099465728036) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 126456052375714) (lf 138550679928886) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443753096) (lf 14161674416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 127555160834108) (lf 7449960491) (lf 7449960491)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 12416491669) (lf 7600923336363444011038) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632900) (lf 96766418976780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 113260302033034) (lf 107214866432046) (lf 113260302033034) (lf 113260302033034)) (node (lf 138001528610987) (lf 1008908582655885370) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 101166882226232) (lf 2056347) (lf 2056347)) (lf 2072701)) (node (node (lf 120956615032972) (lf 116558836432926) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681079912863791333380) (lf 116007604027400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 855780697364217894) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 10994520702000933650442) (lf 136352327729216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285601153092) (lf 134154579509308) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148749317144652) (lf 1062977067220303976) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 9150666011339979096094) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679959) (lf 114359947870222) (lf 679959) (lf 679959)) (lf 16712114405)) (node (node (lf 1220629) (lf 878307492936286266) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1008918473160097838) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 882806692772347960) (lf 1810637) (lf 1810637)) (lf 1958079)) (node (node (lf 855771900802154638) (lf 16912449576) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630279) (lf 1098994316951322636) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 96768432242730) (lf 16577847527) (lf 16577847527)) (lf 3162411)) (node (node (lf 130303739125925) (lf 123159127523406) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 855771899257929736) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1071957873766400056) (lf 1957999) (lf 1957999)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 61027123585039) (lf 1008893184392364062) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071971074416656582) (lf 8560054936911655288840) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1657386792662171752) (lf 936856487383826494) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 16644595832) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 927843783054671912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 936856484162600974) (lf 6510288969) (lf 6510288969)) (lf 2039929)) (node (node (lf 12282159239) (lf 1117002671837872200) (lf 12282159239) (lf 12282159239)) (node (lf 864796144299327646) (lf 9298023806540972556346) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 1099005863165591656) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 15369347237) (lf 16107044910) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 116010289250342) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 114361156108338) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 6863008537417445982238) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118984) (lf 8560145008904202862600) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16175177937)) (node (node (lf 1171471) (lf 107214866432040) (lf 1171471) (lf 1171471)) (node (lf 34638710399027) (lf 1117004865827602472) (lf 34638710399027) (lf 34638710399027)) (node (lf 614427) (lf 1098968479770247204) (lf 614427) (lf 614427)) (lf 9187586568371679461560)) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 9150593972437638709312) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 1044931881579905060) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 31338833174565) (lf 113262180548666) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214667) (lf 116010422599730) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 882809992380973118) (lf 15906726059) (lf 15906726059)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 1335336) (lf 2617319431) (lf 2617319431)) (node (lf 101167016476820) (lf 7822320294045380313118) (lf 101167016476820) (lf 101167016476820)) (node (lf 134705007206597) (lf 828739301277106188) (lf 134705007206597) (lf 134705007206597)) (lf 66528306159701)) (node (node (lf 149534520999944) (lf 116561319460910) (lf 149534520999944) (lf 149534520999944)) (node (lf 1126004372998078634) (lf 864791188308672558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 13960085664) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675216444)) (node (node (lf 10551960982613777399830) (lf 138549069316126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1071972718918615048) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1062946280223637542) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 102815948431499) (lf 116561655005256) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601103884) (lf 1098994320709419076) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 936849889508655154) (lf 130307900154029) (lf 130307900154029)) (lf 3424597))) (node (node (node (lf 4899282953) (lf 13087752250) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957927) (lf 100059182383144) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 1098966279539032078) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549845)) (node (node (lf 1220755) (lf 954870335869190202) (lf 1220755) (lf 1220755)) (node (lf 35738356211743) (lf 1117015860944044078) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 104464342564924) (lf 778271) (lf 778271)) (lf 137455464202430)) (node (node (lf 15101075617) (lf 12886310976) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 1044951121556996110) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1098975077511102506) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 9002866893062316474424) (lf 62129856700463) (lf 62129856700463)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 12886352044) (lf 94568603566110) (lf 12886352044) (lf 12886352044)) (node (lf 1071970524325265550) (lf 114361021562888) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192107241) (lf 1044949475913433156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 107213927727134) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 1116994970222805032) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 9003056021156922195982) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466033208)) (node (node (lf 2080595979) (lf 1080976073842098252) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702584) (lf 8855355991966666555450) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 792724804888477732) (lf 1876131) (lf 1876131)) (lf 3260675)) (node (node (lf 30239724199943) (lf 105565330604086) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668971721) (lf 1062965521677123622) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117024664621465828) (lf 114361558761528) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 7084387480700872769566) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 1071971069651173384) (lf 696403) (lf 696403)) (lf 132506789224625)) (node (node (lf 5301854223) (lf 136350381572136) (lf 5301854223) (lf 5301854223)) (node (lf 67624059232299) (lf 1117015860944044072) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810635) (lf 1062940782262845478) (lf 1810635) (lf 1810635)) (lf 8389615675)) (node (node (lf 10805747853) (lf 11544018974) (lf 10805747853) (lf 10805747853)) (node (lf 581699) (lf 8265096218100487585864) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 57728185999399) (lf 136351925076026) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 116010825252920) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 1098982774495150142) (lf 16846250155) (lf 16846250155)) (lf 3342667))) (node (node (node (lf 10134560903) (lf 1409091) (lf 10134560903) (lf 10134560903)) (node (lf 134152767963284) (lf 9298059819944828796958) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002018649834406036) (lf 936856484028383244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724918087124272316500)) (node (node (lf 1204243) (lf 138551552344110) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 864793387331960878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 134152231059572) (lf 8389369933) (lf 8389369933)) (lf 16980549869)) (node (node (lf 88521357582479) (lf 12482723880) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907571875973) (lf 950357387305697292) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 936849888703348774) (lf 7449944167) (lf 7449944167)) (lf 3260709)) (node (node (lf 1053944578930204834) (lf 138551887888456) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 1099008059235991635) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1044949474705473586) (lf 139104127590573) (lf 139104127590573)) (lf 3424599))) (node (node (node (lf 109960357789828) (lf 13087801408) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 112155286683688) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 936842190511226894) (lf 1777815) (lf 1777815)) (lf 8121147507)) (node (node (lf 1745045) (lf 1135014320964337722) (lf 1745045) (lf 1745045)) (node (lf 34638576082975) (lf 7527109351664846848054) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556818524) (lf 882809991307231294) (lf 193520556818524) (lf 193520556818524)) (lf 2072769)) (node (node (lf 352291) (lf 15033794656) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 116009483894820) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 7010591503803715354666) (lf 66528037642341) (lf 66528037642341)) (lf 3277107)) (node (node (lf 8707655931444491223180) (lf 131956428636256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 6789140484234552836104) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 1062953972912341052) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260777)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1080958479173025822) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 936846588155150344) (lf 123709085573321) (lf 123709085573321)) (lf 16175194345)) (node (node (lf 1207006482449645572) (lf 918841536971112478) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1405158271937331240) (lf 954868679756480552) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16711885001) (lf 1062937482922655764) (lf 16711885001) (lf 16711885001)) (lf 16712130793)) (node (node (lf 1302683) (lf 1135020366734786638) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 9298239979323086733370) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 116560447045686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 116010423550002) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621449416) (lf 1098979475960266808) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 16443187379) (lf 8264979101420431556638) (lf 16443187379) (lf 16443187379)) (node (lf 1990867) (lf 855771899526365196) (lf 1990867) (lf 1990867)) (lf 7852679219)) (node (node (lf 113810124955783) (lf 107214598930486) (lf 113810124955783) (lf 113810124955783)) (node (lf 94905178124557991190806554) (lf 837769597792239670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 93469226270762) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 87971266199692) (lf 105563719991326) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 9298239989218691383372) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8560054953404329705510) (lf 6778560549) (lf 6778560549)) (lf 3195157)) (node (node (lf 57727112224777) (lf 113262583201856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 14161674300) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 127557308907624) (lf 68727060930667) (lf 68727060930667)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 548910) (lf 11208351879) (lf 11208351879)) (node (lf 34638441930791) (lf 8265096195010743402526) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 765699907113009166) (lf 974937) (lf 974937)) (lf 16980549875)) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656265465914) (lf 1116998268757737518) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832804045) (lf 114361155977266) (lf 14832804045) (lf 14832804045)) (lf 2056431)) (node (node (lf 105014031999119) (lf 14227767336) (lf 105014031999119) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 116012436520972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1044926379994873894) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 97318390292645) (lf 131955086458956) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 936826796945555464) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 882806686598266936) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 13826023502) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322675) (lf 131948911902760) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 114361021612046) (lf 2023623) (lf 2023623)) (lf 2040055)) (node (node (lf 3691175955) (lf 1008913531800387648) (lf 3691175955) (lf 3691175955)) (node (lf 12953575611) (lf 8265006136212335362102) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 1071961175657136190) (lf 15101206689) (lf 15101206689)) (lf 1974497)) (node (node (lf 1400995) (lf 12214255662) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123534344) (lf 14161281084) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 1062942977796046890) (lf 62129453998121) (lf 62129453998121)) (lf 3211577)) (node (node (lf 34637770743847) (lf 138554572243056) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920488879339913230) (lf 6272640657369000624136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192058063) (lf 1098986069003108412) (lf 132507192058063) (lf 132507192058063)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p28818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c565854d0bca0b7c3c587151046196c34786911866159431685968e1b2f8461c8445006a307c06d82270ee61c3439e80ea8ff729b45f08e811d16308c1218c1f184e036c157825b0626088c3b9871d8e1a1e1c16d47118b5e0762107c20f184d089e06d8222841f3a041078711181a089c61c871d1d02089c61c855102f61dde00581908e331c643bb471d82f6075472c8243024a0b42388ce811d16308c1078c2d062630241138c390aa205d40bd81ff05621c445ee804303211c4604082db038e0a863cf8786841f30240ba8a6d17c23a047458c23054230d4613820f181a1c44012804300962f7461880810a6e0f1474a809f183e1ca406d825d05661c343b982228e23089c61c85511d02160e0bd8190841f089c61c82a10aa23024740817b032230d40bd800b0086012c0ec8bdd18620fbc2da83c5041e30da150ce810541089e6048a6d17c23a047458c2302f6192c113825f185a160c6198547158206446188043088a2b2c3168abc8b073a047458c2304be30b461385830d9230d4150c3270541160e7408e8b18461a442988a6d17c206dc2ac87110b0e0ddc3c0865b10461c543c5871d0b051fde19c804b0aa60d8238ece811d16308c12f8c2d0fee1c7461a47f78c161e263738c368f03110c2228c310e870ce4025855306c51c467408e8b18461a442988a6d17c21fd438887890ff6208432d8655088611142858c310672012c2a98365077e1c742e48c348e3b309c1718311054318c410d422798123a047458c23158230c429d822718661a4461181b70ab2086430485830fee1c643c082a10622085a36cc71d0e8517965368bdd0a9a30c429d8e8102f61b1c31886d90bca30341df80811d29089e5368be11d022b0461884450a76089c60f864b02f6151c0c8800b00862f7431a8acb0db23a5c60686c7010217941df8e9495972f746188b49186a0fbc1e28acb09c6116a74bce81158230c45368be1088a151c1138c1f02f606440218bdd0c6a002c29d81750db230340408e95077e178428c85a10b52165c61b868f0406196c0e5881f0f3f20e43b346d98b5e177c0ed86d90592051a113c17514da2f847408e8b1846036c31f825d044e1dcc386879f103e2b0461883350a7600d4222865706921a3c3488377186618d42ce4a6d9d0205ec0238a6d186a15340c84a6d94da2f7409b8be894db3a5c60680471d022b0404c85bd1d0205ec61883ef078a06447408e8b184605ec28785110a8e30cc53681b718123a7e0d4801303b13a5e0408e97184d0fd623b829087df0fd425b83ee9d33393c0a34e819d0230c42a981ed186a309c0f58bdd03be30340c680810b4a3a5c5f08e99183e090c61c853518721b245f0802d010216945a48e9f1d43172404f88010e5b1f7c3964e9f86720efc1b083651d3b125c74dc4e308ad3a660168339010205dc15980db039a1d9c38687290e7a027c07583bf08860d9274bc5a502ee091c120824d1846307c61c82b30a6a1b2431f81cd0ece1dac38687150f0e207c3ba82dd0caa0a641124e8183d62f740ef8c0d010207b461a85a502ee309c29b83c500623a5460f82b3039a3a043b34e9580620cd4120824317c230e4222809f06963a4e3958e9190521e8a740c70d1d013a3e0ad813e9d1705ec5608c311d16002c012804717c208ec1248c1f1872309c0bc80db0c7e1114075873d0e1a1dcc11482ad056607546064e8d8102027a745cac1186205ec0c8824704760924288852d0a9a2f8460f8c39184e30d406d844502f218fc3648659103e1c343b98229055a0acc0eb8c0c958305ec025855303212af610d88c1864a2fa2107cabd1182080c1068c0d17be083c04781d4841f16d461b8abd041e30241058c2d1d160c245604e8b832a29b2744c7fd1d0f20a43aa420f8b6a16e455e820f0a322304742c05f03512b261fb85f0841f30dc5ef8413041e2b2461680bb06162872741c5b9012a076a740c729013d1fbe38a87ef0a1939fe0478e7d8b6a076273dc4d9092a14022f1c5e30a22179273cc17700a208040ce4e778e6203264258744818f031c00980c89ceb0a7414c89549ce70a6c4cb4e71809e15640ce4e6f831a03cc12b4e6d824639ae04a84c89cd3190c2a186729ccf02442644e65811e16bc0ee4a67863620bc418879494ab299c5048a550afa294a3d8c8190f61299e5338a130af62842533c57f0b02299a2cfc6330b3b167c287859c9cc718e410e4e6188360ecc2084e5f823e05821c8c391070a121272ec5b50c0d396e16082390a42077272cc5b703b1395e36286c30a550e9e7198169025304a401143a1874e11cc1d04e55867211442a783649ca302d472845b18b6616c42644e53877213242d884169ca324e405c89449c9f048409180229c9b1f8c725c8410f99392609480969c8f21043f14e4587560f223e3c3bb082d1b7624286dd09911ba624286e909911c8639087c69c870db41d984190821390620f8e3f86da105271ec36d083e104271dc6bb0db538e66008c11036e306271bc5b503b90b3e0ea81d9024a16dc2dc84c8859b0b3c26382cc9c6b16942e24e33820e049c0b44e318c060312717c5430b2938b62e685d70a5538ae09581629c470bbc7114e2989d6122426684f49c4f047c0b14e25899e13da711c103029d021e043808b099138860bb82070562072270fc1730311) (q (ReplayFast.packedGroup 6 0x72c71082ad040630b460481ab84f63b0206bc033184606445fd81730316061429981af186606ac60440218322026400685bd03f50036019818103222fec0b981e303c2309c61a8bdd0a7200bc0c587550eae20a440587fd0e823b7472d8be106ca0a0c11c801b001a008406b825703ba38dc07585110b4230dc22185550b92171c363860b0ce61a8c6194555877e0f14745436583222fec0b98539005e062c3ab880b104a1d54414872b0302144c29085270c7a190c0ee8c39001601f436486591d2a027a141c25903c22f740c88bfb02e6078c61a8539005e00cc611818b0eaa20a4395875110721d740c08b490506002c00f807d03a6027c12b83bf078a30c42a7836506c214ac22685550d1a0dbc1d284850aca157c13e8c09186e3b84616428384b207845ee8c2703222fec0b981e3186a14e4017818b0ea220e43ae818103ba38dc2db8c371d5630b47638c0905061bba763c033184606040c88bfb035e15747674eab84b206445fd8033184605cc13d8c09035e15740cd819f041a01347558bde9cb700cc611819117f605cc0f18c350a7207845ee802f184e062c3a888390eba3b743ab880b104a1d5441487fd030203841228c390d923b7c7718c2d1dca30240d78e5b04b208bc76381dd1c6e148c61b80230aba01340cf4ec78066308c0c88bfb035e05cc0f18c350a7207845ee802f03161d5441487fd0ea220e43ae8181003e074c76385550a12156429585c918660f142a28c309cb703840c08b490472396c31e8647012a024c32a84c90d1e13a426e86a5064e1c22772c18104f608e472d851b002606b2771c6c903222fec0b98539005e00cc611818b0eaa20a43c5831305c53b860b981af0416066a76fc19117f614e4005804918620f142e485a103b93b760c88bfb02e614e401780331846062c3aa88290f160ab41608c2d06260b6a76dc08f03b13b663ae876703413b5e0048eab9d56030276ac79f0ea11e9e3ef87a69da71d843a84ed182e6062a1f4c3d907d21322767c19117f605cc3ae8767033606841058c0d1c6e30da766c3d70991161e2ac85869d9702240ea41a183fe0ac40e481c70a12000c0d04ec98b4a1722763c18103222fec0b981dd0036023c11c8bdf04b201440cf46a583222fec29e86a48067305c11e8be1184e08fc61c819117f605cc29e803303161d5441487fd1d8e1a9630486270c621a92763cc17065a0872762c37100451a9661b8c350d921a92761c335088a0d22760c1810a3214840d6801504713a8e61b8c2d1c43169c7104e558302004c00d81ad0a3608e2012c54903222fec0128037006600bc6188be117ba0ce42288ea28e2b05cc29e81868d4b168c2e245078c12177212dc08103222fec01781730ea2096c0e585050315096e3a8819117f600bc61681730ed61c543ba825b1812062c0c285070a7a06bc61c8c23184e0ac411f8c1f04c2089234ec6090b2d14b624b848484b71d440c88bfb005e30b47608c3304b6307c0d5c56502fa06445fd81731692062c29685390a7a14fc61a8c391862190c19c852b0b96165c2cc869d07220a0403181aa84b73b04619856502fa1d440c88bfb005e05cc15c818b0a0e14b429c853d0a7e08941148c35187230c412c825b01b606ac6118be100121a9472a85d50b2d3b063a8819117f600bc75fc1730a66062a75ec0650355209e0248e548e3f1c7c413412d825e04b40114ebb82ee1d743b3819d0006072a75cc78918593ade425882a9d6b1dac3868e788e3b1c743b3470b8e16001a759c12d05a11c3e38780069d63190c61c4eaf8a9a177a756c8290f153aae0ad8be89d5316dc2644ea790521ff2752c3391d470f9c1b24e9f87ca0f54264477390721dca74bc4c307e13a561df8443088a3a2e1b28c309d0301842424e5986720d92565c6bd0c9129b62af85968f4b1e94405882490430a8416e481f834a069c009851903b9200e0d387818aca30ca0c8c191182d1dde38f88028ec320e43ae470d8e2a1d8232bc5dd0bcb16ac2d684c885bf14ac01181a30a56008c346810f0521089e3af820f90761da20c8ce8102f6083c3fd8c0d05be30b42f281910012069413d8c1f044e0acc61342279d02083c3fd8c0d05be30b40bd85e5032200240d4856b186e169c0d2827b183e010c5ee808104b220845368be1044e1dd438a876b03990b7e10788210eee0b7a2f2ca6d17c2154461c8e81041e2b042a383a10f023a2c6118c330d2214b428787fb181a20846188035066a05ec0d381a9009a017c5ef8083103e1794616827b183e036c31f80070cae1c34385481f84b229b45f0855118723a041078ac10a8e0e843c08e8b184630cc348852d10420b7c616827b103d1fee0bd87fb0322143c2888e9e90433a040bd817702f2303460f87fb0322143c28881a70456075a3fdc009001606a428c81d88eef3a040bd82ad0bca30340eb81d50a221dda2f2c2b1184d0b7e740820f02f60b7c00580130322143c0d442df94da3a045608c310ff630e47458c2302f6179402181910a8e15346198c350d220b7c613481f983e18fc11386570ee61c3641c881e85bf2f84222853b18460c4c364865b10461c543c582de8bcb29b45f08e81041e2b0461887fb187211140bd85e504b22b2c2a68191001206922f2ca6d17c23a041078ac118621fec61c84450a763a2c611870d184e) (ReplayFast.packedGroup 6 0x3af634286890a553aee3e6831a9d3710ec74d479b8f3a1e6a75cc4e902851f1640c87c49d630ecc2074e7f9cfe0b4a703c57b0b86381a756c30b1c553aae249857b0d313a8e17d83328603047c1804e9588d20dfa279c48f09e53a3e2418e8b85fa38aa412c4e108ad1fa63c8879910961fac3a287e9104a053a3a7c79d0e9d1a06340867d0a55396e26e8c30904703c401142c38586053a32ac6550f1620a44114e47876638c6300840e9c4305ac1828e268f9f1f3c3a24acb8d7e1af429547ad887e2b2a3a6c74d0f5a0c6261cc2091b5530de360830b0ddd30d621d84df08ad30c621d845698130d342294bfb8d92334a5f0ccd51976080c6584ac589a213ac3f084f6957b1e641b2815094df10ec2294a6b8fd61fa2460c11f02d101ee1b8848480f301e4004807a906b179c309482588c213d232ec65d0cce14aa401c6b705b21b3a3fec22b05a11f3e42587e086030c0408681628f9b1fa43d6c7eb0f311e36183810d1c551e261b683a48f03210441f476989de0bac08c814e8ecf1f8c714475d87021d563e688410f591a9641887ce8cb310dc244844b0c3b3934714456d8d9e13d41ecce47107d0d963f5874c858b1fa43f5883485870c5c141c74510961e420c4c0370311071e24b84e308a9066626f834d08a905760448e7c81af15bc2b68484806705f42b78ebc804b149428c8059035100862a08596801b01040114001982e06445fd803317ba00bc01080d7000205cc00682ad058230340c280810ea220e43b381cd0b4a169c61a82c3186d003601080250ea220e43ae815d001a30320aec02101ae00040c0819117f605cc0ea81d70036023c29085b504723b945ef8c3704b2302410680510331003606b83270042309c012875510521ff43a888390ece00cc0c88bfb02e6071c3528627187230dc12285a7050600346048bdf04f60574747830e838f035c19386588357024c2644033830200040e38ecb181a309c0198c35004200943a8883903560b1461b85a705060d9460442c581ae0004161c61d157906ae0198c350042071c012875110721d9c06b8001030206445fd817317be020c2818c0904f606ac0068c370ad618740d68607002a019411c84110a260f642f04033804200943a888390ece035c0c0819117f605cc2d28033002601f40428789039500ce00082c301ae00cc16185a5004200943a888390ece035c000818103222fec0b980830a06072c604820904f630dc2b581ad001202b2161c5a503222fec29c8021004a1d5441487fd01ae000416141c78042035c000819117f605cc15682c1181a00943a88755107220a43b387fd038e30d429c85a5039a01f40418bdf0f020b0e1df85c70c122af20e3c0d7058230340c88bfb055a0084012875110721d9c16182c5000205cc5a483e90ed2071c03e808300671e045ef402181ae00cc611819117f606bc0de8c09004230ca3b4cb4901ae0b1416183e90582303400081810ed2004c042878997be08241008c37181215ac13d81ac8ed31e043b48bde8f033b5c056476984121e223afcead0ea91c7624f848481af000406b89510066308c0c0819117f606bc0de88031811035e11580d68cb3000410d40d7985a309c06b833117d1035e0198c23062600040c08ac5056230340c88bfb14d606bc0eb8c090a32035a282c67f0d5d035e0ea8013035100860c0827b0aca069a006c5a70412020c0e54001801a30340008c090042017c06b8c2686cb017c06bc0d7004a1d4441c8767030206a40d2856b04f63a8a102c5651d09035e0198c23030206445fd81bd0f0206a2010c00d181a2f7c010820504123ae2010c00d181a020c0008c0903222fec0b98c270042035c012875110721d9c0e585a7186e096e2b58364804b06445fd81730049035e0c88bfb02e630b415881c70ed61d9c41488390eaa096c0c38bdd0a7207bc61a40218066308c0c88bfb184e00046048021001a30340c08173037a30cc2b28365185a0c4c15881c70ed61d9c41488390eaa1e1c12d80d705ba2f7401b81ef186230d419c85450d923ac42954001801a30340198c2303222fec0d7865900022f7c281c051040205cc282819d0a0614240c38ed50c7914160b9875d0ebe20e441d87510ed2061c282863c8cb306445fd81af02e630b412f8c271db220e43a88025830e1c540c285391872009461a419b94de08ac53840018cb2003460687890066308c0c88bfb035e05cc2d382030aba0a0c0cd88390ebe1d4441d87690396000406b465991822d2412c8be902ba056c18780c702e20b1437284dd09fa1324048840b0aab03040d0c05d0909062e405878c82bb0b0c0ae830e804300346068033184606445fd81730b4200845ee81ef186a309c29c818b181206bc0c3875110721d743b381a1185a0a0c61b863d17be2fa40ad85548c7b020c10081ca8aab180c06342838406157475d41a184be06820c5c033184606445fd802117ba309c0f78c350a72168428c800d181a05cc141818b00020d94616831305621c740e64365830209ec0d34283984e16840c88bfb02e61d4441c87670506073415681aa85071d4441c8767184e14640c0807d01062f7c02f81ad04f630b47108e31186d06ae2d0819117f605cc0e682b1035630b2010c5a1001a30340c88bfb02e600bc0408021186a16a46138c3701ae1d4441c8767039a))) (q (q (ReplayFast.packedGroup 6 0x19227d0c4c507e13e7e1b483f89f3b133424483411e6d3e6e1b1854b07e13e6602f81ac9f2f3c2475c4f958b02114a7c9c4e71c9e050a3f5c3690fd51cfe236873e9f233dac36d4f8f86121bba39fc7e50f761f8434b87d5020603f414f80e90e7e1dfa74ac06f0b023a527c6c14d106b02bc41a84169f17154c72c4f899a0e32d40d98cac9f0f093c73482569f0b11ac1fd4ef785ea046477b4f8387fe0ff423584af02993e061b684309eff130c36d475d8682134c3ae84489efb3b5c225471b8e3615d42864f7b808a0d827bcc4471eef3c4c3654f75817e397a7b9c08501593dc626e81449e9b10847a64f6f8852137424d85009e4f04347934f6d879a12b43654f6b89860fca7b4c68b061a1bba7b3c05500e91fae05b87ea9ecb1f143a5407b80ba01ea7b1c46d0d2d3d86343822f0c913d7e04380ac88df11bc3d8837e9ebb14ac7adc3b90bf6103a7acc2cb09913d5e01d80749c5f150c7178f558a3619ca3aac755088d08b6084822c9e83028c7a04f53811e39f27a8c5bd0c2110362d8840d07793d3e086830d0d160a427a6c36d08213d2e24b8ee29e93179c3774f478bde02e464a4f4586823cea7a1c68b09093d061db83ec9e7f0da41fd47f1821e1fc279ec0c90fc213d279dc4cd0ca239367148e4d088d3ce63df87d09e6f11247258f358fc613d2390c72110353cce07b86729e63041c0114f2f8b861842796c4771cbd3cae2b986ae845b08b40724f298a9e0d82793c30d02c53c962f783fe9e470eac1fd4f1b895e0fea739c5331c3d39c6266865109ea39342254e25820e0392425c5b10c0d210622d87f704ad20ee38d850c907300040c88250906315141b0446988d21a4a414c7bb105220c419f864b08b511a6234837a906315ec34d482f81921f8427c48298f5e1eec2bd837b08d21a621fcc3ab07f1207e1158288903301241b0480f87a61322405c03b007e1152402c10f0ff3016c24247f18212008a3f5c4ed1e350d4e21d83528fd313ac71247df89d61fa2167c17f059d196626686588fa710843e941898a7e06223eec17f103d18f60ba863c8fb70a7473947d9837239c20a8c4ef02a113e627584f8844b05e4112422982f208a2111c179044506760ba819c839705dc0e541cd82ee07320e4c17703910d1e19a834686930cd41a4434b866a0d2a0c3c173030d0fee27683fa889710dc2254447886e111a27bc4eb09ed0536277814c82a713bc0a943ff89da0ffa1fcc4ed07f10ff627683fc830b05cc0c247378fd61cda3d9c7eb0f651c4e41487128e1f20ec38747a190761e8239fc83b0e7d1d4e41d87528f7f20643df473590321cd23b2c8190ec91cee418873a81bb20c406e47bb906220ba3d5c8410f551e3e42087ba8967212c259478590961e123b8c84b0ee11c5e3c787168faf1e3c40747b78f1e1fe23d4c78f0f510dae3ef836a8e4f1f7c393474190161d02385c8390e151ed641c88048a1b1fc428644b38fb612ca3d5c7dd096511be3ec846e8e771f5c23743b18f6a0ec238bc7b707610dae3d5836a81bb1cec06e40078e2e001a389c713000d067e0ba819e89e713ac2794ef78206053e277814e9813125c26f8c089c4713bc71141c78876071a76dc17f1db53a160be8e8482bb05fc0ae4e6582fe399271bc17f1c6d0d7619c835c86c70ce41b14649887e1922072c44101c906b60be81ac83ab05fc0ea41a982fa06a20d3c17d034d06960be81a488b710ec22d44558876115222cc43b08b10ef619e83bc86bf0ce41af436186720d820eec17f03b9075e0bf81d683b705fc0ed41d982fe076260fc001183d08e60c082389d4f126c75347ad860e3bda180c16b06011a1634287ac840b05f41024e8382fe3a0a3fdc1df0ff53c8601f83ec9e3f127c2c986ae9e3b047c186810d02d1115e24c84e3087603dc22b4f1b829a12bc1fd44578cd2115a78cc3b307e13c5e01c80729dc7138c21d80f71dc53c561b684849d4f136c21285008f473a9c3d147c18fd61f02789c79d108d3c462a3859889eb13ac27a4f0f853619ec34b4f0d89b6106c1f5474588c21d12785c4bb1e13131c36d47af90621eba3bac8290ee93c1e16286989e0b1a2c1874453853619ec34c4449886e11221a9c45318120d4c2f04edd89de3b723a2c4ef06361e443ca884b10621d14417814f08da1a62781c615105e20c440a46638932198a38dc0070fbe1c6a73ec17f1cf91f4e1b68e308f3b1fac3e947398f3a1ce23e1c84b0f853c0601d80728e2305fc38846638876198a77fc46108be09aa604c43b1811066621d81989dfb1e6c18e48179032205a73fc1b1182120963458e7f186d198e33188249a5730546a381b11a5538e66a681c11c713bee03483a4907f065413542c389de0b0a145c28b107d2af627780b5157a0c6277cc7810f2539fe3608309025639fc77b4ed79dae1a5a411c0f910453bde0868ef5825605a2779c4e10db53bc61d984c89ddf13141f94eed84ae09bc12a4eeb8d8204943fe428b908220b2144c28909060a2a774c57b1d2b3a543494ee7897212ec1684ee5886e19442254ee38cde115a770c2d9062d3b7e086830d1c4d3b760a7828385060c6a76cc60b0d953b5e725882c8adb13ac24884d10ad93a7621d8e9c9d9f10dc1a084469d9700e4056477b90961dea75bc6971d6e1dea763c1251d711f5642587d508dd) (ReplayFast.packedGroup 6 0xeac79f50d98cfe121276bc2d91dad435e6658313198d313e6f28c4f078a377a86ac4e90289434e04c813ea1a3126481550cf824a0bfc7e650cd89ce02ac1f94f0d86720cf478650cb892a13645374f778ca23dda7cbc4e901ee19bc7cb50c9911e15ec43c50c7899e3fb2822d045125143166ac81f4a18713a419e843d2183049435d84c8a17f1ae419e843d09d2047c26450bd8f7e1f9a718c33d067638c2600cc01183234bc0d88d4c9eef13547bb844aa177136422a46d388a20d8a366c6cd094a1b4a738c4911ce13a96022854b1d49235646a88d70a5542e612082d0a16f02e452e50b5830205fc16a471181121c42859c5bb0a551f660ba87d8a083010c82045838a22160a858c547215f010c2c150ad8b4e0722855c565034d08a631f82288e3f1c7c3ad50a98aca09c40d350a7807a160a393c7270eb142962b280218c520082851c0a10045428602c81aca13f16940e5509d80b201ca84dc75b0eee171284cc2b3039a0a8417050978ad6069a84ac05f0349424e05b8ad8a123093c0f28146a1031594840508f80b206a2846c0590349422e02c90898aca06a2843c0b9016a2832842c6a30ce52c8e2478b22a10702640a2508183520064295507b809e41ea83fc56b0351067e027819ea0fb155c2c2507b8aba067283cc60920b141de2e7852aa0eb023c71b5073848e051a838ca03016e29e2837c7b70ec541b62b58e8484cb0bdc08c905c84c709942368262a0d706fc608506984a2114412750678056387a832c06500be1042831ce890b8d41860178e1ea0bf0e3c3fb505d816e20bc0a8505b8bde0ff282cc5a90bb9415e21a840e8bff17fc1b9840ea0ab02f47245053872a151401f8362a0a308346a5504f891e13e2826c05f205940fe27380ab028d40a6249857b1f4d35660eb81dd011207f268fc03f0a8a0e541b045e18b5e15340f385e0954f15f42bd8aa6981724a449588df116623442be829b032a35625fecc0b1a6e347c0da8bfc981740a40d781bb181540a661281b11ab130862488c2109f1354e40b87e6984340a43f34c01984206fc0d98c00984340fc5f94c03984206fc0d98c029843354c0d88c20a097095c07082389fdb12447f65049836634a2823c61700414116495857b1215410e00b80191d7941062a68582a07b1e2c7438ed09b2b1ce43f64d8b853640f26b2cd8b1b2a0ae46b2503f8372345a81ec4910afa40ee78384f49f3315ac7cc414982d6052281cc49109e940de26784f4a06b02fc05e8022a067011c22d50318a3a148c303502f8a22181a816c1ad0d1215ac377502b89c629ba134c17502f209a2814c8170c21409e2718ffc8e77134427a44a98e961f143a484ef016e0da439d84a907f540960928144a04712e425d82d2a043035c0d64199892e066280fc5ad077940760728022a037010402284548293047c0a24129a00e059c0b2810b025104fe09f84bb0291406635b86cea02f02140625015998a33241598cbaa02704ac0b2501188ee12041d1500f8a66387c769819ca01b040c7eb8992a0170bcc4c84e2582d640223d4c7a9068d049e0938e24a01313a48025007820e389a802c11f0285400e2ed83f2a00310242184fff87560ff2798c10b1e611df62468493139d13b6328877c88df13b41b4846e9daf170c35b86d08efb3b5c223436586ca1df27fec12502853fee33d8fe69ff31afc377472b9d0e1caa7fbc1f31cca07f27fac0df02213fc62488ff09fe7012472c4ff1891a27ba7f7c5630ac212123afc4cd08950b8e0c3875f05c511261a084489fdb1a5c7f5c2c509e93df63288f7c8e2307a43884fe983a214aa7f3c48d0ca213547be4fe5824a3f327f1c35501ea071a7e1cfc307393f8632886969fbf1e043a347a1801601d23bfc7a10efd3f76047802287631fbc1d84fdb8b860f32757c5af1d5d3f6604481d89fa3016478b4fc3807e39627a2c33d0991156e4b7855b0e0225e242bc96b020638a442b87e09d2301bc069455b92de05bc748855a90af03247eb89688ab7156c4bb47eb816a034a3c1c6fd12dd1c5e24181688ab713ac2ad8fc312de05ac7e8885712e225d44be89371e8a15ec21b84cd1c5219443f087e30fca03243e187810f761ebc34d86931d2a11b433d87eb12d63f644b681190d6e0a7c0a686cb09661e0c05885bf0e2d3f661818eea9fa33f444b74fd785f202d40a94fd58b7202540ec4fd385ee05422adc55b1d231bdc4b748538b5214aa2adc9750ab625f239fc28904a21fec166455b9f8625dc1bb896f02d624dc71487e31c9613ac26a84371fa63a44223844b006a1f9c40b87e50f761f84064885710a625bc37e897b0ab63f540a6846b0e7d3f5605a89688ab715f430986930c2a168c2ad86770b86170428687a7068d3f4e3288fd18dfa25ea7e5c00b1f953f3e1158fcd8d820b427e5c4e701463a627e4c099028d3a4625881191d213f1e05b814c9f8b139c2644e918f02392c26a844708961b3c365803505b6170c2e0878b1d220d1a7e1c975091225da3d4c7a90eb5180e30286030a553f0642186ca9f7f20f43654fbd8d6e12ca7c2cf8502993eee06481509f730edc1f94fb78e9e20da7daca6b09e93ece05b8c669f631b043774faf9ef6051a723c41d1c8d3eb623f83a49f570db42074fa9895a0f327d3c7bb0f5e11a27d2c8471f4729ac27b467d8cfa)) (q (ReplayFast.packedGroup 6 0x32477b89a08f831adc7de8fbe83ab07bc2f141c7838e0cbc1968323204e0a8c0ea42bf847e33d467e8ce1055e26ca0eac9b313420bd466541c78e0e0c4447184e308760efc82b83290662210433886611aca07548a0831111c61c1c82b832906620efc26b843b09c6170c420864b0ce219846b281d503b626cc35b86cb107a032477b81c7028e131c09189a10d1638dc37741c78b860efc27188410876192c33886611aca07540ed80990266028405281e5038e087c12741c7838a170c26b81190d6e1b2c41e884701921e143e08ef7057e0bdc568817f09c610ec1df822d079e0f3419f83a90756071c22a84c9086a11cc35f86df081e247416f41db83ea090c6b989b283ab138c21d8c3109c6170c56381db028e048c0ea41db89c610ec09981da958f36cc6d48ac71ad9076e741808909921afc0ed5141824a1b047f284b305a613240c081d1067a0ef475e91289acb1b1c82c85dd0d7e16b42d786ef09921a2c092812104723594891d123134135966b289b2a27f15242a5845a8a27144c29085dc9863049436084b318620b4a82bc31111c6170c271870709ae1b1c1df9027027e050c04c84c51082192c3388661227e360444388831366393c35b86cb108e1f041e683cf07560cfc4f381c70c060dd482b513f89c6050c091813f0bc602b47f1913d886a342289dc5e71e5d1c1e18886090e0e238a7dec4ef1f792cde2468493166d0a2e1458696a27302240565137839e0b4a89ac4e322433a74890513381923cea898c5490ce5448e14d8960a147138c2644ac785622b1a1e4c78f07914246271845aa0133cec77b898091c71c040a745cb8b9614aa1fac47507e908b6090822c91c30a8c17d88e305460bec47048e3824a08ac773909105992386092822b1dce0b3412781470112010c056414f829e271447089f711c6402456148e3a01205ac08f88e30285402680480e71f3a274a804c491099e05ac80489d31c9a19444ff48e193ee428c56190a311c2192c74e89f0a147238432891229c4b047c8518e2691c323844718e24a147059404290f09c4b05ac08f8143158703dc4f848e389c627c2470c491099e238471280e70896392c3f1903691c327fc24884cf060205ac27a84390fc60cfc7258ee501ce38840858107099e124427a87e50f7604fc24888e10cf61a4c444888b0ae640444bc80392145238647088e3158636048514f8187463e041d0414f829e2712897c54b1fe544b602c8076a2571e0472584d7091a1944223912b220139361a08e4c829f252c0a789f6a24f152474ad0591ff21772618c43b09c60b3a259c6c11cd60b4a0a7d1272246124426b84f50fc6392c0a780e701ee3b944f8414f877e135c24884f50fca1ebc3dd87e101920a8c277868b031226d408c86b7186227c421d84e31082192c4b18e9513a6125c0a780fb08ce3c5425983ab13d1053e08c814f05ee263a618c4d7092213d421b84390ca244b2420c841186144b63f187810fc213bc26b81190d6e12cc895c3c10d95449e89391229083125c42051298c063ec2893c4d7092213d43f080c9224b268c79d898ea2471bdc4ff51218fee116a3b8c17b049d0d4e36d849706a51c8e05a81508427046416c8abc842302d4178911306361184236810302021e443ca879701921dc43dd873502a21a6475580d101a6045c2be8575013a01c439187610f3e067c10982110bd2073288fc5ef22321c84308511d883e126c7208fab097a0eec03d80c0a23717bc88c87211e5d44662f78ffea22f135c16c8ed7222b3be418c4f498b86135c40a88431e5e3d2436547898936107c3c45113816a0bc486ec28302a51d1608c82eb0e8a4372888c3ab016e05347b283fa9e073c0c34c510f99ae13fc6e250dd82320bac76e4fa999a613fc6e04dd59baa33d2252c4a51f5137de6648de589fe36926eac4ff1c05374e26e849521b937461e28db885170a2c3654d7b9bca35ec1598dd09b030294079813e9aff048c05081449ae735cc6c08dd5056637da6b9cdd31afe0abc6b94dd385720ac46e9510d867610f4242510b830205f41474ca39b4636b42228ca2a2130e941cf91078a8a3962882c055007201da881c121030208e42938e4ea20310dc26987aa8eab3ffc39086128d2b124c26b83410ca21d541bd445f8d2a117c34d4fbd82323ef27bbc48d1eed3ae612b824f0c8608e2006ceb901de00340a250ff89c6049487ec0f7028543ee1d585c30af61ef287cc189134d43de26b834109d93e9e32590f28f7b124c26b865106823e9c3de83c69e931ac47a450f389ba43ca789c4d70ca20d044018f13088d43d62398500a1e7125407b8c308893134c22450f18216037c01150818afa15ec4ad506b82fa42026c5c67b1b15024625b80908ebb122c3ae4abd85e22af27ebc1bd20d53f3e7f889f29e77040c7eb443989123cea1b5c3091f9d037621c80dc866f0cdc1b546d38a9e1b4a823c55f208d43be02b8ff4a0ab0eec82a50ed89d240927a0c08f03a93bae2738f4083130c24775417382e60622875c6450a42146c30386470ddd3cde24484cd1e6d42ee24a90ba8e9b1d340a844f389e643a63f390e7902e1852296c43b0a59439606484ef0d6e1da408c84670965438e21d84e3081b1324048c0910819438612b824f0c8619ca85ec3cf217a38a286fc33909c6437607b8454a1b7) (ReplayFast.packedGroup 6 0x12962e1857b0c2a20543dd881b0f66204c3c0878f1022032424984d70d9a1b2c3ac869b09621294065831302a10af61df82bd0dfe1f0215ec4d709ba0efc08c82eb05b21adc7ef85bd0dfe3e9c4bc88031ba603dc41e87f71cd21e140fd81c505793f7e35b82d905d6135c7c6d1150da13df63cd83189df719ec14c8eaa8f833f0c4da47bd8bce3ec234ac9c90dfe27142e18fdf09ba272437f89c50d2a3e344e0849b0b86135c277836d083e1f044d48125130602d43de8efb0f1e392c1e68f7d04a53bee399881301a63bec30a47bd895e12b43de912b0bce204c79747c18ca210dc2e184d720ae1f04409913b0f793e364e486ff138a170c7c68fdf937e02dc88f89829f1b272437f89c50d2a3f8c21d849b0b86135c439887709ba0eec4cb8f8d1352049436084c913060ea405a8f3b0e8e1d2c3c78735078e034c19f80691f913e368ac8fdf1ded1ef61d483ab137e107c7d5469593921bfc4e285c3137615ec87389c121f60d0432886950f7a26fc814836708d612bc1d48749102a3e32873c3bf21ce3f0c4d450e793921bfc4e289bb0af6170c26b915921ce21127e1c1251f85456635b8fa70d95455e6c981e11ae9396e24a8e5a9f93126c1b6841f073d3b1619d8ec49edb1e3c3c08f6c9efb039c7e44efb8ae63bea145c4d30b8619447be86970516039c41681470f1e02642524fc381ee13740a38e69892a406c7344789883e0db424d8fc30f112c761a08b1ca28715ec30a511181421fc2735c4b1029938f673b80d088c713bc1d580b72222053423187ab0e8d0eee34584dd1e2a0db420f810f0fe2393c1dd84c90dbe103a08bc0af1c7904568a180ad138606244d082990206444c4c640539cd60b3a003c053022a045c003874101d1455633d82990d2d450e05689c3131a450c14e8960a28702b44e189b30232450c18d879101921c8a38dc5770e35454e07b914aa28312e48a05151855633928a7c6890ddd45362628146a29719c474d466b8cd6175c36d5119817644628a4ce371b12451e09184c8a28b1f143e8514393860bac4d95141898e051a67ac7f119e944fe25e8416a27b145428e85969863143c61845958a2a14742ca5131874618ac1cf50e18a2e147c2cb50b183d642c2857c0852079415e27781190d6e44aa825c1e30bc540f602a80c0a04f01bc4af4f8b80963e2a7dfc34113613ede28885190b2d3ebe09082389e93412c1284ee989c6116c74e913f1f5d3a8e271845b1d3a04fc89f8f7a9d07138c07b8840815b1c0c0564e7d834a069c03180d69cd3125472d8f292175386e07b813e9b3f04d42644d89812a077267ac3710a592f5e0bd817f03e50f3e0c0823505bd02b605686f713f50f2e1e584a3079d24767db8ef6906311d423b828e815b1c0c67a891d01591b1617f83328d6335942a584c90d8a1772194c38d106102b638180ac85b70b6c01b853f2079094e2468ee4815b33d40568bd70b86039c12981311b121ac435b89b306520c8411e82d08653039c2e18d890d6e26cc35881310652386c1988d9e9c3706248914329848a0ca41684253815a039c5eb8cf50b86362435b89b304a609fe17f823d1fc9094e129827f0606448c1938d9e84ff02b45eb825319ea039c13f4e15824a1b04169427f9fe2135c67691230d1627bc77286a51e91094e67a80ad17ae170c30486c7077e1a3c13f8253048a09341258e1506060bfc89189b31af60c9c6ac4e15815a2f5c2e18cf5048a039c7f289b30d6e36267bb89ee9ae702d40684d658a9616b42ee4cf581ee02b23acc4931dd10d2601b853f06921e9c3ac8e1e99c316bc2ee4c5d8a821654618c5190bb91cfe2d781dc85f70bec751822b0e7d2f5e188870311c52a9e23a84770519238605b83fa8e0f015403945e18b8634421e1c17b04a90afe0f885e284a71444290867283b712344f840ad8e0602b20e3c55103d642ba056c0ad065e076c056831111c6170c0e38707077e0ca419882530786238415f43c3838e247418881c711c6170c05681db06620efc383832904a6095c26b8e1517ae38342ad8e6f031e26cc72c82b10f82386c6c483c303ca3172129c253024a1b0416985e104ad094e36385130bc61a3c12b82531cde153472c85dd20b214642d580210dde11d43458239002a01cc7c08435154e36fa0edc0ad065e1a3c0e386c7077e1c1c13f80ad0622238c2e1833103b6062415fd1231b35076e1888707038e238c056868f0d8e0ca4198855b077e09fc32585c309ae076c4d986b70d9620f40648ef713421a2c15f82430aa20a341448673021e146c0d442bfa1c214446ac40ad8622238c2e181c70e0e0efc056832d123a0afc66b491d8ca227ba15fc6c70d1e09fc11f83231fca0afa056c3bf186224747fe82ff027e408c199808903c202b40218256923b0efc26b8707038e0c4447185c3186233847f889ef136610dc32886b70f821b2c423879d088e0f0c62e891d12ee07ac12b4ce18d8e178c09f81f104ad30c634786c70e0e0c4447185c3038e0efc09f827f15a233847fe82ff1fca408c1998e6903c2022489c8e7d00723ec423a8f81186133862e184ef13de26cc08c86b72256204c30a857d12c130c61df913c923b170c26b891d06652b462a780451cb109fe2899130838f1c0c0e3427d84fe09f42424ac789c60924890491d860626cc35b86cb107a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c1fc50fd815a2aaa7dacfb50f313efe7df89aca1f3040c1778152957b0bbc55e50f59aa6184a82ec18d03e53f861898cc89f371b9c67c4f95a1ae33ba792c18102fe0b32779c66f1de53a8e07b866f1d463e5a41fc10305f220fa537c54b0a9229ba3e4c7c90e9e0532125c19904963022790c4d10922238c2e184f51eda1f8a76ec4e7098a3c847274e3d898a0512711c3691e49068603081a0963b19847b04b158c6a1c22575c5bd1f7a0ea41f84ad580aa008a417c48d1fc10af632882bc8927124c7ca43fb891a19447874317962a2c7458c42839f360fb2003c283000e264c37f89ff000e0c5c1758119050613c405689e31d4e275c2bd80b502a21d2c40b86130bce17bc87a89ec862f0c5c14c800721f226e21e4c2ef02063b7218bc317000e0fea18bc18907910a0e00389fb062e0a0a415c82f1ded160e021808903ca160c0ec4283800e417441582830922001c56a800720ba3aea56ac4f5094e388c4d3482b800e2b52231c0b715d50c5e0c48317000e26e44fa811905d638a43f080c908c50f2600389b8862f03dc003831707920c4c4dc813f023202644c980b50d3738f40a843c9800e26e400383c8862f001c4dc8119062d13b626a82c38ca2200a003c82b05861a6c27689a1000e43fc4f744ed89221cec3f287bb0d3620ac87f84ed1cea43f2276c4910e761fb43cd800709d943f687f899f0ca23d8c889897e9c5f138c87e4abd85e22b321acc67106b2116a415c1890d370b0c41584910e761fb43cd8abd13020bc434d831a957b124439d87ed0f360bac16c8318905726cc109898c8e9b02ac09f44ed933e12a614c82ef063509a606b81a8800f194426a848d086e13bc33d829905de040c8aa84ed1fce20ac19a803501921dec3ea8e2302a609a400342c38dfe0b0c254915b22d21354328916b1d4e136c55e850108e638bc08c82eb05b2200c3a6883d0766104406480af02a138be3478e2f13552af626a865122d63a9c20d916d02320b6455e516d93561c864d7857b016e0da439085ef130145ae4da8213131d45a64d88213131512a68ad84a8a27314fc76844a98d82136c0c491690a0211c425483b3227112a675384db095145a675384db083612a6254812522d2051414c80ab12d545a609284db0286051407380ab1fce19ec4b544a9933e273c25489e48e9b1d343288abc8e9b26c43a689e49c5f15ec6868e2f1a0d456e73d8dd301ee0f7c09f474d816e0bac3a64abd957a2604175915aa2cf13747fe4fdf810e0ef2161d0dd1fbe0b0c14c899a858713744cd82c30cf643fc09289db0286039c7f34fdfa1ba3f7c14e895c9fbf062486e82c3935a046417582d91fbe0b0c3ca87bb1ec6192c32890f313b5459602f80c0a2c7124439d425389aa094a8b0c4790991457e26a8802a2bb0b648adc6b7222a1b3a87ac4db083643d47585159816e1d328a5c7cd0e7544e609284c8a23b1e64535904e99eb3f8c67a8822a22f139c87dc0ab028943de2ea80ab07e1439e2688fec9bff37fc3844fbb9f761e4256ac2f105de2b52390c6130e420ffa254c0b7092619ec17781030952054a77ecefd106d3d8e2308f62a1bb13c4056505d8532269a7efc2eb1dc13f0e08c82eb20b93e9e3008a669e270d0477d42bd89a60d042bd82bc9df712342698446902320442644e6b83ca44e26ffc62514cf1a2c1848fb08e8b15f414e87448f83152c1ae47bf89d2045215ec49305791ee60ae82d28f670d046ff47b18b7a0f3208bc4d7100504560928146815b02b408b81148d370a744ab4469816a11a234ac66d0cbe14aa234c0b71311084605a8984822f1bd434a81170dfe27fc108829d12cd084610883c987920464175828302a1118e1e4815087f7269c0819113132508461088992879302d44c94317957a264a15ec4470fa2392c3d8882d08d1045e34a82bd022e194437f89f10d361f0208bc2bd0d2a1bfc08b83c90532118c18b43c987920fec18bc3c9135e26d405b911b13010a2e2be845e822f1a5414584d7022e0c5c14e8957031239d218bc6ff05161a5426b8117057a0c5c1fdc1890f6612341fd867b05de1a5e533869687f7268c108897e862f26d41088980857b3e9c15e843b0d2a137437f8dd301ee0cfc18b829907920fec231c189133a268c05b911b12fd0f261758463222e27a218bc4d7077e0c5c1fd81250d82051c264809907522044172831b07921e4a1fdc4d7135e26d41d580b70b860f1c3dc87bf01921f0c42283fb0d9611ac735431785b20bac4018ef9062d204636084b3094b0b4c1ddc5b907790af67d3828b0936437c7f1843b0d2a135c26e814b022e43cc07b914b0cc20af409286c1099242d41dc86031d7a447215ec49b10d60eec30189951c820a641778103015e437208bc11905d6200c41e80c921ca0ea408b815085171a5415e877d094a273c26e88111356049437f89d30312266433d82990515204617582d920ae1e4c18c47c1936204941b587b39316267c3acc2990206444a366c6cd100512963be87590dfe129432889b113e2170c2bd8615102a06243dd8efb133d129625289f1136a06244d1867b053243da3acc2131e26262a231c0b70756135c277811905d61adc0a884630e8e119c3d546cd85b20bac88a42bd8d2a0af436686ff13a51b361df869b1f8626aa34dc2eb222d0af634a82bd1f4e) (ReplayFast.packedGroup 6 0x1b044084f3d82561b0461b8f5305a53c86816904d021605a278dc16b1e13047c7174ee5823e1932770c49109f13b7608f81649db733440de8cc69daf1f0c06491729d830bb418d47c99e7a3cea1fec68b0ddd0ec61d887e10f920ff2741c16d1c4d39ae1738ee09cab16bc76d4d89821e0a326b2c11905d60542256c4e70959302e175846a87631f0c06483b087fb13dc27c84a307f920d626884f688d711ac3f088349683005c00e80c0966f01747fa4b17824a440a048c4c501211d7e244875e88cb12242324af589222cda574c3d51ac91126245844895a716e46c44abd84f60b0472a8ec103b9279689e8c0a93b3135c76b498b816e02d45744835816e20d427c84a7094611740a88f6511c12626047916487fb11841fe47c9894e13da1fec0b70f920ff2471c0b7106a13dc17287e10dde03243e185e71f0521b617782f115a521a67be87ec90c717541f94835906a13da42fc5d5084e0fc242dc125207d20d623587e089e715fc27948299e761f3c27b43cf867a0ce41f94237846e0f3a406c29706351ad605d86b48fff29ac39d47efa26638a23b8c14b09e205c437e86f7075e06244d2899122661dc23eac4d1099a2d022c9c59307411ee65d284c88eff006400f833b01821042235c7c3019202dc0a9815108d63c6a3b8c4f709a2280238dc0431cd51ad6178815282bb0bdc57a40538d820494169805302ba11ec7d846b3853a0c6a349c2f1016a31ea33cc0af1e7d025e1db80968cef176c0fd464d887a3d122fbc4d10da117ae14e828a8b830fcc1f783b3086516fe05981468ab7049405587b88a1b180438444ef83021dc21e1c1810785104e1d98412895b176c36d44ab87de0fc42288f7e81fb19bc07e446789a21cec1ec86d088cb1334223445585d62af221cc441087e08e21ffc3b322c2105a1d7c14b09e201b40b8435b816e0cde3e180c9096212b47c2429f86b61152036c70100d902ce27380b281fb139c2ed8f09207d02ce262813307e501b603686c109e202cc14f849107fe1cec3f287bb0312268c07e8f0f12c503f63258651016227c2059c49107fe1cec3f080c900da0c44278818908ce0ebc05984e322de026479084648167124439d87e50f761f8c3c08e4b0fc2134417f83370bce3ec433a86931db215ec2ba857709621ad435980fd0956267c08180b281fb134424884371dca10e419a8035016603f408180e910c61b6428640b3819213bc3ea80b302990cde248873b0fc2032419b846593363cec4c343af85fe062409286c105a6139c1d7843b22de02ac02943af89221cec3f080c9024a1194248873b0fc6392c2688311075d119e036818909220ffc39d87e10192192c328846708ca0cbc74144678ca2192c0c486c1016211964cf8f3b13150cde248873b0fce205c79740b3816a02dc05985f7066e20321d7c3af1dc90ffe03686f7092227fc27c87e10fce032440b83ff0d821bdc3ff85e70c2615f44b343ffa01a269a1d8c0b71f050ebe073903f0ab508b6271916e8163139c092843b22de03dc766845a80db124403680b109f21f840648fd30dee264c278849109f21f8c3f080c91fa6134414f8ef704590a7e18883b0845b25fc3c086b7130e415c2e1898b0d96192c1d6410181de08b2058c0b107ee01b4278829f02021bdc4dc4101892213e43f388170fca1eec3f187810fc203244d684cf10da21a418884f10b860ebc79086cb0136027425886b50d6604040a680b50c2a3cbc2ba85770fde20242fb410188da040407e871b0d250ebe248864b0ca226c427180f71d063a7414a882913550a7e188829e816301b418884f101620ebc1d8c8e313bd0ebe08c8491075e0ec48ba86f713c50ec637b89ec875f124427c87e101923bdc3f287bb0fc61e043e1811909a21adc1d786cb0b86276405b814d08d611b476c83fe875f12443258651075e45d44ed83ad13350ebe4ce89e5075b0a8c74140b1862213c4058829f91c62c5a058c49109f21f843e18981135a44644d7406d862212441df86f722f613e43f087e30fca1fb43f380c91c961e043dd87af0e72205c1d881191dee3f4c4c9885b10be134435b83ad13120ebc4c2857b00da053405884650d961a4c2df85c1053d11962bd83b30c9619444c580f7186a11cc41a43af876610648b8898b0ca225a4055844a875b03247e9885f10b604643e180b7029a119c235846d020203f47de83ff075a0ebc2f5864d12a50ec624884f90fce205c3f687390fc21f0c06484e7130202d406880d301320dfc4d783b1135601bc4ab43b1876610648bb83f10bce3d421bfc0b50bde3e0a1bdc4e7015617640fe855307e50d2e76e8146853f119433c867707623ef2036c46b08da0dfc1bd86930d3201bc036853b0ca20a7c3bf834a9db33b64349464d8afa034406986150d26009c2e0864d107545f61588d6aa2f726d48bcc49109f21f84064898f1fa704647e95177876610647d55133a2661f828bac4cf09ea1f8406487c3075645ce05b8f84a2e3139c1a68199026e0fb27e9c0b51fa545be07b81148897139c223844b067e039c8b6d14d07d908d62c583a081cb08d4072516b8af613ca8b4cfef0b2d114e2be8452a2b7152c72c50b5824a42d2889c02b0a72387a7c7c539030d1ffe3458f8e8da7012436947df8fbe0c623ebc2e103161ffa3b1c7d70ec50fe61b4904f0fc2)) (q (ReplayFast.packedGroup 6 0x2282046c78510ee1b3c05d887f011a242c85f8369113902363c2808d099a42fc43b82650d9e1e1405d887f011a2bd42728339067a10cc1f585bd1f8645ac452408d8f0a139436782bb04ca165482290bf0d72228c326887f0032023421980b7192102ee15d887f1256249471487e1019242fc4538d650176234a431c43305051e1615d82650e121b3e13284dd003e00643678ee5018a05b43708edc8d9f006415d887f003e030c37a91d70a4e145433985951126223c426888b110202dc8648651192d099637f8877057621fc132890f12160da444e82bb121e42fc48882d90d6e0ce42b6864b0ca2230c484436989223f0a132c8b304ca21fc43b82bb091e40dc3f087c31f3e179c86d87ed0f361f8c3c084cf07560da437987850d6e0b6436788630c961e1432880af11c2469c19c88972076230c45048978672230c46e48638172234a132c8b310ee0aec132904f0fc61e0443186f31235218e35b82d909a2244c3674265916621dc431887f091e0aec46288bd05d209948d491e3112d244e32583391232194448988c381ee4242459c8b3122a218c46148b385760efc216892b0022147428a80190b3622cc03b858100de30ca8f3d0df12414796039839ea3bf194447e503b861a40ea8ebc49521bd218e2738339067a02ac43142bb85761bf443b48d7860a006400f88d6a2df03140b44e4d89123932866ccef22de337246bc16b018a3b723c2c0b911ad0aee15d86fb110d0aee15d887f109a1e1426884f702320bac3f080c902a202ec43047858de2224a15dc87f057619e685f8892857719fc16c90cd10ce04348eb830d23be127c44088791c521f843c287c3054a0a3410f82bb05d2218215dc6b7057612bc33c88c0a19b0b9c16c8457110221a4714485986720cf44ec8859219a21f28d2c10d2349478e45f91db861a007c00c810d23b5478636084dd024a19328efc4990d0644328eec67f186e1be481851db818a23028afc82f0ca220b43c0915ea3b304ac32651d78d064756086910ca3a71b5c2ee51d1897e12122e5c5d10b95429e0ef90a6a39f139c0a251cd92a601bc4c2483f836220fa8e5c6f512f9202e14c897a900b20144058072a39306bc6cc51c7815e3652230c4610ed13dbe24c8e9a85af299c18486c102561eb47a9822b05ad086e10d8fa89e1325c43818f6f1d4e25cc4b786f512fa1bec4bd91c71dbe25ac14c867b145e3c244ba4f6f9ede25e28e3c007126d0bee15182faa38b0e6c21a51c39b2e34b40d78d4aa1a7039c86947c9899e1f228e0c303052135066a28c790402359a41fcd3d1a8a0acc6a04365907e0d9479d51bf834e42540d2851d001204a28dec4211f553eee7dd8314a377150430b85de86530f7c194506f890a09e48104e798ab239e27afc5570b0a1fcc3b082030fb139e62c2906f1cf13b360228ecd1ebd46e61568238a36f18e438451b58f6a17c2761c0351d8546ce02b80728453036c11451b1808a0d8474e8e5880eb0ddc03a51718d8e45c28d7ccb1195206c45f151ad892e01e20a0cf5700ea00e40a05033809640ca793cf27098e3da28d5cf31090946a614c911da23a0c6a8a5c2d922960c628d3c2991cd5469672f8019003e03128d1cba1173e09745c74f5997461b245d642c985923d628d0c6c90795467e26d841b07d9467627084c89b2b365427b472385e21c8a8cdc3411b7116ce07b8e9a877b16cc1de519988c21cea78ac49f1e29052627381489f2313942ed8f90a00713948014a2389ce288a8cbc4e71c7a0fca8cac243059945a62a39168a327408c8124d87830205f4144463d82561b0418582d2800715742d38203000514263b0879f1cf2142431e4d639b0e08046b14c8f99222f7c1bc8c8e9b07360c1bc8c0ca29f069c84b914ea3230ebc056518f8a8217721ffc4e707fd463616c9176a317007406250fb9c96094a517ca2f0132134c2e1882f0ca23db44164a2f9fce039c09f4a23824a43ea510cc3d01962f8a22ac455144628bc1748a2094470b9c1768a22a3131b7c043918909913a4e749809e95af3f7c264408d811a047c0614acf95ae289417a8ace959b0ae40ff8261159946262d8840307791c762bd8dbe872315847f7839106c612642ce45998b32165c341871ca30f3814700860b1c0544de011812d226d17ee2fd8faaa30b13942ed8e3a9da7056c063419f8056067c7698e1ea30700ec38350f18a724182712c12b02c63b740798e2521e2051404790228fff1ffc423518181e638927dacfb5063145fe0b6878ca2f701940d450d7861a435a8bbc2e9063145d621f8484a2e73bdc562c0c9158945c61d78006a1af043474147178e2e1bba7f0c3fd0d1641b41494f959f2a435c7f08ce29d6b3ad431e50b3887a10fc25e84bf21651e9629d87a4a04f409c4e747a5888a3b0c3d2865a997f45bc67782af057232fa8b7c2af056633028b0c081220716940e64e899d123b4287bccd518c2083465847a180261e8282bc013001601ca826c6ad072e1672001c19d0006072a81dc10d07fa131c0b4414981560522816c055202d403607980a5028d3fd606d80e89f0b3e147c084349f0b127c24e84349f070ee420b4a0b942a28442e18a0a9eff15f45484f7d892240ea7b2c7e91b2b36540684edb9db632a220ec4e70766107487b4e25826e38927a8c08f03b93d16185812b1023) (ReplayFast.packedGroup 6 0x152436b85de8f8310ec23c847122b61f0401f83a48c37186c82c4b9d89fe1c225cdc53d1da12de60da822695eb1b245a342bf8c120afa3b3d1010ecd2b5631785dc959f00fc8ad4ac786ee01e2429c55f10a524b6138908c92531aa458a4913898212d40a34853887e10f42a0885291ef23dc5cd49098b52181a47bc8f71cc62e7247fc609043923de1988b788c47188c10e48f1807210f4220808515a917d63b185f491cb18e421a48e1878a2f2a3f5ce770fd5237e0c781fa91af10ec85148d58032007c060448b89163b3a469c4e70505102e23c840b0991233e04780c0864b233c37f815b064a05c2468c4e707e1233e192821c919b13fc21a48cb8026007400f80851d3123262ae819e918f000c6be48c580560612113c5a7040641ec11381ca917f04ac7e64463816a118a45ec6511e251e9601a87a4916b115456748b386163cf229fc0370a7d22a62678e4c90b3007c42c48a783ce3aba452c5a9237517ee1dc85fa914714ec761477f867a1dfa003c6c7000d024625e8090877707c48204095812a0eea450ce310021227e786801085bf361c16f435389c20d4a44ec5b522910036274800c89571384255489b8172446a44cc4cf217921fe05c911e896704bc2594859803a3f2a3bfc77f002103f607b80fc90a3136473447df81ee2b1a3e2c6131aa638a2253c11909a20b643ef43c987920c6c2538fa30f311ea627384e31cb114fe29f87a902e51ef669b81b91a350a7e26f829e8e971d2c71c8d430e971d2c60881b91b311d2e0db81b518311ad63a586b51a4e06dc697474b9a2e350c0de8d4c8d6b06cc8e4451d88fa0582254c4c908fa058a094c17f0016007c047812888bf34241e28d0288573354669860b19a109967568483186d0236254892c80230044215406d8ca2117a008c8510ed2004428e808d04ca01b400c814b003e030c43f8fb30e0210c2132c51d011a0994008442b8856214404680110a3a02b43b489148a3b4784428442b8a3a0044347842b09e21c2228ec01108562144046814b10fe148c293801f0a3a145400c83af018602dc63386250c72299c0d690f711aa45c4464442ba1862142046c08d10de10ac8f088868857213446b842a8adb0904121845a88572134046842b10dd128e2b6890888571b048ec84e30ed242fc29380110d1e145433984f106720cec2158477090630dc38486250c3e0e742514011911e1bec3de8011111e023443f88f110b20c2446888a311be040c37e88ff0ed2245435a874b0f8a446437c892890b3004404688f1111e19fc291851d1f621be430347bd8022216404687bd11e1220637c888a90b31bec44747bda3ba223a161c1bd17e5004642c888f00221be416147858fda1ce406642c38de213c42188019003e030c43f808d0a4614542ee87850cfe1b041618c930f7a229448b84cf11c51ef6440846b07620b943de4881913e170c45447858a2a148c2ee88ed11ee226c47980b70b86324a008c88f10b213c4046833900220cec00c86f9086247743c288eb093e479243cc49f07450b0e05b82c290b31da4428c08d10dd1e16278837708660234479887f003e006446380c520623d1a3b4c6c1067a10f40928fc48d9f04ac360830b0e2d10ae095801f00320c2c8b7408d811a10aa254c6511241128e19c887d10f2224c440865106823862236c4c702890aee6008850811b0aec380808c8577222c43f86cf05760ebc24884a90232052c046833b003e006477087e10fc61f9406487810f76030c3b480b707620d6c7e38ed70dee1a2c63380fb08da128c44984330a5a3b6432888808d9f12a4443469b9102194444945e192461944498456d8ca22442254c70301190b0e05c88988577213446b808d8ada21dc43f808d110e0464175915905b21bd4449408d89520b0c215808d05761a6c36791a51d4e1bd444f88a50a46149c28a91d7115219cc2ee88a10ca21782367c08d0d36126c16182bb06720cec27f913d07391a6e254856d23b6228a254c56d085621dc43f8785016e3594064879102320bac8ac80ad05b21a6c25480990d9d1e1643382bb10ee0234215856d05ce0a6433d831b0f2a1eec4268785217e24b4459882f090e479a3c2c29909ba3b940b686e122a11da677b88668adb15b443b88b510fd15b621588770586023426882d90d6e0ce48b1856d0fc6192c3288781114e1b4449185bd10b10b0e43f8877011a10ac44e8785092213e43f087e301921e043b484971102133416188b5981619e23c2c78501192276046889d0f0b1e1444348b38cf60ce48d387950f764554417864b114e248244ec42b10ee227443346798cf22132453c4972055227644b879914d63b8244bc29905ce0c6a3b4c68b221a475407d876910991e1619c80110676006424d842923c91b3e19c833d11ca236c80188be88570aec447408d8f0a02ec0464369914609960568914817703dc27083390cde116a046c6cf04ca023421588770f0a02ec15d859506720da44868923122e0d0470b858111690da63678265011a10ac43b878501760aec2ca887f06d217bc46583390af6385c4668341119d0da615d842b0b2a0da42bd90311c390da6215890b1212241c71487e10f8621fc7ff82ad0a46007c28e801903ba232c30382e92232358c709889d061a06b2046c87f10ee1b3c3c280bb15ea023485f89211f86))) (q (q (ReplayFast.packedGroup 6 0xcf4410484b9de2212a637cde71aea082464243c985de0f22402c43b1009317e174915c987f1a0c15286ae94df10ec537865681af035c1484c39898205a2602c2ed06312fce06b828e97cf13fc6b54b8188363ac206bc48501ae45ea58dcf2b0c292ab64da8a95a2ee263a549c5d920ed2a46176880c951f0434186868b1e9e08f4149478b861a1e2a546c4db08363c6253fc68b0d820c24734478b821a1e2c3d64a7d8d160c344714a798d7e3d42471c8e30ddd29de63c8c391acd29b66588cd103722f8a303c51b0c0d295630180c684c3372c6aa82611bb9285605c905a8c0f14843034a118b863e32505c2991d8128160ca8eff08a5238e35c87088b770ee42dd428d8d0e0a3228fc51f0a4a181a46fcf7f163522be26184c505a11426248850890d321a427b48a78972130c1f648a5849a1aba162c2c522a922561768195052e20343c887990ef629ac77f84f49043105c00840a9815241723c5c22b0d823f823bac67f0ddd1c7e1ef81fc8cb70cbc66445099d7613e2245c1b3180908066ba82011909103e25d82d4864f19ec7be411188e611d42b840e381c6044217dc33b067a103c00842dd84623aca143c4d30915086621d919c842b348415c8d2483970a1c13d864920d5066e1a083ca82cf1c7c32d41518a1e3d520a6c021066504be17f8ccb05fe04bc655832d19ca05340108950829b06f40d781bb19f632cc8458be6825f0bfc0978cfd06220ab40a68cef02a2077c0f58cc1232a30fc0408d0122061b244104151829a1c0410c414d85fe0ccc17f8cef025e33f418882ad029a0924680414d8d920b743c58775048e08ec64d822919b904be17f812f029a32ac0f381f12325053638082ff029a33ec2a086fd05fe165c53686891f61053617f812f029a0cb4665414d99ca0ccc0de81ca825f0bfc5c086f70d821c042f1814d0b5e04bc1f08cf8829b0bfc0a88cab0dee1c04660814d0b5222945f985df19f6143c2a5860719ee059c65981b302e61d4467c8509081231920b3c2ff0d820bec8a7414d85fe1b040a6415185fe1c0437b86c10a9a229c2ef8cc10b5205365338cff12d2080c8a78cb281f70494169409385ee0542010c327065a1c0c37b81cb152200840b3896712c2255433d809319c633ac36490e681271bdc4b3832d064e00840b38955109e46fc10a89630396024c2e1814912b9024e67e825f196d008654886f70e0600844a9896112ce24d44aa913322c500864a98327042a0cb438186f70dfa072c548809307fa131c25c8cbf0042281426384b9222e050c5058aac80432a4438180fb15260bdc88b802081f7124427c87ed0e72420c6b94093997e1a2c6c385e70dbe28c41178a55052203ec087814d0336024c4b1419b818e235483a80c10c06021446f40938bce066c44a8a0f142216d40ee8c210126445c505419b816a31946318c6b05ee22bc54c8a8f0d92170c2da81dd18de2a3400582451f250536345825914fe29f4541819b14063b8461084d111c604643f087e70b8629e4064881714ee053430980af142929562f3906d0ad606a400980191c6e284453f8a7d1506280c7708c2109a2238c3f385c314f2205c53b8613142b390c2bd8a749423285454a8a11016a317a50ac5e7151e317c05a9087142a283c8b187e71842205c5058e4314a9317e6328c630562317a547ca991526281426880b511c63654547809911be180a518ca31051132fe40f8a67045628c62b58a3095231bf44b241678d1604340b3829094ab284452a861282cf3c9c836816683970cb40f681cb04ae078c0f785bd0dfa1bdc381832715222594556c0e7155a259c73880f712bd2ab60738ab90d6e3ddc07b8ab49523039c556919315322a4c73880f715212ab68c98a968397078c0f785bd0dfa1c0c19382150396179c5568245027d2ab616687cf152a2a4c6108a9683970c9c37b86fd0a92072c0f78f33027d072e35e86410ddd061e06b908e80431bdc193868f065a08545c08aad19fa07b40f781e3186200846558c3f198232fc67d8533030e020423a868b0dc61d4473e8cff0f3e072c6594aad8dee1c0c10a8311155a259c2e1895c955b053c5564cbf9d2a00842a48ce519f61a446804b17849e3ae40a18015162d32f605e87c6946f07848124a31834e06a43458d888f9f433465f8cdb056232f20a8c0b5023205443e78ee0916b08f409f47a3846619223c2cd99037634ba22ac4d11f4a27620ecc7851c51075e29b8eaf0f461722097c1d91faa075c09784c882bb115445a815d05e60be451b415d82ba28c2767ce771ceb39d476744b383ae12cc0ec4ecf852e2692761c40d02d13ad62748e3a801b047c7988f75001922fe18588be9d5f14dc01883469d13023c0624e7792b239d44b24e698c4e1bba70fc1ed1581169e29981bf1c3d072e2d382030395089e04081b1044d3936429840e9c7313941f84e3189320d8a70ec2730909117e22f8c409c333f3c7f8848913f1384e2ac8eb499b732fc66d4d4d9a9a301a1ecc3d90d9535366a68d5e9ac724f417489389aa7017c8104d4d837e3472470c8e117a134de29c8e890b8d30ce21f843b1865346e21f843b2109325e1568e6498671b5c3394bd997b22f4a5b8cb7101962d32405c80b12d52f665ec86911775167e1cd859e97ab1b245ea4c0b897a10ec25a8f8b0e860e341f84bf38b52) (ReplayFast.packedGroup 6 0xbfc15d827f054e25244fc80ad13ba0cbc511427f8576283c13f8ffc941f0cac4b0898d12922fb44d0436594ca2cf40568b4285fb389450742bb86ca0bf41808d51057522d60b58d811d16120423e84771d1e0bf47928cb3235602847ea42bb82d63a2c17e90131e4a1b0437e90cf0e020cb400f823b1b0222d47988eaf227a0aea1b2c2a306c91f26248870114ce27fc2f3857d21ea40da1b2cb09134e2c244a786fd0ee20d9455d8a830f922ac21b2c6fd052a264c500867b06c92c261548b0897db065417c80b51a8e425463d445389a23fac2294b099612259449a895312aa0ebc5f64b09824a433c11e903f161225fc49d89a5133602d41d78f65013222d2584c4d1065e0c4487f8e190e0213d43f087e501921eec229894d15df3cec4c8445388a62ade0a789de803f007c009800b00361162531cab714c62c245778beb865a2faa5f6c2f9025d2fae17c81951a8d1dc63b88a2297cb2f945f686c917d511667929136832f09040cb84589feb0fac38883ec9fe343d427a4a5d8c0229727e1d1d10ddd3d4e7e9899280db25544d3857d00d934ce12f8fec9077041441d4d198172034a601c6a918012fd60c0817b04a11a8635086a9090a00cc6018d331a3206e45fa4d418c16370a294c1810a2e05ec294867304a129de56984c8851b29dc6a0422f845e0a3277ac511031e17448624eefa016269232dc7dd1f850996196865a823709947a9863c81bb046c06e4ecf88823fc26e4c52f1d9d2bfe1f38afe9423135c5084b179ffa2c5a0e5c1cb2155075e1e281d6919306c44644d51a12a06940858ef4844306a414440dd8442037265fc4bb1ddd329e17382e912fd2c8e6538dbb088a3722425c489164520ce2228ccc8fff11146a846b5a11a1ad21d3c17f1fba0e9a26fc4d109bd1f161848cbe8ecb17bc3e2458189ce212a26fc7ff2031070e14d84930b0201bc419876503850d6626f83589cef39dc4ac402980523fd2814d0292285387610989848f4340c450041419c3a27fa00cc11f0f4200640a047a1823e05043d08009002e01547ae505d816a318282dc6510bd540a68148814a08b2f8c66881bf19513d4e7a99012a08319444ed503b8426264270ec94b000e27f213ac2751c3912a62698e448123047c360830b04ca12a40488edca063278c056894ea057186417d502197c633341bc8cd09cef01bc4dd47db8fb639da697cd2f127d407626e816d1d0611dc2804f2d89ba05b4796850098b7316c64a43898a660e242d34c5b8196316a621cc43019631da2cdc3770b35400e0f38ac09cab079c72a4ecb8142393c09b901c84f309dc13c443587c610d20f4c1e91d953fc6274812109911f2624887c89fd3380461383791bf13f86273916c9fbf13a4860434b89ce0d2a765c0891d953f662748fcb9f9604fa7eac16b027d3f3e08f90d49ef73dec6a24fcb828e047c0b84fc78a8e16662cc90aa9f87425453bd09714ed3ace6948c13037e369a2ccc565211201942cc46218c423aca7d9c20d0b4606727d2c37708693ace2af8eb28ff3015c3fc4f7b9ef634a274bc4b91d2d3dae25c8f6a9f4312ec7d0459980c616626f1d0251bc53e8e77390249f3f139c5118de39afe38da6a6cb93176e09745d74d3b807244b268ecd5d1afa080c7024555a3561552614cd1d1852378c0d78d3a9a6b017c80b420184023552614cd1d036e06cc69a4bf99a9a30a40d981b917f128b62318a2c985334ec61481b11abd3e4e8828421205934766af8d1d037a35527c6c1330b623d1a7bfc3c5068d3dee0d88c128ec71d8c6234f7590b2216c0ee4f5f88ae3e2a7aecf311cbd3d5679881689e8f04ec7ef8efe9e7b04dc42846478596191c11c4f2b871a0d8a740c7f1051d06762ae819c8187030c740805d01853c660ad817080071e7c001407780b200e403b442f86ee10ba789c5570aba357a786c53920c6444a1b0c37706c117d62ae85f520f53bfe09d813309913b6601c91b29daf16d476b472b9db21cac8304efd89ce3bc276cc02f1d193b5e0f08fd89da300f484e462b8c56471213cc27909090e263ad87b71d9d01de8d9807707120e648374ecf8c1641f2167c1df011e0b3a1a3c031068d3a4e2af8f10868f3a4c1a34ec1a36a1d4257fc54b1ef51006200848495bb2bfc56e819515413aee1bb842c9d67102472e4eaf80721c1a754cea9016a424a754ca4701722892712d0fd156d2c1658280ad1611362603789d09a5f26f405689c6835716bc56981ab03b9349630a857d0041348652285c31499346e5698ea899ff27744a480ad13f1339672b8ce4940b0a6c5024cfd90fe26ba393c02b00e21c9c2d347639826032c63c419d833a1d8c2f94197986a1fda082c197020933ee505896899ef45dc4b4426b85321422082c10504d533be4cc834113351a5e33d82990d2d33ae17689808bd70a7477e85ea99cb3fa416944a785d6129a0cfc1b1033d33761888ece9197002c4654929865a24a266dc68b2381169e01585a699830f1475747a38d861e8a619c5491865150e2a18d1a90b3004c42c4329808a0ca22fdc4210bf532de2fe85f90c02004429543918a1e0e42659cf251c4932ae0dc8f5e993705f48df4a2194423182343c68d08fe1a1c7ae4a5b82561b043d6840d14cd262e4c58a2b0172296a14fc231024d03e607c829e880f101c24248218676)) (q (ReplayFast.packedGroup 6 0xc7a0a7c65109aa139c725878104c9048624881030e761f8c3c084d100420c041048283029e1adc07b82830e0201b41818d870d1602ac2738859028e450426281210dde0cc471b837b03e607e42de85cf0d96192c61a903308b611dc553833907ba336c74c82df20ca43aa141c43b0e020c0c0368125219e1b041418e1510b6299c3b481d101ea16042878236841300840c480210602040c05583af04121adc4a384910e761f8c3c08e4b09a2139c328826584ca094a104c1030d1e0084180820884cb111c36580e7067e16f42df410384ca040c1888701156d0996511810300420c0438089f7136a263c049894a82070084181810306020a6c1518265129e264c4f180930f9226e2151c0210606040c2be806d06660a6c347830119fe124439d87e7102e349430985c30bce250c4c38a67012626b214dc06d00420c0c88b84c70d161bbc2f381030afa02ac09f8a231462090426084e7113a07ec2de860f103629ac14d8ee113f50a6e055813f01ce01b40108303222e131c34586ef0bce040c2be8a231462090426084e7113a07ec2de860f1026392c12980f70afa0a8c4f7424b8fd63cea0a6c19b21a61122010c7030041040e036814c80431bf40108f1b02050526055832d207d040e01081490206092c4d2414981ee01b427784e30876049486786c105fe385442d900d046608c432681d11082204422c8671208644a2081c0211e36040c4d081030042252467f80ab01ee08b40cc89b313a23bdc3a487bb09262582081c10309220084271806d1276269c1d7873b12fe1f840648fd3132a0bfc70a8a370d89040e081894f09a20cac380894a820712440108311075e03dc87f87010e9a040c22984d11052254a010c2a913f20aa40368529065e05ac0a483050e0238846c08edd0666401c23b847d0902042c0108e7d00e6279481a84312212167414d8d571be206e4611432f855238644fd89ef13422524328898d1e761d243dd8f0f12c10cb62ea8fa0855301b42948e1906220aa40b58149023e0c143808e21200e05946c0833308ee11f40108e7d065a05ac03683330042047c0b28d81200e05244d2888f1322065445a9035136e0bcc2188d60865b085419689a71b1627fa196cab708a615f4433897f133e1d9481a899c85530aa44a682a91c321f5427a87e101922bbc4d242a985520ebc4a782a91c321cec3f287bb075e24ec4a386511e1e24d2154c2a9129e269c4fa87ef13250aa670c873b0fda1ce43f080c909a21c04154893b12960cae6c5893485530aa44bf899f1ae6434c73842a9a0120c4451187010552114c01043278b860f6481b43239a360772190c8af1fea0b3218fcfd313190bd61698f4e85370a6c4d042d394ce41b43d642bb958a3f4a154c06d0d890a8e24884d11fe10a2e360812d05a50a0e17f86c1003d09fe0db8cb0842b133c26689da80db1bdc380806c838706540e14209936e053e1d7893c80db0aa4381814f00da05240b5830104fe36041048a97116e22e45438a8105e60c1467c900705163b72104c06d029e0c0413f8323065a26dc4d28eef041226420a7c703042a01b40b5830104fe053c0108a8915322a0c17983051995053e10a806d02920c440a7806d042a15f478d8301052a269c4fd89f5099a0c9a10ac70300da3c6c10a8301052a25544b0869912bd0856381806d02920c4455b831100da0c040a4827f1e363864141816b1b0215f478d816b06460cb48038edd1c4e1c1c23b8481054608546df91090b3908560b583231c4e120c76e9007065a047c18090010dde326c25c86bd14f2050c11c8247107e085469542a39832305c89e90e1051740d42184283932a114c4d9406d854601b20a7c14f167d099653280ad167901b603689a50e0601b413f824b940226dc4a6917313f101b6381806d13460a544d389a1092213e43f287e712aa1eec40b857d05161854364826480db1c0c14a806d1292252c49a894f0afa0aea036c06d01ee09fc14a83110506092c3a6807906420cac1d789b312c2362417a8c14850733fc33d84910206134487384531efa192c4b18e9d2101040e248882b137101b625d806d0e0627e2036c1031276040c25d80ad13460a544d3899f065e266c036874d105a039c87d41038976040c3818948820702b438f82f5020619ec14a832f1b02237c073831f086e12347fd87a113f6259c4ff84e701563a9c88b857d13ae1314037846f0506106c4f6431f93e227bc4af89db0afa3a9c03c859d204e0c7a46fc0ad0e3e19ec14a874d0f42276c48e882e8e3f19ec13f82950e3e28fc5208a43147a05bc7f380e70e9a28bc51d471f815a09fc14a89b9136226cc4d68ffb02de039c3a644bb84fe12ec3ea84f11c3213d43f080c9136e269477b894c897709fc14a84f11c3212ec4d189a70e761f943dd806d133d12ee33d84bb0e3e20ac4a7471f9056251c34cc4d10cf619447f644bb89761cec3f287bb105e237c34c44bb953212ec58f431f985e0c7c60c44bb892215f478384f8841306546a387dd212e42546b48db5041231ea15dc4d1064d07c626284bb07da07c41f5427f8dee1c0c13f42a787ba1c7a13fc27f0576221c45a427f85fe0aa4151827f09ce0aec17e827f09ce138c25c82bb229e0a543808a63054e299451a8a5914be298433d848d0afa170c78142a7815a2c145f58ae684ff) (ReplayFast.packedGroup 6 0x2340f2801100420c0489e87888603079448188fd11f20af448041178dfe02360bc81e500220cf4010808d060a045c482890311fa23ec32888a911f21f4c18041f983ca410448c411782f2224c180831f060a023408b89db0ca21244008873b020e1f8c46d878109da3e9c476411786020c7c0bc8011067a0c448de869b011a07e424884f50fca1eec3f18781022e455419388a911de299c46e432791d6299c46c431186220c0218fc1e502f20084384808d03ca249424481791266004419e873b0fda1ce41888821237a02bc4878e9111710c463008010860b004419d8e47060107e60bc84cd09a2249a046c1e502f2008438481f901190c0e20e8052811b07940bc89211256023429385150ce6004419c833d122a0c043e988a1121623941a08dbc860307940bc82f980421c2216fc17903ca178449742c589fe341211cc11f02da3dc20bcc6b9087a0cf427484c9022642fc86186f50dee014c162817904710b164268861058a1f840648fd30e46239a162c1e51dc238a4492423983ca0da4495406d8022149c19d8515170201b473041fb98360de46dd41f980220cec72341e583ca182444041e583f2052c0f286c70cf107960fc802110ee222c44986fb110e20d43f687e70f36205c33f81fb03ca21ba0fdc769186e44ec43e41f9804221dc44580530a46145442686f1112607e443e85dd0b8607ec6ea82d923c221ba0fdc893111621dc42681f910fa170c28a85230bba05c443088d5016a31aa0fcc0ab02d6221c253877110dd05e62ed80ab02f107968c6886082f3139c1e7416f83f2014a0b5c01106720cf48cf412f842a13da090c1e5059900860108052823707ec029410789220b148b1405390aa046c4be810712de04bc0b7805312ea122471487e30fca1e043dd812112f61944276915512da20944b5412182de014c4ba8e290fce205c3f6879b023625f4083896f025e19fc090896b02d60b644b6830b0c7a1be44598fb112f223042f385b508fa3cbc4b984e7096505ae083896f180a25a2090c16f00a625d471487ed0f36215408d897d020e25bc097882505be25b2029c05308ae25ea029c4e3023625f4083896f02de1a3c8b187ed0f3604844b5880b234e0c6c4b682e500a608b2090c107025e05bc2788120823704bc08f816f09d21ae408d897508761bc4379897b12f2124427c87e7102e05ac36d85bd0bca18541a9857b12e105ae08d866f12e9046e0b5816f09e204bc08384e902363f2c04c8e290fca1eec24484cd12de365405786f112f6455478e896a82d705bc278812f020e13a408d8fcb013238a43f38817099a1ae44b7811f0c961b6c37886f30b7a25ec4bc86151b2a308434880af0bce14241728716823705bc71487ed0f3604bc35c84e9020e25bc27880e70cb2192c36d86f10de616f44bd89791842179c53e8cfb12d5041e08386f712f9041e0b784d1025e05ac1808e21060a25ac24181071dba046c7a0896d0f9e08e435e86431e361bbc37e89751f3225ec3288cb90cf634cc680412f860606240bc897b126e0c0c0b783af062225bc097896b05f225a2188c32d12d50c0e4b68179126e05bc4bd809312d105e60b7845712ea38a43f6879b0f0605e41818a19142e2a444a8430382de115c42b897482f31e0c0bc816f08ae25d471487ed0f361bc44be82df85b233da0bcc18912d905d60ba817904c5085e24484cd064d05be4bb91cb042e25bc37d82df060605bc32884d5126e0c44366896c8623085c4b789770df60b7c49b831f060725dc37d897a85bf1374181811f02da3b7c0a1880b01ce25ec8e5816f04a63fec3528abf05af210c27642178e0625da0ccc64b0d922c6a090c10d12de047c271843b01ee04040a381990c96230c74e8e9b07860ce4766804508ea0b5c35c8121061a1afc4be88c111963d9c7b9802306b2017c16f82930476254410b8d2b12da0b6417491cd182506664b783111186047c07b84e3028e0b5c21d8ecd0d7206644be431192de19bc4be82d7033306644bb421b9fc63b14296419989a2458c3f18781100625b20b7c975065e3c240b686ff02de0c4450f832f1e12286c8e586c709fe066419585e304350cae50d834d1ba506662de85c3143a0d34195819882df0cbc0b78f08865f0ddc188893702da0cba188c31112de05bc7848377065f39ec07b8dd3027e0f7c428432d8eb225a2188c311063f0c7c4b4432b826e0fba18fc759031225aa188d1cb12da084c4b4430382da0c2c08d42ff815619da154c2a915e6180451642a9816a29a405c8a5c85471384335429b80ca09e2141cdbf1a823702132c4ff11c908261da83f0832f090c0cb414f896e38f2090c6bd163902a629b8f7e80431bdc010406d9682235452a40218e061bf40368021060202a44a64103814a4442054c6fd015201b44fc40a980da02a437e8a0081531bf4010806d031226dc41a87e101923f4c4c8406d80da27ec0108301020601b41d7894e80db01b43478021060233fc010870100da040c24884d1075e1cec3f1878101520c041888ab7128624f42e186b70d96192c32883ad128d02a60c4802080db040c0108121050610ec181868b0156139c036810101ee21648a083590dde2c74198889d03e607e405485cf14620b7c19c856c82430084090830112920084081812103121a3c70c80ab136627bc35b814f0e8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c37a89f70042271407889df0fd21f943dd84e90d72222437886db13fa192c248865922aa27c402989a281e305044a586f513ee13a435c811f111212b405d85d5087a192c073865913e2086415180f501e211441da83b706d2170422d821a8763192c244848f13e230244e940a7823e029c8e743158282252c08f83150762133635c80fd81ee19bc07e8ee91de50ec601083150282252c4e289ff05b226d487f845702da1c2218ac9f10282252c18a89ff076205b44fb8e290fda1e6c35c8595099a004c00d865f136a008437889fd138a263c17486b312c5197e18584588b2b05044a584e9023e180a266c141129600844e283b102da27dc71487ed0f36133408f8889131e16547ec80991b2a02bc270830d1346282c37889fc8b2b00840a0894b138a263c1d8816d13ee38a43f6879b0d72047c44486f113fa282c4d1830d1ed22a3c83684e0876305044a584e9023e22240bc85e31f9e050c4ef86f50132010426989f7238e13e218ac021138a0b644da81db804227140c489a3131e0bb44f8831513fa076c3288696862b00844e281891346263c37d89f71c521fb43cd8a9112c50506010814113ee0ec44ff89c5131e0c5416c89b50312268c3ac86fb13f90c564c780b5138a0bc41d889ff062a19e44fe82990426197a18ac3151f761e4408c80c9136a43e42ca467982821bec4fb465f8b2a26d2046c2f1016a023418c414180420ec44ff84f1029627140b8814108ae27c471487e10192129c4da818922490ec635c84e9076219b42e586da87630ec437a89f6876319e432f85a90bce008437889fd138a1ae444483b113d218141ec898f08de3d843ac89a28cbf19e42f384e90d72222436d86f50cbe27dc1ec83b113d119e601086f113fa271434089b514ce19e44d146818de227f437a917913ed19e63ac898e8cef1fa4332c7ed0f362a52055c4e90cca38ea029c0ab00a516062c080528243048402942a38546014a008c01100a519c642f805283e307c402941498292014a335cff700a50a9e1538052803f007c029445988b2014a32ecef500a5149e29380528c9b3e7c02946439bc6014a307cf7500a5137e26f8052896712cc0294603a01a014a2f1d11700a5124e24980528bc33e4402945df9446014a2edc85b00a503f607e805286f70dec02945d9a2ae014a2ebcd8100a5175681f80528ba739bc02943398672014a2e7c5cf00a517362e6805283db07b4029418d831a014a0f5c1eb00a507be0f78052814b029402941e783ce014a0efc1df00a5078e0f1805283c3078402941d183a2014a0e9c1d300a50286050805283fb07f402941f783ee014a2e8c5d900a5172e2eb80528b7f1744029418f831e014a0f9c1f300a5073e0e78052895b12b4029443d8bb6014a055c11f0d72235c21d84e90d163da4186810d1d8640fc05585db095a0edc21e84510b810bfe17f80528b2b06244d1458189d235fa2b6c4a30d5d11ce239848108fe2fca001c7610005155609e8d9e820716d419940118022040a295c011206911660088458874f00441d3452780223b2a291c0110aa90d2e008834a8a2b00447404509802246aa27cc0111eb913860088f5489bf004467244bb80221a1a259c01115250036008800c8947004434044938022172a237c0110d29116e0088f3088a70044659443d802233d211bc011046d108e0089180883b00443f843d98022180a1e7c0110cb90eb6008882286d3004475e435980222b2a1a9c0111d310cf60088e4e8677004472b4339802238b2199c0110a55008e0088022829b1e3c725814c8517004414543319b36371c0db8d4e865f268c58085c315f504b6008847d00ba04b47338022865b004424291ab02ae3922195c67f0e11029e05180a7064f00447988e26863f07ac5604305971a1322180c5d300a50bee345817d03020c34086829285bf1b0485a42c5826e07d20fcc5250a2e14041f18ad483eb2f5c02941e583ea014a0d6c011035a004c02f8f5c82f335fc029416ba30a014a0a9c4dd02da401208bc50f205d02363c88799019229ac8cc815280db00440bf8fdc802301b4449801123ae221c046801109c63b9486f84870672045c36088c310de192c16c84de822f008443b408d804221dc010801123ae02340b88007109902ee0558052811b0794036893300220ce419e90df23ae121c49584d11186192c01089030e761f8c3c0880311ea049436088d680db02ec008c08d002201b408b84232055045e0368053011a14540bc85230bba02ac0b5406d811a0794008811700da165420f877f05f61b9c80e406d80da05e40f28117011a227c29385150ce600443c481f9058a243448789110b86128c8f08e0d05b223aa162c08d113e045c0bc81e503f20ce48f082df1266249c498857b06820b1470b42df80da079419c830105b20b7c2e18e071bf60d0449242df8a4e079428a81790ce60ce449182df0f650c060f288f311ea0af447741f98a2a0234008878900da149c0f281790ce6246c0fc8919122e241c2bd8e0b05b24784476406d82f201b4010890480db008403681e523be240a036c08d060201b4182889f062317540294305804223ea036c08d0a4e079428a81790ce60044291833b060a01b444f816b17021c0c2ef87110dce07bc31e8dad1b6e35bc15888e6860b0c04046870311f50c0628a83bf022e) (ReplayFast.packedGroup 6 0xa421d8f8b017600a401080050d8e10ec7c584bd08f612d42388c0b07e219c4212831f049a1dca18fc3eb0051071e014802108763e2c25e84b5063e071a2a8c4c1006b12d40a24005800a00a421d824d00690fae21d8034800b00a4002822588763e2c26082470ba9001601480050876090401acf8b09821752002c029006a10ec7c584c1097e0084256822517422e8c5cf8bab03ce0012112c43b1f1612fc25684c108f611c470f81eb03be2f0c5d98c0b11ee0b543578bd905662c8201ac5bd0069071e338821c806b008425f84b50db610ec0148f8b097a11ec23880bb18160fc433886af084a1c22014c4c1097e0fac0148247049a09040108035038e08945d08ba517462e7c7ac89e3078a2d542c1800591ee0b541598b0f15320b8414b80050f0d0cd657a8b50838f00d40148247174212fc0148241049a12d436d817b087e0ce412381c708f611f41478021066a163435d4335804211ec23886af0d75071e25f8029049a12d436d817b087e0ce423c84710aca071a112c035044a154447b42258052090419a8259006a063c12683eb175a2e8c5cf8bab0c7e0acc1dd822516aa1c64040876d039a2e9c2d08ad4866b171c19a88f68b8f00d42a8c1e717550cd60148247048200d4054847908e242ac0e3ced1074502a65d18b9f097e13040e282d50566468c4ca4035831e00840148241049a091c1f5837702f6130425f847b08fa12d40f581df03da23dc16a86db006a02a4147808317862eec5d98b63172e0acc12e8af7150a23840da839b169902a62b286232165020e0418bbd01522d6a041c47b08fa0a3c04181c70d9214ec0548b57066a2d4a29dcbb1172a0cd6159825d15f1071e5e780a916cd020e5ac80a9177100d6014824d097e12d40f686db098209040ef82d511ee07ac12383eb06ee071c0418034838f11e423883a300520164780408388f611c4357808302ee02a45b38b5716b22d843b882b30d222c820bbc47b08fa0a3c23886af179e2ee45d88b95179a1b2412e86911619020e23d84710d5e2ef45e38bb717822d6c5c983c50d2206dc55740358052091c5dd824117662e5c12e847b08fa0a3c12684710d5e2f645e9874d150d00a626084b500522e8c0f581468053008429d8249006a090c26084bf12261e640e388f705aa2e845ba8b9f168a0acc4d48957052e1e9c0144035898212d401a83bb028d00d626084b5006a1f2447b403586ee14ec2a885c7007a090c0bd844102ee244c0e388f116ea2e945cf8bab16d2036c01a83350566020c881876b0e2601343c447a7800a1cf22e3c021177a2e8c5e181eb214e14dc5ad88f7078a33042d287a7100223fc2e347c98f32051a3d9c02112b114ee3d0853b17591e860f589128a77244c3cc88f706ee2e940108b7511461e9c400853b1746130425f84b507761b6c5d586c90b4a1e942e28ba70d1e18245ce81428f330fac38d47898142008a3c1c771078a1dfe5e786c917791dc65ad86c916cd02a604080a887d70fac212842702f6130425e843f08f612d4238802101760fcc21e84b30baa091c12687710ee71abc38447718b1a1c221f5c4bd096a0fac1dd83ec858707041614769826e095a094ce2b0252116a3b2c7f900e51d365dd81b7172d010e0238043027d1d2669d912d007a046a38fc42302a51c5e1898db08e07025480f81e48d27031c349419b88923ce40cd46fda2c61bde3e68a0a8adb2fd42b646cd9ab2079233bc0372271040e0be867681ff05fc08140dd81fe0372362c13b1f19149e052852689bf3c9426f46998d3207ca164c0950591103e25c840e8d7f047c0b68e2e8d771f6c66e89c68d370ac41598d8c8d3318c408d446388c628b234ac1010045118e23190b688d3394423489388d0f00844e3468595162aa416c8a9a8c8319047994681972e2e643648b928ccb12fc25e866517aa2f02143c34123420a1a0c8c2a3032119e607980ef0045142e11582aa844703bc079806c800b1e7c3b98223044a001428581cc8cef021402f80228ccb2f4c26441038abe040a201c4910d2243a481b43bd88060ef232fcd990c16367230ec785037e349a2cac68509650f861f0880e8b0b1a2c149432b86563ec2247c0f508760eb427c80610a1103ee35d80fa87630c2c3708a76862b14bc2ac81b90b090a8e63f80cb1895086e29b8ec88433116c0b041db8ae20cca0a0c24d0486049a078c61d08c9014e18a8021138a014c4ff80f109ba27dc0a089b50cca20d20a0c0f109c6014c0ed89fe81e3050407889f68283014c4ff8021138a05044a5816d02a61bec76f80e713fa268c14c8ffb158503c6078821b134606244da8021138a263c17482188437014c01089c513fe0c544c78c050f3229ac41a42198042271402989ff09a20c547da83b122b903c64ef8021138a0c543f487ed0f3603c44d18c05131d03c601089c513be1fa43f6879b0282252c18a80f114b62ab2078c14112960c3408688c109e20c5425f821b1ed1014e01089c50282252c08f831511121ae427486f513ee03c44ef87e90fca1eec10c86f10db6014c4fe864b01ce12448aa8fd9134602940508011061a3da42708ec3043740045df4219862a05044a586f513ee00844e280f113be1fa43f6879b09d208644da863d03c6263c5d18c0514b6268a10cc3150dea27dc01089c501e219dc4ef40538282)) (q (ReplayFast.packedGroup 6 0x9437c86f30e0201440fe81510c3e3acc05282a882a31bfc09480250df21bcc380878700a236ac3c386ff0252009437c86f30e02014469485390c12168c0a8863b1d66304c8338f0d0ea20efc3da83891b4e0ddc2ab8ac9085905463798701041e01463048b150c4e46dc1a18e01184e322c70285a70ea21ed42d185570be602e42f840258de61be4028805902a241fc012405180a21bfc3808d45236e35720a8d08d211e1a2c287851b0ade0a1473484b9097e05440c3827905020944402867282a3016478091ad02a23bb2142c059050a09c413d824f04a23d5c2968672804b42340128a670d99014609486090f0e0b4c2ae81fd00720aa463c80511b550aa637c86f30dfe07f401081e50112188c09486090bf2180418f86df024a1e8c05d82fd05522dac7a38c6285530aa4754898b22e2280c05c8a0c8abb04a437f86090f0e189c37987010df246dc702805119150b4e16986ff0c6a1be43798021236e38040d9834285a707dc107c6331b4907de8248da6825304a42ae81930bf6083c0fe81e503ee0b4c7bd420f825215742fd819300421c3402a86f91cc618d41078c29023617644678f6905551c360c9863517f117ee0c986010bf51576094855d0c0241b42fdc62703fa40b47bd455d825215740fe81e503ee0b4c7bd82051d65157609480211cc61574107c6351d5e17ec5fc412982521e84010820f1cc615746ae85fb810a425474291651a6a17fc2618f688abb046c2ec8d5d212a3da44c4420f825218e43d081290c121e1c702820f009a168c0ce820b1bea0c94679420f8f4204a430487870aba405c0f083f71c0a17ec40488070e1a083c463455d8aba1e8409486090f0e046c74483f706861e9c3a887b51c0a17ee2d185fa8f4f14e4878906717b515760948343025218e402a87a10c121e1c70285a30aba3abc08d8c531d1243c41fb8ec08f43189c09445fb8aba17c22ecc6c114f10b4e3118f93205a40f4882863b0bf6163c3d0412983ca1764169906d02510b4e6a2909513120b4c53c8f688bb307f4757802103ca07143c381931a5214e409486f91b56304c464825905561aec2ec412983fa00840f286230c020c7c06390170d8222fc37c830b0012142c0948f4f0d7602ec5db86c480a301447d947a3861613821c4cd291b4e0e2460947a183ba0da461b4799826604ec8c447879c061e0c6d4421d804208723c1c0211cc51a461bb86d2891703dc7c541db88f6076a0dbc1b70915187630e869089172ff43c1848b17ed1e0e0df87bc8eff0ddc40c47739d3e456a3b8c10d1c4d1d7628b85250bba188a2dac4751f590eb60bc83ad0b691d363d183328e9330b470783791c21171e19e85c70cf11d1e7c58ea70e851cee0ee8e371ff11c7e6b1893e83b711e421f81da836f2ff40de81b68e3331a4636860b18d51c4e77c88028d2330947eb8bf68d0326cc4e182e9131919c61b486ee851f1a2c1474537806214dc1e28ea0862f139c18b466587fa3c820fbc08f010a07da2c2c41d0b0918de17283fd02b906ae0f981ab03f9188e0bd817f03c9129625284c88b8f028c8e740f589c6002407a85b4825b04b406f8eac825b1b041858ead025a3b722dac13f0286406c19e453b89ba0452230c4e90db50fa609d85e507d23d1a229c1b91a290fae1f58d3f0362303a1f5c1bf03662ffa1a1c6391a71035606a87350fce1fa20dbc1b703822fba19acd271cfe350a18fc6cd0b6a16a40f2431781760fca132c71f0471089605d8238843718f418584530252071e052813e82ef03dc2ea41198dfe014a054c4c10ff20cf2041c11909d613447de86b70fc21eac39d874708c100a601081eb087600143a1802903da087421d84bd096a0fcc4ed863911c22d7a014c1ed005209043d04029805207ac21d80050e8612f425a83f3170a09945e84029897a12d421d80050e8607ac1f984c1097e020c3fd88f705aa244c12686db015202040bb8749005105de2d28bbd17621dfc84c4029849a1fec47b8031078a05dc5a389e3178e00a40028651038e159431a8f10838f11ec23886af17820de459a40a9887600143a181c6810702a43d084bd096a10ec002874303d60fcc26084bf03be23dc16a824d0db6020c0e3cb5d16b62d5c3b882b3062d020e25f84c103be0b5447b847b08fa00a414784bd096a10ec002874307e61b6c04181c7177a14ec5dc41c788f611f41478031078a05dc6a68b06810712fc26081df05aa10ec0028743005223dc25a86db010602043c18681066a009c3bf8177038e2de45db41c7804e12d426081df11ee00141bc81770cca2efc5e286371d2502a63d084bd096a10ec002874303d60fcc25f824d0db600a4054824d087600143a184c1097e077c47b82d501060d0c1a081c702ee2d5c3b882b31631071e23d847d051e00145db8baf17260974677417781023a34394872f0f3e1ddc881821b05661b245da40a9849a01a4073847b08fa0a3c21d80050e862ef45d88bcf172a2ee40bb86c904ba15cc4f1875d160500a60f584c1096a41ca002c005044a00a2002c029009610ec7c5817b08f611f42388021038e0014752900301520e5418f824d04821abc1f58ba1051e1aea1f5c4c1088201640118707012d02a60148005200623dc21d8f8b02f610fc25983dd038e130423c8471074a15942ea847b08fa090414780a8800b) (ReplayFast.packedGroup 6 0xde400c400d89d2047c3018179001922be08f830d1e3a3da429584411d8522a647b8bc905622efa247cf4b0031058608f848f02c1228e0fe8ce103e5174e07381468b73093408d455b83da0fba0b5c4410a11007e08f814309720c2c16f801f02d5143621d811f0d8218f446b85b9093211d48a9836889331b047d8855b0a1a1b120c6c5eb023e02f42958679031a174c2ea91270235123e08f84e30932050c0a28085091d2286152910a86db0db400c41d38e76074c7a8489f8cde3e5c70d88c307ce3a8a449cf150031223e10e8ba29117126c00c408782a605b411c84dd0876125437086e5010e123a3ebc30b04c908de0e881cf046d171629a86c90fae1712444c17d0012004c02f84e0910f08e454680c690c7139c21d84bd0982001446991cf09fe218a118c23104a9054612082cc804300840a8471f80421c7a340c0210d0118de01086368d77008435d4881804239da43ec021236d0cae010832a865f0084197487780423f2a286c0210a19212e010884a90eb0084697487380423482438c0211d5121be0108adc90cf008478c48618042238a42fc02114f90576010815c90b700847824859804237fa42bc0211541215601088b090a3008443a484d804221c241fc02110e520ce0108b00905b008454e482b80422912412c0211649208e0108b269043008456c4819804226fa409c021148d204601089c0901f008457e480b80422ca2404c0211655201e0108b30900b0084596480380422cca3fec021140d1fee0108a9e8fe3008455147ef80422a923f5c02113791f6e01089c88fab00844e147d38042265a3e6c02113511f260108ae08f7b008453947b580422b6a3d5c02113051e9e0108a4a8f47008452447a1804228923c4c02114991df6010893e8e9f00845974171804205c2386c62307ce07d2384c24d028d1c0624f8e308da710ec0028742875b138c1d646938dce28c2342c3cf187d17061d08018860f13fc82e412b82560c1c3fe456f876613667d580188793309c61682af183d0a5e3178fe8835b0b9c0d641c78a8e0cca0d6c2991bb9041e0108ade816315342ee4019816226ac4c2810705d206b400c86ff13a213448a5915d090e122438441ad80321bcc4eb40198032014a058c01902320064083805301621be44ea416b838e0c9a00cc019035a0a5c1858265052e0064185816b13961364083898505da1b044e8826b0fd227543f386f10eea205c89d89d682d713640838019052e261445f8125025217540b6824513a205ac4eb84d1112a256a00cc01913550aae05785f2835b006416f88e8803313641e489d10df606b437a810700320b644eb41ad820e0a644ea401980320a5c1e489d10472054c05084dd023e0ab40d68211804223fa0d6cba31b260c8c12381e4803300842b782970792274437a84dd02da006411c815300821bec15682110c12041c62e8c3103de0eec3ae81ad18020aac66e86851b2515be14b83c9044a27421e4c3c9020e1364173826b13a90f2637889d7020e136417384d10add0a5e4a0810709b20a5c4e886fb13aa1d644c2429789b21704349829710521fbc26886d2852f041c26c83c9052e29d2369c45716711a4e2e0810709b20bbc1358b3b09a220a457145c1820e1364177826b0d2513664cc8211820e08442e08e1d09b11706369894102da1702369cedf128119d62e187868423275c37a85c10cea08444a0467593a219d43f68ee113ae1a4e37889d48ceb17043a7873901a20264010810702e225044eb8d6521da26aa2e0c02113a2182408f8f1d015e19d44eb86b90de213a47b489d50bce3b8461087ed0b7a1ce423080d10c9602647ec80e70da619642e090e3139d19d64c289d1020e20d43f6879b231a1362300c4b31ed5112e26a86510895041e01089ba81631bcc4eb87010d1e1bcc34989d101621afc3008c3708ea19d44cc91630fca1eec14c8107105e1c2632585b3139d1c0634786f30d26274452b80b10d7e28cc37e8a268d2727440a591710de61c0458183091f4e29fc3498ae48e0345c43ac8ae48d7f00847d387088ce7130c23045eb814a1e221ebc02109e205c2058c3d7016217ac527865114a2458c08387e314661e042768189147117ae01084e307ae02c407b81711f9602ec7fe842d14720b6467940b187ae02c44cc84d913a2458c3f6879b05b245dc4c244d9831226aa058c9d1023e27342689163020e1f8c3f6864b0ca21e3c3cd91a701622c4c27180f71186051c19f80990176391458840b1939e1b04185811f0876138c058881087af0f5c3be89cf128219440a9816d01ce094c7258edf105a45544cc43d78bd6049436088d701ee049426c853b2176050c1eb8f3c8bd71afc51c86bf01ee396c32582d90dfe294c2f58a088c3f1ae4230450b823e3da48718f1c85eb008445f850b05e917ee66b8833193100f601c803d03f907de0fb8d448bf304947d745f3823e13822f8c02114e22a0c16c8a72895b1ae4256458780420aaa2b7c2d910d11576178911c8aaf05ec0bf82fe861f0084187446d897211b2296c3ab1429146e05d85e3232e3e842a28f2a8873397408d429188f60a4421c43899b06361217ec3b7228d0b4e0f983e303c90aa60918096850b3d3c75c420f830209520a8c2e5059a0572094c11f0bc502ce29981b30b0d014609f80b30ba9009637f87870252))) (q (q (ReplayFast.packedGroup 6 0x1fd46be875303be444c1a14015802a00646138d5d1c0a473444089610416447200ac6350c7218c43c38627116a0a54304801506ee38147008f130a5e008402280bb03d633cc794876880433574613829519e6314c0658c8b064a37d412f819f12aa34e41fa8289032e1d0a00acc271aba380418a87f30fea1d843a987d9222634740ef8d38800b04fc00a803b0e0e04fc02180150076008421a81f5029e01e4667839b0732015c002862f08620be48e7867f0151001609f814f086a0084021801500f2016c667839b0732015c01d807300b207f40b78241000a063c3b2904303a2101202bce431e9a0be433f805680db0f6420b405b827e005401d81f520ae13e202bc6af0cce09344514043802a04fc12381f30086004c02d805703fa16bc0ee9025096a06242c3867f0d561212021c0151e0204fa00ac015198e28840fa813f01de091c07981f30cd601b40479025024a018425a836b0b0e19fc3558522802b2f8c14a80151442010c10a8cb1036a08841608cc504ba0c244aa4221827e07cc12080b0842b04fc02f81a5044609ec0584043827e0a540798a21004207d410a805f1d0a088c2e3816f008630c210ac13f144219ac1208cc5052a2f8c0798015004207d4658821504ba06d44aa82210d262f82110c08f20ea3c9c187885b0a2908566648cb1036a17c2021c13f0086090412680f301ee11b40fa831122b6085433f867d1e3e124c00c85892041085609f8043048209342a880f7002a288421a81f5029e0854250862f198e1aec7b0847309261a342ff848502be031a10ac13f01ee03cc188915b0086090412681f5042a1924249862f0469085623a847f226102c62079024808704fc0798015144200840fa81f3011e088c02f8e650582177c12885490086190428a86bb198d010e0f98a211cca0b0412885490df2228a00ac01502de010c0f94015827e03cc51081f5011e088c1938014808704fc07981f50086171c0948014808715340218021198e085435d80b120b216ac3ba4215827e03cc0218a21004207d43b880150446171c0b781f3186209041104043998e3e5451081f5027e03dc147816f03e60c441208f8b042a1aec3b88289008641b433c817909720ff210ac1f3049a08542c9888110710a3e09f80f301ee3e545108021086a039c0fa808f04460c9c02f8043048246bc3f788570ff639c437c87f0842b18bc0b74015998e010c7ca813f0aa2288402f80150482207c33540158d76005409f80f7048207cc32381fd0b7a07cc21a8a2100ba018402f867f0eea121432686a7093e300410a40439442017c7d1849a804307d409f90ed21aa3f3c263849d00860934120833d08c2079c123828f1442017c02e8020851f04fc24e804321aa131c1268461048e079c0fa833d21da09047e7805900ae0086147830f0042332a24ed0d5098e130427490ed035510d67b884c1024a1374263834903550f8e2c38f4886933dc409284c1047207d409f804304820cf412384350692331c510898900c201741f1848510b6126e665828902b910d621a849b00f110d626e85011ee213040fa8043067a1fe402a8059027e091c0928241047201e420f840590b63e54144887102ba31921a4c13f00863dc412381f5067a049412084c10472331c510806100ba017c1f1834909090f8e24e88310d750d2642d88b719950a5e2ac81b3201d083e284817083d3187c17c4039919e04cc09b813b007207a410785410c5207bc1dd80bb01421c4432b86d70e0a22cc8d890470b3a3f247578e40841f07bc5d141e9919e00e43148541027604dc09981ef077610141f18435065218ac1bb884b174634a46d1865706921b5c65140398072233c09d813702661f044558297041e02ec0f48d7c841f0f8c21a839903d223dc107429791561f0401c88cf027604cc14b88c907c6196c238849f02e2462442f87110d76161c6ba48c98e2235f2455c8cf03de37923e0c62f080b07bc6d24269802e3c5a01cc8cf027604cc0f783bb038a101401c826908e213f47578f1720ae01e40b88017093e0e6427087c10c3238fc37083e88f830be437382ff1c7e22ca134c40500f210140f788cf027604dc09982690c5e13fc5d1820f80720eec2f28765041e19fc17c420f8dae083c2e58368851b22cc32b4269880a00e4134839d08fe11e43b24269880a00e40f783bb04d207dc0e288cf027604cc1f387c10a9617943b283690d163abc14688aa880b233c14b81ef077609a40fb81c5027604dc0998ba3119a13f424b81711d4a22d41f1862f0862232436b86d52312328c77f8f6914f6101414648cd852e369432dc13b026e04cc1f1862f09fe3e044668ea484d30714467813b026e04cc0f78ba30bca3f4414b865b04d2120480883a507ce3a942a5862f23a63ba232dc29703de212c5d184fd093e125c0b88ea5116a0f8c31782f9231218f436b885f1946196c53d4269919e0a5c09d81330bca05f41348371074612142a58368919b29bc36b8ee8852f006457f8297116a0f8c46648cf83de3322425c3bb1ef63acc85286a91b26304c0dd8d28905b0de46d14215803220b442b87fb029a212c10a8f3491933e1417c42978c520a5a463c60b1b4d230e6158dfd06f2382245ccc071ab60de46af48b78482091c1448020916b0e847f480188e8f39ec3a348b383ca1c0c36a84c89163) (ReplayFast.packedGroup 6 0x1f340788225135a26cc03e80530de626e419b917104ba24f2112c225137201f42c9422581e21f342c8899500fa014c4358225127a0a3c3e680f11366089449e807d00a616444ca86f9136e0cdc78e80af228202647b2433781e226cc07380f71ce226c2147c68b061a0ff4734822e844b03c44d987cd22e226dc0c6c07d01f31be402940f1823201f6435807d135a03c426e86f51372170c07c893d023e054c11c816d0c0603bc05085eb09f2260405f8cfc81f303c4278807d135a02b437d89b681e301f44d680f1135e0eac4d984cf09ee1f843e18a15130103c63e68591132a01f44d689b3099e182443580f11372040407c893d09ee1f9c40b8f2f0bce1a2c1868f1d10be074c05f82a5031903e63e6807d135a03c44dc89b30fd21f84064837513661f348b889b708ae26c4244807d135a1fa43f388170fc61e3c2c88995054a1a0c2e184cf095e12c41e3821708ce3efc21c819881e31f3407c893d136603c44d88e290fda1ce43f080c902e226043918d730226026486a40f9936601f44d687cd0b22265443586b9021a047c2748f1d115e3da405780a5081a10243028f65028e10fc19c804911c103c624780f101f224f407b807d135a198c4db9191113d03c607c893d136601f44d6904f0fc626c47df8f9d01e2039c32582251e1616f40a691910de226da112c4e902e2050a07cc9b300fa26b4274811f0d7203e44d88fbf1f3a03c4073864b028e118404c828e81f31f342c889950d72142c03ec07d127a11444dc80bb044a1bec4db835b067e03e454689af066e26c40bb841b1f410cde26a8651091a111c3e580c90f860dfc4c040f986b61f34112807d127a11444dc86fb136e02ec304886b0b7a173c2e88ae907ba0da419b89af01f226c426a8651025a1f2c35280c910861b2c25883758e46260207cc43b02ee43cc24a80f9067a19840d0837500d90cde1ad83dd0b7a0cfc112807d127a11444dc86fb136e02ec05b8337136243cc1a6864b20510cde26a8651025a1f2c35283371f810d6e112807d127a11444dc86fb136e02ec2738dd313620fcc2de841b07da04b47f083b30f96039c4d7835b1eed106e112807d127a1bec4db841f08361c821f9c0bb09ce2a3402883f307de26bc07383a9083e02dc12991451e7d08964c0807d0f9a26cc49e8451137245c44db8457136238a43f080c902e21c8c08985e280fb01f411289b280fb1f3408f84e7077e21ac2788591132a3c7405784ad1372134441a81011b2a1f8404c87c3028e039c07b852301e626c40cb852b0cb23cdc03e8981135e194c7118346895b3c7408f86b9095a17547b49075049a0bfa228c0bb087a1bd44d986f1095a26dc1d7813f232e039c228858f1361171e2ea813f0b6b047c0b8459d8622014a2c9c6f300a516462c889b309a2255c44a89808b2326e44d986f1136e33ac135458f8cb23cdc325833f0bc1163605d83608b1710841b6839c8b130dbc1ce457586da10522acc36d082d14be00c9107073d021e04382648a472a3c186888889570db4208444b89ae3db211bc2c1046d04b6246844a803f04b400f43e982660fa2193c6f1064d12860df8726859f3b5c321402980520b3a03cc43d00f10bf627382fc84370b7c10d428b9e4a0a2a1d1c2df0fad0aa602283a28147028c15440f5801e03d224fc43d1c7110ce34188a086ef0ddc219449d86ee12821aec37706b90d8e1bb836286bf0ddc1af43a586ee167200cc3a500310e761ce8018873f0e7c00c435586aa006220cc419003110862108018871b0e3400c438f871e00621a6c34d00310d461a88018870f0e1c00c4385870a00621c1c3830031126e2c58018869f0d3c00c435786ae006224bc58f0031124e2c6801888ff164400c4397872e00621cac39500310e6e1cd801887170e2c00c4399873200621c9c393003111ce24b801886e30dc400c436f86de006221cc49f00310c867738320821318cc82240e58212039221ac60905f110b62ba85ed0c1910a623c913e884f10a400c4425921210e220fc425003110166468c55019630b21fbc10f00220d4a1fac2891aae35e46e78acd1bd90f6632f8d9a879f1a2424243a184820852054c3a1003202a460b43a387be39621bcc47d18710dae62b8bdd18b20d0e1d088b0864f0be415287c4862b107c00c422f8bfa0c34086865d196e0d6430c822f1ec2092418f42c393da001c4f5428f8b7a226213dc18f03f9014605d805084bf215445682d91175097608f85d4846b0f3c251874c8443187416187851831085609282d484170e84647801883f71d242e0419f90f200620cec1fb1b8d065e33c8352815336e41bc8dbe80b7016c613407b88ae0be203cc4e31f4212ac0a3405b9916032c629405787460062021c7f71e963e2a01cc6c1024a0f82012c4270031005600a80390f0e009405d888f0f323322012c8c71b55005600a862f004a1bfc02180150c72015c1ef84270032304c4168da680af010c00a862f0f0e189431c86090e36015c1bb8c131a8a369c6b38dab0a5e32aa02bc0190fee10b445c88c307ee168c60985f50406359a021c0150c5e1e1c31286390c121d8c6a28c131b5633246fb80430416219c6d040438b46013c0ce402180961fdc7c587a90b6a125c07b807b06a500566d286270c621bfc00a8377184e1e1c3048d5d1c0a38042978dc91956)) (q (ReplayFast.packedGroup 6 0x23047138137027203dc0a8811f011e0c8c53c847b1cd1054631a86310c7203cc34c815102f6090403e81fb1f16154c1ad83f1076e0d8c0cb8061003211d473441fb8b8207ec45a82b1055e360c6b8428b9c4e08cc07b8137023e0a2c164869902de054412082470c5e18643148da50cca01f418082890e9625542f8831105e63e2c0fd42c9851603cc46080ef1c4e0b142958233027204dc08f808f0446017c16486190c5216fc18885af0e7e076c25242c983fa42e41918e3705910a2e07988c11c4e08cc07b81370bb205bc0a8862f0c5201f46d2835b22b617040fd82b1071108ce07780f301ee389c09c81371d06230408f8233097e0874162852b0bb207cc0b786d50a9a0a2c32b433797ea1a8c0db4233843a08ca164c47b0ddd08ce07780f301ee389c09c81371d06230408f82c50a560b2419b834303e6023c39f82d104662e9c2528773087a12cc054855f05350d0e6d282412172079c03e869b1ad50cde0b781fd011e093485c86db1c6e0a6a164c0ef118203cc71382c50a5604e409b8e83023e10c4164816f03fa023c85c886306450b261bb8431023e0f841e983dd087a11c423c843f10c60dec02b829b01fe07ca14dc77505f10a4635486ab01523e9402b415182a21a62145c4c3097e1af417c829b06ee0a2c148429b897e229c74b80490a9612cc1b187010722061a148c2f908721b72145c38306de180213bc63d00f9038604780e1074e08f402f8291064509c604782c9064509be653831a80bb0174060416b82d6008a12fc88b092a0d8a124cc951922182c6494229804a08720f0c1e103d60bfa0ebc3150055073601d80748383410c3fc41bd80fa016c60f8b49056613245698c0c8377316c0da82d913da17bc4c941b5903217bc3d541b19f4a10c421c836d0a1106be1b1818786de0062058c431005500be23b8481073900ae667821d199e18d401581c10162182431881bb0c4e342c7e88d07016232b40158d03006e06bc6618cb51f12000c3a88e72805702c40d7802b005e089403bc1e507ce07ca017c02b035e02c4017822503c900be015802f0c5a333a017c02b1a3e2fa42a281af016232b46618cf3199e07bc62080810196319c0d88205118a32d43a88757044e1e7c0c58d0b005e0ac47cd402b999e02c40d781870236152c0158e1b1fe604fa017c1cd05c2168436385dc8057061c05881af0236341c0158053005e2e0c17f83e506a20cdc17c84390cfe06940da86e11d3e177c0d78cf300fa01dc0c0833c836b06bc6618cf319f20a2c158807c834b0dc43fc8018830f00ac0f78d0900a6341c3058d0b1f3606bc6618cf302cf0b9415880ed9c2a01f2017c0b1195a14cc679857f0af600bc02281ef1a1202ec1b0835f0a9e110c68686c902ce1c52017c1af016232b4661811b1882152c83087570e8200bc1df872a805f02c4656802f06c20d74024844301da3272015c1af01621a640d780b10c12341c661804503de34242d2802b030e01d402a805918ce32d47c48e12830f182405881ef1a1200ac6838cad17060e4c0da81d71f1206f40d2818704ee33a20ebc0b1195a189c6858dc90fea1d4c7c741b5816232b46838533035e330c02a805918ce32d47c48e78805706bc66185a5008a02c46568d070a6633cc5f4802b037e169c78681b50eb60efc686877715a2209c227854f1c6a11347fe814306c21b1c12f833d06e20062058cccf03d606bc679813f048201dc058807c8383341c5f483431a0506be0d781e3199d06c60d881bf196a081468341af8382075c0d7821103f9075e0ef8cce8383333c0ef81af199e078c0ddcd0900a63104656802f19e6189c68585a3036a343469b83bf08be209c09f41b58a721b2484d8b9a835f0784667410989ba222c28040eb842a0acc03e407799860acc66f402d805a042403b824701d606bc03e823b081e3ff20d7c0eb00ee00b4084823b202901de0168077196206d4663402d97c62b1c016839b199d06a6533807c81d703ac5f18077196206d466380eb005a06a42c18a21199e188466a8c3d1992079c66985a30d5218cc1d2838d199a075c36386c905f2092488741a997c6042608481b11951042603b8cb081d7104401680eb0d52167c66740eb998e01dc65881af1951036e3fc807480ef00b403b8ccf16f618cc7e34077805a15946548077198e06ec8478be280ef2dec01685652156423c0d48ccf05360424826402d8382334403b8a6d196206cc654824919ae104465d826f077630f4123823b01023264662901501b600b411487790e5a1b6404f80eb077e110c56785fa84df06cc65484111976092466b85311992334c2d286c90476331480a863f0b8a0b842be865480ef2dec0e0826f081a09c42048411208a016483f80770e22001203bc1fd00ee0a0a208c583000910361378cc90382423484b9095208a288466a83bb0b060924669842b202a335c2d185c484df0704137823b211a411213fced52159070613f8cd1198e07042068be284ff334413f8cc6881b3b4476d4283850618ec02944098f9e0b3403e43f3892616221d5cac706da1c1c0398411097a1fe21bfc4b722990dd604c80a501420aac6ca435b86223a5a19cc4e301ee051a19bc88b083e1402181c21d02dd097626a8f78844b18d410e41138e4635cc0899082831b087400240f18606014a03ec18d136e) (ReplayFast.packedGroup 6 0x12c2a980270e02061c03e86d301e505de0258553004e1c040c3807d0da605dc079c17108ae047c1b185d5048e093405381590cfe03ca0bbc04b0aa6009c38080bb03da115c28d813f048e093428240f38d5e0e1424240278176061c03e81ff02ee07b40ef804b0aa61ea443b855300961ea4369817b048e093412080f706c6080474b8fa111a20bf40a283b5032e05c41b880f302b20c9403381cb003211d4324833303461aec06f8de11af6310c01382b3189908062a9804b01ee0d8c1144177817607fc0258553000a05c408f81770baa0d8c12681cf02b606441ee802503d107fe563838f009601cc36983930ff2154c0bd87a903fe0fc41da836883ff05ec2e78368838b0df422e8380834b15fc6df4187834a061c360804b0aa61b4c05d87a90bb604948e78efd217213241e88ed30321069636081df03170e842ed41878d822b1c1c7818703d607b40ef8fa105aa09042ed4187958e0e3c02580730da60e4c1ca81a50d821b4c2ed812521723a7c3768282813f07140c34081861201f2013c1c501be009c040809f030f0b3403e82b30562373204fc0cb038a16f404c816f04a2088c66c83251905020601385bd038a02640b780df0102081c13840819b9607141668ddd057201f2013c5bd038a026408d816f0102037c013818700fa4584065876f0e5a027c1df818b190a338c62783251f16408c12091208317020406f8027030e45843b7872d013e1db40c581c50b7a02640b782e10b861b2402986391be5061e2de81c5013205bc06f818703fe0ac4364826483ff061c2de81c5013205bc04080df040a1ca43cf909f03fe37741038c6f04b60802103c32519c507fe0658c8503fe081c6aa906d1bcd0816013809f1bc2170c0b241878b7a071404c811b0102037c01385a50a6e061c6f48ddf0a6a0a2c102809e851716f40e2809902de1cbc3bb82111c6909c60658c84830f0ac42de81c5013205bc06f818704cb37bc128c0cb19120c94676418781020ac42d285370b7a071404c811b01be14d412885c9077e061c2de81c5013205bc06f8deb19ce0c940658c8684a30ac42d280810a6e07142de809902de032c1288c871bd60c9467342518102009c400872d013e0efc2de81c50132061c08d42238d920acc17082a122c108161df81879f16090489a41658c72014a0a8cfdf00f9037e60880df0c72308a06fc21d182101961c485c080bf03dc8974021815205f402586d30aa61ea401083bb01760a0c7c583610ad603dc890866108e60ccc00c85b100ca0cf2010c5530da6012c0be819101be017c836802104be1c0419e8177093a054206fc0df02de15340c8805f02fa02a402587a906a603dc1b181871d09054614185c10872222c7c58311087a0be206fc0df0322016483f908b03ce0a0a06fd06d1caa08141414029823e05440b2813901e605fc014810b021a037c23e86471cda19e20e7c0a700fa03cc0bf80290216073c33c415181e600a40858222814f03cc014810b04460ab408f8165027203cc0538029090211f40a887c706450546014847d01e6047c0b281390dbe2272079c15101e507ee05d85dc81e703cc053802920aa116c0bd81f50d320872053c09503f6094434c811f04ca059412881fb014e02540148483090211f423b817b008e0cb426184831cd10996053825103f600a4241815708da39a2128c21d014d07ee04a8151826e108c0c08408814f00a4085811f014e04dc211918b02c9029e04a80390052042c11c81f3008e054421880a702ae0012053c0a703e5054604a81f302de011c014810b000a055c31780a780e6064204ac02902163a24017c02902163c0404a802f005200e40bf82650846120423b80a71d7618bc3198057091607f2053c11f02ca04e40bf84230052042c15180f3032e073c1e4807c812b00bc014803902fe108c132810b08620a8c7808c16805f08740148039023e059423e8095027213240ef80df021a191c31a8639005e0944051c6f90b0d00be014810d01be191c0bf8423104e00bc56388b50d822b1c202807d055e1be435d858718a2320c0658c1c807300a4085810d01be11f401c8181014e055c33c82fd0c8e028a070c1cf00f900e60148483090211f423b811f01c2059409b8151058a00e40248509076e0bf40fd835b06f60094119c0f706c507ee01484770906038408f816502a200e423e8481058a012428480a303f60f746d281cf011e01f20fdc02908ee120c070811f02ca04dc0b68151007211f424082c50092142417e80a30b6e07f40fd855306ee0e3412682470ada07a201cc11f01c205940a882c502da04dc2738029021a120c240847d08ee00e417e8fb91dd61b5431782f906ee1b7c35e84b3092639f42b84039823e03840b28151058a04dc273802908fa116c02381f303fa0c8c01c832082a3038408f8165026e054410e405b8792016c20282b1188507ee27380290906120423e8477023e0fbc74b804905fa0b44284832302f6046a0a8c4e70052120c240847d08ee047c31c863106b60fbc17e82d100920c8c284817b0d3103860148157014e05fc204408f9b1e0abc6d840299182460c07b8e27027204dc74188c1023e039c07980ef04660a2c31c86310c6a05440bf8029044614ac02f808f01c208f416581b71cd211ec13883ef067e257c79b8960811f047c7e682330516)))) (q (q (q (ReplayFast.packedGroup 6 0x73c20f88270092047c11c81790706009c37d80a301223b7c21f83e28023017c09980450716005426e8179062a109c20f838d0706009c08780b7022e0b3c08d82a90876004205bc05301ae118c10280b5016e2082087c15500a5017e022838b002a13740bc8427062a107c1c18027203e080439f805f03e607fc21d8187098e04d474d86d703461d741d6810f023e18dc118410f821e3d0a118c30f199508163d0882b1136204a0c3c43b116629ba02fc045002a107c02f4133808a0e2c00a84dd02f20c54213841f004e04cc80f8201030e017e0f7805e840304948128ea508763f7c53741878a9601f439f81f303fe10ec146811f026a031c74d8cc90dae0b642318c608267011400a84dd02f2109c0298315083e0e34013813302ab1c0c21581fd063e045c09286df11ae0aa2099c045002a109c10e412f85b219d206bc0c70e31004626e81790a3e181c1de86e7059e1b8c36f811b090a132400885f90811028e37086e515ae1494284407b8f1a01f200ac07b008a0e0c1c5801508760d542d984570072028c11f81550b0e09d406b87830c45035e050858481470054022838b071e0e0c1aa834d007203dc271843b00f6009c277906901460eb458b810f04fa1a2c06b40a389de02840b8850908b61a2c099817109de028473e80a3053e17ac03380bf1e89028e191878303c9017622d805c8073386c2da8338802b04bc03d861f007205c4097807b030e01141c6838f004e259c5f280151a1e344465785a70eb61edc6e48d130c4a087466b4015830e01ec01c817112ce0054029863917f6332200ac04507160e3c1c6818700f600e409780a3055205c44b3860903d2182428b85110a1e1a140d3821d17f60052051c02700f607f431c80a283bb05c48e7412f8a9e0aa410280a3804e01ec0ee4039807201ec0138201004e01140c3807b007208142a783570146108404c80af004a0cfc06887330e6a1e3c3f3812f15662aac2548ab48147145c08f820101420864270813704aa028c12b422383ca0b0436640a384da028a102c07b004e0aa4100c63903f900e608f807b008a0e341c1838f0716014c100843107be0f6c1e881290baa00e40ad81590dd21b9c10282230c162d845b780cb1695088e5b88b62840b2d3c5b980cb16c90806022807b07060e2c01382010a2e153c1ab81e9040a088c33f8508844702840ee42058a2e110425e852b06f21b9c20b420180f6009c15481dd843a07f203dc0450706009c2a583dd0402108403d811f040a3a9489781dd228204fc0a384e90346228c14d8325082d081608f842107ba152c1c5843b09c6081203dc54b04460aa407b82010a960aa4022842107ba46c436b807a84470f740b8805f80be04fa103c5a91f050516271817102890816771865684030f74317843083ff079475281f283bb131425b8ff30552051a0d1c54b0c35061e022838d071e009c0d1818683970fac5f884531a4506fe8a0814709d20a6a0d1c783004e01141c7838d04420e0c1c5815517522e2c0df8b44830f1e0c600415584f239f2096c43b1fe6244a07ac379090a0554264404581ea009c09681871d76068c0ee84e3039604940ff80450282145c2df854f03ca03dc0a18e9b04aa08c40b88477058214ac46041ff804e07f408a854b0efd0776013812106ba16fc0fe41cb834604b401381cb028214442df86cc8397068c09680270c5e07f20d1c6390259061e09680270c720a9a0bbc1cf02e104b607a80271f4a087415340f5825a152c1ee836106ba125427f80f4825b04b4348854f028213fc09f4141808a1632096c02721e6048408d84dd09fe05e481285d703ba14441b14121808a02ec1af40438842014a013c0271ebe010a079c40f00f9027e185807c809722fc03e4043804e3e2c2a9804b06c211cc2d980f70486010c04f84ff1c36459c079409f8086009c7c5855300960d8423985b304861f7c07b87a90da605ec3a3809f0242006424083710a4e0d4a090c0730ff21bfc34586bb043a365a04fc0430aa6012c3d480271f160d8423987df01ee1b4c1c2822502f6027c24283f70d76365a04fc4830dfe45a2021c0271f16154c025836108e616cc12187df0da605ec096811f02820ce42c185eb01420dc428480430dca3f9434588890d760fd2021c0271f16154c025836108e604b4369817b0b66050408f83390bd60dc40508509021603dc3d4814304861f7c021832920be027c37288c0813f07ac2c1815b02060484144874b00fa1aec4aa82610be2027c1798d76825b009c7c5855300960d8423985b3048605c470d90ff01e7160c0f5901500f9009e01380f3025a02ec20f843d09b6127c7d087090ce504b601380f3069a061c03e833f017605dc11c84db083e20443ed877d086e135435b86fb0d0e04b4328848d0f962bac12e4177817608e437f805300fa05dc4b3894f0e8a1bec5004177817608e426d841f00fa0b640bb895f03460c64175893483471e4c3c0879105b21adc05d84d50da216f41f883a921ca24d20bbc6ff017608e437d82d900a605dc82d903b129905de4a3874513e503ce01386ff0aa6012c1b180f308ae0e92079c55300960d8c07986690cde009c0c3807d158e05dc0d18c1900de259c3d980bb06920b646f241a38dfe014c2bf857b12c905de37f821c81e7154c025836321e6009e05d8177000a) (ReplayFast.packedGroup 6 0x3bac0a288a71fc2178c7788125022a064409980c280eb02ec0fa80b709ce03fc03a800f03ce04b41f6818b003a214c36f81aa8317062c05b80ff00ea077421a86a30176003c64b82a3001e20e20c5c00f09ce02ec09683ed067e02dc2de80ff0ae60774034839520a607143d788150c1a179c00e8457086904b61238074824b13f43538434822b070433c40ff80ea01f603e80fe816f003c0e8407d801e049403e80bb0236091c4684075816e01d407fc00f0176014a05bc075039501f600790b1030d01d605d8211065e01f403a84e7022a01442a0800f03ea07cc09688a7044e08a410e804901fe124c0e7801d016e0d8a096c32f00fa01d4028800f09ce045413881f503162e9c15185cf0a820b141ea8235025a2b1c60b42c580a23f120c5c4e7001e04cc06383b31de2102c726413382b6073a03ec00f03ce009c453818a80eb08440078075028a0cbc2a08325058a470c00783bf1a5a14fc6dc407589ce0454197854103ba01d41a68529042207cc07080490b9e1504007869d0266365c2b2807d0d750cbe00781e1842201e20eec6f509ca003c21e832f03c23e840a383f1097a061c08d81dd0762073a19ac88b07390cbe007843d03a302ec03c400f8176003a0d1c37100ad01f60e8807c80a7068c029432d8c121092099c60902650076304801c837f18240df42ad8c1240020c5c18b00f907ee30481fa836318240d841bd855a06f2195c6091f490ca6304842e851f014c156828e8523182414843278c1210c2058c60901610c9630483a48647125c02943218b16014a11ac23500f9085610a807c863f01f43048326862f0ab439f41d3855a074a188c50d00f90c3e1d1807c845f0ab411780528617182445141e98c1207a2184c49900f90bd617a807c825704ac03e43038d7e01f2142c2ad05090c06156832285ff0ab438f42f9855a1cea17bc2ad0d010bae304875c85c30ab431b421b843601f20d5c2ad0355007e00f807c822f182408b42df8a7601f216ec6090a3d0396072807c85ab01f4304832a85a7182448440ab815601f207dc0fb00f90b4616f807c859f182419742cd8c123eda0a4c14900a50b2e16e807c8593116403e42c79aa201f2162c6090b310b068bf807c857318247e342af89be01f2154c4bb00a50a9e30488608543182442f429f8f1601f214dd02500f90a36734805282bb0ab40ae428b9d6a01f2144c609224d0a061568f5084fb0ab483a42798c12195a13ac609231d09c62ef807c84db38ec03e42659eb6014a130cf2500f909767fe807c84b7216403e42558c12412a128c6091861045608a807c849b1efc03e42498c123a52123c2ad15a5090603e86090d6108fe304851283ab18240ea4237a1da01f20c4c18900f908ce763807c84631eb403e422d986e01f2115c2ad0fb908a619d807c844f1b0c03e421d858e01f20edc6c100f9072e31a8052831b18bc02941838c4a014a0c0c61700a505fe2df8052824b18b4029407785aa01f2028c12500f90096115807c802f0ab4187400f801e13fc00786ff0319003e0088017001e465c0f68004801f0144012800f00ee005c2e381710262073c0ac818107320e6c008817f05f21b9412388a483031b84008817f004a0be437386e50482060423c83e10605060621c801100ae12141138547092642ca00bc077002d05fe12685e080ef01dc2e384e7002205fc0b88131039e06040f381e317160ec20bfc4e70022072a03bc4e7002201dc0b89197204a05e439f817e80ef060c028802500ee087416940778252171c0e78867023e060c0ed800f00a2139c11481e30dce01da114c5c7039e047c2738011062e3ee425e830b0645076e2e380510832139c008843d05fe0c5c65f84bd03ba0ec404a41cba32e40940bc873e83030c5c1858ad280ef060c01281fd0ba2173c17c83b10d9e0c3403b87dd03b505fe0c1801785a60144114400f802e003c039855703ea0144008822d02fe05ec0be818110fa0b7c21c807d00ae120423c8433109e0cdc5fc81cb05661a82116c55703ea24a443e86a317e9089e24986a30b29082623f84a2840303dc24e4051840201440c6420180a20ddc0b8811f0baa073c0ad86e10dce0ffa028c63900220c440289197062e05bc56981710616073a0ffc2f705d61eaa0e8c2370a2906ee09281aa83470c4403c4187804e156a0aac1d100f9051625a84bd07d90506445839e80f301e41f7413589a213cc3d94133894615842cb412d88720fca087c1f509ce0bf40cb4079804e07f203bc43f0a861aa42498bf5066501d60248232803b02ec11c8011003a02bc2098468803b014c03b80bb04720044013810f00f2005c0be801d001e05fc060807518ee30ec6388c9518e6089c5ef410f8a961514443824880f302ec11c801101c6018403c84fd0bae097a030c4131d6211e4030837301820ccc35e82fc81c7139c05d85cf041101e605d8239018e004402980771916009c03c803f00922f7c307853b05fe06ec03e40798472031c0298c8b16da0d8c03c836901b62f7c0dd80d7845a01f203bc0bb04720044013835111160d3c2b7821d00ee1c340fe85af06d200440638ba705461d9460b40b782820512048c1710055018e35d85870669017e24d8052808b152c21d8ea502590056031828101c5004600a84ff002a1bd40088045002a0c541c584dd02a6)) (q (ReplayFast.packedGroup 6 0x10e000801d004a06242c980f913c6264c4d38a010dee1fa200ec01d01f2009401787e9008606244a989650dfa2552021c7ed0f3646344a9402f8002257200ec01d01f20004012807713c2458c14e87ed0f360c7416c82f513361bf44c3401d804a01dc3f487ed0f361ce407c801d005e0094268807700861a2c18680530519010e01284d10d8e01dc08f8e750b0e0c7418d82d905ca03b40ed81cf06ea0b1c0ef828d01ae3e1c24181b702d201a405780d2805f223417d885d1416219200ec0f900ee00740be817b05f607d41348062803b03e401284d100ee010c16c809f05ea09dc1ba8e750b0e055400e802f1b2d014e0e783752281010e01287e90fda1e6c03b83191b4a0b94008818d00c20dd40298786804b03e4021805f004a0464441807700eb0004271843b0d160c342858f1d0342073c8a088cb20361a52021c00100ee017c0868025023227e44ee87d5110627bc2c989fb0ca201d4276883d108e1a2c1868f1d0f861e740578efb117a0cfc02189e71e463ffc1b385e71f8501d602f829f00ed017e08c807500ee017c04f80010232277426b89f9134219ec89180250faa457c4f780790b65017e000811913ba135c4fc89a10cf6448c01287d500ee073c02f915f13de3a6c03cc64b0e2639aa02fc11913f2017c27189ef1c3201fa02fc077039e1b1c08c89f9134219ec89187d51106047c0a38143062227bc03e882e804b04644fc87d500ee047c238847508ee017c23989ef00f2058c0e78083028e00944d091230cf6164c4fd915f0611009608c8075000201dc08f8079039e020c0a3847702d204644ee805f08e627bc269847513f21f5432881010c062634081829318be0092041c0790232017c23989ef090e11d44fc84b900fe0464441807702561bbc146822e80ff046427489fb0ca21f544d0915500fb20dc3cd8a0b131901e603c830d00ed01e603b809f023227e44d0867b2246017c23989ef0faa457c03ac59313f5017e08c89f900ee017c186898d1342070c4b0405f82321f542c989fb00ee047c24e84e300be050c0a3807505b2029423b89f902d201e44d08587035901e60008119110601dc080852b05ee3aec6fa4075813e11d423881190b260c2202fc1190401010e190804306da0c8c02f8265055201d203bc00100ee164c08c817100f201f43be87eb0f561fa401587e101923cec3e980f904b501f6000807900ee164c08c817100fa250c49c87e900561fb43cd807f01f20c0c4a68a0b127501fe08c8171018e11a40b28c6080fb01e42c9807d132645c407c899080fb01e403b8593023205c403e80f9060600ac02186bb0ab901f603c82f108d6164c08c817101f20b0a03cc001023203e467f40778b26046403b89490faa263410989fa80ef01dc3be87db05761eaa03bc0770fd21f8406480791ea6253a03cc11902e200ac3f487ed0f3600443f187810d6e0b648c685f716fa33c449c83c1010501de00087eb13c6250c4c382d9011901d68ba833280c305946d1405b848a0852029c3c5188d00fe0568788801f003c3d3402f83b6060c338401d82fe09ea007c001104a02b43a74001803a00042ce80bb001e3e8408c81710bc50076000859d001e02ec029818702363e8427380f101c60524468802f097a0ec2000c00f01760844030802b0546305c03c85cf0ba22e9c0ee8001047210d402d85c7158e1b8401d84390382043a000c00f01760844625806118fe00ac03f8001082601d46df83bf00ee00fc2bc834702e200746dc4077a10e41c2030c211001e000405d80790b9e17440fa807701c6018203bc0e3018d000610880010dce02ec002805b817605dc2e3403f80ea003c0d2400189b601f408b8125007e016c03b800104be04a404b86910b65025e03e84db024a00fc00080bb004e0cb428c82110176183c0f9407780b600fc03a800f0b820d34094405b807e049403e84db017600040138049065a136c092803f0002009c28c8077007e049405d800f00b60a8c60b40778176183c08d405b81760494007803f03c60b7c373805a800302ec03a800f07de229c1f6820b06d6131406581bd015200040f18076807f02ec0078097007e030a04bc07d017601d40078097087639ec24a86e301b60d341f7858905a5025e0078075012e01f405d83ef05a615a419a82dd022e173c1b484db07da13140a285e301b713f406d4097824a01f408b82dd09b602ec007802704be0d8c1968501070e14642b386e70dbe03d404b812d079e070420e90ef069504b60078211174d025e09284db0176003c1db83f105fa130404b81e3174d03d61bc80f5076e1422092c07d01760492094c07d022e02ec013832d00ea003c12f81ae824b08e4063411582d6030203ec605042201f207fc1ff05fd01f600780bb09b60ecc1f68027151a17440fa84b306b210fc0dd8ef080eb01f403a800f0176078203ec00f0176072c029407580ea01f4354858680fb03fc0c0807d035103fe03a85410d52077416681fb00ea045407f82730d16003c82382a707fa0074453411580ea07743568325111610d207fc54100ea03fc2b186a90d3903fe34584850a8201d40ee800f0d520b3421a904703f600740a240e3823e04a409985d4818700ec7f0407580ea084407f40b7826605c203ac0b70a82139c07f81dd001e02ec07181f506d201d40f9802703e2) (ReplayFast.packedGroup 6 0x11201fc77d0072054c11c86f502da039c04c81d701ee001c01f8803101203a40cd403f800e1f6c0bf8810807300e401f8205000e00fc074808d09e202b44118163020d00fe0038039012e0234278803f1005019637581ba8073023426e811f02a608e40b68041039e019437080851cbe00e423e84810116028a042c08d02a6073c03286e70dca05b411c8085018a06840da8b8680cb054c0e7830f21ae08e4020816d023e13742388477092a222c72f823f043a40b404280ef06021b8437382010a22146429085e50b3646e40bd8065056637646ed80f11bad025e37a808d8faa001c40c87e90fc21f0c11387aa80a7090402940838ece001a03bc02b00af09044498228803300640088056805f09040154007812e023400380e3012e134427b87ed0f36020c0668077152200ba041c0db0311001e37d80d9000e05b404180db012e0624066875900ed036e06d809705b2001c041816d01c6134443482e900ed036e04b821300ed035e0d78004810f06bc66440078436038c37d821b01c6035c06c800704a6021c06d425382a6039c04b82530d4a0b5c187421b812e086c04184a704b20624066425989a220a403b421b812e134427b87ed0f3601dc8c6821a800f025c041800701b1068e0d180c484ab179c116424d81d21fa43f388170186179c3f18e4b0f1e135c7b283cd050e02bc1d4855883ab1b1c05d418189ae0a544c6818709ee1fb43f3879b102e0c6c08c82e50bce0752098c131027206020ecc36d062a0cd2079c23d01e5069618a84d880e3090403841758a920392086c36d0669041625e840103b1040e0d78c168203365c38b8da480e308a4008836d033d014e1b68228805300a4086811f09d20b9c07d808d0d721bd408182990cf6225c3c887930f2a1e5c3bd878f0f761cd40ba81a5020a0404441818b0dca1b9c126815b02b2095404d809d00a602642e980dc80a7221433d829902020964387872500e234644f3836d046210a4242839900a5095606880b913ce0db42148417090a0ea424384730d2e27bc32584d30f621182126c11f09d23f3c2c081430132010409ac13501a108c637385748317047c05381470132029405082ab01a1043607d810c826b02bc10c402981f600a4086c6f5131900a601481038dea27e2014c2ed0532282c3c887950ef61eec33d804b04ee027c10f802904ce09347b187110c960a2a07dc08d099e03ec08182e505ce018613081cf00c1040e3f487ed0f3609ac406896481f7023408682e505ce0bbc1768a2b053219ec863864b04c21ae407d846102aa16f42e586710bce040a086c08d0fd21fb43cd84cf04d620345098829132102360868135011a01dc176826b01b10236378808c826b038c37a808c821b023408686f501c50436066808d09e2062403d80830de20364049807680f71ae427486f1021a047c0c58f1d061a06ac13e8251115101861ba824c808b0144118807b026602fc030824c803b04d400e400180020112102c01d00020812097c12f0039028e00080a2837f06fc00e425180020ab400e4249885a0072123cfdb003906c600e80010361091638e801c84830004195801c847f00740008328845f0004148801c845300740008326844f14b400e41b5836a0072058c01d000202c210ec00106bd085e000852e84230c7c00e420b803a000418541e983d20072100c00115ad07ee38c801c83e3007400082ea83c30b7400e41df880600720eec0010e050766000901e83ab0b5400e41d185a600720e5c2170039071600e8001059d070e00083648333066400e41c1800233fa0dec00110e906ee00086c4836f0ae400e41af842200720d6c00110e600720d5c0011d850696502801c8323284400e418d854e00720c5c2a10039061e22a801c83070074000828883030074000827882ff0af400e417d800209d400e417ba30e00720bbd16b003905ae00e800104a9059600e800104a1058e43f801c829300740008248828b0004120801c825b000411f801c8257007400082be825300040ea801c824b0f6400e411d9136007208dc75500390466797801c822f276400e410f803a000483c410398420072080ceab003903e62f4801c81eb15dc00e40f18c160072074c5c30039039600085070039038e00089dc81b700044ed40d98002278206bc00110f50336000899a8187184400e40bb886a007204bc0010fd5023600089e2810700044a1407f8bde007203ec613003901e630a801c80ef00044c34075800200240d08055087614ba035c00108e211dc0b8811f1d85018e00e85b308ae19bc21a406181ca17aa02fc09f06e9014e2c380de808713a43014039823e04dc28e8554804b028428484410bd5007607c8001003a00943f584cf107e01dc08c8687092213d43f68739008600e404c80531e3a01d40578473019a01bc3d940538002010c07b84e3003a1f4c029864b0b0e2102029c001003a1a1c01287eb099e124427a87e50f763c3c3d940438002009400e87eb099e1a1c24884f50fca1eec2c987db1022010c3e983fb0f65010e000801d0fd60094267849109ea1f8c72585930fb6194423283451ce21e04426885109d601dc0c48f1d0d6e02bc89586cb01b204741e280e903b21cf4385806b0f65007600e8043000200942c9889113c6264c2678053134e22544b34053804a01dc1868053051d))) (q (q (ReplayFast.packedGroup 6 0x15042a590d100ee00cc0f982f90026002c00d91b90072073c0398ca300e2023a01cc033000a003401086fb07ae21ba019c00d00421bec437800f002e1bc40f8803302ba0f5c6654033800e133c1ba403183fa079404482f8802f008400686fb0cfe007c0078017006207c402f803303fa07946e08bab011202940d84033801e003437d801f006607cc10583170a82152c009800b00e601c40544033800e07c42de800f002e008400686fb10de19fc00f80990142029422d803309f2058405780771c521f8c3f687e7029a1ce440b80cf00f201a402784a10ae601c46964033800e1c442de8021001a1bec43787e90fce205c0424021801e003401080170cfe1bec0198d4b171e0904029822900ae1bc43738439197a05640f88509014a0012019c01f001e003411581a703ca1bc40b24021803e003c00680210456069c0f2850f01050086006867f0df6007c0078d451a8e057415881cf1a7a074c17c8d4b118238cc005801100a646cc1178284803f001c007800d003e00e401986f1011a071407480210f91023600f8039001a19fc01986f11a9e022e2a681488067003400f80390cfe1bec0198005001e005c0ac8d4b171e015a041c67f011500e601980050072003403b86fb0cfe21bc71487e7102e020c2de81e70a9a0214045c6f102910216007801702b6030c3d58203041a31d2041c007001a1bec437803900ee38a43f388170fda1ce43f080c900660014013800f02de1bc402f87ab010625543f782f31dee1adc0e587fd0c96047c5d58b231b6604e41d84083818601e410681b901a500ce00680330de21bec02f803310de00e403b8e290fce205c1dd800f0b06007c3c38d6d018601e415982030ae636443de823b066101de3da87fb032a203a02fc00701d207143e481950fdd00e622b800c80670eec2c1801f004e003437886fb08ae001c0078d491a7a353c5c88d45056e0ad407483c1100a020c403402185e6351a00fc00d2156423401086fb00e1003e003800d001e115c01881db0df60844403880b01d206bc437801f000a00e4013818f00be42ac0d3908d006605940ce819e80bf353c6a48b8f03ce04c410a8ca104861ffa01cc01f001a1bec0078857042221bc0d78031041607f428785410a96069c0fb8d4905b6345a00fc007001a1bec0078857042221bc0d78031100e03a422b880b0cfe029400f843900b6059409581a700722e3c3b28c0280b72eac73e8d4e8073001c00684570df6003c40581af003e215c108886f0062201c07482d100a200e4351847f092642ac12b82351a9e2e3c09e85e480731ad4110401f800e0d0409082411b71003e0c4800f09e2017c0428171001e017c00f803100b605f4006803903b613c414d8711042a00ac11e82410872141202fc01f0062003c02d817d001a19fc01c84f1096a04e409e800503c603cc282847700ed016e007801f001a19fc2d4822d00b612d409c84f1001a02c4015805300ae2cdc7c1405b801e007c028800d0cfe16a411685e500b607bc09b8b7a80b713c40b8829a8073076c0ba815500b500c6378800c803f0034378800f001a13c401881751ede017c3888277003e00e202fc007001e003433f85bd09e204fc3f487e7102e05c401fc255018500c6003800f001a19fc2d4822d03521fa43f080c900621f244198f3b0f1100c6278800f001a19fc2d4822d03b601442d688d7003f05c4003800f09e204fc015809903de08a4018824d1991003e01f80d700a200fc00f814309c6026400780310072001c3f487e30f1e03a422583cb088a327a00fc00705a2076c04c803f001e133c020813d003e1fa43f187ed0f1e1ce40458d730f9203a402f408b800e02643c481ad00bf091c5c283a90aa900fe007803f0fb501160038dd11b8100fe003800d09e219fc3f487e7102e04642f3822d02e100e6003809905a21fa43f68739099e1f246b9805f0f1100c6003800d0cfe1fa43f388170fda1ce440287b51ae61e8c12a8118801f02ac006c007001a1a1c007803109220ebc81b87e30fda392c39c8045007213a411b823304da0264073803f0c9635cc3af848f0f69011601884f10176001c2de86870062124481b87e30f1e13c40ea800d075e133c007823701320eec0f783cd005a0ea40a88b7f16ee30cc5c4853d05c500fe278802e801f00e4343800d001e024c3d5400f801a052c37a800e8073001c343800d21ba07543ed4031801a052c0de400d8d0e00fc3be80bb09d220fc08f8039001a00c40a380a1014a116c35c804509c214ac2208ecf03560ee43368670808b13a441f811f007201140068031028e0284052845b02861b5c35c82e50dce056c21483b10b7603f42378373079e105424e83970222161c0c98e190d76192c09281eb049e087c3e9867b1d6e098a018c08b039e1b9c36b84e9023e3f3c0ad8429076216e2006c007007213a441f8045023e07a42de85cb0b9a0da404287d50f561f4c267903905e61f8c3f287e702ee1e3c40b836d0186179c0c6800d02b6105c1d483cd0132051c07380dd0061003600680388063001c07387d5099e16f40bb836d20721f9c40b80c30bce32f407c807901ea09243f1878f0fc21dec33d884d10a202dc0ac84170aea0ea408283c7079a11cc018809b1022196432781df1075022e09b800c810b047c04f8277039e1c440a3404580f6) (ReplayFast.packedGroup 6 0xc5405d4009800a000c18a8099017601c40348007000203544fd4005835e002c0018315072e0034009836d0012311c5aa800501761aa486c8c4502b20c4c6244009814207c4006800307360db40108009021602fc2f98067005642a40128015004500961b680030736003405f810b00ce07c42a381b7087e12f4036402383e200342f981e5157a093a010c0a5001a07c4001836d062a0e5c0098021015e00ac08f802308b617cc01284f90882049c7f7813b1ca619140be81c7044500ae020813709f1008600380011eca27ea009c00d00060e5c18a836d013206bc00980bf017a00ac0fa802103f900ae04c81f50a82082c010c0bb0d3e00dc02381148027001c0d7801300060e341b68c7d078a0054640401381320034001839707360c541b680af019608940094015840e05f2009c00b14421d8c5a280bb0d52436406f815906263052006c00d00060c540d78012801b06bc000894f013215cc00680070002000c18a85e700fa206c53587370fd235cc578400d801a000c1cb831506da10a47c18015000e000404c8f65016a2a0c0b8802c802b00040f880a1014a070c55c8209041e00b2006c00b000e000404c8003062a02bc12880d11eca1cc453280c921f235940d48b0a80070004001800d129e003437a8090801b0034018801500420db40a9802b02ae06bc5d38033002a00ac0ad81af174e003405280bf0072130c1dc803f05960b2201fc0150056056c0d78db11b4a0a048be40398d723bfa00ac00d014a047c01084ab096e00540a184c3097a15d4796800d06da00e40d5806b00c63b6410b4039804208c200ac031001b0054010836d001a15d426c80370266053a006c01500420db401c84ab001a0dfa01cc00d006f08e408f8913027e051c0ab84e9006702ec21c90d8802b008404884dd002a0dfc0a384ab02460304010801506fe12ac04881a511160db43718074802b0084048888b06da00dc004803300120244010888b00aa0eac3718014806f00841b6802b02e200dc01d8049028100de010802b02e2222c1b68073006703dc10b4031826e00aa010c001000e000c0d78ac7020601bc4b38935023e1334021895f043a466a00ec00113e9006e0228c4a802f35ac6d280eb1b1d00565638574801f06bc63f4003800e00040a5802b02e213c437d80ad0dea2802000c0070d8e03a400781af09ba00540288001002237045d381448003001c005801500a2003c26e8001035e03a436380171b822e9c6dc85e502fa05d405490cb00d2000c0ec8341048a006c178824b1b6202044cf4003800e06bc00b80010d8e03a46e0800f09ba00540288ba70bca05f405481650006031c0e88c7f1b8641440c490a0802f001c000811d0006005c0638945035e0004183800e802f003c18a84ff000e0054028800f09ba06bc07486c70536334c5bd87110bca05f48108017001e137400a825d053606bc0008003215e073402c90f68037003c37d80031299005e37380ec802b002c003800105b21adc17481908003001c00780e9000206bc7d44001800e1b1c0b2800f0002043c0e885490a96150437d90cb002e005418a817f1321005600786fb2196005c00a810c802f001c00784f1000628a40568aec802b001c005800f0df6000c1a0817f1bf228ac16c86e7031221b47074001835e002c003800f002a137400085410a96153428b8de505b20144301801b0ea21e7c00e90ad002e1c4427f8c4b1b7e34b4054809d004203840cb4021809a016414b8d4a803b003c27f8dc28037003c27f8db90cee34b200bcbe7001d0056005800f0002152c2a686c7002a04a43888df7005a333465d8cd519520b6413f8172802b003c26e846d002a0a6a000c6c701ca16b42d785ab0b42003c26e801500a2179447b81c90ed63a1c00b800117962e9c0f686770609005e00784dd0d8e039402885e50b5a16ac00881af0f7213fc33b829b02562e2a00ac0070016000c16c811705c24452007c00f000605c4043400f80160754007802b05b2005c0d78b7b0cfe015c16881db001600b416c80030d8e175c00280a102561c4402e8ca9042a32ec63080150a0632c200bc007001e03a40d78cd2801f05c4001c0070016000c097830f001d000e005800f0d8e047c26e816d02a608e40bc802b039e029409581290e2233245bd801109f632a40f8802d19760b646668037030a086422d82c10dce1d446a98cd5000632c2007c0070016005c0ea86c70cfe03a400782d9022e211c42288490e6e205c3cd80c30632179c17280a70eea060c1e184b90315003e005811f0d8e005c096816503aa19fc007822d013e09dc15781830116073c0b5854100360a542828101048210e200dc0070bce046440e879b00160c6c12b800700161b1c0c082ed0312268200bc0070016075436380e90f0e04bc04f804b002e0c4c00d81810d521aac11d82ed031206bc02d8dc71a6206cc4aa401b800e03a40d78d9a802f001c07481af1b65003e005800709e2075433f84d701d213dc3f38187102e00fa005c1af0015003637381ce8017003437887db002e0034007800b0d061adc010801d0036007a00ec00701d2003400e843880430a94006401f8fd2001a00dc00701d2133c3f187e70f02205c36581990bed005e00686fb0fa9004e0b880048017003c006801f00421bec33f80170de200c4041812d0306)) (q (ReplayFast.packedGroup 5 0x40038939001225344a4804720721fb43cd8059031224ea003c003000a000400386f5129200244a6804720721fb43cd80531269001e07f800180061bd40048003000e00044d0804709ee1fb43cd800b0d76016a005c003008e027c030400780061bd403d829e800b000c00280070012017c005818912fd002e0038009000a007c3f6879b03fe00844c8804312a500263788002800b000c0038005003e1fb439c87e1019213a40a5817100b9001e001800502961bc40e040058dea000e00980050012002c0b68241000600b401c807f000d002e004811f1c5e00740048005001613740a9823900820264073811f009e1f440bc80450e6a04d2005c02f00090026002800b0482000c0638057001d001600680130022002444584dd000a05b411c8015021240b40fc81e100760e6c05c81fa802b13740b68153047205e4816802a8023004c004888b09ba001401c8045001a02e403f816d02a608e4026810902f200ac2b9801103450036004800b89e200cc02886fb006100260d78009000a02c2004c009000a08a45d380bb0d1e002c6258049002a1b8400c81f3002e009c2a68db902623294121800c803302ec21c868f0b5e079c0be817501ca34b46df85050a963afc2e0875b125a1edc0598d4a802b001411480bb0d1e19fc0a481830116152c6e281f31b72015404880951949002e5d38da50e220fa46b586e102ce36c2004c00504522e9c05d8009014200540ee8eff0dbe1b8414186a9001500560048137194a1a3c5d38da5004e160c6dc8d6b02ce36c403282830d46003602a8dc4801307f4013801a800b000c18a800d023e0024002836d003216f405d80250cfe060c21c86af039e06fc14a8147006e179c2658f1d0186206c40e8a6b0f3613dc0108015004600fa00cc019004b000c18a800d00120db405d86e70cfe10e401284170852053c0ac90d8804b047c001815b02be00d42034019801a00241b681cf006e002400681cf2282047c002836d02d238cc23b810b0032009416481af0079009600480030022004c01281af1b6631240258dae801704040054001800200a4005405f800203ec005405d8226002a02dc26f00150166505800a80af0004231400787f2001a02ac0010f49014e359800a80a302b4003404f8892001a026c11b000d012e1e28006809302740034047899e001a022c0011121010e14e800a807f0004585403b8002247a01cc00113d900ce000894e80630004500402d800227ea012c2e90015008e176800a80430c6c005401580022bc2009c001132500360048003062a05c42a88003000a0c540068071001205c409f803b0cfe10e43b2400d8006) (ReplayFast.packedGroup 0 0x186f5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28818 : (runProg 6 (evenMask 217) (s28818,get4 s28818 0) p28818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h64 h76 h78 h84 h87 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1160,(R (R Z5054 u12 12) u76 76),Z1160,Z1160⟩,⟨Z2023,(R Z6794 u24 24),Z2023,Z2023⟩,⟨(R u127 Z2821 127),(R (R Z7782 u40 40) u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4100 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R (R Z5337 u84 84) u87 87),Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R Z7114 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u43 Z530 43),Z4576,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1604,Z5670,Z1604,Z1604⟩,⟨(R Z2483 u111 111),(R Z7375 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4968 u12 12) u76 76) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1863 u40 40),(R Z6262 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2648,Z7608,Z2648,Z2648⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1266,(R Z5223 u87 87),Z1266,Z1266⟩,⟨Z2081,Z6834,Z2081,Z2081⟩,Z2872⟩,⟨⟨(R u78 Z281 78),Z4232,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1435 u26 26),(R Z5377 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2294 u76 76),(R Z7203 u24 24),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4676,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1657,Z5750,Z1657,Z1657⟩,⟨(R u113 Z2515 113),(R Z7411 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3337⟩,⟨⟨Z962,(R (R Z4997 u12 12) u76 76),Z962,Z962⟩,⟨Z1886,(R Z6454 u24 24),Z1886,Z1886⟩,⟨Z2681,(R (R Z7652 u24 24) u94 94),Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1341 90),Z5264,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6926 u16 16) u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4338 u22 22),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1503,(R Z5446 u22 22),Z1503,Z1503⟩,⟨(R u109 Z2324 109),(R Z7324 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u78 Z719 78),(R (R Z4928 u12 12) u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1742,Z5860,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z7501 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩,⟨⟨Z1009,(R (R Z5015 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1949,(R Z6582 u94 94),Z1949,Z1949⟩,⟨Z2745,(R (R Z7674 u24 24) u40 40),Z2745,Z2745⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4068 u12 12) u76 76) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1371,Z5303,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R (R Z7056 u16 16) u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u65 Z440 65),Z4498,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5549 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2361 109),(R Z7349 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z772 u111 111),(R (R (R Z4947 u12 12) u76 76) u84 84),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1780,Z6082,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7540 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3501⟩,⟨⟨Z1124,(R (R Z5033 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1983,(R Z6758 u40 40),Z1983,Z1983⟩,⟨Z2783,(R (R Z7735 u40 40) u94 94),Z2783,Z2783⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,(R Z5199 u84 84),Z1164,Z1164⟩,⟨Z2032,(R Z6800 u40 40),Z2032,Z2032⟩,⟨Z2840,(R Z7788 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4106 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R Z5361 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2243 43),Z7135,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u107 Z554 107),Z4600,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1611 127),Z5699,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2495 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 Z3316 128)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4972 u12 12) u76 76) u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1870,(R Z6286 u16 16),Z1870,Z1870⟩,⟨Z2659,Z7628,Z2659,Z2659⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1279 u26 26),(R Z5229 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,(R Z6851 u94 94),Z2092,Z2092⟩,(R u128 Z2877 128)⟩,⟨⟨Z292,Z4248,Z292,Z292⟩,⟨(R u90 Z1452 90),(R Z5388 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),(R (R Z7295 u16 16) u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u109 Z659 109),Z4696,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1661 128),Z5774,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2519 113),(R (R Z7425 u24 24) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5002 u12 12) u76 76),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1890,(R Z6474 u24 24),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R (R Z7656 u24 24) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1348 90),Z5271,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2177,(R Z6974 u24 24),Z2177,Z2177⟩,Z2942⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4384 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1509,(R Z5481 u22 22),Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z7334 u16 16) u24 24) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3176⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z4932 u12 12) u76 76),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1755,(R Z6006 u40 40),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7505 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨(R Z1064 u22 22),(R (R Z5019 u12 12) u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z1965 u40 40),(R Z6606 u40 40),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2759 u22 22),(R Z7683 u24 24),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R (R Z4077 u12 12) u76 76),Z141,Z141⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z7063 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4518,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1574,(R Z5569 u87 87),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7356 u16 16) u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z776 u111 111),(R (R (R (R Z4952 u12 12) u22 22) u76 76) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1789 43),(R Z6122 u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z7570 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3519⟩,⟨⟨Z1131,(R (R Z5038 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1989,(R (R Z6773 u16 16) u40 40),Z1989,Z1989⟩,⟨Z2791,(R Z7739 u94 94),Z2791,Z2791⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),(R Z5204 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2044 u111 111),(R Z6819 u24 24),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7803 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4114 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,(R Z5367 u84 84),Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R Z7158 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3067⟩,⟨⟨(R Z559 u76 76),Z4616,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1625,Z5717,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z7393 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4976 u12 12) u76 76) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1877,(R Z6355 u24 24),Z1877,Z1877⟩,⟨Z2668,(R Z7639 u24 24),Z2668,Z2668⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1286 90),Z5248,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2099 u72 72),(R Z6863 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u8 Z302 8),(R Z4274 u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1468,(R Z5395 u84 84),Z1468,Z1468⟩,⟨(R u45 Z2311 45),(R (R Z7308 u16 16) u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u78 Z698 78),Z4716,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u128 Z1671 128),Z5781,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2524 49),(R Z7430 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z992,(R (R Z5006 u12 12) u76 76),Z992,Z992⟩,⟨Z1913,Z6506,Z1913,Z1913⟩,⟨(R u113 Z2718 113),(R (R Z7661 u24 24) u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5280,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2201,(R Z6995 u40 40),Z2201,Z2201⟩,Z2958⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z4404 u87 87),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1515 u94 94),(R Z5527 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z7338 u16 16) u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,Z6022,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7510 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨Z1077,(R (R Z5024 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1970,(R Z6658 u40 40),Z1970,Z1970⟩,⟨Z2773,Z7693,Z2773,Z2773⟩,Z3712⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4081 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1391,(R (R Z5329 u84 84) u87 87),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z7076 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z492 78),Z4536,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1580,(R Z5579 u87 87),Z1580,Z1580⟩,⟨Z2435,(R (R Z7363 u16 16) u94 94),Z2435,Z2435⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z4957 u12 12) u22 22) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u107 Z1819 107),Z6154,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z7583,Z2626,Z2626⟩,Z3536⟩,⟨⟨Z1140,(R (R Z5043 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1993,Z6780,Z1993,Z1993⟩,⟨(R Z2808 u63 63),(R Z7754 u40 40),(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5210 u22 22),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2076,(R Z6824 u24 24),Z2076,Z2076⟩,⟨(R u128 Z2868 128),(R Z7821 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z247,(R Z4200 u87 87),Z247,Z247⟩,⟨Z1420,(R Z5371 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2271 107),(R (R Z7176 u16 16) u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u45 Z634 45),Z4640,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5730,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7400,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩,⟨⟨Z957,(R (R Z4993 u12 12) u76 76),Z957,Z957⟩,⟨Z1881,Z6394,Z1881,Z1881⟩,⟨(R Z2677 u84 84),(R Z7647 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1306,Z5259,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6872 u40 40),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u8 Z310 8),(R Z4304 u84 84),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1477,(R Z5410 u84 84),Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z7318 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u78 Z710 78),(R (R (R Z4923 u12 12) u76 76) u87 87),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5805,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7455 u40 40) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨Z999,(R (R Z5010 u12 12) u76 76),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6542,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R (R Z7667 u24 24) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4064 u12 12) u22 22) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,Z5287,Z1360,Z1360⟩,⟨Z2205,(R Z7022 u40 40),Z2205,Z2205⟩,(R Z2971 u26 26)⟩,⟨⟨(R u1 Z411 1),Z4480,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1523,(R Z5544 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2356 109),(R Z7343 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z756,(R (R (R Z4942 u12 12) u76 76) u84 84),Z756,Z756⟩,⟨Z1774,Z6062,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩,⟨⟨(R Z1091 u87 87),(R (R Z5029 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1979,Z6694,Z1979,Z1979⟩,⟨Z2779,(R Z7719 u40 40),Z2779,Z2779⟩,Z3721⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4088 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1395,(R (R Z5333 u84 84) u87 87),Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R (R Z7109 u24 24) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u90 Z505 90),Z4556,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1589,Z5661,Z1589,Z1589⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7371 u16 16) u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R Z6242 u16 16),Z1853,Z1853⟩,⟨Z2641,(R Z7591 u40 40),Z2641,Z2641⟩,Z3560⟩,⟨⟨(R Z1145 u94 94),(R (R Z5048 u12 12) u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2017 u40 40),(R Z6784 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u127 Z2815 127),(R (R Z7776 u40 40) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,(R (R Z5194 u84 84) u87 87),Z1161,Z1161⟩,⟨Z2025,Z6795,Z2025,Z2025⟩,⟨(R u127 Z2827 127),(R (R Z7783 u40 40) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4102 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1401,(R (R Z5338 u84 84) u87 87),Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z7118,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u43 Z531 43),Z4580,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u127 Z1605 127),Z5678,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2490 49),(R (R Z7377 u16 16) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z883,(R (R (R Z4969 u12 12) u76 76) u87 87),Z883,Z883⟩,⟨Z1864,(R (R Z6270 u16 16) u40 40),Z1864,Z1864⟩,⟨Z2650,(R Z7612 u40 40),Z2650,Z2650⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1275 u26 26),(R Z5224 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,(R Z6842 u40 40),Z2083,Z2083⟩,Z2873⟩,⟨⟨(R u78 Z282 78),Z4236,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1440 90),(R Z5379 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2299 45),(R (R Z7229 u24 24) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4680,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1658 128),Z5755,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2516 113),Z7418,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3351⟩,⟨⟨Z982,(R (R Z4998 u12 12) u76 76),Z982,Z982⟩,⟨Z1887,(R (R Z6458 u24 24) u94 94),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R (R Z7653 u24 24) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1342 90),Z5266,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2155,(R Z6965 u40 40),Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z348 u72 72),(R Z4352 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1504,(R Z5450 u22 22),Z1504,Z1504⟩,⟨(R u109 Z2325 109),(R (R Z7326 u16 16) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z4929 u12 12) u76 76),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨(R u113 Z2550 113),(R Z7502 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3418⟩,⟨⟨(R Z1014 u24 24),(R (R Z5016 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1950,(R Z6586 u94 94),Z1950,Z1950⟩,⟨Z2748,(R (R Z7675 u24 24) u40 40),Z2748,Z2748⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4073 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨(R u43 Z2216 43),(R (R Z7059 u16 16) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2984⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5556 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7353 u16 16) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z773 u111 111),(R (R (R Z4948 u12 12) u76 76) u84 84),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1781,Z6086,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7554 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩,⟨⟨Z1125,(R (R Z5034 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1985,(R (R Z6767 u16 16) u24 24),Z1985,Z1985⟩,⟨Z2784,(R Z7736 u94 94),Z2784,Z2784⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1166,(R Z5200 u84 84),Z1166,Z1166⟩,⟨Z2035,Z6801,Z2035,Z2035⟩,⟨Z2841,(R Z7789 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4108 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,(R Z5364 u84 84),Z1408,Z1408⟩,⟨(R u43 Z2244 43),(R (R Z7139 u40 40) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u107 Z556 107),Z4604,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1614 127),Z5700,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2499 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3317⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4973 u12 12) u76 76) u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1874,(R Z6302 u24 24),Z1874,Z1874⟩,⟨Z2660,(R Z7633 u24 24),Z2660,Z2660⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1281 90),(R Z5232 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2096,(R Z6853 u94 94),Z2096,Z2096⟩,Z2878⟩,⟨⟨(R u78 Z293 78),(R (R Z4258 u84 84) u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5392 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2307 45),(R Z7299 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u109 Z660 109),Z4700,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1668,Z5776,Z1668,Z1668⟩,⟨(R u113 Z2521 113),(R Z7426 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨(R Z986 u84 84),(R (R Z5003 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1892 45),(R Z6478 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R (R Z7657 u24 24) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1349 90),Z5272,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2178,(R (R Z6976 u24 24) u40 40),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R u8 Z354 8),(R Z4388 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1510,(R Z5482 u22 22),Z1510,Z1510⟩,⟨Z2329,(R (R Z7335 u16 16) u24 24),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨Z724,(R (R Z4933 u12 12) u76 76),Z724,Z724⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7506 u24 24) u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨(R Z1065 u22 22),(R (R Z5021 u12 12) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1966 u40 40),(R Z6630 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2764,(R Z7688 u94 94),Z2764,Z2764⟩,Z3707⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z4078 u12 12) u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1385,(R (R Z5317 u22 22) u84 84),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R Z7064 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4520,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1575,(R Z5570 u87 87),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7358 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1807,(R Z6134 u94 94),Z1807,Z1807⟩,⟨(R u113 Z2614 113),(R (R Z7572 u24 24) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3521⟩,⟨⟨Z1133,(R (R Z5039 u12 12) u76 76),Z1133,Z1133⟩,⟨Z1990,(R Z6775 u16 16),Z1990,Z1990⟩,⟨Z2793,Z7741,Z2793,Z2793⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),(R Z5205 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2046 u111 111),(R (R Z6820 u24 24) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7805 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4116 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1412,(R Z5368 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R Z7159 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨Z1626,Z5719,Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z7395 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨Z936,(R (R (R Z4977 u12 12) u76 76) u87 87),Z936,Z936⟩,⟨Z1878,(R Z6366 u94 94),Z1878,Z1878⟩,⟨Z2671,(R (R Z7643 u24 24) u94 94),Z2671,Z2671⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1287 90),Z5249,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2100 u72 72),(R Z6869 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u8 Z305 8),(R Z4296 u84 84),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1471,(R Z5398 u84 84),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R Z7312 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u78 Z699 78),Z4724,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1672 u94 94),Z5786,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2526 49),Z7439,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3393⟩,⟨⟨Z993,(R (R Z5007 u12 12) u76 76),Z993,Z993⟩,⟨(R u109 Z1918 109),Z6518,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7663 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4061 u12 12) u22 22) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5281,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2202,(R (R Z7003 u40 40) u94 94),Z2202,Z2202⟩,Z2963⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4412 u87 87),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1516 u94 94),(R Z5529 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z7339 u16 16) u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z4938 u12 12) u76 76) u84 84) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,Z6046,Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z7517,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨Z1078,(R (R Z5025 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1972,Z6674,Z1972,Z1972⟩,⟨Z2775,(R Z7701 u94 94),Z2775,Z2775⟩,Z3713⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4082 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R (R Z5330 u84 84) u87 87),Z1392,Z1392⟩,⟨(R u107 Z2228 107),(R Z7089 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2993⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4540,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1583,(R Z5582 u87 87),Z1583,Z1583⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7364 u16 16) u40 40) u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z6158,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z7584,Z2628,Z2628⟩,Z3553⟩,⟨⟨(R Z1142 u94 94),(R (R Z5044 u12 12) u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1994,(R Z6781 u24 24),Z1994,Z1994⟩,⟨(R Z2809 u63 63),(R Z7757 u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5213 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2077,(R Z6825 u24 24),Z2077,Z2077⟩,⟨Z2869,Z7828,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z251 8),Z4212,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1422,(R Z5373 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R Z7180 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u45 Z637 45),Z4644,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5739,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7401,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨Z958,(R (R Z4994 u12 12) u76 76),Z958,Z958⟩,⟨Z1882,(R Z6402 u24 24),Z1882,Z1882⟩,⟨(R Z2678 u84 84),(R Z7648 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1335 90),Z5260,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6895 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2889⟩,⟨⟨Z320,(R Z4306 u84 84),Z320,Z320⟩,⟨Z1489,(R Z5415 u84 84),Z1489,Z1489⟩,⟨(R u109 Z2317 109),(R (R Z7320 u16 16) u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u78 Z712 78),(R (R Z4925 u12 12) u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5814,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7456 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3405⟩,⟨⟨Z1003,(R (R Z5012 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u109 Z1931 109),Z6554,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7669 u24 24),Z2731,Z2731⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4065 u12 12) u76 76) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,Z5295,Z1361,Z1361⟩,⟨Z2206,(R Z7024 u40 40),Z2206,Z2206⟩,(R Z2972 u26 26)⟩,⟨⟨(R u1 Z414 1),Z4484,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5545 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2357 109),(R (R Z7344 u16 16) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z758,(R (R (R Z4943 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1775,(R Z6066 u94 94),Z1775,Z1775⟩,⟨(R u49 Z2586 49),(R Z7532 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3496⟩,⟨⟨Z1093,(R (R Z5030 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1980,(R Z6722 u94 94),Z1980,Z1980⟩,⟨Z2780,(R Z7720 u40 40),Z2780,Z2780⟩,Z3733⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4090 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1397,(R (R Z5334 u84 84) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z7110 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨Z1599,Z5664,Z1599,Z1599⟩,⟨(R u128 Z2478 128),(R Z7372 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4963 u12 12) u22 22) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1858 u40 40),(R (R Z6246 u16 16) u24 24),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2645,Z7593,Z2645,Z2645⟩,Z3572⟩,⟨⟨(R Z1146 u94 94),(R (R Z5049 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2018 u40 40),(R Z6787 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2816,(R Z7778 u94 94),Z2816,Z2816⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1162,(R Z5197 u84 84),Z1162,Z1162⟩,⟨Z2026,Z6796,Z2026,Z2026⟩,⟨(R u127 Z2830 127),(R (R Z7784 u40 40) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4103 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1403,(R Z5352 u84 84),Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7128 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u43 Z532 43),Z4584,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u127 Z1608 127),Z5682,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2491 49),(R Z7378 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 Z3302 128)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z4970 u12 12) u76 76) u87 87),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1866,(R Z6278 u16 16),Z1866,Z1866⟩,⟨Z2651,(R Z7618 u40 40),Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R Z1276 u26 26),(R Z5225 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2086,Z6843,Z2086,Z2086⟩,(R u128 Z2874 128)⟩,⟨⟨(R u78 Z290 78),Z4240,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1443 90),(R Z5380 u84 84),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2300 45),(R (R Z7232 u24 24) u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3093⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4684,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z7423 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3352⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4999 u12 12) u76 76),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1888,(R Z6466 u24 24),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R (R (R Z7654 u24 24) u40 40) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1343 90),Z5269,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2175,(R Z6972 u24 24),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4360 u22 22),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1505,(R Z5454 u22 22),Z1505,Z1505⟩,⟨(R u109 Z2326 109),(R (R Z7332 u16 16) u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z4930 u12 12) u76 76),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1749,(R Z5982 u24 24),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R (R Z7503 u24 24) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z1042,(R (R Z5017 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1962,(R Z6590 u94 94),Z1962,Z1962⟩,⟨(R Z2756 u22 22),(R (R Z7676 u24 24) u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4074 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z5305,Z1382,Z1382⟩,⟨(R u43 Z2217 43),(R Z7060 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u90 Z2985 90)⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨Z1572,(R Z5557 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z7354 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R Z774 u111 111),(R (R (R Z4949 u12 12) u76 76) u84 84),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1782,Z6090,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7568 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3512⟩,⟨⟨Z1127,(R (R Z5036 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1986,(R (R Z6770 u16 16) u94 94),Z1986,Z1986⟩,⟨Z2786,(R Z7737 u94 94),Z2786,Z2786⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5201 u84 84),Z1167,Z1167⟩,⟨Z2038,(R Z6812 u40 40),Z2038,Z2038⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7792 u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4110 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1409,(R Z5365 u84 84),Z1409,Z1409⟩,⟨(R u43 Z2245 43),(R Z7146 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),Z4608,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u127 Z1617 127),Z5705,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2505 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R u90 Z926 90),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1875,(R Z6326 u40 40),Z1875,Z1875⟩,⟨Z2662,(R Z7635 u24 24),Z2662,Z2662⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1283 90),(R Z5233 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u72 72),(R Z6857 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2879⟩,⟨⟨(R Z296 u72 72),(R Z4270 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1466,(R Z5393 u84 84),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R (R Z7301 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3098⟩,⟨⟨(R u109 Z663 109),Z4704,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u128 Z1669 128),Z5777,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨Z2522,(R (R Z7428 u24 24) u40 40),Z2522,Z2522⟩,Z3378⟩,⟨⟨(R Z988 u87 87),(R (R Z5004 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1904 45),(R Z6486 u24 24),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),(R (R Z7658 u24 24) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3653⟩⟩,⟨⟨⟨Z88,(R (R Z4056 u12 12) u76 76),Z88,Z88⟩,⟨(R u90 Z1353 90),Z5275,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2195,Z6982,Z2195,Z2195⟩,Z2947⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4392 u87 87),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1513 u94 94),(R Z5521 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z7336 u16 16) u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4934 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,Z6014,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z7507 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨(R Z1067 u22 22),(R (R Z5022 u12 12) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z1967 u40 40),Z6634,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2769,Z7689,Z2769,Z2769⟩,Z3708⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4079 u12 12) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1387,(R (R Z5319 u22 22) u84 84),Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R Z7065 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4524,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1577,(R Z5574 u87 87),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7360 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4955 u12 12) u22 22) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1815 107),(R Z6146 u40 40),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R Z7574 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3522⟩,⟨⟨Z1134,(R (R Z5040 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1991,(R Z6777 u16 16),Z1991,Z1991⟩,⟨Z2794,(R Z7742 u40 40),Z2794,Z2794⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1242,(R Z5206 u84 84),Z1242,Z1242⟩,⟨(R Z2047 u111 111),(R Z6821 u24 24),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7813,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4192 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,(R Z5369 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R Z7160 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u45 Z631 45),Z4632,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5723,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),Z7398,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩,⟨⟨Z941,(R (R Z4991 u12 12) u76 76),Z941,Z941⟩,⟨Z1879,Z6374,Z1879,Z1879⟩,⟨Z2675,(R Z7644 u24 24),Z2675,Z2675⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z5253,Z1292,Z1292⟩,⟨(R Z2101 u72 72),(R Z6870 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u8 Z308 8),(R Z4300 u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1474,(R Z5403 u84 84),Z1474,Z1474⟩,⟨(R u109 Z2314 109),(R (R Z7314 u16 16) u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5793,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7444 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩,⟨⟨Z997,(R (R Z5008 u12 12) u76 76),Z997,Z997⟩,⟨(R u109 Z1924 109),Z6526,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R Z7664 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4062 u12 12) u22 22) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5282,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2203,(R Z7010 u40 40),Z2203,Z2203⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4414 u87 87),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1517 u94 94),(R Z5530 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2335 45),(R (R Z7340 u16 16) u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3186 128)⟩,⟨⟨Z751,(R (R (R Z4940 u12 12) u76 76) u84 84),Z751,Z751⟩,⟨Z1772,(R Z6054 u24 24),Z1772,Z1772⟩,⟨Z2575,(R Z7522 u94 94),Z2575,Z2575⟩,Z3491⟩,⟨⟨(R Z1089 u87 87),(R (R Z5026 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1975,Z6682,Z1975,Z1975⟩,⟨Z2776,Z7708,Z2776,Z2776⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4083 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1393,(R (R Z5331 u84 84) u87 87),Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R Z7095 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨(R u78 Z503 78),Z4544,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1584,Z5653,Z1584,Z1584⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7366 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6186 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R Z7588 u94 94),Z2633,Z2633⟩,Z3557⟩,⟨⟨(R Z1143 u94 94),(R (R Z5045 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1995,Z6782,Z1995,Z1995⟩,⟨Z2810,(R (R Z7770 u40 40) u94 94),Z2810,Z2810⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5214 u22 22),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2078,Z6829,Z2078,Z2078⟩,⟨Z2870,(R Z7834 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z260 8),Z4220,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1431,(R Z5374 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2274 107),(R (R Z7182 u16 16) u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3080⟩,⟨⟨(R u45 Z638 45),Z4656,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5741,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7402 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3326⟩,⟨⟨Z959,(R (R Z4995 u12 12) u76 76),Z959,Z959⟩,⟨Z1884,(R Z6426 u40 40),Z1884,Z1884⟩,⟨(R Z2679 u84 84),(R Z7649 u24 24),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1336 90),Z5262,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6920 u16 16) u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2893⟩,⟨⟨Z341,(R (R Z4316 u22 22) u87 87),Z341,Z341⟩,⟨Z1490,(R (R Z5423 u22 22) u87 87),Z1490,Z1490⟩,⟨(R u109 Z2322 109),(R Z7321 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u78 Z715 78),(R (R Z4926 u12 12) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5830,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7489 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3412⟩,⟨⟨Z1004,(R (R Z5013 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1939,(R Z6574 u94 94),Z1939,Z1939⟩,⟨Z2734,(R Z7671 u24 24),Z2734,Z2734⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4066 u12 12) u76 76) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,Z5296,Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z7032,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z429,Z4492,Z429,Z429⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5546 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7345 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨Z764,(R (R (R Z4944 u12 12) u76 76) u84 84),Z764,Z764⟩,⟨Z1778,Z6074,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z7533 u40 40) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨(R Z1094 u87 87),(R (R Z5031 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1981,(R Z6725 u40 40),Z1981,Z1981⟩,⟨Z2781,(R Z7733 u94 94),Z2781,Z2781⟩,Z3735⟩⟩,⟨⟨⟨Z194,(R (R Z4092 u12 12) u76 76),Z194,Z194⟩,⟨Z1398,(R (R Z5335 u84 84) u87 87),Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R Z7111 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z525 43),Z4568,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z5666,Z1601,Z1601⟩,⟨(R u128 Z2480 128),(R Z7373 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4964 u12 12) u22 22) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1860 u40 40),(R (R Z6257 u16 16) u94 94),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2646,(R (R Z7599 u40 40) u94 94),Z2646,Z2646⟩,Z3578⟩,⟨⟨(R Z1147 u94 94),(R (R Z5051 u12 12) u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2020 u40 40),Z6788,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u127 Z2818 127),(R Z7779 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R Z5198 u84 84),Z1163,Z1163⟩,⟨Z2029,(R Z6797 u94 94),Z2029,Z2029⟩,⟨(R Z2836 u87 87),(R Z7787 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4104 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1404,(R Z5360 u84 84),Z1404,Z1404⟩,⟨Z2242,Z7130,Z2242,Z2242⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z551 107),Z4592,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1610,Z5685,Z1610,Z1610⟩,⟨(R u49 Z2492 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z4971 u12 12) u76 76) u87 87),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1867,(R Z6282 u16 16),Z1867,Z1867⟩,⟨Z2652,(R Z7620 u40 40),Z2652,Z2652⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1278 u26 26),(R Z5226 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2087,(R (R Z6850 u40 40) u94 94),Z2087,Z2087⟩,(R u128 Z2875 128)⟩,⟨⟨(R u78 Z291 78),Z4244,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1446,(R Z5385 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2301 45),(R Z7234 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u109 Z657 109),Z4688,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1660 128),Z5771,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2518 113),(R Z7424 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5000 u12 12) u76 76),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1889,(R (R Z6470 u24 24) u40 40),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R (R Z7655 u24 24) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1347 90),Z5270,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2176,(R (R Z6973 u24 24) u94 94),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4380 u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1507,(R Z5459 u22 22),Z1507,Z1507⟩,⟨(R u109 Z2327 109),(R (R Z7333 u16 16) u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3158⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4931 u12 12) u76 76),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1754,(R Z5994 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7504 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨(R Z1063 u22 22),(R (R Z5018 u12 12) u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z1964 u40 40),(R Z6594 u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2757 u22 22),(R Z7678 u24 24),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3686⟩⟩,⟨⟨⟨Z139,(R (R Z4076 u12 12) u76 76),Z139,Z139⟩,⟨Z1383,Z5307,Z1383,Z1383⟩,⟨(R u43 Z2218 43),(R (R Z7062 u16 16) u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2987 90)⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨Z1573,(R Z5561 u87 87),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7355 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z775 u111 111),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1784,Z6094,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R (R Z7569 u24 24) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3517⟩,⟨⟨Z1128,(R (R Z5037 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1988,(R Z6771 u16 16),Z1988,Z1988⟩,⟨Z2787,(R Z7738 u94 94),Z2787,Z2787⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1168,(R Z5203 u84 84),Z1168,Z1168⟩,⟨(R Z2043 u111 111),Z6813,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7797 u40 40),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4112 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,(R Z5366 u84 84),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z7152 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3052⟩,⟨⟨(R u107 Z558 107),Z4612,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1619 u87 87),Z5715,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),(R Z7390 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨(R u90 Z927 90),(R (R (R Z4975 u12 12) u76 76) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1876,(R Z6354 u24 24),Z1876,Z1876⟩,⟨Z2666,(R (R Z7637 u24 24) u40 40),Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1284 90),Z5247,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2098 u72 72),Z6858,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u128 Z2880 128)⟩,⟨⟨Z300,(R Z4272 u84 84),Z300,Z300⟩,⟨Z1467,(R Z5394 u84 84),Z1467,Z1467⟩,⟨(R u45 Z2310 45),(R Z7305 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3102⟩,⟨⟨(R u109 Z664 109),Z4712,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1670 128),Z5780,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2523 49),(R Z7429 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3380⟩,⟨⟨Z991,(R (R Z5005 u12 12) u76 76),Z991,Z991⟩,⟨(R u45 Z1905 45),(R Z6498 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R Z7660 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5279,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2198,(R Z6992 u94 94),Z2198,Z2198⟩,Z2949⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),(R Z4400 u87 87),(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R Z1514 u94 94),(R Z5522 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2331 45),(R (R (R Z7337 u16 16) u24 24) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4935 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,Z6018,Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R Z7508 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨Z1076,(R (R Z5023 u12 12) u76 76),Z1076,Z1076⟩,⟨(R Z1969 u40 40),Z6646,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2770,(R Z7691 u40 40),Z2770,Z2770⟩,Z3710⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4080 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1388,(R (R Z5328 u84 84) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R Z7066 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4532,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1578,(R Z5578 u87 87),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7362 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1818 107),Z6150,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z7576 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3524⟩,⟨⟨Z1137,(R (R Z5042 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1992,Z6779,Z1992,Z1992⟩,⟨Z2797,Z7746,Z2797,Z2797⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5208 u22 22) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R Z2048 u111 111),(R (R Z6823 u24 24) u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2867,(R Z7818 u40 40),Z2867,Z2867⟩⟩,⟨⟨Z244,(R Z4196 u22 22),Z244,Z244⟩,⟨Z1418,(R Z5370 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z7165,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u45 Z633 45),Z4636,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5728,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7399 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323⟩,⟨⟨Z953,(R (R Z4992 u12 12) u76 76),Z953,Z953⟩,⟨Z1880,Z6386,Z1880,Z1880⟩,⟨(R Z2676 u84 84),(R (R Z7646 u24 24) u40 40),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1293,Z5258,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6871 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2885⟩,⟨⟨(R u8 Z309 8),(R Z4302 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1475,(R Z5409 u84 84),Z1475,Z1475⟩,⟨(R u109 Z2315 109),(R Z7316 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z708 78),(R (R (R Z4922 u12 12) u22 22) u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5802,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),Z7448,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3397⟩,⟨⟨Z998,(R (R Z5009 u12 12) u76 76),Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z6534 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z7665 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5283,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2204,(R Z7016 u40 40),Z2204,Z2204⟩,(R Z2970 u26 26)⟩,⟨⟨Z406,(R Z4416 u87 87),Z406,Z406⟩,⟨Z1518,(R Z5532 u87 87),Z1518,Z1518⟩,⟨(R u45 Z2337 45),(R (R Z7341 u16 16) u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z755,(R (R (R Z4941 u12 12) u76 76) u84 84),Z755,Z755⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R u49 Z2576 49),(R Z7525 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3493⟩,⟨⟨(R Z1090 u87 87),(R (R Z5027 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1976,Z6693,Z1976,Z1976⟩,⟨Z2778,(R Z7718 u40 40),Z2778,Z2778⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4084 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,(R (R Z5332 u84 84) u87 87),Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R Z7101 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4548,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1586,Z5655,Z1586,Z1586⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7370 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R Z6234 u16 16),Z1837,Z1837⟩,⟨Z2639,Z7589,Z2639,Z2639⟩,Z3559⟩,⟨⟨Z1144,(R (R Z5047 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1996,Z6783,Z1996,Z1996⟩,⟨(R Z2813 u63 63),(R Z7772 u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R Z5218 u22 22),Z1254,Z1254⟩,⟨Z2080,(R Z6833 u40 40),Z2080,Z2080⟩,(R u128 Z2871 128)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4224,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5376 u84 84),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u107 Z2276 107),(R Z7184 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4666,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1656,Z5748,Z1656,Z1656⟩,⟨(R u113 Z2514 113),Z7406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3328⟩,⟨⟨Z960,(R (R Z4996 u12 12) u76 76),Z960,Z960⟩,⟨Z1885,(R Z6450 u24 24),Z1885,Z1885⟩,⟨(R Z2680 u84 84),(R Z7650 u24 24),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1337 90),Z5263,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z344,(R Z4324 u22 22),Z344,Z344⟩,⟨Z1492,(R Z5443 u22 22),Z1492,Z1492⟩,⟨(R u109 Z2323 109),(R (R Z7323 u16 16) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z4927 u12 12) u76 76),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1731,Z5833,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7496,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3413⟩,⟨⟨Z1005,(R (R Z5014 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1943,(R (R Z6578 u40 40) u94 94),Z1943,Z1943⟩,⟨Z2736,(R (R Z7673 u24 24) u40 40),Z2736,Z2736⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4067 u12 12) u76 76) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1365,Z5298,Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R Z7055 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5548 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2360 109),(R (R Z7347 u16 16) u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z767,(R (R (R Z4946 u12 12) u76 76) u84 84),Z767,Z767⟩,⟨Z1779,(R Z6078 u40 40),Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z7534 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩,⟨⟨Z1122,(R (R Z5032 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1982,(R Z6742 u40 40),Z1982,Z1982⟩,⟨Z2782,(R Z7734 u94 94),Z2782,Z2782⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4096 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1399,(R (R Z5336 u84 84) u87 87),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R (R Z7112 u24 24) u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u43 Z528 43),Z4572,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u127 Z1602 127),Z5667,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u128 Z2481 128),(R Z7374 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4967 u12 12) u76 76) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1862 u40 40),(R (R Z6258 u16 16) u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2647,(R Z7601 u94 94),Z2647,Z2647⟩,Z3582⟩,⟨⟨Z1159,(R (R Z5052 u12 12) u76 76),Z1159,Z1159⟩,⟨(R Z2021 u40 40),Z6793,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2819,(R Z7780 u94 94),Z2819,Z2819⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28818 ok28818)
