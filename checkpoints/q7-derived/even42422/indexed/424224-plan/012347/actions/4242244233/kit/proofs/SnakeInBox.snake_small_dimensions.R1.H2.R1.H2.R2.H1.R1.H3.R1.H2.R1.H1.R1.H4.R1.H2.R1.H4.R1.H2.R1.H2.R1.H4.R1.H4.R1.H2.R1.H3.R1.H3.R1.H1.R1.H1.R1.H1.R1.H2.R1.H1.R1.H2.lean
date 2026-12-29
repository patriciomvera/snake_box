import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30213 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34291445439) (lf 3589) (lf 3589)) (node (lf 31182900388) (lf 22586376208) (lf 31182900388) (lf 31182900388)) (node (lf 31329718981) (lf 28479367226) (lf 31329718981) (lf 31329718981)) (node (lf 60657319) (lf 22294847526) (lf 60657319) (lf 60657319))) (node (node (lf 22722974341) (lf 203051) (lf 22722974341) (lf 22722974341)) (node (lf 16378768215182) (lf 14039199553560) (lf 16378768215182) (lf 16378768215182)) (node (lf 107089) (lf 8883536441438320) (lf 107089) (lf 107089)) (node (lf 34019333805) (lf 34423760944) (lf 34019333805) (lf 34019333805))) (node (node (lf 6581131785) (lf 211297) (lf 6581131785) (lf 6581131785)) (node (lf 16930540702870) (lf 34124362782) (lf 16930540702870) (lf 16930540702870)) (node (lf 60999) (lf 6696318960945160) (lf 60999) (lf 60999)) (node (lf 34557255401) (lf 17623374417982) (lf 34557255401) (lf 34557255401))) (node (node (lf 40707210) (lf 26894700574) (lf 40707210) (lf 40707210)) (node (lf 17070649) (lf 17481634741320) (lf 17070649) (lf 17070649)) (node (lf 32815693) (lf 8597238751192084) (lf 32815693) (lf 32815693)) (lf 13237654827085880))) (node (node (node (lf 3412485) (lf 34560402113) (lf 3412485) (lf 3412485)) (node (lf 31452124810) (lf 7261743893483536) (lf 31452124810) (lf 31452124810)) (node (lf 53843595) (lf 8458431312731200) (lf 53843595) (lf 53843595)) (node (lf 31333388969) (lf 8597928361883686) (lf 31333388969) (lf 31333388969))) (node (node (lf 37558923) (lf 220471) (lf 37558923) (lf 37558923)) (node (lf 63532211) (lf 28498241566) (lf 63532211) (lf 63532211)) (node (lf 15187876369) (lf 34418280484) (lf 15187876369) (lf 15187876369)) (node (lf 8882779749193900) (lf 8386961177345074) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 27955370120) (lf 199021) (lf 27955370120) (lf 27955370120)) (node (lf 17070651) (lf 17481623703582) (lf 17070651) (lf 17070651)) (node (lf 126615) (lf 11288799365132) (lf 126615) (lf 126615)) (node (lf 64349875) (lf 17624191786092) (lf 64349875) (lf 64349875))) (node (node (lf 17055249) (lf 26218119214) (lf 17055249) (lf 17055249)) (node (lf 10353936901) (lf 26888683592) (lf 10353936901) (lf 10353936901)) (node (lf 54887) (lf 17624974026772) (lf 54887) (lf 54887)) (lf 32831083))) (node (node (node (lf 51726981) (lf 208137) (lf 51726981) (lf 51726981)) (node (lf 16243074877580) (lf 12527360031768) (lf 16243074877580) (lf 16243074877580)) (node (lf 31864494795) (lf 16519547371592) (lf 31864494795) (lf 31864494795)) (node (lf 8742248285049000) (lf 17617463572522) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 23257750149) (lf 209221) (lf 23257750149) (lf 23257750149)) (node (lf 30702137) (lf 34136456222) (lf 30702137) (lf 30702137)) (node (lf 16520780028104) (lf 16797529598002) (lf 16520780028104) (lf 16520780028104)) (node (lf 34288819919) (lf 16243326221368) (lf 34288819919) (lf 34288819919))) (node (node (lf 20440228996) (lf 213369) (lf 20440228996) (lf 20440228996)) (node (lf 8740697631) (lf 17345794844702) (lf 8740697631) (lf 8740697631)) (node (lf 56988313) (lf 17623898183692) (lf 56988313) (lf 56988313)) (lf 34022484693)) (node (node (lf 84517) (lf 27700019278) (lf 84517) (lf 84517)) (node (lf 20746823) (lf 17478134035502) (lf 20746823) (lf 20746823)) (node (lf 27576901) (lf 7330603494040612) (lf 27576901) (lf 27576901)) (lf 6849877879488034876))) (node (node (node (lf 52252295) (lf 217375) (lf 52252295) (lf 52252295)) (node (lf 14910510607) (lf 17065018716184) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732934) (lf 17482429022286) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8812479994762410) (lf 34409052208) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23526186631) (lf 209233) (lf 23526186631) (lf 23526186631)) (node (lf 15988453943) (lf 14180660309022) (lf 15988453943) (lf 15988453943)) (node (lf 32940337813) (lf 34409070140) (lf 32940337813) (lf 32940337813)) (node (lf 15195757137) (lf 17618542037052) (lf 15195757137) (lf 15195757137))) (node (node (lf 14955017) (lf 215423) (lf 14955017) (lf 14955017)) (node (lf 17062194719) (lf 16516072398894) (lf 17062194719) (lf 17062194719)) (node (lf 114379) (lf 16786641678350) (lf 114379) (lf 114379)) (lf 66974455)) (node (node (lf 23532490375) (lf 22586342416) (lf 23532490375) (lf 23532490375)) (node (lf 14112033289) (lf 8950049110786102) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 8597928093448228) (lf 60132005) (lf 60132005)) (lf 9024618900871356)))) (node (node (node (node (lf 69253) (lf 9024756340341950) (lf 69253) (lf 69253)) (node (lf 87595) (lf 23123247120) (lf 87595) (lf 87595)) (node (lf 8177645701663940) (lf 34124382266) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16270021221) (lf 12254361707558) (lf 16270021221) (lf 16270021221))) (node (node (lf 27022140041) (lf 201009) (lf 27022140041) (lf 27022140041)) (node (lf 15179472401) (lf 16513104920600) (lf 15179472401) (lf 15179472401)) (node (lf 10892384785) (lf 34418268172) (lf 10892384785) (lf 10892384785)) (node (lf 32408717997) (lf 14317562916914) (lf 32408717997) (lf 32408717997))) (node (node (lf 12853769) (lf 218465) (lf 12853769) (lf 12853769)) (node (lf 16257413687) (lf 14594320924702) (lf 16257413687) (lf 16257413687)) (node (lf 114393) (lf 16373517934600) (lf 114393) (lf 114393)) (node (lf 32408720081) (lf 17624985036862) (lf 32408720081) (lf 32408720081))) (node (node (lf 31245) (lf 25183774) (lf 31245) (lf 31245)) (node (lf 34544647869) (lf 17482440047694) (lf 34544647869) (lf 34544647869)) (node (lf 66435797) (lf 16787446984724) (lf 66435797) (lf 66435797)) (lf 34559355625))) (node (node (node (lf 18094597) (lf 17695063007424) (lf 18094597) (lf 18094597)) (node (lf 31855040165) (lf 14038125811728) (lf 31855040165) (lf 31855040165)) (node (lf 8247326714725514) (lf 17343110496320) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481411273) (lf 17623368126502) (lf 33481411273) (lf 33481411273))) (node (node (lf 40705675) (lf 215355) (lf 40705675) (lf 40705675)) (node (lf 16020019) (lf 33866971166) (lf 16020019) (lf 16020019)) (node (lf 15192072721) (lf 34404351530) (lf 15192072721) (lf 15192072721)) (node (lf 17075330607) (lf 8599304362041394) (lf 17075330607) (lf 17075330607))) (node (node (lf 47001235) (lf 209261) (lf 47001235) (lf 47001235)) (node (lf 32799291) (lf 17069842143262) (lf 32799291) (lf 32799291)) (node (lf 23374409) (lf 17615039779852) (lf 23374409) (lf 23374409)) (lf 125557)) (node (node (lf 33305) (lf 51167290) (lf 33305) (lf 33305)) (node (lf 28642218693) (lf 32257400928) (lf 28642218693) (lf 28642218693)) (node (lf 124645) (lf 11704337454116) (lf 124645) (lf 124645)) (lf 32302651))) (node (node (node (lf 10228231) (lf 206093) (lf 10228231) (lf 10228231)) (node (lf 6589011471) (lf 14039194287128) (lf 6589011471) (lf 6589011471)) (node (lf 31867642573) (lf 8458432923343948) (lf 31867642573) (lf 31867642573)) (node (lf 29152811) (lf 12943168136240) (lf 29152811) (lf 29152811))) (node (node (lf 11839114384516) (lf 216393) (lf 11839114384516) (lf 11839114384516)) (node (lf 16009749) (lf 13767268129822) (lf 16009749) (lf 16009749)) (node (lf 16520779501712) (lf 29980392504) (lf 16520779501712) (lf 16520779501712)) (node (lf 34288293551) (lf 34411153464) (lf 34288293551) (lf 34288293551))) (node (node (lf 77335) (lf 199555) (lf 77335) (lf 77335)) (node (lf 17062723127) (lf 33855422494) (lf 17062723127) (lf 17062723127)) (node (lf 63069) (lf 11289067800590) (lf 63069) (lf 63069)) (lf 17350658483412)) (node (node (lf 23129574020) (lf 17483252431956) (lf 23129574020) (lf 23129574020)) (node (lf 60658375) (lf 14591908161582) (lf 60658375) (lf 60658375)) (node (lf 28625445) (lf 8597240898675748) (lf 28625445) (lf 28625445)) (lf 34023009005))) (node (node (node (lf 4758336132710927364) (lf 198949) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 25681548967) (lf 6767377047903256) (lf 25681548967) (lf 25681548967)) (node (lf 32132931271) (lf 17070915895380) (lf 32132931271) (lf 32132931271)) (node (lf 16805844557) (lf 16793084132400) (lf 16805844557) (lf 16805844557))) (node (node (lf 14175577117830) (lf 217429) (lf 14175577117830) (lf 14175577117830)) (node (lf 5586648824694721558) (lf 17066889341982) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600134121530564) (lf 16797532743742) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 15195742769) (lf 8319479992864828) (lf 15195742769) (lf 15195742769))) (node (node (lf 20574709896) (lf 26210221072) (lf 20574709896) (lf 20574709896)) (node (lf 34276212399) (lf 17066901958710) (lf 34276212399) (lf 34276212399)) (node (lf 128715) (lf 17624167144462) (lf 128715) (lf 128715)) (lf 64874167)) (node (node (lf 31052357287) (lf 19342572560) (lf 31052357287) (lf 31052357287)) (node (lf 5911824443228325896) (lf 14592981903414) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 8598065532402724) (lf 27577895) (lf 27577895)) (lf 9024618093459644)))) (node (node (node (node (lf 71303) (lf 34560932601) (lf 71303) (lf 71303)) (node (lf 10492234943714850) (lf 19352548368) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8177645701663880) (lf 7261750335934528) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12674084653025352) (lf 12941557526566) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 7048439726935172) (lf 211253) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10703754299202576) (lf 45174814) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 15192072783) (lf 14523743364132) (lf 15192072783) (lf 15192072783)) (node (lf 34019330765) (lf 34406428722) (lf 34019330765) (lf 34019330765))) (node (node (lf 28089589389) (lf 202083) (lf 28089589389) (lf 28089589389)) (node (lf 31748633) (lf 17343110479902) (lf 31748633) (lf 31748633)) (node (lf 108231) (lf 8597237140579336) (lf 108231) (lf 108231)) (node (lf 16593399697616) (lf 8389851421921360) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 5155429569463331854) (lf 33337176094) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 67207870) (lf 33866971232) (lf 67207870) (lf 67207870)) (node (lf 48719) (lf 8316450967156756) (lf 48719) (lf 48719)) (lf 17625670871272))) (node (node (node (lf 39129733) (lf 206083) (lf 39129733) (lf 39129733)) (node (lf 25412586125) (lf 14587881629712) (lf 25412586125) (lf 25412586125)) (node (lf 14651005509) (lf 7262026287585352) (lf 14651005509) (lf 14651005509)) (node (lf 33483510441) (lf 34404327466) (lf 33483510441) (lf 33483510441))) (node (node (lf 53302923) (lf 211265) (lf 53302923) (lf 53302923)) (node (lf 16016933) (lf 45118494) (lf 16016933) (lf 16016933)) (node (lf 28105874065) (lf 29985120304) (lf 28105874065) (lf 28105874065)) (node (lf 6597710796861000750) (lf 8601365946358834) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 22293011) (lf 211313) (lf 22293011) (lf 22293011)) (node (lf 64061) (lf 27674057758) (lf 64061) (lf 64061)) (node (lf 31769177) (lf 8597237677450252) (lf 31769177) (lf 31769177)) (lf 32830069)) (node (node (lf 49729) (lf 16518473613347) (lf 49729) (lf 49729)) (node (lf 30791801541) (lf 12530313882670) (lf 30791801541) (lf 30791801541)) (node (lf 118467) (lf 22026412068) (lf 118467) (lf 118467)) (lf 66451179))) (node (node (node (lf 18632199) (lf 206095) (lf 18632199) (lf 18632199)) (node (lf 14911036967) (lf 16513104886808) (lf 14911036967) (lf 14911036967)) (node (lf 7754883078391948) (lf 17344721109068) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 65919723) (lf 25248690224) (lf 65919723) (lf 65919723))) (node (node (lf 73231) (lf 215373) (lf 73231) (lf 73231)) (node (lf 10840917301282836) (lf 16516057685022) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 108227) (lf 14318905892924) (lf 108227) (lf 108227)) (node (lf 8953355324476622) (lf 34420609080) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14429703) (lf 213919) (lf 14429703) (lf 14429703)) (node (lf 8471211567) (lf 17486992433182) (lf 8471211567) (lf 8471211567)) (node (lf 63003) (lf 6626363338413070) (lf 63003) (lf 63003)) (lf 126583)) (node (node (lf 30646815364) (lf 34142485600) (lf 30646815364) (lf 30646815364)) (node (lf 60657287) (lf 8883527583068206) (lf 60657287) (lf 60657287)) (node (lf 64344805) (lf 13491047002148) (lf 64344805) (lf 64344805)) (lf 34560404189))) (node (node (node (lf 9293625259201028) (lf 208165) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 32128196267) (lf 12527371054104) (lf 32128196267) (lf 32128196267)) (node (lf 27836386959) (lf 8883532683341908) (lf 27836386959) (lf 27836386959)) (node (lf 16805841485) (lf 16383181627440) (lf 16805841485) (lf 16805841485))) (node (node (lf 14179603649670) (lf 213335) (lf 14179603649670) (lf 14179603649670)) (node (lf 5588619561984085014) (lf 26862449694) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600133718083732) (lf 16245742151248) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 15194169905) (lf 8390123615475772) (lf 15194169905) (lf 15194169905))) (node (node (lf 29031214216) (lf 26212352024) (lf 29031214216) (lf 29031214216)) (node (lf 34141732526) (lf 14044587137088) (lf 34141732526) (lf 34141732526)) (node (lf 113245) (lf 6696320571557908) (lf 113245) (lf 113245)) (lf 127609)) (node (node (lf 15828877659782) (lf 14175560023056) (lf 15828877659782) (lf 15828877659782)) (node (lf 31325523653) (lf 17479207796790) (lf 31325523653) (lf 31325523653)) (node (lf 62771943) (lf 8599302482993188) (lf 62771943) (lf 62771943)) (lf 13449173914926142)))) (node (node (node (node (lf 99979) (lf 34560930497) (lf 99979) (lf 99979)) (node (lf 31586604683) (lf 13213492084752) (lf 31586604683) (lf 31586604683)) (node (lf 20223499) (lf 7262025213843520) (lf 20223499) (lf 20223499)) (node (lf 32407670473) (lf 6697972254930982) (lf 32407670473) (lf 32407670473))) (node (node (lf 11278859) (lf 210231) (lf 11278859) (lf 11278859)) (node (lf 15494707) (lf 25813876766) (lf 15494707) (lf 15494707)) (node (lf 15187876425) (lf 14525353983012) (lf 15187876425) (lf 15187876425)) (node (lf 8882986311862476) (lf 8386823738390578) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 14313150027912) (lf 201065) (lf 14313150027912) (lf 14313150027912)) (node (lf 5660817894048293914) (lf 26868748318) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126687) (lf 17618528405512) (lf 126687) (lf 126687)) (node (lf 124531) (lf 17624989755472) (lf 124531) (lf 124531))) (node (node (lf 49695) (lf 27431620684) (lf 49695) (lf 49695)) (node (lf 102083) (lf 24472764470) (lf 102083) (lf 102083)) (node (lf 130783) (lf 8598063384919060) (lf 130783) (lf 130783)) (lf 17625670340824))) (node (node (node (lf 43326085) (lf 198921) (lf 43326085) (lf 43326085)) (node (lf 12942525941900) (lf 17474107523088) (lf 12942525941900) (lf 12942525941900)) (node (lf 5984586550283113540) (lf 8458432386473032) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 8742248285587624) (lf 17616121390122) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 9434636550935556) (lf 222127) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 30696997) (lf 45137950) (lf 30696997) (lf 30696997)) (node (lf 32401365705) (lf 12943174170674) (lf 32401365705) (lf 32401365705)) (node (lf 32409245359) (lf 16243057784888) (lf 32409245359) (lf 32409245359))) (node (node (lf 22292997) (lf 219505) (lf 22292997) (lf 22292997)) (node (lf 66157228) (lf 17482429013022) (lf 66157228) (lf 66157228)) (node (lf 56994505) (lf 8316449893414924) (lf 56994505) (lf 56994505)) (lf 34022484723)) (node (node (lf 10139704829161488) (lf 26894712904) (lf 10139704829161488) (lf 10139704829161488)) (node (lf 8036082504795268) (lf 13217510224942) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16661580728514) (lf 12254093272100) (lf 16661580728514) (lf 16661580728514)) (lf 13378667733375068))) (node (node (node (lf 52236935) (lf 220445) (lf 52236935) (lf 52236935)) (node (lf 8468059687) (lf 13216727990296) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068973708) (lf 14596203128910) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62772939) (lf 67137584) (lf 62772939) (lf 62772939))) (node (node (lf 4866635143709728266) (lf 213327) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 93751) (lf 24442858526) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 16247776401468) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8953355323415726) (lf 8316593774820412) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48049811) (lf 221565) (lf 48049811) (lf 48049811)) (node (lf 17062196783) (lf 45174880) (lf 17062196783) (lf 17062196783)) (node (lf 113355) (lf 6626913094231054) (lf 113355) (lf 113355)) (lf 31254071)) (node (node (lf 10351222040579618) (lf 10464695693328) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 14112034313) (lf 17479207777334) (lf 14112034313) (lf 14112034313)) (node (lf 62245573) (lf 16789594468388) (lf 62245573) (lf 62245573)) (lf 34021431997))) (node (node (node (lf 27017941639) (lf 207143) (lf 27017941639) (lf 27017941639)) (node (lf 32123997839) (lf 13214565826584) (lf 32123997839) (lf 32123997839)) (node (lf 7825252091006094) (lf 17486992433248) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34020383467) (lf 34420609072) (lf 34020383467) (lf 34020383467))) (node (node (lf 6581132809) (lf 212315) (lf 6581132809) (lf 6581132809)) (node (lf 13081309170838) (lf 25195550) (lf 13081309170838) (lf 13081309170838)) (node (lf 61017) (lf 34422242926) (lf 61017) (lf 61017)) (node (lf 12955629020815408) (lf 17624179203132) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 13835) (lf 51147806) (lf 13835) (lf 13835)) (node (lf 17071677) (lf 17068244136000) (lf 17071677) (lf 17071677)) (node (lf 49757) (lf 34398560276) (lf 49757) (lf 49757)) (lf 13237654830239832)) (node (node (lf 31317118629) (lf 17061789056016) (lf 31317118629) (lf 31317118629)) (node (lf 31325523593) (lf 17480549957690) (lf 31325523593) (lf 31325523593)) (node (lf 64872167) (lf 17623904475172) (lf 64872167) (lf 64872167)) (lf 34560931567))))) (node (node (node (node (node (lf 5637) (lf 34291441343) (lf 5637) (lf 5637)) (node (lf 15965644998792) (lf 17065016619024) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325522569) (lf 32241664058) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 12941557522470) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27022135941) (lf 207147) (lf 27022135941) (lf 27022135941)) (node (lf 16380782793870) (lf 14176638508056) (lf 16380782793870) (lf 16380782793870)) (node (lf 10892384841) (lf 34418266120) (lf 10892384841) (lf 10892384841)) (node (lf 31871310509) (lf 12943168139314) (lf 31871310509) (lf 31871310509))) (node (node (lf 10876099081) (lf 213345) (lf 10876099081) (lf 10876099081)) (node (lf 17068599) (lf 13769684058142) (lf 17068599) (lf 17068599)) (node (lf 60951) (lf 8596275067897864) (lf 60951) (lf 60951)) (node (lf 32409244369) (lf 8601230118017086) (lf 32409244369) (lf 32409244369))) (node (node (lf 16004621) (lf 27431573534) (lf 16004621) (lf 16004621)) (node (lf 17070641) (lf 27424505932) (lf 17070641) (lf 17070641)) (node (lf 47693) (lf 17616115622932) (lf 47693) (lf 47693)) (lf 13237654558650424))) (node (node (node (lf 9703941) (lf 34559353537) (lf 9703941) (lf 9703941)) (node (lf 31452649098) (lf 13763247902736) (lf 31452649098) (lf 31452649098)) (node (lf 61710027) (lf 14594324080704) (lf 61710027) (lf 61710027)) (node (lf 33483510501) (lf 17617462523942) (lf 33483510501) (lf 33483510501))) (node (node (lf 40704651) (lf 202041) (lf 40704651) (lf 40704651)) (node (lf 32528492178) (lf 44089374) (lf 32528492178) (lf 32528492178)) (node (lf 15192072777) (lf 15352404156454) (lf 15192072777) (lf 15192072777)) (node (lf 8882986310277292) (lf 8598067411450930) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 39660179) (lf 200045) (lf 39660179) (lf 39660179)) (node (lf 17070651) (lf 14595931543582) (lf 17070651) (lf 17070651)) (node (lf 8670640303869078) (lf 8596275604768780) (lf 8670640303869078) (lf 8670640303869078)) (lf 64874163)) (node (node (lf 25443857) (lf 13770115551286) (lf 25443857) (lf 25443857)) (node (lf 5840188786643076100) (lf 27425554508) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6381115388755739682) (lf 6274247689784356) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 32831035))) (node (node (node (lf 6907426824589445) (lf 198925) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 89647) (lf 20416314392) (lf 89647) (lf 89647)) (node (lf 27567950477) (lf 17069305282632) (lf 27567950477) (lf 27567950477)) (node (lf 120427) (lf 17623369175082) (lf 120427) (lf 120427))) (node (node (lf 27552717445) (lf 209223) (lf 27552717445) (lf 27552717445)) (node (lf 14961173) (lf 12530312829982) (lf 14961173) (lf 14961173)) (node (lf 14390073069712) (lf 34415141938) (lf 14390073069712) (lf 14390073069712)) (node (lf 34288819887) (lf 16380765699128) (lf 34288819887) (lf 34288819887))) (node (node (lf 28494080658) (lf 214393) (lf 28494080658) (lf 28494080658)) (node (lf 17062723131) (lf 17483234322462) (lf 17062723131) (lf 17062723131)) (node (lf 65385113) (lf 17624971929612) (lf 65385113) (lf 65385113)) (lf 33484557013)) (node (node (lf 20079518696452) (lf 28505325652) (lf 20079518696452) (lf 20079518696452)) (node (lf 19172871) (lf 13217518616622) (lf 19172871) (lf 19172871)) (node (lf 27576869) (lf 8175028430464036) (lf 27576869) (lf 27576869)) (lf 13378666925963324))) (node (node (node (lf 6977933276680327) (lf 218399) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8468057615) (lf 23125324824) (lf 8468057615) (lf 8468057615)) (node (lf 6020121941324106766) (lf 8742244632813646) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 121453) (lf 15968447265840) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 211285) (lf 27821153927) (lf 27821153927)) (node (lf 7664848407) (lf 14592978742302) (lf 7664848407) (lf 7664848407)) (node (lf 32941386437) (lf 34418292796) (lf 32941386437) (lf 32941386437)) (node (lf 15195757105) (lf 8317830725410876) (lf 15195757105) (lf 15195757105))) (node (node (lf 5047131659050690568) (lf 217471) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062190623) (lf 17478145080366) (lf 17062190623) (lf 17062190623)) (node (lf 128735) (lf 8316450161850382) (lf 128735) (lf 128735)) (lf 65400551)) (node (node (lf 24606232199) (lf 23123213328) (lf 24606232199) (lf 24606232199)) (node (lf 14114132489) (lf 13768348176438) (lf 14114132489) (lf 14114132489)) (node (lf 8601235784829092) (lf 17617461999652) (lf 8601235784829092) (lf 8601235784829092)) (lf 9024618900863164)))) (node (node (node (node (lf 71301) (lf 9024756338244798) (lf 71301) (lf 71301)) (node (lf 7931188747) (lf 11976541494288) (lf 7931188747) (lf 7931188747)) (node (lf 7614145052117128) (lf 17074673999930) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15194180169) (lf 6697285060158502) (lf 15194180169) (lf 15194180169))) (node (node (lf 27022144137) (lf 203057) (lf 27022144137) (lf 27022144137)) (node (lf 20899323730960) (lf 17062862831640) (lf 20899323730960) (lf 20899323730960)) (node (lf 13040393801) (lf 34418269198) (lf 13040393801) (lf 13040393801)) (node (lf 34020383437) (lf 16241715605554) (lf 34020383437) (lf 34020383437))) (node (node (lf 10884489737) (lf 220075) (lf 10884489737) (lf 10884489737)) (node (lf 16255315481) (lf 25795002398) (lf 16255315481) (lf 16255315481)) (node (lf 111303) (lf 34395414536) (lf 111303) (lf 111303)) (node (lf 34557252305) (lf 17623375990852) (lf 34557252305) (lf 34557252305))) (node (node (lf 16001549) (lf 25200158) (lf 16001549) (lf 16001549)) (node (lf 50691260) (lf 28498247764) (lf 50691260) (lf 50691260)) (node (lf 66435789) (lf 34398564372) (lf 66435789) (lf 66435789)) (lf 33484559065))) (node (node (node (lf 9710085) (lf 17695061958848) (lf 9710085) (lf 9710085)) (node (lf 25412589197) (lf 8458287431325712) (lf 25412589197) (lf 25412589197)) (node (lf 105037) (lf 17480549974080) (lf 105037) (lf 105037)) (node (lf 33481411241) (lf 17623904999462) (lf 33481411241) (lf 33481411241))) (node (node (lf 44899979) (lf 219451) (lf 44899979) (lf 44899979)) (node (lf 14968357) (lf 34135407646) (lf 14968357) (lf 14968357)) (node (lf 6056785156821782544) (lf 34418283562) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 15195741743) (lf 8600953629495346) (lf 15195741743) (lf 15195741743))) (node (node (lf 47003283) (lf 197999) (lf 47003283) (lf 47003283)) (node (lf 32799291) (lf 17344721098782) (lf 32799291) (lf 32799291)) (node (lf 31765077) (lf 13075507339276) (lf 31765077) (lf 31765077)) (lf 31779443)) (node (node (lf 49689) (lf 25795002403) (lf 49689) (lf 49689)) (node (lf 30789702341) (lf 33331146848) (lf 30789702341) (lf 30789702341)) (node (lf 117443) (lf 8596691142857764) (lf 117443) (lf 117443)) (lf 32298555))) (node (node (node (lf 10231303) (lf 197903) (lf 10231303) (lf 10231303)) (node (lf 14911036971) (lf 14176633764888) (lf 14911036971) (lf 14911036971)) (node (lf 31864494733) (lf 14595934693452) (lf 31864494733) (lf 31864494733)) (node (lf 32298539) (lf 13080607614000) (lf 32298539) (lf 32298539))) (node (node (lf 14038137640068) (lf 218441) (lf 14038137640068) (lf 14038137640068)) (node (lf 30702117) (lf 14042147085342) (lf 30702117) (lf 30702117)) (node (lf 43603) (lf 32804497464) (lf 43603) (lf 43603)) (node (lf 34288291535) (lf 16795500060728) (lf 34288291535) (lf 34288291535))) (node (node (lf 14430743) (lf 201607) (lf 14430743) (lf 14430743)) (node (lf 8740691487) (lf 34124382238) (lf 8740691487) (lf 8740691487)) (node (lf 47643) (lf 8596275873204238) (lf 47643) (lf 47643)) (lf 17075377129684)) (node (node (lf 30646816933) (lf 32263430240) (lf 30646816933) (lf 30646816933)) (node (lf 52792967) (lf 17065815621678) (lf 52792967) (lf 52792967)) (node (lf 30722597) (lf 17616119817252) (lf 30722597) (lf 30722597)) (lf 34023008957))) (node (node (node (lf 9293624183622660) (lf 199973) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 23533014671) (lf 11977615236120) (lf 23533014671) (lf 23533014671)) (node (lf 28105870991) (lf 17345794850900) (lf 28105870991) (lf 28105870991)) (node (lf 16806894181) (lf 34411153456) (lf 16806894181) (lf 16806894181))) (node (node (lf 7259957204161670) (lf 218453) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 5588619561984091174) (lf 17341768297502) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 7755433910044820) (lf 34415148094) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 15195230801) (lf 8389848737566780) (lf 15195230801) (lf 15195230801))) (node (node (lf 14863981684872) (lf 13426105548816) (lf 14863981684872) (lf 14863981684872)) (node (lf 34275684015) (lf 25813876794) (lf 34275684015) (lf 34275684015)) (node (lf 104091) (lf 6274108103346196) (lf 104091) (lf 104091)) (lf 66973415)) (node (node (lf 31052353159) (lf 13213483678736) (lf 31052353159) (lf 31052353159)) (node (lf 5912387943877872648) (lf 16517131452470) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150759) (lf 17617730436132) (lf 29150759) (lf 29150759)) (lf 130687)))) (node (node (node (node (lf 75399) (lf 34560932593) (lf 75399) (lf 75399)) (node (lf 10492233332311050) (lf 17474107503632) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177645701662856) (lf 13769690353728) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12674635349150792) (lf 13078997004326) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 7048439728771718) (lf 212277) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 10703754299202576) (lf 23397948446) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 13040393745) (lf 15348377084964) (lf 13040393745) (lf 13040393745)) (node (lf 34019330733) (lf 6697973865543730) (lf 34019330733) (lf 34019330733))) (node (node (lf 28089589385) (lf 207203) (lf 28089589385) (lf 28089589385)) (node (lf 10985779033828376) (lf 17480549957662) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 126675) (lf 13074970472456) (lf 126675) (lf 126675)) (node (lf 17624595028176) (lf 17623379136592) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 15897) (lf 33874049054) (lf 15897) (lf 15897)) (node (lf 67207868) (lf 34135407712) (lf 67207868) (lf 67207868)) (node (lf 65119) (lf 8597925945964564) (lf 65119) (lf 65119)) (lf 17625670871256))) (node (node (node (lf 43324037) (lf 208131) (lf 43324037) (lf 43324037)) (node (lf 31859235493) (lf 16512031178768) (lf 31859235493) (lf 31859235493)) (node (lf 10891856397) (lf 14045642004552) (lf 10891856397) (lf 10891856397)) (node (lf 32407655081) (lf 12254898578474) (lf 32407655081) (lf 32407655081))) (node (node (lf 7118946179815563) (lf 213313) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16016917) (lf 25814925342) (lf 16016917) (lf 16016917)) (node (lf 32401366729) (lf 67223088) (lf 32401366729) (lf 32401366729)) (node (lf 6597218146260130862) (lf 17624981891122) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 12821) (lf 215409) (lf 12821) (lf 12821)) (node (lf 34007775917) (lf 16520352668702) (lf 34007775917) (lf 34007775917)) (node (lf 25473561) (lf 16786373242892) (lf 25473561) (lf 25473561)) (lf 31779429)) (node (node (lf 25440785) (lf 16518473614912) (lf 25440785) (lf 25440785)) (node (lf 28642216581) (lf 6767929756511278) (lf 28642216581) (lf 28642216581)) (node (lf 124651) (lf 13078728564772) (lf 124651) (lf 124651)) (lf 66975475))) (node (node (node (lf 37556871) (lf 218393) (lf 37556871) (lf 37556871)) (node (lf 8468585999) (lf 17062862797848) (lf 8468585999) (lf 8468585999)) (node (lf 8317833031813260) (lf 17482160586828) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62248651) (lf 25517649968) (lf 62248651) (lf 62248651))) (node (node (lf 10615537167) (lf 216397) (lf 10615537167) (lf 10615537167)) (node (lf 10844766130430996) (lf 17065815596062) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 124627) (lf 16243057796668) (lf 124627) (lf 124627)) (node (lf 8953355324476590) (lf 16799258171448) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 40185491) (lf 215421) (lf 40185491) (lf 40185491)) (node (lf 8471211551) (lf 17350626701342) (lf 8471211551) (lf 8471211551)) (node (lf 6237280849675981850) (lf 12938336296974) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33354359)) (node (node (lf 85543) (lf 17487010528368) (lf 85543) (lf 85543)) (node (lf 8106588688450694) (lf 13218583966774) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196997) (lf 14315683868708) (lf 61196997) (lf 61196997)) (lf 34560404157))) (node (node (node (lf 20573393543) (lf 197927) (lf 20573393543) (lf 20573393543)) (node (lf 32123999887) (lf 8738251655375896) (lf 32123999887) (lf 32123999887)) (node (lf 32132404879) (lf 8954176305952852) (lf 32132404879) (lf 32132404879)) (node (lf 12815647716463716) (lf 34414305328) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 74257) (lf 214359) (lf 74257) (lf 74257)) (node (lf 25683650215) (lf 27400369182) (lf 25683650215) (lf 25683650215)) (node (lf 45651) (lf 16385220598864) (lf 45651) (lf 45651)) (node (lf 12955629021876304) (lf 8601229849581628) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 29031213192) (lf 51204126) (lf 29031213192) (lf 29031213192)) (node (lf 17480567057582) (lf 14594342955072) (lf 17480567057582) (lf 17480567057582)) (node (lf 25475669) (lf 8596276678510612) (lf 25475669) (lf 25475669)) (lf 16271594041)) (node (node (lf 15829951401606) (lf 14587878456336) (lf 15829951401606) (lf 15829951401606)) (node (lf 27030030985) (lf 25795002426) (lf 27030030985) (lf 27030030985)) (node (lf 64869095) (lf 17620146364452) (lf 64869095) (lf 64869095)) (lf 13449173378055230)))) (node (node (node (node (lf 99987) (lf 34560926401) (lf 99987) (lf 99987)) (node (lf 23399061130) (lf 8457462797598736) (lf 23399061130) (lf 23399061130)) (node (lf 28089931) (lf 14044568262720) (lf 28089931) (lf 28089931)) (node (lf 32407670441) (lf 6909078489036838) (lf 32407670441) (lf 32407670441))) (node (node (lf 11279883) (lf 213303) (lf 11279883) (lf 11279883)) (node (lf 30174771) (lf 26887622686) (lf 30174771) (lf 30174771)) (node (lf 10891858449) (lf 15349987703844) (lf 10891858449) (lf 10891858449)) (node (lf 8882986311862444) (lf 8597929972496434) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 14313150027912) (lf 202089) (lf 14313150027912) (lf 14313150027912)) (node (lf 5660817894048289818) (lf 16519547359262) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114327) (lf 6624438924614668) (lf 114327) (lf 114327)) (node (lf 6669628066400871474) (lf 8390129521055848) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 8139281) (lf 51204192) (lf 8139281) (lf 8139281)) (node (lf 104131) (lf 45137978) (lf 104131) (lf 104131)) (node (lf 12391577405141072) (lf 17617726241812) (lf 12391577405141072) (lf 12391577405141072)) (lf 128635))) (node (node (node (lf 51714693) (lf 200969) (lf 51714693) (lf 51714693)) (node (lf 16243074880676) (lf 22588439576) (lf 16243074880676) (lf 16243074880676)) (node (lf 5984022775292528652) (lf 14595397822536) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8460291869348008) (lf 16790399774762) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 23257750155) (lf 200005) (lf 23257750155) (lf 23257750155)) (node (lf 30696981) (lf 32257400862) (lf 30696981) (lf 30696981)) (node (lf 28105347729) (lf 14525357653042) (lf 28105347729) (lf 28105347729)) (node (lf 34288819943) (lf 16380497262648) (lf 34288819943) (lf 34288819943))) (node (node (lf 43541) (lf 210291) (lf 43541) (lf 43541)) (node (lf 97855) (lf 28479367198) (lf 97855) (lf 97855)) (node (lf 65385173) (lf 17617455708172) (lf 65385173) (lf 65385173)) (lf 33484564181)) (node (node (lf 18979) (lf 17481641819208) (lf 18979) (lf 18979)) (node (lf 8036632260609156) (lf 23379080238) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 117349) (lf 6626916047021092) (lf 117349) (lf 117349)) (lf 13378667733375036))) (node (node (node (lf 43851399) (lf 210207) (lf 43851399) (lf 43851399)) (node (lf 6319525391) (lf 14041361717272) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 16520352677966) (lf 106063) (lf 106063)) (node (lf 62772907) (lf 15968178829360) (lf 62772907) (lf 62772907))) (node (node (lf 4866635143709728262) (lf 216399) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 7664854567) (lf 13218583964702) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 16795921606716) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8953285932850350) (lf 8598068753628220) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 48049799) (lf 210303) (lf 48049799) (lf 48049799)) (node (lf 17062196767) (lf 13217537490990) (lf 17062196767) (lf 17062196767)) (node (lf 128733) (lf 8597237945885710) (lf 128733) (lf 128733)) (lf 33353319)) (node (node (lf 10351220965000198) (lf 11565310947344) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 14114132549) (lf 13218592358454) (lf 14114132549) (lf 14114132549)) (node (lf 62245541) (lf 34402758692) (lf 62245541) (lf 62245541)) (lf 34021423805))) (node (node (node (lf 20573393541) (lf 208167) (lf 20573393541) (lf 20573393541)) (node (lf 32128196239) (lf 8457463871340568) (lf 32128196239) (lf 32128196239)) (node (lf 8389164252632206) (lf 17350626701408) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408721101) (lf 16386939738160) (lf 32408721101) (lf 32408721101))) (node (node (lf 12853775) (lf 215387) (lf 12853775) (lf 12853775)) (node (lf 16930540709030) (lf 32241644574) (lf 16930540709030) (lf 16930540709030)) (node (lf 45591) (lf 34423815796) (lf 45591) (lf 45591)) (node (lf 12955628752379952) (lf 17624984512572) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 30235) (lf 25786598942) (lf 30235) (lf 30235)) (node (lf 8740696625) (lf 17480560999488) (lf 8740696625) (lf 8740696625)) (node (lf 24422989) (lf 12251945788436) (lf 24422989) (lf 24422989)) (lf 13237654830239800)) (node (node (lf 31317118601) (lf 17336668011536) (lf 31317118601) (lf 31317118601)) (node (lf 29180138181) (lf 26868748346) (lf 29180138181) (lf 29180138181)) (node (lf 62770887) (lf 17624978221092) (lf 62770887) (lf 62770887)) (lf 34560931519))))) (node (node (node (node (node (lf 5639) (lf 34290392767) (lf 5639) (lf 5639)) (node (lf 31182900360) (lf 13767018582032) (lf 31182900360) (lf 31182900360)) (node (lf 31329723081) (lf 33317503034) (lf 31329723081) (lf 31329723081)) (node (lf 119401) (lf 14315952300070) (lf 119401) (lf 119401))) (node (node (lf 22722978441) (lf 208171) (lf 22722978441) (lf 22722978441)) (node (lf 16380782791822) (lf 14588955371544) (lf 16380782791822) (lf 16380782791822)) (node (lf 13040393805) (lf 34396481036) (lf 13040393805) (lf 13040393805)) (node (lf 34020383461) (lf 13080607617074) (lf 34020383461) (lf 34020383461))) (node (node (lf 12853773) (lf 215393) (lf 12853773) (lf 12853773)) (node (lf 14970393) (lf 14044563013662) (lf 14970393) (lf 14970393)) (node (lf 6165082517612825622) (lf 17614233421832) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557255377) (lf 17623911290942) (lf 34557255377) (lf 34557255377))) (node (node (lf 10765) (lf 27700010014) (lf 10765) (lf 10765)) (node (lf 17068593) (lf 27692941390) (lf 17068593) (lf 17068593)) (node (lf 64093) (lf 12939141607444) (lf 64093) (lf 64093)) (lf 33485089513))) (node (node (node (lf 18092549) (lf 17695063011568) (lf 18092549) (lf 18092549)) (node (lf 25412589221) (lf 8458012553416720) (lf 25412589221) (lf 25412589221)) (node (lf 54367883) (lf 16518473629760) (lf 54367883) (lf 54367883)) (node (lf 32407669449) (lf 17618536269862) (lf 32407669449) (lf 32407669449))) (node (node (lf 44898955) (lf 210235) (lf 44898955) (lf 44898955)) (node (lf 63530642) (lf 32256352286) (lf 63530642) (lf 63530642)) (node (lf 13040390673) (lf 34418281510) (lf 13040390673) (lf 13040390673)) (node (lf 122479) (lf 17617734106162) (lf 122479) (lf 122479))) (node (node (lf 40708755) (lf 203117) (lf 40708755) (lf 40708755)) (node (lf 16794286651) (lf 27405621278) (lf 16794286651) (lf 16794286651)) (node (lf 111193) (lf 6696456936770572) (lf 111193) (lf 111193)) (lf 65922739)) (node (node (lf 25461279) (lf 14044993460278) (lf 25461279) (lf 25461279)) (node (lf 5840189336398889988) (lf 27693989966) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118501) (lf 6696460157996068) (lf 118501) (lf 118501)) (lf 33355379))) (node (node (node (lf 69127) (lf 199949) (lf 69127) (lf 69127)) (node (lf 6589011495) (lf 13214557420568) (lf 6589011495) (lf 6589011495)) (node (lf 31864494789) (lf 17481623715912) (lf 31864494789) (lf 31864494789)) (node (lf 29153899) (lf 17623906048042) (lf 29153899) (lf 29153899))) (node (node (lf 27560059533) (lf 211273) (lf 27560059533) (lf 27560059533)) (node (lf 30700069) (lf 23369112606) (lf 30700069) (lf 30700069)) (node (lf 16520780028048) (lf 34418287666) (lf 16520780028048) (lf 16520780028048)) (node (lf 32409231023) (lf 16793084132408) (lf 32409231023) (lf 32409231023))) (node (node (lf 28493292676) (lf 215971) (lf 28493292676) (lf 28493292676)) (node (lf 8740695599) (lf 32241664030) (lf 8740695599) (lf 8740695599)) (node (lf 17071611154584) (lf 8595176361568270) (lf 17071611154584) (lf 17071611154584)) (lf 34021427925)) (node (node (lf 23264053893) (lf 17070935568468) (lf 23264053893) (lf 23264053893)) (node (lf 5876288089845695494) (lf 8457466824130606) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30726757) (lf 8315765919867940) (lf 30726757) (lf 30726757)) (lf 34560407285))) (node (node (node (lf 70153) (lf 220447) (lf 70153) (lf 70153)) (node (lf 14910508559) (lf 23125344280) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485732878) (lf 8883531878035534) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16806894187) (lf 16243326221360) (lf 16806894187) (lf 16806894187))) (node (node (lf 27829019279) (lf 212309) (lf 27829019279) (lf 27829019279)) (node (lf 15986880039) (lf 24452819998) (lf 15986880039) (lf 15986880039)) (node (lf 32941386389) (lf 15352410447934) (lf 32941386389) (lf 32941386389)) (node (lf 15195755089) (lf 8388199470112828) (lf 15195755089) (lf 15195755089))) (node (node (lf 20574972553) (lf 219519) (lf 20574972553) (lf 20574972553)) (node (lf 25954184879) (lf 13218611232822) (lf 25954184879) (lf 25954184879)) (node (lf 108235) (lf 17617456232462) (lf 108235) (lf 108235)) (lf 65400503)) (node (node (lf 31052354215) (lf 11976528378896) (lf 31052354215) (lf 31052354215)) (node (lf 14116229641) (lf 14043226085430) (lf 14116229641) (lf 14116229641)) (node (lf 118375) (lf 8316590553594916) (lf 118375) (lf 118375)) (lf 9024618898766012)))) (node (node (node (node (lf 75397) (lf 9024755801373886) (lf 75397) (lf 75397)) (node (lf 14376787499) (lf 12526297312272) (lf 14376787499) (lf 14376787499)) (node (lf 8177095005538440) (lf 17486992433210) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021193) (lf 8597241167111206) (lf 16270021193) (lf 16270021193))) (node (node (lf 5921439234722948) (lf 207153) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 20905770115630) (lf 17337741787160) (lf 20905770115630) (lf 20905770115630)) (node (lf 15187877449) (lf 34418272276) (lf 15187877449) (lf 15187877449)) (node (lf 34020383405) (lf 16379155083314) (lf 34020383405) (lf 34020383405))) (node (node (lf 21258769) (lf 197987) (lf 21258769) (lf 21258769)) (node (lf 17068569) (lf 16518473613342) (lf 17068569) (lf 17068569)) (node (lf 126681) (lf 12250335175688) (lf 126681) (lf 126681)) (node (lf 9023792654438608) (lf 17623912863812) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 9998691924977676) (lf 51167262) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 34410429628) (lf 32256352352) (lf 34410429628) (lf 34410429628)) (node (lf 33880910028) (lf 6697969839011860) (lf 33880910028) (lf 33880910028)) (lf 34559349465))) (node (node (node (lf 18106885) (lf 17694793523392) (lf 18106885) (lf 18106885)) (node (lf 31859235499) (lf 14175564766224) (lf 31859235499) (lf 31859235499)) (node (lf 14649955909) (lf 8742242753765440) (lf 14649955909) (lf 14649955909)) (node (lf 31332864681) (lf 12942094393386) (lf 31332864681) (lf 31332864681))) (node (node (lf 53288587) (lf 220475) (lf 53288587) (lf 53288587)) (node (lf 14968341) (lf 23398997022) (lf 14968341) (lf 14968341)) (node (lf 28105874121) (lf 28366627888) (lf 28105874121) (lf 28105874121)) (node (lf 17074802255) (lf 8601228507404338) (lf 17074802255) (lf 17074802255))) (node (node (lf 7400970914441363) (lf 205711) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33341) (lf 17482160576542) (lf 33341) (lf 33341)) (node (lf 23374361) (lf 34396463116) (lf 23374361) (lf 23374361)) (lf 32828019)) (node (node (lf 33297) (lf 25795003968) (lf 33297) (lf 33297)) (node (lf 30791799493) (lf 33868019808) (lf 30791799493) (lf 30791799493)) (node (lf 120551) (lf 17615046071332) (lf 120551) (lf 120551)) (lf 66976507))) (node (node (node (lf 18619911) (lf 203023) (lf 18619911) (lf 18619911)) (node (lf 8468586023) (lf 14588952198168) (lf 8468586023) (lf 8468586023)) (node (lf 31863442061) (lf 16520084242508) (lf 31863442061) (lf 31863442061)) (node (lf 28087851) (lf 16791473513520) (lf 28087851) (lf 28087851))) (node (node (lf 7189451020506244) (lf 211277) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 30702101) (lf 14591904996382) (lf 30702101) (lf 30702101)) (node (lf 58963) (lf 32807643192) (lf 58963) (lf 58963)) (node (lf 34288291503) (lf 34414305336) (lf 34288291503) (lf 34288291503))) (node (node (lf 14429715) (lf 211325) (lf 14429715) (lf 14429715)) (node (lf 17062723119) (lf 17074673999902) (lf 17062723119) (lf 17062723119)) (node (lf 63059) (lf 17614234994702) (lf 63059) (lf 63059)) (lf 17350255036628)) (node (node (lf 15691170269828) (lf 33337176160) (lf 15691170269828) (lf 15691170269828)) (node (lf 60661447) (lf 17340694577198) (lf 60661447) (lf 60661447)) (node (lf 26511909) (lf 12941289091108) (lf 26511909) (lf 26511909)) (lf 34023004861))) (node (node (node (lf 9293625257364484) (lf 202021) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32123999911) (lf 6767926803721240) (lf 32123999911) (lf 32123999911)) (node (lf 32132931215) (lf 17483234328660) (lf 32132931215) (lf 32132931215)) (node (lf 15195228749) (lf 15970863194160) (lf 15195228749) (lf 15195228749))) (node (node (lf 14179603914378) (lf 221525) (lf 14179603914378) (lf 14179603914378)) (node (lf 5588619561984091158) (lf 17479207775262) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8600134121530516) (lf 34418293822) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 15195230769) (lf 8600954971672636) (lf 15195230769) (lf 15195230769))) (node (node (lf 29031214228) (lf 26210254864) (lf 29031214228) (lf 29031214228)) (node (lf 25819966638) (lf 44089402) (lf 25819966638) (lf 25819966638)) (node (lf 128667) (lf 11289873106964) (lf 128667) (lf 128667)) (lf 66973367)) (node (node (lf 12530342776454) (lf 13763241589776) (lf 12530342776454) (lf 12530342776454)) (node (lf 5912387943877871624) (lf 17066889363510) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31247911) (lf 8598477849266212) (lf 31247911) (lf 31247911)) (lf 13449173917031518)))) (node (node (node (node (lf 99975) (lf 34560932545) (lf 99975) (lf 99975)) (node (lf 23533541003) (lf 7050087903559696) (lf 23533541003) (lf 23533541003)) (node (lf 104011) (lf 8458018995867712) (lf 104011) (lf 104011)) (node (lf 12674635349149768) (lf 15965226037286) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 7048439728771716) (lf 214325) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 20905770115600) (lf 24471694366) (lf 20905770115600) (lf 20905770115600)) (node (lf 15187877393) (lf 28362960932) (lf 15187877393) (lf 15187877393)) (node (lf 31869737645) (lf 7331292567861298) (lf 31869737645) (lf 31869737645))) (node (node (lf 28089588361) (lf 209251) (lf 28089588361) (lf 28089588361)) (node (lf 5658706694147429402) (lf 14045636759582) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108183) (lf 8316449356544008) (lf 108183) (lf 108183)) (node (lf 17624595026128) (lf 8390126299830352) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 15889) (lf 34142485534) (lf 15889) (lf 15889)) (node (lf 35395) (lf 17487003450480) (lf 35395) (lf 35395)) (node (lf 48671) (lf 17617457805332) (lf 48671) (lf 48671)) (lf 17144231350488))) (node (node (node (lf 51712645) (lf 209815) (lf 51712645) (lf 51712645)) (node (lf 31855037069) (lf 17061789089808) (lf 31855037069) (lf 31855037069)) (node (lf 14651005453) (lf 8458294947518536) (lf 14651005453) (lf 14651005453)) (node (lf 33481396905) (lf 6626916852327466) (lf 33481396905) (lf 33481396905))) (node (node (lf 72205) (lf 215361) (lf 72205) (lf 72205)) (node (lf 30702131) (lf 26888671262) (lf 30702131) (lf 30702131)) (node (lf 28105872017) (lf 28366630962) (lf 28105872017) (lf 28105872017)) (node (lf 34288819947) (lf 13081949796408) (lf 34288819947) (lf 34288819947))) (node (node (lf 22295061) (lf 216433) (lf 22295061) (lf 22295061)) (node (lf 50428588) (lf 17070110579742) (lf 50428588) (lf 50428588)) (node (lf 31765065) (lf 34396467212) (lf 31765065) (lf 31765065)) (lf 31779413)) (node (node (lf 25461273) (lf 16518897262656) (lf 25461273) (lf 25461273)) (node (lf 8036632798268098) (lf 12530323844142) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120515) (lf 16789594464292) (lf 120515) (lf 120515)) (lf 66975467))) (node (node (node (lf 39654023) (lf 212253) (lf 39654023) (lf 39654023)) (node (lf 14914708015) (lf 17337741753368) (lf 14914708015) (lf 14914708015)) (node (lf 8318658068976780) (lf 8742244364378188) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62248619) (lf 31703724080) (lf 62248619) (lf 62248619))) (node (node (lf 4865508142411944966) (lf 218445) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 10844766128850964) (lf 17340694551582) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 108179) (lf 16246165788732) (lf 108179) (lf 108179)) (node (lf 8460704723606702) (lf 34421659704) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 40185479) (lf 217469) (lf 40185479) (lf 40185479)) (node (lf 17062196791) (lf 17488066179102) (lf 17062196791) (lf 17062196791)) (node (lf 114397) (lf 34396987406) (lf 114397) (lf 114397)) (lf 31780407)) (node (node (lf 13838868007) (lf 17350645315704) (lf 13838868007) (lf 13838868007)) (node (lf 102985) (lf 24452822070) (lf 102985) (lf 102985)) (node (lf 61196965) (lf 16239836557348) (lf 61196965) (lf 61196965)) (lf 34560400061))) (node (node (node (lf 22720877191) (lf 200999) (lf 22720877191) (lf 22720877191)) (node (lf 25681546895) (lf 20426290200) (lf 25681546895) (lf 25681546895)) (node (lf 32132402831) (lf 17074673999968) (lf 32132402831) (lf 32132402831)) (node (lf 12814822679300172) (lf 16248963387440) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 2285640201) (lf 218455) (lf 2285640201) (lf 2285640201)) (node (lf 24608853655) (lf 27669328926) (lf 24608853655) (lf 24608853655)) (node (lf 48729) (lf 34418303056) (lf 48729) (lf 48729)) (node (lf 12955629021876272) (lf 17623910766652) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 15899) (lf 26218093598) (lf 15899) (lf 15899)) (node (lf 34141465774) (lf 25813893184) (lf 34141465774) (lf 34141465774)) (node (lf 25475661) (lf 17614236567572) (lf 25475661) (lf 25475661)) (lf 16271069753)) (node (node (lf 15829952974470) (lf 19352534032) (lf 15829952974470) (lf 15829952974470)) (node (lf 31327621831) (lf 16518473613370) (lf 31327621831) (lf 31327621831)) (node (lf 61198023) (lf 8600951750447140) (lf 61198023) (lf 61198023)) (lf 6885977045520137278)))) (node (node (node (node (lf 13351210519684) (lf 34560406257) (lf 13351210519684) (lf 13351210519684)) (node (lf 31452649643) (lf 8950044010512400) (lf 31452649643) (lf 31452649643)) (node (lf 54368971) (lf 8458293873776704) (lf 54368971) (lf 54368971)) (node (lf 33481412297) (lf 8175715893671974) (lf 33481412297) (lf 33481412297))) (node (node (lf 11286027) (lf 214327) (lf 11286027) (lf 11286027)) (node (lf 32662972051) (lf 27424495646) (lf 32662972051) (lf 32662972051)) (node (lf 15192072781) (lf 16795915315236) (lf 15192072781) (lf 15192072781)) (node (lf 8460567284127916) (lf 17617465669682) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 27955371148) (lf 207209) (lf 27955371148) (lf 27955371148)) (node (lf 5660817756472759322) (lf 17069305270302) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 126663) (lf 8172963624921100) (lf 126663) (lf 126663)) (node (lf 64875251) (lf 17623922301032) (lf 64875251) (lf 64875251))) (node (node (lf 17055257) (lf 32263458928) (lf 17055257) (lf 17055257)) (node (lf 100933) (lf 25814941760) (lf 100933) (lf 100933)) (node (lf 52837) (lf 8599300335509524) (lf 52837) (lf 52837)) (lf 33356411))) (node (node (node (lf 43330181) (lf 201993) (lf 43330181) (lf 43330181)) (node (lf 16241060825228) (lf 23125310488) (lf 16241060825228) (lf 16241060825228)) (node (lf 5984586550283113484) (lf 8740319682144328) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8741766846058664) (lf 34404331562) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27552717451) (lf 202053) (lf 27552717451) (lf 27552717451)) (node (lf 16020005) (lf 33331146782) (lf 16020005) (lf 16020005)) (node (lf 32401365649) (lf 15349991373874) (lf 32401365649) (lf 32401365649)) (node (lf 32409243343) (lf 16792815695928) (lf 32409243343) (lf 32409243343))) (node (node (lf 28628560531) (lf 203659) (lf 28628560531) (lf 28628560531)) (node (lf 8740697655) (lf 16521157978142) (lf 8740697655) (lf 8740697655)) (node (lf 56994457) (lf 8388193027661836) (lf 56994457) (lf 56994457)) (lf 34021435093)) (node (node (lf 20003) (lf 27431583820) (lf 20003) (lf 20003)) (node (lf 8036632797480068) (lf 16516057691182) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28627557) (lf 6697284791723044) (lf 28627557) (lf 28627557)) (lf 13378667733366844))) (node (node (node (lf 52240007) (lf 213279) (lf 52240007) (lf 52240007)) (node (lf 14910510631) (lf 14591117535256) (lf 14910510631) (lf 14910510631)) (node (lf 14919441935) (lf 17070110589006) (lf 14919441935) (lf 14919441935)) (node (lf 65918635) (lf 16243057784880) (lf 65918635) (lf 65918635))) (node (node (lf 23526186635) (lf 218447) (lf 23526186635) (lf 23526186635)) (node (lf 8470687271) (lf 13768341875742) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 34409063996) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 123505) (lf 17617736727612) (lf 123505) (lf 123505))) (node (node (lf 12527385519238) (lf 211867) (lf 12527385519238) (lf 12527385519238)) (node (lf 8470158879) (lf 14179610172462) (lf 8470158879) (lf 8470158879)) (node (lf 113307) (lf 17616114050062) (lf 113307) (lf 113307)) (lf 33353271)) (node (node (lf 10351222038742022) (lf 6765864145661968) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 10890807817) (lf 8457467897872438) (lf 10890807817) (lf 10890807817)) (node (lf 64342725) (lf 6697971986495524) (lf 64342725) (lf 64342725)) (lf 34019326653))) (node (node (node (lf 22720877189) (lf 197931) (lf 22720877189) (lf 22720877189)) (node (lf 13080233331854) (lf 8738938850148376) (lf 13080233331854) (lf 13080233331854)) (node (lf 8389164252630158) (lf 17488066179168) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408721069) (lf 34421659696) (lf 32408721069) (lf 32408721069))) (node (node (lf 10884489743) (lf 218459) (lf 10884489743) (lf 10884489743)) (node (lf 16930540709014) (lf 33317483550) (lf 16930540709014) (lf 16930540709014)) (node (lf 42567) (lf 6694669693491208) (lf 42567) (lf 42567)) (node (lf 32409246441) (lf 8388199738548286) (lf 32409246441) (lf 32409246441))) (node (node (lf 15482395) (lf 25787400222) (lf 15482395) (lf 15482395)) (node (lf 17071673) (lf 26887635016) (lf 17071673) (lf 17071673)) (node (lf 32815701) (lf 6626913899537428) (lf 32815701) (lf 32815701)) (lf 13237654830231608)) (node (node (lf 31317117577) (lf 17474107489296) (lf 31317117577) (lf 31317117577)) (node (lf 31327621829) (lf 27405621306) (lf 31327621829) (lf 31327621829)) (node (lf 62770855) (lf 6626366559638566) (lf 62770855) (lf 62770855)) (lf 34560929471))))) (node (node (node (node (node (lf 4650039322884967428) (lf 9024756340350174) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31182899336) (lf 14179335445520) (lf 31182899336) (lf 31182899336)) (node (lf 31327621769) (lf 33855422522) (lf 31327621769) (lf 31327621769)) (node (lf 16270021223) (lf 34403278886) (lf 16270021223) (lf 16270021223))) (node (node (lf 27017945737) (lf 198961) (lf 27017945737) (lf 27017945737)) (node (lf 15183667759) (lf 8740313239693336) (lf 15183667759) (lf 15183667759)) (node (lf 15187877453) (lf 34396487180) (lf 15187877453) (lf 15187877453)) (node (lf 32408718029) (lf 13492926050354) (lf 32408718029) (lf 32408718029))) (node (node (lf 10884489741) (lf 217441) (lf 10884489741) (lf 10884489741)) (node (lf 31748663) (lf 14182002491422) (lf 31748663) (lf 31748663)) (node (lf 111315) (lf 13074970468360) (lf 111315) (lf 111315)) (node (lf 34557254377) (lf 17624179727422) (lf 34557254377) (lf 34557254377))) (node (node (lf 31253) (lf 28505319454) (lf 31253) (lf 31253)) (node (lf 11263474171670576) (lf 16520367366222) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58043085) (lf 13076581085204) (lf 58043085) (lf 58043085)) (lf 34559356649))) (node (node (node (lf 9705989) (lf 17695063011520) (lf 9705989) (lf 9705989)) (node (lf 23264578189) (lf 7262018771392528) (lf 23264578189) (lf 23264578189)) (node (lf 61707915) (lf 17068231540800) (lf 61707915) (lf 61707915)) (node (lf 32407669417) (lf 17620146888742) (lf 32407669417) (lf 32407669417))) (node (node (lf 53287563) (lf 212283) (lf 53287563) (lf 53287563)) (node (lf 32528492178) (lf 33330098206) (lf 32528492178) (lf 32528492178)) (node (lf 15187874321) (lf 34404345386) (lf 15187874321) (lf 15187874321)) (node (lf 17075330639) (lf 8598479728314418) (lf 17075330639) (lf 17075330639))) (node (node (lf 47000211) (lf 207213) (lf 47000211) (lf 47000211)) (node (lf 31291) (lf 16520084232222) (lf 31291) (lf 31291)) (node (lf 25473621) (lf 17614502906892) (lf 25473621) (lf 25473621)) (lf 8813030826419378)) (node (node (lf 12817) (lf 26220216374) (lf 12817) (lf 12817)) (node (lf 5840189336935760900) (lf 28499296340) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120549) (lf 6274522567693348) (lf 120549) (lf 120549)) (lf 33355323))) (node (node (node (lf 3936775) (lf 203021) (lf 3936775) (lf 3936775)) (node (lf 8468586027) (lf 13764315331608) (lf 8468586027) (lf 8468586027)) (node (lf 28105345677) (lf 14183617829964) (lf 28105345677) (lf 28105345677)) (node (lf 28628523) (lf 23905461296) (lf 28628523) (lf 28628523))) (node (node (lf 27560057477) (lf 214345) (lf 27560057477) (lf 27560057477)) (node (lf 30700053) (lf 13217510218782) (lf 30700053) (lf 30700053)) (node (lf 16520780026000) (lf 28369779768) (lf 16520780026000) (lf 16520780026000)) (node (lf 34288293583) (lf 16793889441848) (lf 34288293583) (lf 34288293583))) (node (node (lf 28494080644) (lf 219513) (lf 28494080644) (lf 28494080644)) (node (lf 8740695583) (lf 33317503006) (lf 8740695583) (lf 8740695583)) (node (lf 47691) (lf 6274107298039822) (lf 47691) (lf 47691)) (lf 17350658483428)) (node (node (lf 30781297317) (lf 17345813477460) (lf 30781297317) (lf 30781297317)) (node (lf 54366919) (lf 8950048037044270) (lf 54366919) (lf 54366919)) (node (lf 28625477) (lf 8386134664569892) (lf 28625477) (lf 28625477)) (lf 34560407229))) (node (node (node (lf 9290325648739332) (lf 205089) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14914706959) (lf 6415533324393496) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853485730830) (lf 16521157984340) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195231821) (lf 16380765699120) (lf 15195231821) (lf 15195231821))) (node (node (lf 11976553862278) (lf 214357) (lf 11976553862278) (lf 11976553862278)) (node (lf 8470154775) (lf 16517131430942) (lf 8470154775) (lf 8470154775)) (node (lf 32939281045) (lf 16243326232126) (lf 32939281045) (lf 32939281045)) (node (lf 15195755057) (lf 17620152655932) (lf 15195755057) (lf 15195755057))) (node (node (lf 29165431433) (lf 221567) (lf 29165431433) (lf 29165431433)) (node (lf 34276212407) (lf 24471715894) (lf 34276212407) (lf 34276212407)) (node (lf 128723) (lf 17623898707982) (lf 128723) (lf 128723)) (lf 66973427)) (node (node (lf 24607805063) (lf 12526286289936) (lf 24607805063) (lf 24607805063)) (node (lf 5912387943877872708) (lf 14180665039926) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29151847) (lf 8386959298296868) (lf 29151847) (lf 29151847)) (lf 8918858818762940)))) (node (node (node (node (lf 99973) (lf 8989227831901374) (lf 99973) (lf 99973)) (node (lf 10488934797427722) (lf 8949356815739920) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8177644761352328) (lf 7191381591232576) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674635349150820) (lf 17616120341542) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 7048438653193348) (lf 208177) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 20905766181904) (lf 17475181264920) (lf 20905766181904) (lf 20905766181904)) (node (lf 10892382737) (lf 28362956836) (lf 10892382737) (lf 10892382737)) (node (lf 32408705709) (lf 16791473516594) (lf 32408705709) (lf 32408705709))) (node (node (lf 19499129481) (lf 200035) (lf 19499129481) (lf 19499129481)) (node (lf 31752761) (lf 17068231524382) (lf 31752761) (lf 31752761)) (node (lf 111255) (lf 6697281033626632) (lf 111255) (lf 111255)) (node (lf 17624595028200) (lf 8319482677219408) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 16530959) (lf 32263430174) (lf 16530959) (lf 16530959)) (node (lf 34410429628) (lf 33330098272) (lf 34410429628) (lf 34410429628)) (node (lf 49759) (lf 8175713477752852) (lf 49759) (lf 49759)) (lf 9024343486091480))) (node (node (node (lf 37032581) (lf 203659) (lf 37032581) (lf 37032581)) (node (lf 31855040141) (lf 8458424870280208) (lf 31855040141) (lf 31855040141)) (node (lf 14649955853) (lf 8953348987871296) (lf 14649955853) (lf 14649955853)) (node (lf 33483510473) (lf 14316489170986) (lf 33483510473) (lf 33483510473))) (node (node (lf 44906123) (lf 209815) (lf 44906123) (lf 44906123)) (node (lf 30700083) (lf 24472742942) (lf 30700083) (lf 30700083)) (node (lf 32401366733) (lf 55341104) (lf 32401366733) (lf 32401366733)) (node (lf 17074789935) (lf 17623908145202) (lf 17074789935) (lf 17074789935))) (node (node (lf 76309) (lf 209263) (lf 76309) (lf 76309)) (node (lf 32801341) (lf 14596199980062) (lf 32801341) (lf 32801341)) (node (lf 25473609) (lf 12250872046604) (lf 25473609) (lf 25473609)) (lf 16808995413)) (node (node (lf 49681) (lf 26222837824) (lf 49681) (lf 49681)) (node (lf 28641168005) (lf 34136456288) (lf 28641168005) (lf 28641168005)) (node (lf 124647) (lf 12254091698212) (lf 124647) (lf 124647)) (lf 66451187))) (node (node (node (lf 10235399) (lf 204047) (lf 10235399) (lf 10235399)) (node (lf 6589009423) (lf 20426275864) (lf 6589009423) (lf 6589009423)) (node (lf 8318658068976836) (lf 17069842153548) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62773995) (lf 34406425648) (lf 62773995) (lf 62773995))) (node (node (lf 14041895736452) (lf 212301) (lf 14041895736452) (lf 14041895736452)) (node (lf 30689813) (lf 23379074078) (lf 30689813) (lf 30689813)) (node (lf 109267) (lf 67223096) (lf 109267) (lf 109267)) (node (lf 34288279215) (lf 16798721298488) (lf 34288279215) (lf 34288279215))) (node (node (lf 14433815) (lf 212349) (lf 14433815) (lf 14433815)) (node (lf 17062723103) (lf 17349552955422) (lf 17062723103) (lf 17062723103)) (node (lf 63051) (lf 6626088460504078) (lf 63051) (lf 63051)) (lf 17350658476244)) (node (node (lf 30645766788) (lf 33874049120) (lf 30645766788) (lf 30645766788)) (node (lf 54365831) (lf 17478134054958) (lf 54365831) (lf 54365831)) (node (lf 62247653) (lf 13078728568868) (lf 62247653) (lf 62247653)) (lf 34560404205))) (node (node (node (lf 9293625259201030) (lf 207141) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 25681548943) (lf 7471614250740760) (lf 25681548943) (lf 25681548943)) (node (lf 32132404935) (lf 8742245438120020) (lf 32132404935) (lf 32132404935)) (node (lf 16806894157) (lf 16245742149680) (lf 16806894157) (lf 16806894157))) (node (node (lf 14179603914374) (lf 210263) (lf 14179603914374) (lf 14179603914374)) (node (lf 5588619149531696150) (lf 25786610718) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 8599858840176788) (lf 34418296900) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 15195218481) (lf 17623373893692) (lf 15195218481) (lf 15195218481))) (node (node (lf 14863981684872) (lf 26212318232) (lf 14863981684872) (lf 14863981684872)) (node (lf 34141732534) (lf 13769709228096) (lf 34141732534) (lf 34141732534)) (node (lf 8811378329097370) (lf 6625951826855956) (lf 8811378329097370) (lf 8811378329097370)) (lf 64868023)) (node (node (lf 15829952975015) (lf 14038120545296) (lf 15829952975015) (lf 15829952975015)) (node (lf 28104298181) (lf 17341768319030) (lf 28104298181) (lf 28104298181)) (node (lf 27037223) (lf 17618535745572) (lf 27037223) (lf 27037223)) (lf 13449173917023294)))) (node (node (node (node (lf 75403) (lf 34560930545) (lf 75403) (lf 75403)) (node (lf 31587130027) (lf 7190825392963600) (lf 31587130027) (lf 31587130027)) (node (lf 20748875) (lf 8739493974675520) (lf 20748875) (lf 20748875)) (node (lf 33483510503) (lf 34403282982) (lf 33483510503) (lf 33483510503))) (node (node (lf 3938827) (lf 219445) (lf 3938827) (lf 3938827)) (node (lf 91699) (lf 44069918) (lf 91699) (lf 91699)) (node (lf 13040392777) (lf 29973573668) (lf 13040392777) (lf 13040392777)) (node (lf 34019318445) (lf 8316454993688626) (lf 34019318445) (lf 34019318445))) (node (node (lf 19498866824) (lf 199017) (lf 19498866824) (lf 19498866824)) (node (lf 5660817894048293930) (lf 14595394670622) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114375) (lf 17617454659592) (lf 114375) (lf 114375)) (node (lf 17624594501840) (lf 17623916009552) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 33311) (lf 26218156078) (lf 33311) (lf 33311)) (node (lf 101059) (lf 23399022638) (lf 101059) (lf 101059)) (node (lf 114383) (lf 6909213512072212) (lf 114383) (lf 114383)) (lf 17625670865112))) (node (node (node (lf 39131781) (lf 220075) (lf 39131781) (lf 39131781)) (node (lf 31859235469) (lf 17336668045328) (lf 31859235469) (lf 31859235469)) (node (lf 14649952781) (lf 14183080959048) (lf 14649952781) (lf 14649952781)) (node (lf 8742248285587656) (lf 8597241703982122) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 20193805) (lf 220481) (lf 20193805) (lf 20193805)) (node (lf 13388309) (lf 28499290142) (lf 13388309) (lf 13388309)) (node (lf 32401366673) (lf 29977243698) (lf 32401366673) (lf 32401366673)) (node (lf 32409245391) (lf 15968178829368) (lf 32409245391) (lf 32409245391))) (node (node (lf 10757) (lf 218023) (lf 10757) (lf 10757)) (node (lf 66158781) (lf 17344989535262) (lf 66158781) (lf 66158781)) (node (lf 31765017) (lf 8175712404011020) (lf 31765017) (lf 31765017)) (lf 32827989)) (node (node (lf 25461265) (lf 17068653080640) (lf 25461265) (lf 25461265)) (node (lf 7473132551373956) (lf 8738254608165934) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124611) (lf 34402754596) (lf 124611) (lf 124611)) (lf 129661))) (node (node (node (lf 43848327) (lf 218397) (lf 43848327) (lf 43848327)) (node (lf 14911036943) (lf 17475181231128) (lf 14911036943) (lf 14911036943)) (node (lf 8318657665534092) (lf 8883531609600076) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 65920747) (lf 32779563056) (lf 65920747) (lf 65920747))) (node (node (lf 4866635141830415366) (lf 210255) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 10844766130423828) (lf 17478134029342) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 109141) (lf 16243057802812) (lf 109141) (lf 109141)) (node (lf 8953355324464302) (lf 34423760952) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 48050839) (lf 219517) (lf 48050839) (lf 48050839)) (node (lf 8471207455) (lf 17488603052062) (lf 8471207455) (lf 8471207455)) (node (lf 113363) (lf 12251140482062) (lf 113363) (lf 113363)) (lf 33353331)) (node (node (lf 10347922430116870) (lf 17488621141116) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 14112034373) (lf 17066889344054) (lf 14112034373) (lf 14112034373)) (node (lf 64346853) (lf 16377276035108) (lf 64346853) (lf 64346853)) (lf 34560391869))) (node (node (node (lf 22722974343) (lf 202023) (lf 22722974343) (lf 22722974343)) (node (lf 32128196263) (lf 7472301445513240) (lf 32128196263) (lf 32128196263)) (node (lf 8389164252632262) (lf 17349552955488) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12815647313021004) (lf 16386402865200) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 6581132813) (lf 210267) (lf 6581132813) (lf 6581132813)) (node (lf 25683644055) (lf 28476208158) (lf 25683644055) (lf 25683644055)) (node (lf 45639) (lf 34420670056) (lf 45639) (lf 45639)) (node (lf 12955629021863984) (lf 8601367288536124) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 13843) (lf 26220194846) (lf 13843) (lf 13843)) (node (lf 98881) (lf 16518488318016) (lf 98881) (lf 98881)) (node (lf 32817757) (lf 13076581081108) (lf 32817757) (lf 32817757)) (lf 16267915833)) (node (node (lf 22726658697) (lf 16512031144976) (lf 22726658697) (lf 22726658697)) (node (lf 28104298121) (lf 17343110479930) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 8601226628356132) (lf 61197991) (lf 61197991)) (lf 34560931575)))) (node (node (node (node (lf 68101) (lf 34560406209) (lf 68101) (lf 68101)) (node (lf 16103756617354) (lf 7191375148781584) (lf 16103756617354) (lf 16103756617354)) (node (lf 61709003) (lf 14182007217216) (lf 61709003) (lf 61709003)) (node (lf 33481412265) (lf 8316453383075878) (lf 33481412265) (lf 33481412265))) (node (node (lf 19682827) (lf 219447) (lf 19682827) (lf 19682827)) (node (lf 47802002) (lf 27692932126) (lf 47802002) (lf 47802002)) (node (lf 13040392721) (lf 16797525927972) (lf 13040392721) (lf 13040392721)) (node (lf 8882986311850156) (lf 8316592432643122) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 27955371144) (lf 209257) (lf 27955371144) (lf 27955371144)) (node (lf 96829) (lf 17344184225822) (lf 96829) (lf 96829)) (node (lf 102039) (lf 6274107029604364) (lf 102039) (lf 102039)) (node (lf 65923827) (lf 17624190737512) (lf 65923827) (lf 65923827))) (node (node (lf 25443865) (lf 51206240) (lf 25443865) (lf 25443865)) (node (lf 11428729413) (lf 14183100881992) (lf 11428729413) (lf 11428729413)) (node (lf 54885) (lf 8600949602963476) (lf 54885) (lf 54885)) (lf 32831091))) (node (node (node (lf 51718789) (lf 206089) (lf 51718789) (lf 51718789)) (node (lf 16243074880652) (lf 11977602120728) (lf 16243074880652) (lf 16243074880652)) (node (lf 5984586550283110412) (lf 8951425916250184) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8742248285573288) (lf 8316453919946794) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 27560057483) (lf 206149) (lf 27560057483) (lf 27560057483)) (node (lf 16019989) (lf 33868019742) (lf 16019989) (lf 16019989)) (node (lf 32401363601) (lf 16795918985266) (lf 32401363601) (lf 32401363601)) (node (lf 32409243311) (lf 34409052216) (lf 32409243311) (lf 32409243311))) (node (node (lf 28628560517) (lf 211321) (lf 28628560517) (lf 28628560517)) (node (lf 8740697647) (lf 17070915889182) (lf 8740697647) (lf 8740697647)) (node (lf 65385161) (lf 17623361310732) (lf 65385161) (lf 65385161)) (lf 34022484709)) (node (node (lf 22051) (lf 17482178690124) (lf 22051) (lf 22051)) (node (lf 101959) (lf 17065815602222) (lf 101959) (lf 101959)) (node (lf 30724709) (lf 6908391025828900) (lf 30724709) (lf 30724709)) (lf 13378667731269692))) (node (node (node (lf 43855495) (lf 215327) (lf 43855495) (lf 43855495)) (node (lf 8468059663) (lf 22588473368) (lf 8468059663) (lf 8468059663)) (node (lf 14918915655) (lf 17344989544526) (lf 14918915655) (lf 14918915655)) (node (lf 61707947) (lf 16792815695920) (lf 61707947) (lf 61707947))) (node (node (lf 27821153931) (lf 221519) (lf 27821153931) (lf 27821153931)) (node (lf 8470687255) (lf 14043220831262) (lf 8470687255) (lf 8470687255)) (node (lf 6128983214008076308) (lf 34415147068) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 15195757161) (lf 8317006091683900) (lf 15195757161) (lf 15195757161))) (node (node (lf 78361) (lf 213375) (lf 78361) (lf 78361)) (node (lf 17062194735) (lf 23397974062) (lf 17062194735) (lf 17062194735)) (node (lf 114387) (lf 15962004811790) (lf 114387) (lf 114387)) (lf 65400563)) (node (node (lf 24607806119) (lf 10464712994832) (lf 24607806119) (lf 24607806119)) (node (lf 14116229701) (lf 8738942876680246) (lf 14116229701) (lf 14116229701)) (node (lf 64342693) (lf 8316453114640420) (lf 64342693) (lf 64342693)) (lf 9024618900871388))) (node (node (node (lf 27015844485) (lf 199979) (lf 27015844485) (lf 27015844485)) (node (lf 16380782793894) (lf 13764321644568) (lf 16380782793894) (lf 16380782793894)) (node (lf 8389164117101710) (lf 17488603052128) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34019333837) (lf 34422185008) (lf 34019333837) (lf 34019333837))) (node (node (lf 4463113) (lf 207763) (lf 4463113) (lf 4463113)) (node (lf 16929599868054) (lf 33855403038) (lf 16929599868054) (lf 16929599868054)) (node (lf 61011) (lf 6274106492733448) (lf 61011) (lf 61011)) (node (lf 32409246417) (lf 17620153180222) (lf 32409246417) (lf 32409246417))) (node (node (lf 15480331) (lf 26222821406) (lf 15480331) (lf 15480331)) (node (lf 17071665) (lf 16519562059848) (lf 17071665) (lf 17071665)) (node (lf 47701) (lf 6697282644239380) (lf 47701) (lf 47701)) (lf 6777679273082794040)) (node (node (lf 22726396040) (lf 13216725893136) (lf 22726396040) (lf 22726396040)) (node (lf 28104297097) (lf 27674057786) (lf 28104297097) (lf 28104297097)) (node (lf 64868007) (lf 17615046595622) (lf 64868007) (lf 64868007)) (lf 34560925375))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x812c99e8125fbb2679fb949ad26e49a610f2878a423c9610b2c58d163ef61073b18c2e3c761032c58fbd274c75a27460ff0d8957181ace8281a60fb40e8e254a7cefa17dc5f64a760f77fe916583ce0c63be60ef20e8add83ac27a00e60e73619059838ce7a2dc45f74a8928117cc5f229085f5837d0ae48592ad836cf46398a0d71948f79825ceda82560d30ab8a7a0b660972cc902a82560cf2658e5e26e603f068a03d832c10e7a260c730a9281830c0f6039803982fd0421c95fe73a99fe582ec5da82dc63282cd13682bd2a245360ab3cea00144cd2ba44c60a7364a0a1477d2ba4778a09828cece3b58b71276ca7a276516f45c916d827d2c646dd26e46d609b25e88a9825cf5a40460933988ef9797ceaa1839e5d823ca562c289963978f7a0c389b9822c5320b9608729aa0833068f01808cb261b1a02181fca5e2518b3581ec14e00e607725b88f981cceca3c9606f3118b7233c8f623ef43972ea839581acb1227660670728959432d17243260630438c7544ed28a44e605f3b18ebe2dc605b3da8f662dc60572698f6639360532678b0e276604f26789d9812c7522746047258883a228604320a88ad80fc16a08b603b26789d1484d2164845fa33278dfa7e8412b093853d049c12600481297f6cc467f660373648d9a2dc602f40b8ec22cc8e7239f8f5a80b603314c9d2580bd00e80acd6a35d8b71809ca860b660233548fe1807ca867f5514345c9141806ca7e3178f2d472d6b2472601732a843d804d202803d2ba4ad600b3178e2d801cb163458fc9800cb263ae86c23f75d4b1a89d497ffc78e2085ffb4a8929d7fdd2a67fa89b97fcd1ce3de928a4a95fef14c85a57fad28a4735fe72c98f3a7f08fde7f8d29e5acd2a24af552354883325ac5fdf2f8900d7a0de824a75fdb3b08b3230b8b723da8d6a4035fd70ab82d97f4c99e3a18cae2dc5fcf39c8e7e2dc50c748590c542ad2a242a5fcb48492164a35fc70ab8eda17e5fc33ce8f797efca763c9438701683857eecb0e1d489d5439c0d6300d0e64a490712ffcc022ff8a457edccb63695f473009f457eccb6609585497ebc0ae0f850a748590a57eaca3e2055fa72e78c717e8cb9e34e5f9f32a814a11784417e6c0b60735efb7be90d57e3cbee7e34d433ec8bae3505f9729f8a457e4ca860b748b32fe8cb622c83e97e3c0b60fa5f8b2a18ec23ca5f872ee8e8d7e0cc9213081361095f7f0939eb57dec13612d84257ddceca7dcca7e31a8f297dbc72a21b874d45fd1fe45f5f6b7bb90d17d9c24e01b82817d8cc8e33b5f5f2f98b717d6c79600e454f2d68b660fa80261535f57008802e0fa8b5e1535f5329c8a457d3cba231d5f4b01f89ce0a25f4703083e57a4c07e7a45f4339085417cfc4ee0fa4f331c285193c8cf222868f3148dd27a48d5e672fe80b67994d472e38d45422d2964225f3b2c58fc57cdd1024179eb17ccccb610e5f2f07b85157c3cbe23809f0d7cad0e64a49f2744385157c8cbce7c7cdce3075f1b7b885251dec72e22687793f4cad222a4fc33f08ab63f45f171cb87797c4c0c22915f0f3ff8da57c2cbe231d5f077be9245351cc8e0df813221b8d457c0c0b60f85eff4229efb4a591117bdc15636c4d4735184257bcc0260a252533989e6941ad06a4945eef4a490e543bc0822f0839d417d05e43b522b2d1906a48a525b01c83a1433d25a4334bf72ef83a102ec73202e88ea2fd87a57bacc8e1084ca73288ca62b75ec77b182897b9c51a7b8d0e64a4910d7b7c2b61805edb3e98f123a35ed743a90ff4a590fd421d0fa4215ed31cb80822f087717b3cffe4155ecb1cb80822f0877543ed29243e5ec70ab8a7a0b848b3008843d229c8b22ac88a57b0c84222a509347f909145ed27a45e5ebf01c81917aed24a436d27a4365eb73908549488d05e4888b45351ccea43e9292490446f11b8d3f34f8b4e3515eb30df809612d83b542dd2ba42d41df2ec8fbd076c1da00881dd510d4427ad9eb224c890651754437ae9eb2512890e5105ebb7ae986a24498717aec94224a98617adc94e24d891e6245eb35139456246943d7abc0922f483b57aac40a0ff8baa31b5ea70588add7a8c15632a84457a7d2864a291697a6de9a54d519349b91917a6d54e3069549320ce1631fcc822d28c7d200c4da7a547e320087e22915e9732d8da9209c7921e583e9206c82628588197a4c72e2738bba1de4caf32c8cae2b75e8f2a082dd7a2ca820b85e874818c2b4a891c9309cc2a2ce8c257a0d2a24815e7f5f58cde5f751bb20b887541bd06e46e495b2cb878e20e895a23c5e7b392854936cccb61114daf36c8b5a36b5e773b686e179cca860b85e6f43192164b242e70bd864e18c42d30b98a1e0b45e6b3238ce5799c4f20fa4d232e88c6d33fccfe3488b71798c60619e9e5f14c85d9796ca3a286811620757bf14c864216954fb53e861a18297bd53ed4fa18194e5053c1460538add795cb4e794c07a0e85e4f0938545792c3760e15e4701b8195) (ReplayFast.packedGroup 6 0x1399e957e4c0ee0aa9f918b7c10e0b462db360900d85dcd0a85d62d720b915d8b4cebe39362cf345897a38b62cb01d876d81bca8681b62c71e09f798b0ca868afcc623cb62bb042840d873cae6293892e1cfa1cd8adc1c600e62b33188f218abc7762ec88a981bd03a81b624f8938fcd8aad02e8a9cec23cb62a304282d18a7d0223d6a29b3b0900d8a5c0ca0b4629304282e18a3c8ce07c8df1847ca16847628b3aea1c58a1cc562dc6283319897e206840e01fa27f2f09f1589eca8240ea01a89dca420b8627346d920d89bcc0a3bc4d933668d927f3626b1ce8e5280e626746d92c63f9626383c89b9897c0761dc625b85c8f71895c8c28278fd9894cafa09a8e6e26e624f2b488ad892c3ca3b78c05891cf3a88acea688a6243009828188fd1b6430623b8548add88dcd523f862333ce8fd988bca063be622b3538fd9889c83e2dc622333f883e227621f2a78fd9886c1061d78815885ca6e188a159884cc8a2de8c2233a921a48c620f3cea20b3a98fd9881c996208881a1df873a4198c2a26c620300b828141bd06e4ab61ff3d3a1fb3a98fdd239ccae239885187dc78e23c61f38548fc587bc84222861eb1e088c5879d1ee48c61e32eb8d3549bc2b649b617f812875285f5e877a189b1877cf9a2b761db82788c1875d13279761a32b98e6a86861d3233a09e3f861cf84d8c2a4818b3580fc8c680f8879872cea6871cf3a3f761c303287d186fcbba1dc61bb3948cc63e061b7068823186cc83a23b61af06887822334e9f35588cd3a4ce9e2d48e917bede4a7be852986acb8679261a72b98e5e868cb367a189b9418d06247c619f3b69011866cba61dc61972c2a0d73d1a0d585ec3be1805edf0f19edd81de0763bc61630208bc20e8607728087cd7f6cf5a4035fd385e900d7dec82e2305f6f3ca873a30287cd7bae03a5efc07e1dc573b35486be3f952bb0ef85f1220c8822b752a335388c14a5cf3a80852933b28f294a2c06201a89d54a1c2b649ec0b229152771d8a03949bc2b200e525f2c89739495ce767f451a329e91a1491ca82858523f40b9fd9473c6065ef459b16691cd489cb2e81d43872e68385487c37a7de52172e39f6d45cc37e7ba43af0de83ad0edc37a0ed43b30de83b1109c37e109441f0df841d108c37e10847471ca87451d2c72a1d2474f1ca874d231cb2223149bb26589b926cc99626c49bf26589bd2cdcb1e2cd4fdf2c98fdd0c8cb2a0c84fe32c98fe13f6cb263f64feb2c98fe9233cb2223348c32c888c1232cb22232515b45c915947ad21647a5187485918542bd21642b5197485919541ed27a41e514749e914547bd29647b51774a59175435d296435521b4a59245469d26e4694a0b4a28a09479d28a4a1512b4a29129478d2a2478519f4a8919d449d2a24494e374ae8e35457d2ba479514b4ae91491e2d15e1e251ff457925d47ed15e48f51c345791c1460d15e46050a347f90a141fd1fe41f4b474a48b4547dd29249550974a4909538dd27638d4b474868b4547cd2262d151ef4878b452a9d1f62a951eb47e8aa5479d1ee2a951e347c8aa5282d1e6282518747a8a09419d1e2282478b4618789003d06600361932f483bb0de83b981fcb1e81f5edb2e89ed9812ca722c3a0493f9cb263f949d32c489d17f7cb327f761432a1a1417e0c37e7e048032fe88011dac72e1da47771cb8775393c9a6393425b26a8259278c99e27849d726789d5277c99e27748531cd88511dbc72e1db47731cb877123ccb2e23c47a71cc87a523dcb2e23d48ef2cb88ed23ecb2e23e48ff2cb88fd407cb32407500f2cc900d405cb32405618f0ab9e71404cb32404501b2cc9019825c6ce82560573b3a055841c2a60b5606f3c98f228418ebe81b618b1e48a45861c78e25a882121cc82e21c61833178f1d85fcf9e22949d32678e8a2745fdf3b59fdd85ece8a39ea02985dccf28285ff729082d9475cb2e1e38a451f6c0ca3ca8c0a1f651cf163859e6e651a30b682e209ea0c126dce6e7fd487f29489962c28cde1cfa17626d91d647392164a292ae4688f7e0c4887d85dcb0a0c3830a3df887e4ab91ab48591a97fdc9962c286627fd617384692ad85bcbaa31d5ff73de82767fd616b20688162e88bea31c61670438815858c97e04382d6857ca3e208615b3a98f3a2c28662398929e3de61574a08ef17a7de9e1c361533d88f5e2dc518f4a2918d852cd0a85250b345c90b1853e0fe559614b33c8b7183fc32e83f61473c0927e4add2ba2c992b63f756b33d38b261aa8eba3f7514f5ac914d850ceca3cb60433d386aa822573b37988c2331a041559d73a0cc956584fcb32360900e4058a3a3b686da072a07584ec18600e613726589b584cc7821f552674a1928a499606b29da06984bcf2e2fa8a4584ad022849cec23c9506300391fe41849db2678b1227661232a0810e090823e050819e01d806e205a11f28f82d5846d21647551af4ae91ad81ac99e81a611727d89f217861132658a5609d8e6a2bf89b9)) (q (ReplayFast.packedGroup 6 0x97bc33254b65eb04d8492972e5ca14565e75ba833254c65e32fe9f01977ca863cb65db15f85866f0642f0cc9575175c27690b45d31758a0617464130b2a4118cfc0467924dff3278bfa37f88da8cf65d70139e49974c7fe7b465cf3248496147a5cb8f08425971c0969715eff1479efe05c65c72f4a5c3127851e7b883b596fcb3a2d08ce996ec0d6460d18242065b704c848a10945671599af61649b71159c5661589ad982cc60a82c65b33578fe196bc78224588c517bca4240390122fe84ee17b83e9932ce4215163432daa4ca8d08da196ac05e087a4dd61cd87261a8916624586324e9861969c90e2469865618c922251986161cc90a24b9871968cc9e34c654702a82ca951659f29d8b123a0a039966cb0e20e895e343a5971d8889d88ecb1688e65932018ba601a8775963cb9e2eb8f1d962ca5e2458b35961c24a0548039960ca5e2bb8b3595fc96e38862373d3a235930c0b6930657b2488d4e27b8fda27c8a022cda27223049ef4b192ca46d921223089ee2cd626735392a23aea26595dca5e25192b595cc43a111814a120656f01a8ba6201877195accaa2ed845234e656730696f9067c44e01c819d958c35652b655f0d594a1915e55a915968d956c332955c356529520f49a920d954cb122c59f15953cbb22ee8fc110fccb610f654b1ea8745951c0620486543298893a8f6653f00c801e067653b4e68c1a4dc6537225898994cc3022b7652f00aa0a194ad3964dc891a4e065270cc95ed948c4da7cc41df2c48e8a077a0398f5e3d63c0651f0cc835e4f4646b91a95d1946d80a14c97d9940c2fa90a86a6940651700b8289944d02a1c8650f943a5126e4858e6b5651316285866c0650f7479af61679b71942c33255e650701b8289940d13682b862993fc07e00e64fb2c48d0a3a28fbd93dd0164068ed681663bf319a3bd93ccaea2cd64ef3e28add93acaea24e8b35939caea24b8b35938c076937c14206564db0528195935c986934ce2e2368e1d879e1e630864cf01e808227564cb2d88b6a36a64c72d38da9930c3ea3b58bfa4075fd33f29fd23f164bf2a788c192ecbae3a364af80ea4ae81364b71508e4a391901192ce04e80e824e92bc07e0a064ab25f8c6620864a721280397eeca727ee64a329c8821927c06e01d89d5876cd5e1e0882e8768fe97f4cf5a85d9fd1926cb9e10164978289019924c1ba0708039923cf463de648b2268241921e05a829d0128299015920d1fa438647f3d392b591eca1e28f881d91dc97620664731e781c623c63c72d98e95450d6b2450a3c591bceaa4a745db15a85d991ac53257e64678cb8745918c97e090645f0be86523d19b3144fc6a60a7a42a0be913e4318321916cefa17d8f85915c32654564532c58d2e3f263cb844827619385328f2644f30880d6810d07e48e514f810914e5ac644b236898982dc82e23252a324c882e1e092a121fc93221f5b3314c86a682da4296a2c2766a2831e6cc51874618f01911d18a1f464433618e1d90fcf463378f7d90ac29e90a643b2d98d3990dc5321a986527496433069a37b8de832190bce6e6cc54cf1ab94cd90ac6a679764272bb929d47ad1ea4ab64233da901d907c9ba8f2e3ca169641b1398435423d0da42364178f29fed4a7ce624a7641309182b9903e40e1b186b256c640f56186b65d8640b90186aa1b09589901c6ba1a886be580480b2988809900c07e7c563ff072823d8fecfe68048b35202ca5629b95091fac80a1fa8a458fdcbea2f98a458fccae626e4a675438a6663463872e8a3858fbc532506437f0df83854add2b62cd63eb2cc86e98f9cae689863e339a8af689863df1cfa1358f6cefa8f5dfca2cd63d33a98eaa5f863cf117a015450d1424b363cb846912d8f1c6aa7975fef1949fed4a7d29e83660b30a585321aa8eba810a0b217663c343f91118efc78e25988218eec1160ab9e898edd06a33a63b336190198ebcf3a1ada1967f88fdd8eacd8286c63a736190158e8ceca8da52b74ad92010a3cb16345889d0a1c28e00682858e7c0ca103639b89c88cd8e5cbee0fa63931b287198e3dffa3de638b05580398e1cb9e3f06383236898d8dfcf3a26d637b88f88cd8ddcf4e1ac8fdd10fc14a10f637301a9f158dbc7362b7636b411a0198d9cd8223b636339ba0d58d7cbe2816635b0f380398d5d012406a1263cb8f6a3d9a3532f88ba22dc62371aca2358d3e05a403634b0ef84011e2cc423168b71003c78a00363470f083fd8d0c6d2404612740ca12547cd1f245f87458cfc4f236a633b367901d8cdcc6a3cb63331b3a05a404632f46090e1365cd963638b718cae04e80e8fbe09fa3272ec87718c8c7a6291631f09d9b298c6d29a3dc631726ca3138318ef14a3cf464575187461928d8c3c29e82a8eba8c2ca0a4b063072e88d228c0cb5e3a362ff18c92b345692b18bec84222b4e3f38f8e8d8bdcb123a0a06d064c14206462f31838ef98bbca3a20862eb1e388ed8b9c2ae0b84cff33fa1523ef62e3) (ReplayFast.packedGroup 6 0x993c7021c29cb95ecc68e1a097b10dbe64e0db96019eac65e3988f799e9c70e83d8f7547bcd5682d4cdb3988cde3dd4ccf3368cce47b67a329a8af61cf8e6a8c5679f3bc85f63dc679b30d8c4e81667971cc89a229167932baa07d9e3cb322678b123d6814d9e2c1760608039841ca7a09ea1059e1dd9276a886e69a67832d38b5a31e425b0a982597fdca1a7fd66db07087969b6676f0aba76e0b8677f9df87021c29cc19dfdcb21c19d7d9d9c10e9d9a72d0dbc6820db677b029805e047673f3d68d86409900d516c94224e890e51666934afa0ae18c40e32658af647840df03780020384ef73bd89f23c1609f3538fe6827a0b54a3c2fa4a366470aba291976ca569cf617b1b58eda0aba179969d2ee00e6503072a1f725aa1f53bfcb021cf8efd8f7caf68f7436f19e868657643430db83420d293bd0dbd49e0db93b192fc532940643f2c0a43d6ccc2fa6cc6083297a08189ec11689e61a3298a1a1185ca6e18564130cba6915c3c69299156bb5ae970d61cd86261c640f248a5a55ceceba5ce640b163a5d9299c80a299621b9038fd69024e3729ca219266c99a38d62532cca779869cae6869462f2ee862d17bc0be17b40ab02aa411067c14a0674387296a2510ddc3760e15217014921522cc4da22c49d329c89d1929cd4e92f8fe123ec8fa23d879e92960f33b58ece816a02a4055f532679f513bfce5e83c89b1239c9161e088c11f9cade05688e502cc0b21f987a5185ceaa1858efd9dec9a21cc8a863b08a459ddcf4e95e677341187259dae76a9dc85821659ba99dcdd72779858a6ef676f28685fd9dadda66fb857a77967672d88b5631ea73631c538f39a8e624e367630428c757fcce6e7fc675f2938afa3979ff37fc89b99d6d2be7fe8f719d5dffa7f0675319d87219d3cec240ca5dd9d2d0321b487219d1c9769c567431cb8b6e2d58a7a3a3a0399cfce5e2a863432d88ec240ca3419ceca8684967330b28a45787de1e7368dc678867233a9a47d94ce50e6c485566b963438d0900d3e2e41a9c98f8a042a7313e2e73e3e2a41a9cca7268a8a7222d88b56199a71e82f8c6e2a08a1294c65432baa54194cc01e00d80320c0828a93bc72e1cd89a22c4a4ee80e4f8b906a7329c9a2a21cb801e1cd89a200d8032103a73a0a28b1229e82e280e8a363e2a5319cfc3324cf653b94e93959cec01e2d5a71e0e8673725fa7159ccc3324cd672f1cb87322a0881d9cae47a7a2672340fa41a9c887259c9c3320ca92d99c8ca8640f872e967801e00d80320c0a7220a282d99c8c7362688a362908f263e58fb62b7641b0cca4199c7c6661c9671b42c831995ce57211d67033b6a7010a3c95e1cb87360a367171cb87320438a82205671325b87361cca3659c3c3324ca670b29d89d59c1ca8626887323b2a7030ab8a459bfc6ce7f15d4329fa3356f3dd866f38556750641b0c992e18a1c1be21288f1896d02e8a64ca39688d32328900d869ca4e2cd4aa32bea25a26e462f273877518ac62e2a886293e1cc3e8a14f773dd8a923e1573f298a1a5284ca3628481120b8540f055a419502cb2e502940e5d2891e5d0540f249894a5cf540b2cb9412503891650266fb0cc93c594dcb2e08aa5354eed3ba51e835655c53bb0cc8326532477b01d8bb21de43470d193b99bdcd7e35c8b719bcc6e20ef85fd9bbd84a0cc96199bac01200581e19b9c35e4ec66e30b094b18f3c14a8f366df3308b71970c0969705eaf0de9ead9b6c3c203166d70cb96959b4c3520d8949d9b3cbee0f766cb13784399b1df6a0eb66c33528e210e6cbaa0fe80660e6667b0fda6799afd0de41f80cd9aec0d641f90dd9adc35652a66b30cc95199abcbfa0f966ab0c99519383ce0e7e966a7203811d9a8c3325ea669f0cc95f99a6c6ca1c54ac32b18ac235c8cc19a5d35e0cc92fd9a4c3260cc94f19a3cbee0f9635b10aa3599a2d6160d594899a1c3325f96683584873e581663798d962599fc6b65e9667b2fb80ae0f96677323842599cd7860cc958d99bd8520cc962199acbfa0f757f31b197f1999cc8a33a6663018811d5c4e3c214856c72fb83e15aecb2e2cc96ba5c496c55cad54a0cc97195c4cb2e2cc96ba35597115aecd5235396b95c3cb2e2cc972a5b08d5e5c3665f0828529326c08e0334c973258c9a47a8f81996dee27cb66572158981994c3620d693e9993c69e1a4868656c664b0d89545991c6c21aa95dd990d61e98fc332613663b024a60d98dc6a65fc662b98a817198ccbfa0f8662f4359112147662b0ca835a989c35e58543bb02483b9074cb2e05081d1988cc9210941d308781d1987cdce2f38c21132c096132a60d986cbe22cb8b323278dfa36866170798515984c2c2033660f2f583b5982c13697366070cc9855980cc9297265ff3418b71549c4ae54965fb41e91154edd1fa43d41d302981d10d9d7220cfc33255443370cd954651d83664f043370cd833e0d193b50cdd4be0cd940197dc3260cc94bd549d5260cc96bd97cd6da))) (q (q (ReplayFast.packedGroup 6 0x26d8f465f942732eca411003c32e904800e098c332611400f003832e3b88b2a2c3935a0988b0a881827229a83325ed984a3988662183829e3aaa2f2306a45a4a08cc67fe95663de818a2a691861e0a90260f62073b8800e098935a4168a7a0cba64631f8332612a566198a8f5098c976098535b003832e3b88b2a25e93560988b0a09c8a6a0cc97b63988662183a15a0a78eaa8bc985649f92827fe8f7a2a691de1df87828ea983d098dfba09f82614d5ca7a0cba6462a8c3325ba49b33478481216c32e09cc332609426329e8b0e2679fba1d4810ea3a827a2058a2e7d6814e210a92d026c78224187d1003c3260cba9660cc94f24d5935a60d984626c984a88197b65f98eaa0a78e5e2bd8cde29589962c282ea2ca8f4621686a68c68aa29e790ba419832220c882e0988272303809a0036207397984a2bd8eff6098bb30aba0c926ce9660cb83326118a5639789962c298360c994f22ca89b25ed829e3aa8bb225f810e2a0a2063028ef28c5927e1ce91de1df88152ecceaa6118a5660d98261838efd26cc32e0c994f20ab89b2832982526cca563978b0a0cb873e26c9fea4a98bb1a59c32e0cca9665eda45e5f9696b071a789a59c32e0c994f229ea96399196e92ece1965f94baf2ec8bae80e695f398a2f18dec91a1e081a68de695b0629565a55c91a84c47431d09061a54cd4a8b1694f404900e36186d9a25ca3a2868c66a25578f1ab978da52c1a208e69470a78321a50c6ce9fc693f4798ef1a4ec10a09069371b38721a4cd212962637b1ab8d568de4e9f1e08e9da28cafaa28692f25da92b1d488a1a49d2aea48d21281f40f703d82d1a47c97a090691b06e822d8abe2ae228691704282e210383fe0aaa395a44c88e8b2690f04283fda42c0e69e282399bce6f217e60e73b686d683957631a59761a41c97a08e690320e896222a475f0448241021c75e4a2a49e93380858b1c9068b168ff80da8b5a3ec3be3b686d618060cf2bea0cd91dc752043a475a3dc66e77768f30628241a3bca7a99168e7050824138fce922b48ab638f8762a3968eb2b48ab6812875238fa8e72eb889da38caee8f6ca628f668df361a8b588bc9f688b5f872759f8681368db49a92a9a35c97e38b68bb290a0c999fc9f6a2e4f073068a6a4798f06280a0852bdc9322bd51931b0a67d2bdcaf61cf8c1a46457bb18397b9a34c65e33668cf0aaa85121dd1c6474a00e46988763f768cb0a49e8da31c1168ef618b3b7a1899fdc44e9fd519329a919184fd02684f673f3d690269cf86da40460f783d870da30c2ae0459e8da1ace6239a98d58c5ca568c5626b3a982fa1ad8f4ea1aa1fa4af92c282b91e63bc8582157863181dded289a8771464c9b24748c2a464928281d68bf32f8851a2ed1e688b5f5b1cc9f5989acbb211d4f07479918e3c1a26a1f368b73b686d640768b33b686d68ec68af0ef83fda2ac9fa47868a73b6900da28c26a7fc4efb3aa86123be689f2e78c6d038c82e038689b1a7868e5f840c7031803985dcf5a409a1769cf60e7404a0e640743c73a2a04d03ac90e06991ed031d26e0f180ea071879e031623f24381a60c8a23e47b68970448821499cef64998de5a24c82e46b915ea23c9fa7de67df360a7dda22c242236822da21c0729fa63032d2a301164dd7a1649bb1159c5666e69d0615b9b09a20e2fe8354e8f2d58b6e3a368372d2a835a1fcb562d88c6da1ee3f631b68770ff9f8e1036263295a26121dca9e21d485b2ca82fa3d18859a1ce45e5f4686f1b4a3b1953c60217c8ed21526463043a4611ffc7fe1fe840e89fc08289f4aa72828aa51dae54e1da686b3a98f4e1ada145a19c07a0e763ff25aa3fda18c4de7a843a301e83a1a17c14207343df09385490f6c3da0f780be2ff685b13786e9a15c16211168531e59f5190ecb5290e684f5ae99f1a12c0ea8d1684703a83c60ff6843a1086b61a997e1a10d8121b097a99f6d02a9f6683f10383fe2fb8d21866c7fa86660cf295a0cd383cb9ea0d8e0d976e5da5f4683b2ed839d9edcade32ba7b5a0dcb5a34c683328785f9a0bcb4e2d98e8da0ae80e92e68173cea815a09c6ce867682318894bda07c5f218082b21525f172ee80767c5681b3b690198c6cf464a3a319a05e75a87268132eb8bb2278680f2d48b6634c680b1b387154a3cb2a4a368072958a6a61d680391796d99ffc82e2428d5e27b8fe59fec90a93c6283044a2810e8cbb60e867f705281998adc1be8ad67f340d87219fbccc611f67eb2ef839d9f9c1a208b67e39f886b61b197759f8d8121ab979d9f7c96e23d67db3d68fc99f5cb2e1e39f518b6d0368b667d31ac92b59f3ccfa2dc635b1ada1fd142c50a8d6850585de1763f267cb3a9a3759f1c90a61067c30f48c058a1c78e8a162f33aaa2f1216dffa30a8b022958e5e26c885a0385e8724b873e7a18b359efc6d21c567bb2eba423968a42234c67b73678851216c85a3dc63c72d3a3c5512c92e51267b31b4a5119ebd28a0b545f717d8ef5) (ReplayFast.packedGroup 6 0x1989bf9a7fe9fe0cc82ea62e989e63aa23e5e569ff59a96a65a6a46a5698d561989d31a7ed04a1ba8721a7dc10e08ba1061998b12021a4927a287161c982ae40a86e9a7cc3325745ed7103840202b83e9107c41e7b583b1a7be83a11f83917f2ca62306a07e7f28ef1a7ac066a79cbaa0e7471f19c871da78c15610d69df8a8810a79483fda76c9aa2678289877cfba877686373c8eea74067af8a8810a794840d93eca7a09fa7ad838c2fa0a786a60c85d1f2c4a4fa8388fbd07ac08e01081ea03551772e09eae1d1917643a5bc36f08482a1884716f0c07aa0e839e11f8b4e05584de11159875cb833255645631589b9274d857a74745631589bc21559d79158c5521589bb1151c54666163571b38eda40c8a768d5695b3b18ebe2dc9fcea5669d73608f5a89669d323b88f61e781cda73ca863c969cb04b8171a71c09612783b5a70c0ae0fb81216b6dada15d9bb1a6fcbfe8c869bb1bb861e53e4cbb32e8439a6de6f638762d72c88aea8b55b436d09dae1619bf5233ceda40748cb23388ca280a21da6ccd8a83b69af1f08745a6ac5e6799693f14f85420098b5e0fa68176c29b121659ad9909cec240ba2c1872ca62909602f2bb8a623a9a1ca4ada8164b08dd6a4f522780b9225a25cc5230ea0595ecd03a80652773a18a7649d51ef24391ed0dbd7b20db63a71b4a3a58fcca4e8fc685725fa895a01ca62a0163df294a3dd9dec21e9de5f5732fa855153c5e61349f5615384458a3c92a8a34c973238c958cacb128ca61db241a1d98f9ca568f9630f2c9a30d8ccceda8cc686f3b09032a1b69a70efa81da68c83e330699b29da999a67ce423a6699b40f8e8281c479330e87922046997361a2599d5e756962699311fa83a11c698f3b18f2d9d5e756481697b1cd872e22b69773dc85823df67a33ce8f7d151c9aa26985457eacd9e83b58e3638a7a260a58e32519fa92b9caee2b998e18e9d0368e9697329da0511b1c6c696c695b3118f21399ce6641854db188860e53668cb045a8c98a1c96a8a14c333128c315e9c6ae5e969532bba0d930ccc322dc636f268a36d8d9d0da9755823249982150ae36650a895260a68533068de59ffc8ae229883a26367e70aba6f18d9c94a25194358c4caee7f060ef072896220e88f5831cd2e3f360937a08f7d81ec61e824495f20e895e22a5beb2cba0ed5e1c76627551d33978ef1461ceda1b390192a8c95e86c485b25ba36518bc78e461400f0cba4122a8800d09cce6a844a0c63bd400f2168a6a0cb83329f9984639a800e81e97b5003e3e20cba41209c83329f9984639a885a8c4984a3068a6a1ea800e2c5a2a20978afe8448efe47191d230a8a023a991ae49a92826158ef685e9786a56a7fe01f87760a2862e2e98bc20939bea1559d559ffe7fe811983d9ffc91a355925d9f9c85a904832e0cca3126128a7a8f8a6465ed8eaa183a7e682167a3251a975282ca0a9624aa30428aa195fe49208b631309c832ea56a91d881e97a4af4eff8c489b9216c32e2168efe0cc97b6611a16b39a8a5681ee2f24a08c2a8445fab2489821450c66a801485b90482720038ee229e9142216810e9d189768128752888a169450e41229e827225e885a04387527eaa0c909cc32e0cc983609c8332450832e5ed98461838eaa881427381e827245083320cb984a6118af739a8af581ec33209c9142904832e003984684491c646ba00e55996ea346810a991a2a2286a9720ef9786a5498563a986c69e88fe63028d4a357a57e60f535728a82aa81e5143450833209c8a6a4d5832e61297b63068eaa183a7e63c051430cc93560cb97b60a7a7fe45098559ffc32e0cc800e4d597b609c8a6a1eaa41229e8b123d690268ca8e528bca7e749f913290a97e594bc79a29153574d5a4118f8c32e2a842730cb833209c98563bf97b60a7914345097e58eac2aa8325e6f79b83213bfe4120cb83323bf61f72baa7fd09cc32e0cc983660982725ed8eaa183a1f6611a207295a3e187dc32e003a41260d8272881984a5ed82ea043935e2c4a1062748086a63a1f600ea78e5f9a7e644f61f70a78b328ea97861aea23e60f81c687d82aaa14884694b698f0cb96e98f8c2768f8698b89c8b35a61e05680a69533d6902684f900ea54983d801cf5a409a0058c6c16a8c6613f3d6a13d83ccf5a409a4fa83c69830449359888cb1625d8112812875239e881a310a2221e24a0b282920983ce0f2404697f251893a607697b82b8635a5dc91661054b318894b1a5ce76e0ff824e01e8289a5bc90208e69679e2822da3fc07e18b57631a3976189dca1a89d68f71479ee20eb51ff47f90f5a3ac2ae1b768bb275a1be81361473a9a1459e7cb160628d2ea40673f06e814e08b66db08b824225a81e18eac10e8ea40872a0827e02163ab0aaa6d98c6c22e09081a224088c58c5cd1a19a6207a2ea73d5ecc69e5ec610b39ea8fd4d6c976a3c52274098f5a84251870728d8a489400f0cb800e2a6c332614400f0cb83320038a56)) (q (ReplayFast.packedGroup 6 0x9ea929e4a689f687555cf3aa863282ea67e454538f57d8532573538b4e39389733dcce5a98e6e59f5ccf3988e6a5a053ab4ea9cce56c867e5615ccf19e868a5625cc77319cce36f9cc95d8cb329c0527b0aa92794eac6825d8538b4e28e6e4ea57675dc958e1a99765833c2ae1b653570a9935532ecb323fca7b52f9ccba7cc900d1f8cbe68fd87e21dd8a7631f5f9731d8c723b29f95166ce5e865a1728334593a05859a16445971659b7115ac56a1585b9b6e6855e1629b756e6db9a15c9d05a84c6ce3b69fc679e90118bacd6e8ba6a0f9778ba29ce63372a1a3357dac0460ee9f6a7926a0b2e4a5d5a81d1ae8039f7aa80ca023f669ff3a99fc9a7ececa17e69f70ab85f9a62e01e86380620a268e32d28bee3a68f29a20dfe290f64331e0a4317a0de8293c683740c901a84990123cb8d9a2e8a0599cbc6ca1c8671b3d386aa9a4c5329a496b19b7cf4619582f618c66db72c871272966a3357882e27ba5b1994c0c20f8662748f8f6689665db3aaa1c9518cf46a2053e73d18532194a8814a2d3e60cc946103cc2aa03c9e89343cd0e2dc418f4a2a8b905fc17e063803993bc90a93ca2d648051f31ca91f190ac51a445905e1325f377cd921d908cec240663ef3ff84f636b484f1358bee7c041672138cc22b681658f5c9a22698aca2b3a6dd8eacba61dd628321887ba1d15f472fb9f45899cd1e2295f477d183e602f8a45640c806640491f609891e60f61ef87b832e0ca833250c61ef994a6264f560b70088016047609f371a6657e9cdc29995e7f43d910a0ed800a1095e43360a0a28d35bc32b9a121640cba631e58ef2a09f5a00e80f220558df1b0a265632d71e0cc954d4a8d20227fe00e88d4307337882e2c28d4e3ce8b261e092a289591b227f919e7fe91e221e83063df40870438a822c387527ee8976021881609e9f5a05ea1ed631c90e82758bf62f858615b9d2162fdb161559b050d1e3ee50843430d0948a0d194f162bda2e1f09dc162acbba89751ef3738dda79051bf00598ad383e71a4764de714f812a09482d5284c24a0c047ff2b98a12043935a7a282d289d82a60aa82ae09787fe9d9a78a918822e47ba49201e807e91e8de61379bc211e8666a0d9fa5379cc0a06887161c8863e1998e0e412847a139901e3cd8de662a9546a1a90c246f9b3260058ab5f797ca79fa5d9379d68e63d97da379980947bc10e7a282a60aa87fe9d9a78a0b48a1262f47ff04382d27a282ae0a98a122a087fe47ba91546fca5626e8efe7fa8eaa4a997de83597a91ffc10e0b4935a284a2827a282ae0aa82a689d8ae6631822e09098aa06e87fe91e8c5a46f838a5df8039631c10e0b48a127a282a66314ae7284810e7a282d20a98ae6631c1820a24ae72b9810e4d68a120b4a2827a282aa0a9a27608b82421ffa47a31698aa63191ee46fc3fe13a84d61c891be11e58c704398bd62ac10e08b9e8a0aa82a60b486661c598aa62fe6da005828962ac4ea0ff91ef0e282892b9ca12043935a9d9a0ca0a982aa9e2a46208b8242068890225a8af262a8ae60cc969a594966a59f8a4e2cd920246b91ee82d95a6353a7b25aa58ab298810e284a76683282aa0a9a78a2bc82422408b364818c2a84498170cc95412b9d7a22b998169a78f462c782f61958332594966a59fa43e20b899647a5817637981663198aa5a68996869882e4a3920162bc156a6458a3554954a33795395f3c33257357af0cc967d5e8c3325a951bf908904937dc33254a4ae30cca5a5284c10e8418a822b8a7169cba7663028a1299191be37d977f4d4934e4e6939e917931937dc9020cc93264bb93221838df55dbc3324c751bf00c86661c9830293b4ae3043a1062b8a3aa9e250c32c18b0a628506f298a3d537dca622bb8b3648291e63988ef5336c1561114ae3a7d810e090896a240822e068a462841899e4d69e8a0b4829228d82aa0ab827e961803a924815a0558ae218f8cda41b90c237d515b398a8e1430c2ea0cc915a1ae832243091b646f976e91797fa03a97fd5dbd13e60151bf63b98be88f98a1456d776917979937dcdf60cc976937dcdf61aba6a141bd06e5db97ae1ab8df541bd06e5df97a2379c6a6379506f1ae906e63298ae64082ea88f506f37983326024de73d182fa83890ba82b86320cca519336ccda574965259a96a65a695fa91a95a647b8f460bd86a218c915a46f4cdb336926641b8de65a752673aa959e56a958a183a1c941bcde659b96925958a622bca98a47b4de71838eaa398a8e257c8f460bd85321a8a0b9336d5be57095ce56195d647b906e3364ae304aa9fa06887161c9847e19d8ff66f08ffe331a836a0a8ade0fa8ae21028c0aa7f8de637d95c257395865758d561988e6277b4df70ba83325da97ce5f2a23e5f54de73aa8de62988b3648291e61838f01379cde6598968a5679692355860e3989265379c2ea0c890ba42f90c27fe913a49aa42a37998ee8369805379cde6a808df590ae42a5dd6a0335584a212598be) (ReplayFast.packedGroup 6 0x5d8627393aa2728b161572cca1554dbcf462c8882ea6f52ff4bf83624db63434cfa26725e818a89962d72c3a7414dbd36e4bf628f268873229e97614dbc32e4c6533b25c8d1ea8852ff02a936e4ce92d600392fd855cf5a8db60630bea3797a1cd5690c5bb33de9ffa8555af724a8a6a30687828a35adb13c81d55f3ca4e7a142bb00780360a082b94ebc60a14c9af50aecec240c8b321cb8a762758ab640486ce0ae53a76eca50e15785726b640ab4e980aa90692dd4e9c0aa0d59393906931902ac0aa4dfe7264c6835e4b4459715893761659b994ddc5621609b994d7c6a61aa93294cec35e4d753331198e1d4b9d0468b040eb40ca42102aeaf69a580aa4cc80ea430976e2d8932e2b850c32a1a64643097cd03ad33202aaaf69a5914e03a90c20cc92e503ad3a603aa74e31a93394cceaf69a580aa4e590c24cd532f4118a863b2a01eaadaac281c50c34118a868b08a428a440ab4308af202a50c34cb90c24e840ab4cb80aa4a6920236eaaf69a5a07e4cca74681893070cc93064c9934b195a43d2b8c01e00d803200a8ae14ccc0ea4dd532f02a92024c2932e2bca07e9dd914e20b93320aba0ca4d1c3324c053334d1a7464d2532f4cb914e4d3532f2a1a6464cd40ab4c2a00e02a90c24e8aaf21ad9319430eaf69a582f636e8a8626887329ce97628d080ea394931a4d38f5a9d186a64e790c24f940ab4c280aa8038b6e00d8f4e5acaaf235386761ad8fda3a8932e0abaaa14cbc01e00d803200aa5a502acdbaabda69602aa7469c380eb2a189a21cc80322d88b5600a90329d397628d08c763d6810a1c887261b481e28e58672118822d02ad1ae36e930aabda6962a1872e268873200c802a81893924df903289497628d08ab69c280aa1c887261b48672078822e118a9164b9933203a932d4dfc9224df93aeabe82f6195a2d690f89e67a053934c2aaf69a58dba818aade40c937e4e4aafa26582f68b56adf36eaaf69a5a0620078b6e2d58e9aab7a10f843a025818c72e0078b622d5a59e40faade8a89ff60b4a0629776af70cbaaf5abecf4e3d193adabdc3624c66af33d38d4e3f8679714c867a742653329d8eca9e55bb3943a532156856e6ec69eb0fea9e94e0ca4e26d530b4c283324e040ff06180fe0905ebb3228b923399eba8cf581b0cc96a91a0c6826066aef2c4a0399f3cd129f36aeb3b28eda4156ae701e8391857de8a2a0a15dab8ddc221b9a758cccdde0838529700cc8e96d44b38cc84b21239c01474ca5230691d18a3e28e84c61bb3c8a1ba3876adf00d8289ab6cd1e389412301981218e5c3fe8e5840d68ec3120c39a39ab5cb166fa693f70ba93e748639b96287828e66ad33188e2dab3c6be87d67b715d86318afc2662bfa7b55d6ceca8af4ad72b5889d55fd57e0cc97598f9ce6a3aa860e8f96acb01fa199895c6ca5cb5c2b3ce8ea6243882e8918d4e70aa255a6fd1ea90f68ab4a6a43d70ae8aa4af4fe73ae8fe56afc48a1249c2a7999abd2fde4ce2fd63737c4a9bd208c35e4a248133178a869778a3a3c888122088e8239fa371ab1cafa9896ac30abaabf7df85fdaaece427936ab70ab82e29cb9fadaacc2aa0b86aaf3b18c2e3cb6aab1b29fad796ca4279681167a49e8d90ec3325605f3b3d79f3a90e6aa72d78edeaa8c54a17e6a9f0509e458f2ce6a183a3c993fc10e83280f20b482a693f6a9b068aa49aa5cba27bc6a930cc955daa3cece15069af012a9ad905cd6a3306333729848a70943871b3a81a35da3310aec02a00d82ba9e5426b39b826a0e1860a9056a8b1b38601a0dcec229fa8963cb662729489b98d7c32a5045ef33b0a4228d79011716cec2989a5dd701cec2a0d5aa701b9ef112ddc066a984b67166a8701f876daa0c88a8c95bc325f9bc1a9fc33255b636f00c80360c0a36da9ecb5e31e603319ea031a9dd0da0dd6a730979fed7f4cb123d69fd1a9bce7680a4d372e78dfa34d5eb312d80967ac81aa42890f1a9ac88e8666a672e9a25da98d1f63596a5f29ea039a96cb324156a5701aa325a94c10a79c499b3aa8e5614d89998a9d0228a9474b2e6874a8cbe32e0dd6a43a90a3dda93d0461c85f4f3b28a868509f4e3c9631b3b6860146ec78220ba31a46e6a4b042822da91c6d29fc61d3357a1d11a3c68e1a997e9887e58a357920246ba00e88788e5a90d1c646ba2c5a8fcc6aa8b6a3b2c48add837e0de0c657d75f397d5a0dc6d22a1a835364cd928a75ff32be8a527fc6a3732c8851a8cc6761c366a32ba890a9a8624f2c58d2e89348a320e895a1e388a20878815a8bca7e20864e3223a4e1a8ac8da36b68672efa8651fcca461fc82e1a6bcb82a6b521f7bb90fa7ac8b424876a271fc8c754edc3b64ed8c1da88cb0e1d4889da87e6263866a1b77c9c8212e9c45898ce6a898699f3b28a868508f262e8a99da85c1167a2681711c95659edce6a188a2619c0d03e1c9667f19e9461756c55675661d73239f3585cc73e76355cf3d18e62197861e14c8eaa5738a96)))) (q (q (q (ReplayFast.packedGroup 6 0xd595c99c2c036007872e0a0a7099d9de66711674701ea9e59cdcf662a1a7270ab9fc60f782d99c5d3265a994aa3e1a5dd9c4cf5a926c3620cb969171acbb69265ab36ac8cda71a670f4529161716cf663da8ace2cc82ae2a1a142a0d9c5a3e1a3f67d3464b181864a9b4c532741631f0a1a31d9b1c4d6a78653f128a53d7a8c4d67a8668b07ba5c1988cb8e9804c832038c81980cdc6322886e33a65e32fe84da0f8a3530088db1268c9a6268a351976c40254863ef2368e0a8fb65a7082a5c97c7cbce2df8eea7c75f3f2fe9f3d95ec3ee7eb653f2f583b1421d08605c653b125a60194ac496988454b26989aa152650f8ab84a27ca4a0f28a8a0e0b864e31ea9ec992acbd2a7164a32e18bd2308646708a847990cce06912640b08480d58abc4a298e51771f091757ffc08e07c80d54d0e5be3074acb01ba9d92abc49e4d0476f2b2899e2aba2ae1db5d5b2c388a947fcbd61328d6747f8d656c9d0f242881ad61ac58a7564da72d28b4e36941cf252895261a403300a80320735ae7097a3dd619ca820459ffd250d866250893a511586750f8952619500b28e900a23b45932cb8a222388add160c6daa2986e115ac592160a40a6b7858a6c9456315a9b9a15845970ab85fd15ac56a1654583164a40a15e85826b95e7779d86d9081c04208180d57d7ced27d7642390894f20d39431908c3520d06417365a29d6b6c14208888da02d9ad95d9d3aa5d95177012917546fc14246f602f3cea02d5dbc05a5db40ff25d80fd904cf6a905474b01687498c6c2ae8c663eb1bb800d2f9ceda2f952270a392258a0cb8e8a063633b0aa0d8cac60e9765f632e49f615f3caea5f35ccb2e69cc934dcc9e34d62eb088a4e18a5c8468ba6247019a9c1855c4e236c4163058a8bd49dcb0e49d61339c480a90a3c28e02a608f991a915450e0964504eff2958efd7eccb22a245f1329ea32926cc18a26c5ef72bea3617b8c11292a54b318794b17a3cb0ea4b51931a79191788c07a0a05ccb016874d483cdf2483a1a570ae3ea0fa80be7c45b3b2fb83f6aaaa6796bdcec62fba5dd6b4d04680259cf0f486015e1c05e064576f2e6a4660dd545f2a190594e6c00a001a6c6792477b01d877a226a4a28c9539313ca5e14e2cb927925387124813699d537f7ec8cad4decb0e5e15373242945d4d7dd526ce855a76541070ff84020418c6d4d1cb928cf534307d851644590da4179e4a2cea9c54cfc4e67bd530b1469ee20ec53075889612397961d4c0e4129b4a689405cf5a40990154bfd38257152db0a2803a0aa91a12d5c00e87b40ab02a8b56497c3324d446fb49786fa1c29cc9497dcaa1bf9d81419ca9e8234e8f3aa82964774d333a382822784b6b0439e8d2d5c0aa4bc481f043881d27bcaea20b89eea818fda48089f22cd4ae72ba882e3cea5792b8cd4e3ae8fd922fc72e00780360a08b0e9c240ab02a88be4e683324c848bf22f93022b888be4c28b5602a8ae62bc8a622488b364819ffa4c14ae72bc8a622488b364819ffa8b583324c9938a8654ae34df930a4bf88be2d58af229889222cd92028038b6a02a803200a8ae29d18ae69d9a53ea9281e20cca7b24ca4ae334c8ae22608b1685588be4c28af22988b562488b36480a00e2daa70d34cd2fe4c28ae222f8b562bc8a622488b36480a00e2da80aa9c5a87e34c8c1a789902a9c34d339c593452dacf4e88a4b572b8976e22fcae24bf80aa4c28b224e582f64e4925e4e78f462c286564b693a24cf8d564d086d22d593862658a56397859a865825e4a69ffa45788be2da934e3aa9bb24199336a32a5392dae17a4cd4b574e793962da8b568a3a2d64d3937a34c936e33799ce1a993194cfd25e4e786562c28f464e482f62b8939602a930a2c8933e4e1a2d64de890ea24a8a94cfd25e4e786562c293920bd8ae24e580aa4c289962958e5e166936e865825e4de92ae465935e94ea52a4dca29684c52db4e78b228919c2a4af937a7fea2d63de8e5e4e1525f4e48ae24e592fe4c2933e4e8925e3d38d4e88a93864b092c629e918e46d926a453934e4cda6464b69af68ee93714cfd3964c28b6a00c8b6200a902a9ec931a36a93420788d560699ad1497cafe26593920bd8b6a2b8939602a930a2c8872e2d88da24e88f4e353a22a4af92c647891b649a882e4de8b164d7a87e94ea52a4dc9e221e0898e4cf925d4d7e7464b6832a4c6533f062933d2b8cae24d79391876dfe23df535f2b893030d583324b752eb3a9a1c92b8e1da4df92fe4c28ae24ba8ea69c352eb9cd92ea908a70e2bc8a62007803600c802a3d383324c0a5a6245935e4ad64232bca7361b2872241083324c09326962a3434819ffaa5452eb9c38af20cc930288792e9872ca623d3a7d12b8e9422cc8ae23aa83328f2860e4c3a1ca4c98f5a2c4a36d876d2fe02aa1da4c68f8a5df61db4c292fe4df931a9cd93721cba42219d86ce1b293a24d08f4e3a9a1da8d09379908e7f21c893a24108ea64e7a41b398a3ad8deca82) (ReplayFast.packedGroup 6 0x50696ce8a4810aa92829295f81a25da86ae0c85b3f3a4939639b827616697ff19582f694697da5a39d361a9832a19c863251a87fe45498867faaac53fdcf362928a7a3fd89b64e5d8d2a1c96753fdca7a2928a1e28686560bd8b0a1b385fa14b89b6634967639894621ab8ff65e4531f3cd931e5ffa7162928a7a26d98cd4c7d3963d98f6a9d38f865c64d3f2b685e22a68f663da833234f931e6cf969a9d38f865525b3f0cc8f368ca8a625f589b69c58a7a59e4d3f2a685e22b683323d98f5a3cd93827a08d3e3b686ce0aba716aa285fa2a08a7a0f78e9258b967e0b4a99e6cf4d3f3cd93822ad854290da32a59fa7f2097827a09f835e4fc853229e932219582f62c28d3e58ea07e480920645290aa7fea6de18e831a9238f7e1a8841205a957a3948cc6569a03a924847aa9290ed34fc0861ff965219c8d3e3379d2d90dc6562c295d24bf8a62836835e72492ae4f395be484808681f95b97a0ca9a1788ada0cc8b0a3cd90329cea74e2a18e529c5a1964a692ae452921281f9e82880e7528225e834bba89656e5d3309782d262fa9ea74adbb61569b95724c93a7a0a43d5ffd8ea5f5a45e5a24ff785e97152b6ca9a178865e3d98f5a19b97fe4c08ada3fda20216c854290d96163fd865614ca4363fc9d3265c902e0bd8b0a3da8f5a2b48f364e0835e4f5961a584a68674aa736581a07e4819ffa3df8dc67246737021896a582936e58366875868902251893a5819e8e58262035ff8ada3fd9302197a7369a14adb5ff9302197a2022b6a6875ed833256d62033d6866e2a685e21958f6616c8532716c54274e4adb2cca7062b69c5a4019fc5826ccde61257ff5ff930153bc27609994ed767c01688057ff5ff8a7a2a685e2197a1ee9909d9e0039615767c3328ca95b699195315ffca9a17886561978f3687ba642003961258582769d7525f0cc961d178c65e178aaa942fc33257745e349785e2601833257d45e31788ec276790363d9935248fa5dea8845e37678a9a17890bb0c995f1178d80a53a8e621988b0a2b48f362ad95f22ca82ea1789802265827684491c64769fea45790b24a9832a0c68f82508816a2178cc682697f9178cab657c82ea4d490363d98f5a29ea7f2097827aa8497aa3aa860e0a7832a508a38e5dd86ba5ff832242e90be449913a16b85e20e096da0e9a90d5ffcad206881a69f797fd8e3d0363da8ab61b4aab5767ca9a8e3a6869a786622c28f36398aa0e3de8a7a9c59d9daadcd86400a49500cc73202aa13200c8d8223f66870cc83569a1638f2a683328e366873d992f29c994858e3cf364e095ed497c65eaada686aad925eaad83328e3aab63d98f6a0c994ea9d38f865b66ab757c8a9a1988a9a8e38b0a3cd8356aad92f2521a73a9d38e52a258f7aa4995e1aadc65e577638f197a38eaaae686577638f2a68b0a3d98f5a3cd8ab6198a38eaaa980a4d495f239882ea3de92ae4a990ae846912a84498025b68a7a9fc825e09e827e0c6832a05aa716508aa4a5ea92da042a49218380228e5838216b6aab8e3aa2357c832653a638f8e3aa0f0d58332521638f3d98f5a2ada38e4ab9d9e84686ce7f183de9fca69e844a5258e3c6622c28f363de8e629a75d9f4a991e69a78a62a57833256c5b3f3988aee306a07e7679b3e481857e8e3699f0fd8c7d9c9d23e9d361bb4a6a1b9824e0922cd67173d986ce9c966d3991a1ed9acd23e8aa4adb3b08f663d68b32150a99e2b69c59878c60a9b45d4b14c9d49746d0323b09fbd2a5c6521888a6e0a585323aa86a24a78a9682e522b48a9e7d4e7d03691050032ebaa0d3fbc5321839d092a6e6b22a6865e3d6900274698523d98f5a3cd939e3fb8ff640ca1e20ab85fa0f7832a0b4946e04297214e7cf663da8f5a3cd9186878939e9d38f865c85d1b3d69691400e6b21978f663d683325889d1a3fd86ce40085425758f5a57f85320af8f663daaa229c59551a88c60e7485ab374c9c9212584ae6ac69e30d793f5746cf5a0cc95fe19796222bca6b22a68f6603a96a6a78854257585321839d1a7486a0f387aa072e98ba280e5d1b3d695d63aa8f6615090365a79d1a7238dce374906da78cf5a3d98eda0ab85fa0f7835e554a2a24fd69c33448e1d9ace6b20d5a6b23d6a9bf0c99691a4bc5323aaa0b99accf5a52a8f5a9ac69170cc94a92b6cada2ad8a767ef8f2e2f89255a32c5866de64af0cc95fd2a6d0062a68ff21c861e3603969263d97de1939b312a6c65e3d696221978f5a2a6475b2d28ace2ada4ae80e8026091875a8c85e8f7a3aa22812818a87868bf29c9f859c4cbfe70a53b70258bd212793b580cc55a6ca465f9c48f5a1bb866e3cd8b0a0d8832e80ca7aa4aba11a844930287b95f2197967629ea8ab991954580ce032a24c32e0d8968d80cc3620cb95f29c48f5a1bb866e4c083624c6865e9cd8ff64019c59197c65e3d98542572a03214c8ff674e687f2dc83d2a0768371bb93019fcca7a7e160df2c282f6837a1959f4d0ee80e6777)) (q (ReplayFast.packedGroup 6 0x2a8ada00786d23d98f6aa1f801e2788f5a3d9918692e8eda2b686d21c78b323e08286a0c87593e0cbb60078b9e8d28cc62ad8f81278ccc602a801e3d98ab679e83de094a8fa278a0363e0e812461871e2a685e21958b0a3cda4563988f824aba11a49949e30079e7a094a8fa0068f660f78f5a461a4ba3318eda02a80561c78a9a17886562c28f6a3cd8ace2ad8b323df92ae846926692ca8122788a162dc87e29f052673b691862b6801e1b4871e1788a9a3d9a45684490ae0c9859948fcad22ada595461c01e9d28ad942bd50e526a45e42ba9a652e50af0c994dd175cf663daa036925401f175801e1c78a9a3cd93822ebc3320d59499175c71e00782860158ada1788a9a2eb85d60c9950a538827639b8f3616a9511175c3261b38f5a535950a1ab82761758e9240c9b352ebc71e527801e2a685e219596763cd8a9509ac26a5724a97296a8a1007c71e2a590ae52790ae2a5871e2b68a9a17886560bd8b0a3d98f5a3cd8ab648f8eda1b3918600794d654586ae398a0da4a69462452852e0ca86364ef94ca10494be7b7a81e17e83ca28782b2816a78a2eb838e11e523f42b8a961c78ada2a685e219582f62c294e214c86a691795167468e5251850af2a5871e2b68a9a17886560bd8b0a42b865e7468e520cc948251f85321a8946142bca96015871e2b68a9a17886562c28f6a3d68ad22ad91860cc94a25298a62a54835e72492ae4ec9492484a07e2cd948e2409e8d2a5c3561c78ada2ad8a9642b91879c2a35542bca9a178832609986562c290ae398862229ba0da4ab92a617d929e429912a3028a060b185ae0328382103859942bc3265a34a971788a9a3cd90ae0c995ca5678a965a350af2b68a9a1789d1a39490ae0c995c942bc266195853218285a644a92a6865500719c87151fdc7f62a24ff742b949d0adcf663b6a81e4618bfa0f880260adaaa134cc6a2567461715a83de158459b0d59545015cada16680569dc459b0158ff61c785e22a68f661978326197a7761978542195a1e1015cff62b690361c785e22a68f5a2ad8672015859a007865e0c9a77609986560bd8f6a3d68f3614c83560a5860a5a38e623aa85a682e912619d86a24a092661858d8630292fd197c65e52794a62dde32a520465f915833291794e1007c036007872e34c459b0158f661c78ab69c28a769ac40572b68f5a19c8f663fd854240d871e2a685e21958b0a1978ad23cd8286166a86e00c80562dd949a520947e48f827614c86a28229afe452900686e4b7709993ae9dd40570c9a86e48f80561a994cd015cf66150903636e8f5a3c88e9a2dd8d122ee8bbe387900601594de09d832a6bb9b2e6b8931f0169ef9015c5320ca9b7a7259afe0159ef948fcf6648f459b3d985423d68e924c783264cca45e53782761665333539950e14c827639b9b014c7ce92733931e529949a8f294814c7c2666c09b12188a4694bbc01289051230c990af0cc832a4ef508f39b9a893fde9422b64d3f0d393e91c7d12217882f63cd8a9a1958ada34f908e42b85323d985420cc8ff68ca871e56986a218c914a4a68b0a4bb90363da8f5a2ad931e4018e1e6ac8cc619c8f823448d1e1198e5273393a629e827e80e87720d79bc24fc531f1788a9a2b68d3e42390ae3d985420cc8ff68ca871e569903675252ffa70a4951c7ca9a1788ada34f908e0cc90ae8ca8ff64bb932240d8f6a3d686d2361939e9258d121c752ef4c8a79a553528f09da41d42bc3323d98f5a3cd8ab64bba72619582f62c295d2298a9520d792fe4ab93ce9fc921242b825e2cd831a240816aa4e9529448cadaa508d3d423cada34f8ab61788a9a3d98f5a423825e09d8ff69fca9424e5508f34f8ada1788a9a3d9908e4c6a72640d968e448a9365725123398931a3d68f368f2860e59d9fee29e9122452a08a1a8a38e499508f34f8ada2a685e21958f5a2b48f3642385b26cc86a60caa08a45590c683881a24a38a7a3fd977e51aa7de8e398ba06997954a3c5e22a6908e3d985b21508f361959b322b68d3e40d8f5a4a3a73a8d88e994a3ce924e58e6e5ff508f2b68d3e40da9362b68d3e3fd90362a685e23d68f365df97da423928e5f48a7a5b3a38e34f8ada40d8f5a0ca87261c8941a19c90064cca08d4a3ce6219582f62c28996844832a47191da7fa941a4a390b24a9831a3e08cc62178e2e25e97c9423cff63d6977e9e696cd17dc5f68654ff73d98ad2a1ba74e00c923d34fcada2a685e23d98f6a3cd8d3e4c78ff640ca73a9d38a86394a716150908e74c85aa4d38f865b3508f9d38f663da931a3e1954516ac6560bd8b0a14c86a60ca86324549156452912a42b90c64a685aa0c6a0e23e0804e04b8cdea82908e05c4ff72a685e22b68d3e2ad8f663d68f363fda716150977e6cfa7f209e827e09786560bd8b0a74da51a5f6968e1a9832a18c946a45590ae431831a838816a068aa4a5c75d371958b0a398a0da837929a4a9816a42d912a74d95ca1839fed74dc2f60caa45e) (ReplayFast.packedGroup 6 0x6858b924d19eba4389cfe41aa52279a9c610e8cfba3e69db633c86663509b6a20490426ed83a234287226c08bc604a83de6c685e62d78c7a9764bc72f19d226e5858a7595bb76da86668a895216cbcb52a9e48136da810e0b49b6a918881206180860a282a683248136da897e6cb90422045b2f6da87fe6cb5b076c1855280c5b0774e857e6c14bc72f19bb615c9dad76dc0aa2cba36d769c49e7c6a4a9756c0922f4a44d74dd21e4435d2b06b9d274289119746c7321cd88ee02a5cd3193973572be6ea08b5ca73898be238b5c972c48f5e39e8fc5701dc2e1229c796a2cd8a02aa6f52c8da8a9f8959e1ac9695038cb220385bfb08d933e3895bf71279bf96eed4be0c995456dad3ba6d8d0429c75b5f267aa3914eced214e80396d0d6760c9950914ec53a3935b3f0cca5616cbc97e8485b1b3428f9a3ec866604290069eb8c3689d85e6393a1496c5db3a17f5b132a1aaae7f3a95aa735b033ee8fb281b5aff14ba9f96a9c2cea76a73117be5129eca0963d68b32199a2a2042900689d85ee7f6a7127999f3e29e9aa6a925aef00980120a25aeb2a1a0720aba01e7dfa9f9383c2762bf8e0e8445ae3251906d6acc3565215a8b9f895f101bc06e01c93a5648ca7a2fd58bf0ab92ba0efa54e180824e7fd58a35d98a110e4c392ab980f55ffe05e3c94bf72c4a1622fdaaed5f2dd3e760855e781552b8ac8fb254a57a762f9d2a6ba5767005a5155c7c55e648570b01882815b3db425b3858a1639ae95b3db161679bb55afcbaa79454e75399ca554ace7239f8c62a6d550f543a8ca6bf550f155855a6b854e7734855e72554df39194cf2a1a071110c54214f8b6600b844152edd1615c9da5529e396526c42a11e54432ea8c714efd03240453ab2fb9fae4ea53af1b3a3194eac2ae8639e8a31f539fa19a9ea3c853832c5a0c54d7d35e4e093c14e5dd6a6ee9396162858676d9f7e6c6539775a9bba1559d250adc2b686751870bd94610d9c33e0d950133b0918640453830d795454d7c32a0cc94014cdcb0e29da0394bfd6b237dc656a2045ab183a1590cfc5aa551835e4f0835651d836254c952e19582f62bb952a3db8df64bf95560cf98ca4ccca8684990321c88e5219d93e54bfd54a2bb8f463db8eba1aaa1c695d92be54d9ffa0438f7e628935a5484df716a95460d8953254b952a37d929a452a00e5ac955640d85aa551836254c952e3d1a20254a4df716a95460d895320d5947654a952e3dba196394833e6328a86849914e55545ab3db85aa0cc833e5c745ab37da5f28f8a5f616a8332453972516ac3329ce8e5240ca3621a98f464cd9c065af801e822a29a45590c683881a65c28d963608e765c6971609d85a937dcdf65b3433f4bfa5ee37da32a0cf52ff5b39722a009545499cb0e8be523f1dc89dd42bca828615007042a9de0ff8baa1024feb347a266062897a26c847e7b29f567564f8323b88f235281a279b8fe9391c5427d08e46a734e3f0bd93e5300c6069e54bc7155855e6fd481f87b930228e8a1a2074bbb4ea97662ee86a21ae95dd2eed7a656d4a9b2a68bba72685566da4bbb162855e6d74a9b72b9b6215c9c8d0f1cb120f14a8b29f8ec240ba181299d02e80243430d0835690841d713980a623682260754a5b36fa665278cb8e0148745227cdbe88441d705581d5202c0ce300a6391fdc356033475b0cc96051c7cb322cb8dad197ce7239345e302a8daa9218da1166c3f24e4433707c812712493868f0851d015cbfa99a83e20309f95007cf662a685e22b6871e015801e1b481261d687f619783260cd8edaa698599197ca9a178871e015801e049875a1fd91862b686d23d9865e3b6a9a652f47f71958356298835e0cc93b25289faa72494911d6d1861c7a455049d1861c785e22a6812619785eb0d5a4560cdcb0a29b8326188a46e57241273d98ada00786d23b6a9a649991863d68ab6049a8be2ad8f5a3d9871e46183362b6801e1b48edaa6985e22a68f363a4a45639885eaa089b12099827642b45eb0d589b642b43372929f86299880a2938a5a545412702a801e3b68ada1b48f66a0783d281683cea6992661d69186015871e2a68f5a2b38ab62cca45639881264018a8a2278a4a17a412702a801e3b68ada1b48f66a0783d2816a9a6499875a46180561c78ad22b38ab62cc812626088ae2ee87622f087f64bf41273d68f662b6871e00786d23b6875aa69a81e0cda24604987162788f812a2ca9a1c791863d68f661788ada015801e1b48eda1d6a9a649980aaa0783d2816a45639886562c28b3205a9006227a19683792ae099921252f98722cd45eb31f80aa7e1a3723a4a2ca0ac85ea2f1935e01c83929e29441227cad22b38ab648f889e38f8a8a2f092ff8dc85ea4e9500726389820629005499c71e76782863d983de1d68eda02a8ada00786d20158ad22ada81e17e83d2287926e816806201b807ea81a47a22b89820cd4f8311e86710cdc2420cd4f6b5a2832654449e313582391d6ceda))) (q (q (ReplayFast.packedGroup 6 0x14180ea104a43e4a692ae452921218d863a14b9fc662c9c929e48a6261e58b359d86a65f4587f636987e591e92690f51ab24e893261d446f11b98b20cc965d11bc46e231d6be635446f57b90ae11b810e60096462c186564b1882e337a43e4db929a4ab89fa46b91aa80f446f57b898260090ae5918b0619592c620b8cde90f936e4a689fa66899e246b846ea5288c5600e5266005647242890e63352c759198cd0c1c90e0c151b74af92c647891b6a234ca33b0a58e32855ef0ba82f657b4def3aeaacd133c4a61338ded2ebcbae6d057171959c914cce4265c54d0b2c286623989bb1299ca6621586be6004a674cc8d0a21586be63398da29996761c990466348ea64109a15299c8561af93326368d0a6338a664109046634967668ccea66854a6721586be4cc98da2998d0a6339a32634932e45397d168cc8561af967621586be4cc98da3a9974e1999a17635950ba1aa3ad299c8561af950a4cc98da34298ce299904241198d688598d1299c8561af9a1621586be34298ce299974d4cccd0a21586be63390365d38a667324d0b34288561af82f668c9bf25f4974e19998d62c2914e6369cce4cc98d1733dcce5f45bf368c8d0a0ab9bf23b2a01e863a98a0939db7a7e85fe1c49b3a8505bf321586be342974e19998d62c29a32634a0da4a6a00e5c59db66fc98d976dd14a21586be19998d61b39fc685e852e5e4a6de1ab96756fce35a59d4d0b34288561af974d6fac6caa7e5aeb1aa86b65714d0b21586be34297d26ba98d26fa9bf2733d8d69179675732db164a25beb5f4914e6365aeb21586be34297d245398da40c8725342c8561af9a3236e9aea9a697926c5928a2ec98761c5872619d86ce41298da59da79e3d398b224687823425b170ca96756baca8659d832a4a2a6465c55ad3104a7ed68cc8561af9b41685d28a0d39509163dd7e6ca9b061639eb677d46532bb8f46194a091550cea62988f4e4ada1ca19d959a62f954159ec2ae2a1a18e3b2a01e40fa5de3c99f7e6c59ae94c3dcca566513b19e864214c913a1c351434098a664505227411932d44ee70e18c46bf1af88212a8c01611148230d8833258446bf42ba5262eb86be2088aa28259bb62bc835e0cc928a59e967e5a08bb258ba07e343d2067fea0d92a8cd0e208833259e967e5718aa26859681343e73a9d38ba239490320bd8af20cc930e5719ef219d8d0e4f99681343c3322a8dbf255b4823a508821299c18a795a91d208c8220d783324a2967e57181868ca9681208d22640d835e29992891afd0ae9498bae44e88221af48a31999be91afd0ae1af8af20d783324a2967a59f96862ec8ea658ba07e2519202872a00e76d95991afcaf20d78332228928a59e967e5a195c62c58a623a986be3d386aa95d959a34392b5208c82242ba5262eb913a6b4833206196825a18656061968259f8af22a89cce68c95996b4e5260cc95c6453968544ed13a20858e7a7a848144eca860cc913a991954144edad244e88a30cc98e62bc967a5a195c61aa8eba95d88a16b4d03e9c7aa7d44ec8220cca77218faa4e411932e44e98e62bc9ad1795c97a347a2669648e2d6b4c67625e86ea5a19682571a9b28a2965e4af92ca7fe92123dfa58a3319ad258b5e53043a761299e7722998671786c3de17f532f8508c622a1aaae4cb5e071baaa4d76dcf4e0cc967e59ea20a88a8d4a83b965d76bd03e9cb58e73d38f466395ccb5a1a23659e5ca714ba6dd6fccb161998d2e9f64a6725e8d1e899818a2998e2e7b2a5926fe84796fad04a1c85bdf007a2593a7c1a63a75bb71b393bd343d62e248a0665974cf733d8d0d6dac1020ff5b5b25c8116a8f5b1b0628d2a11e5b030f89fae004828a0b75a9b89990ee26c5a332ec962ea50a9b25a1a75659748ff23f80a92a8c662398a312550929a991a00e2858aa28835a173aa8af23989fca228da1658b46bf2988eba4c386be354a3fa2408946248962e5978a82228a28693f5a1755b835e4a29a0b25d810ea3c58970cc96855afc3325a056470cc9679530cd5e8834d07341842e11f4aa33528d52357967a2a8965d290c17a84e4a1f2908a1e3188f2942bd0ae591513b061882141bc6b60be8f4e41b50af0cc989541bc6529a44f7304390ad350e9324b24d1713a9f01176cf3a3ae829e1b0a0024af92c27fe913a3dc8f7ea5d85d9342c1a68744cf31adaaf12b2c27e4b648138cb9cc917bc072a79456f7f38fc10e8db0e6e7856e742439352c861a530428f3aa906d061e0be4109b6a1999bb60e48b160a3897a8b38d163899ca61c895220429006a4e8c4e08f84ee061817a2b2a15202da5866fa81e10e4dbb619988124109b6a3db83a233c90426da87220e89bb619996be794839201e9e5638b8e1e2d29006a76896e13b85ee36d4cf31c882be1bb8dba079952204290061038c4e5ef8cf26f79bf26db9a0a2e3852a0129116444907a48680ce79a8ce60239b5a321a6ca6a64cf333c852a44590da0dd9a324d19e1933cdcfa) (ReplayFast.packedGroup 6 0x5ebc82e5eb591f3b69fda35d8d6a3d69fd2636e31674758d759a878258e58d34099fd123fc7321cd88fd3a1cf5a2c483c6842a04d175c5d6829464b40b8ec23a18e7680a9bdd015c05619258cf4aca6dd192c32e0d886eea0d8a8659da1eea2a83620cb95ca192923f5a5914e57c464b0d8832e55183620cb967e5a495ca1bba1ee8a8827e57c864a2a185427d08de604a8b52043a97248f464b19b864962cc01ea6551872c29185625c3828e7587f73191ee78058777629b9e15c9d092a2cec240b9bde2a28e86a9b5817240a6c13a1ca763a18c463c75803330a9a22ac9eea81357d302a8b2e94c57af241a1e955bcc5e55b537b09f93795e4c4eaa2d4db71368db55d3d14e60356bf360a2595a1cc6a8dc4c3b30e8f29096c27a096568323c80a959fca763a0a1291e4c9761e4565f803a1c5591c0aa9244057015a89158bc2ea0bd95f9571ca82a31559b57c914e572556f043897ea8b4a1f0428a1e79c55433b18ebe9f3550b28e8c626d69e594e5cc2681080dd4ccd41a45394214cbcecaa7d530f46a85fd33fcb1633f44170d88415015e83601583621bb832e87b8a8657c9696453a8aa57252c7032a95547cc2aa03982e134acb16811475734a88a622a875688951ab2918bfe9944057015a89134acd2a97f513b2d28c4e7b5506376e86f675f4e9f2468e9d406d01a46a901d335dfda340a0a1332c05e82d8195015c056268c9a2a0d4adb11d85ee11f49a340b8ec21bb8ada8968d7635a8d8636090129098b32833a5de37ea01aa7380aa2a19b12268952219b8a4626fa3521e94b9700982a68c849bf11da88611f40331cd8031169c7ea8dc45372d78b9513acd9e02aa035015c0561bba1ed015c36201584170cb9689015c36201543ab24895c1015c4eaa0d8a863b08b321bb89ae0ea8ada404a29a833a25210586da85094ce7f78e7239f9e5290582de7df906217f850e14d805626a9b0114dca868cd83f28dc995e6568556647441713a83aa1bb866e196913a73043ab13aa83640892c6196832e0ea82ae807a0ca57c969209796323d19ff10eac32e408a49a40884161968afe4c495ca09d83a9105c65a2bf979a5da977610585320bda67d0eace6e1a286061c3a7a645891663378cd633291324498c2a16985ae26eaac626f8536016a1160ea91f14b1c4ea44ec50e418c32e56744eba0d84ea44e83620cb906257c95ca18185324b152ff6bc812a72752c73919c8d44ec36213aa83626b913a1b59fc64ade01e093a98944ed022926832e57295f20bd8f461819139473dfaa8dc44eba0d86ee13a91ce19ba77d473e29e46dcd9e02a8a863b08d923c950632cca1429c186d6aa594cd13ae8361bb90220d8832e1bf870683f931a551810a79c82a60aaa78a95f822e0e29b6a13a866e4e54f530cf9721399c33e5544b972d98da92a4cd2e84040fb004838a03ea39518acd5623945d3a2281e1105ce6e5e642a33448c4e38b429b20b890e2c18d522c982f688d8f4e46d426f2a485d218a8f523d5829a0a8a22e09b83aa1058e652a4c6460bd868a14c9e6282285a247385d218a829a0a88a923d48f562e583aa105831a0139061208d2b6208528b208928a4adc36259d528b0cb882146acf5a41650af0ef8baf0428409208c0ea2089845299c84633048c7936847511be8e608f40eb03a88c6061846d231d80211b91aa23180ea2eb8a66411932e42b833255050af59d906e5f44a672eb8a6642b928a0cc9bc25eb962e24ba342960528b59d98d23a9950946ac46e4a28bae03a91aa90998164cc51ab2eb8a6642b91aa6f092b65eb8a6293c92067fea9525af52b724b833258b51aba50967663597d291798d103ac46e4b198022eb92fe03a8fd629990ae2c18f4e46a967624e92b6566930e1aca6a24b2965e484a4ea9e48a6258b97ae2ec896a40f86ea77f52b759d92b65eb9dae550d14e57152b759d8f4e2988ea64ad95426ba51ab2eb92fe03a833255b903e46a556f0cc98d25d387fe61da806306a2694bfd2c660080ea29990ae2c18f4e4bf956e5a0959a1958cde3df95ef7f8a23555bca6642b83323d38b065e498d64a58656337a1d94bfcbae03a8a6642b8b0655b968219592fe5718bb258b964659d556f03a8bae29990ae0cc86b63d38b0663586563378f7e4bf929a5f4914a0ab86ca68ca6de6bf98d103ac0ea57b968640aa71e55b55ef57b80ea0cc902a46ae71e5d340eb11b980203a91aa4a255ef0cc98d946ad2c657b8bae29990ae61f903246a96765a0967e1958a6272451ab6258332635979262c97d263486563d18cde4d2929a4aa974e42d914a49a87fe838863646a9876130a851625c6ce7f1852e0cc98d65e486563d186ae8bfa43d61fe93629990ae62583325a095c656686563d186a261f589763598b25f486563d1987f90f929a452a08903ac0ea9ec928b62598d903ac0ea11bd28a0d79b1503ac8c62eb8a6611b987a07295ee42b98022c1865603a92c561ec10e8ff40eb3d1987e1b48d9e)) (q (ReplayFast.packedGroup 6 0x30281a289a89f60c84efb0569b5d2a5c05653c98562a58a8687b97e6453a9625ed4a9701581062d5984d12ec18aa4143071838f0505bc72e205410705b830644e82be55c86663be81061c3a99a5a3862275f41075a5903e5a3991e03a862229b90423be86664c682660af9b0a76792ee57c8f4e34f9ca212e9d6a2c895460ef92ba0f79f7e2d48b5e3d7853a01e810512ed68a5a586761b2a1463028c1a373954658c9d7629c81128618dad0c1d6926c0816e44e95725a5959a57c83061c58f3a2a580ea29d826619d86ca56795460d392be88d968a41197590d3c2f62c290aa82b9ffa0c686363df816a6b4430757c82f65a5959a3b2834e4fa8f3a2a580ea29d82be12eaa4e5a295463d092ba0efa9a614b8e767dda4b258c8b0e592934a0c1929a598914a072863a10484f93d0d5f229d96965678b2288d92be82b9ffa9b7916e90f852e394855e592a0520ace9fa74282b215c9e226e744bb0bd8f3a19d86ca1c4959e81c8e5245b929a452a00e18da2363f8968a130849612eaaae5d68f416cec12a7485b0305b96925a5a2165a3591f3a9a2bd05bc16e647913a55c99e340fa71d656c05653c94ca40f86661c3a99a3bd591f05b949e44e95725a5959a199a69a5a5959a5a38ea656795f22c88f4e8dd92be4b0a0ae47982e66d8968a45096328ee9545458d75e5cd82f6458527f49f98f95d3dc96716567709d8e6a3068efd4cecea68dd92b7472a111450ca6a8218c1a1578ef105bd572450913a05b949e5a595f245395ca142c2ae1b28ecaa7e86020ef83d24ad854a3b282ae2a1850a2aa8a46863a01e4899f7e0f78f2a2d4aa25142ceca2a1a18e80792267df83de80e8f2a2d4880631d416f44e949e5a4969657c968e4538f3e57292ae846a11203aa0d25a395f25a48f3e4aba11a84480ea29e96964a6a00e8838d4a45395ca0ab8aca19d8e624c6825e09e827e837a54e14283be0f3a4921c8a2e600e93ea412a662056816e4ce9649597d8124a3cf4626d527f5f6914e602523f60497e28f298f945bcb0a7f0516756d914e58951433be949e0ab913a5a4969656795f22c88b0a3ce8aca5a38a863b2a18e489968a88d92be82b9ffa0b99fc214b8e5217f8f2a6cea9f944ec05658549f38df9ef627c965e4a64f437039f026aa4efb48f95c93bdd51e538914e53a4acb39886891c3e31e03a468b2c29fe50d4c60e75240570d4805519fd26e9f5467b3a2a109191c38e44e436377ca7666b240570d880550cbc83a258a47267840570cb80550d6ca122b740570d69e5a55180566568ea61bb861e752967629ea6d10d6d59a015c32e015864657c40570cb805509be79e6304057796826e015835a5a593ea19e959e551867e5a2850e6569e5a3b682ae187868a59d8f42844852e47685fa45baa311a2d546a3b9e5919fcf5a4c686ee409991e7479142a299676598964a3529e5a09daa428ee963109bc32e01596960d693ea09b8f5a2cc95ca4c69e5a656954604295f28f296762678b129cf8613042a1062b2a2a109bd59e65695ca1848eaa1bb826e143968a19f9d4a59d467f4c686da83c426f572959e1a2995a18493164c4826e57c467b85e9545015c35a9b5832e656805600786ee19fa0e619e95c919fc32e1c39e5a65680564fa9692567861e398867e143968a55c9546042a6468a8a3ba7958a7aaa1963259296763a4a17119fd59e5a495f2656861e3cf867e83d470f2cc9e5a656861e0cb931a4fa969256795ca2c28eaa75296761c3850e5a29572551810a8419e565928ef65988efa58ca462a15a8ce9e24efb29aa07a49f91ae6c04ef725ba93aa5a9e011c3c68a39893164c4870e3be916629a9ffa58c8086592a8d23bd467b5a4867a57c516b5d397dd458d7329c697353d5e326120426f1c39162459916a44c914a42a9126479826d3d0cafe6568a56187928d106cf5610686353cfcb0a8364ef745a91e64599ffa4589132398a7aaa578f763bd8f423cf8a6a8458b7a2f4a1e54a3ce6a4a35e5b0d8995a796a3ea5275e5b1bba42109bd95a187867e1918eaa14c9e5e09ba0896c0db028b15e57062a91d780e90a08f4efb1849e9e3be5daf555a6465765d8b4f0a3ba4f351eb3d191ea8365d4b2bf82768985d1b8ee93c127bc90a27b5b5b40b9b5923edd1a23e595f05e995d0e4c6ee0e44a5b2de8a59747c18684f5ccf011a1a9278c86e278465f3af865d5e1c21e5e15ccb012a281731d0328d85c9f2e1a5d54deca7a4de5bf301daa69259c9668a540573b880556ece29e35a8d76a7580aa7f351bb24191b91fcca821fc5b6b2d7a8e11f8cb4a1f8472f1cba4fd6d6dd1aa87535728d93556d0c49e90a4e8f29b8e8d6c7ca5e89c5b1704d9eb1573df3a3f0438740d8385227cbce227467b19e95cd6c0c4ae5eb5a6f6c7830a69b5aff4758da96bac90e7ec5a333b3a94d685c6da75259e32908235668c7a60088301657c97a7b0591f409991d656c056a2458ef2cb8ede94b48432109fba1d4897209e98ed) (ReplayFast.packedGroup 5 0x3a44b345a82ea39184b2410868a4d397aa27c80ea18483651a2cf3a2c28a860ba829e41ba00217692be4b28cde7fe90c65fe916e0c8818a39481a23c98bc6a92822e4e79ff512cc68a394916e4a6a00e8718ea24b983650f6c35245aa8421ba8f8a0baaa4e4108a862c28f3a45097aa5daa23635492be82b9ffa18c86368358f7e14b855e15c84b239494e66649d866e78dda6af998e0fc83d9450cf3a0a7906e80085da4b28cde43197fa0d98322062aa99410d8069c697d53e2c32a063435360497e214c835263f866640f8e4674e43535f8981214c93a22a1a8420ba8b0a3d193e69b7832a3948e6e455914a06380ea431929a8388f7e0688cc60d4868a63ca43e629818a2b2d2764dea052a92839e09e949a4b6468b2a19046391a2b23c98bc67fd939e89d435360486ea5e7aa4e06998f2630a43e629826f0628b0ea4041132a58106044975e53297565cd91628d682ae4af8c2a84480ea29e832a504a29254841132a581060ba811203a8afe0d4826e54598fa60282763d386b627c832a63d946a19987fe061a69a62198ea5e58a5280892be42a8c2a0c6a13626ea3de05a873a394a24e627426f2958afe09da11239a832a471a00e1a2826e3a9a37e8d68efe53a980e1ff81865fd8c1a601426f84491c646b8a56547965e1ff98fe6228666061a69a63c979e2bd8e9e09b98a51a2d4228d694710d4ca9604480ea0418ef6a10923e49f8ea62b287fe8f48afe09d835239a8efe5f897c61a28c1a5f781865f54f370ca94692b2c3520ca9419044ca960448105063d33251c4113044818e29e90422b28b121998f3606382ae29e82ea3e2a2e6834a69a93e827a2c8914299180e65b68f4e8d692be82b8636104a78aa6451430ca8ea60ba94223d3a35a4af92c282b91e618c9b625199142511a3ba4d74acb0638a7a2b290430ca946a99198c93d0e54eaa983e12b2cf360638a7a0ca8f4299196da1ad8aca5c84f433a9946e90694213cdc18e29e829b0caa2e651c810a5c9418f0a6866649f818e0ca8f8a4cc87fe06187161ba8f36184c6120428176a464f373cd97aa5f197d629aa56689a4f3745396d9063cb121998a7a60497e214c832a1839b3274194723cd8de67d0812a1ff9382063429b49fa8420a698125f8a45e63f429b2b29169044d51e54594ea3bda35a4b091e63d386b60ba92be82b86323a98aca5469122061951245094fe29c86664b290c64b8a69a53594be8888112540829a541896a861823e))))) (q (q (ReplayFast.packedGroup 4 0x27c80ea5f4827a0d3a646039a78aa64841218d914a4a6a0d63df8e5233198e63ca434f0ca8f3a50594664a5834e4af44b32a1832a508a6465b643db0ab8eca0f6a01e8639f7e76d43db0ab8a863b2a0723ca90461c483da18083f686343db0ab8a863b2a0723ca87124ea86010acc1062a58112063829a0ba995a53a951a3d386b60f694d60d482b29dc95124a592be82ba7b60d343db54694ea1ad89f203a8a763b286caa93951252f92baa69852e39da6de92c914a2c3929a90f95010acc6b627c80ea29d8f4e0ba8352394a072411871254492964afa0ae18c852e15785760ac9b0d0d4c6b63d382ea45ba3ae4a68a0642d914a803832218d84c23f8429b5478a860a6418f0448a960418ef612ca7020d4a84245a83da0ca818e9dc82ea41085da4d397aa27c80ea184868a09e827e4b68176141468b80980f60b482a60aaa0c29e2850710aa99112cc1062a581123bd8352a1086660f6832a063866645a82ea12c90461c49042176934e5ea89f203a8612141827a09f92da924802213e450780980f60b482a60aaa49283084fb10a85069ab84f9176cf3a2c28a860ba829e41ba00217693524af92ca3318cde7fe90c65fe916e0c8818a3948e6e0688aca) (ReplayFast.packedGroup 2 0x532829a59e86720aca69a5cb42b35cd92265d4967a19c957e1ad8f4e3b28a860ba83520ca929639494124af8f2a991a0ae0e5863214b9b990a6d162063c1122a5810606382b2142829a2c8967a2a1834e0ca946e99197210d3c3da12c9226807a18e018825e3ce8b0a0ab8a863b282ea)) (ReplayFast.packedGroup 0 0x44c1062a58112063975e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,25807876639),(7,130811),(12,34288797358),(21,65),(27,32795859589),(33,14664815948433),(38,5911824375046506504),(42,105667),(44,15833180768905),(46,32130567823),(49,1912739255313095791748),(55,18151611834377),(56,14680278366460442),(58,55673428),(60,52769415),(61,20574184069),(62,6415536173163141),(63,27567399557),(65,34116499486),(68,34116499480),(72,7048441475699334),(73,3948146684862479),(74,47802005),(83,8811378329066123),(88,27702433451),(89,4295746529001019531),(91,1996002440536423470216),(95,7226151114709638),(97,34020360849),(100,11839114910340),(103,27425327757),(115,4330647011117537297),(116,29968112265),(117,16452051345033),(118,27694538895),(119,9024618896928981),(122,18151609473545),(129,9294250176156166),(150,14661179749011),(152,14594320924703),(154,3283025183730580505),(155,8318176898407057),(156,16267651640),(161,55652501),(163,2183408072502833207),(168,9023791439108777),(173,4620671321718480040),(174,8989154671952536),(180,40183944),(185,21594306541106),(193,1990149329748908232970807),(200,10066995192540174),(203,3736206638953340040),(205,3948146684861961),(207,47796349),(208,50409616),(209,12526297310736),(214,4511425704497851018),(216,4618313202104552462),(217,66153640),(219,34139046463),(221,76581413),(223,39209686565),(225,8988606929142455),(228,17065018688057),(230,31317904009),(232,6697284814273592),(234,3717377427014708254),(235,20210785996294),(236,20217230548007),(237,20217228447238),(238,20217230544393),(241,17416820206228),(247,63530645),(261,62971969),(262,5660290128466959898),(263,1839513058585366026),(264,20492646374443),(265,20492643227146),(271,16447354001037),(272,24474638507),(283,27955369608),(301,3392699689545523247),(302,16588953952910),(306,39489129999),(307,6633281917992853007),(314,17556010027183),(318,1755725476707304019590),(333,16731107859630),(334,2310247085608601717892),(337,34415143986),(338,108211),(339,25682597543),(344,32798500004),(345,12943195449400),(346,32798492820),(347,2365749661415635518652),(352,9024411118173870),(355,17617457849404),(356,8811239142405263),(357,16929599868057),(358,16455271533199),(361,1163855207281272557227670),(362,8744182526007),(372,2207525533728606064774),(373,9024753373904047),(376,2365515122253315022014),(378,8738251656689177),(379,31316855437),(380,25549431974),(381,4406377164338744),(389,32812660900),(394,6020791612624900655),(395,16589229743761),(401,8495194906909353),(402,8989158978988738),(404,4405481256820795),(407,17419647444658),(414,2356526325178800107183),(415,2272793884952518005892),(416,4584110144413269535),(419,8457458489781791),(431,28479629388),(433,13449173906775583),(446,31725246529),(451,9021793737191484),(455,32275021486),(459,13839095898762),(464,72387552950988692995958288946182),(465,11406618723912196),(466,11293198885),(467,11406619798702596),(469,1144938034923066742102668),(470,13769690615872),(471,14320673301132),(474,4620602260527876796),(475,7438223057164420),(476,15695473642116),(477,15696547383940),(478,4277589541349825160),(482,8530729728574633),(484,4493727689787934865),(489,15833181032070),(502,794233480274074833625584196),(504,1135521170724745883233412),(505,2310156276534588028047),(506,4439755275993715350),(508,4439755275991593622),(509,9295342170541060),(511,8739562842305169),(512,16524806543015),(514,1024624332264245038084),(516,11294247461),(518,15970888681608),(519,17004902058176),(520,55617566),(521,13839371951271),(528,2226676954537881318020),(531,16034633436815),(532,16108059989642),(534,8988604112669841),(540,5984586550283639364),(541,1611500467848723836206092),(543,4406445476190793),(544,2310120247737570400922),(551,7642519214152),(552,4584399464314796717),(553,16245767637132),(556,16448427742887),(559,17139791922840),(560,11759150178276422),(561,2180397364566133119620),(562,6893260553058295310),(563,17557083487415),(569,11759152459977801),(571,16383207118022),(572,14321487285390),(573,16383207117966),(574,8388202029718660),(575,62490254),(583,3718016174416756753),(592,7191375158485576),(598,27836912270),(599,8495681052187276),(601,32408182473),(614,28397550233143),(616,34290917953),(620,8493546444507281),(621,16809242709),(622,11970670340647444),(623,8636414236644520),(628,34017225417),(629,15147331848340),(630,17418832654996),(631,16796599290004),(632,22279759104525),(635,4476813820862029),(639,28398219195951),(642,285765431635288838400936982),(643,55390856),(644,40708746),(647,8777708593296017),(656,7226147490568838),(662,25028816327244),(665,8812479994764970),(674,8989158434771650),(676,9024618900855469),(678,32795871280),(680,31452649093),(681,295536007888346133676176406),(683,2255172312243716),(688,8495683069632170),(693,8318658068973723),(694,8319548729414824),(696,13449173915704887),(697,4477020381945421),(701,8330245610057),(717,24202299093072),(721,7011619336587609122),(725,50393631),(730,13833189533841),(733,1681396305655612849176),(741,1163827537165161588667027),(747,15965644993169),(748,27025814161),(750,25817603135),(753,34423792804),(761,9024747328854187),(765,17415074568357),(767,8142874722520726),(768,13080608405047),(777,24755147166280),(778,213845),(780,8531210907521730),(782,8777846451187913),(799,17074703667368),(800,9059457384665225),(805,591367652369285510092314),(806,9290325650313732),(808,2365785796659931099340),(809,8354875116201114),(811,8425243860378778),(814,1216004459163160929973386),(818,7191378387868297),(819,3626842835252187268130),(821,2365785831087983920301),(822,31452649103),(828,13449172698822175),(829,8531211309390530),(831,2365749485905554545346),(833,8282440212503180),(834,4406446558597208),(835,24274784270395),(837,15831159361167),(840,8742592823282888),(842,8915898636247692),(844,6128686284434974),(845,17349448422060),(847,19352534041),(848,26332602867273),(849,3948149370017293),(857,5318195852086909998),(868,8989434394805423),(869,8988677133934274),(873,17487022115502),(875,17487022103726),(876,32123737738),(877,4584082397619377831),(889,14867881603720),(891,4475091667938863),(893,26336366467643),(895,16455819415183),(899,8326480933900),(909,7508591935836805),(911,4406030334719543),(913,17625654060697),(915,17212950832818),(921,33870663710),(929,2356525126708572806804),(931,7444210364093853209),(932,33888004820),(935,11759356200902175),(958,4566454200273804939),(959,2183901960995908116),(961,1990149329748908232970808),(968,34425137384),(972,20905768280622),(973,17061789089823),(975,51035566651),(976,3429186436670760070),(980,33870663776),(981,1885177719484096518276),(986,32252158048),(988,15970754441873),(989,26130208839740),(992,257992979207228885844251915286),(993,8777570231616681),(1008,17626207213756),(1012,8847524773337740),(1014,26267917806702),(1015,26267917806654),(1016,26267917802558),(1017,26267914632247),(1018,4348696606237350545),(1019,6697279020365367),(1021,20438892568),(1024,4620181838129901781),(1025,11842476389009),(1026,8989016565060799),(1027,17626477227246),(1028,34426712766),(1029,17557486951614),(1030,4602414281461956798),(1031,17557085609150),(1047,203559),(1048,9020281205323825),(1049,13393442824825419),(1050,208749),(1054,203529),(1055,207625),(1057,10525352085689348),(1058,201485),(1059,4402208456584768031),(1060,207629),(1061,199439),(1064,207631),(1065,219929),(1066,213789),(1067,8175373521334929),(1068,221981),(1069,211743),(1070,25195545),(1071,25795264570),(1072,2300102372781623132726),(1073,219935),(1074,221983),(1075,204577),(1077,201509),(1078,203557),(1081,10384339718376452),(1083,51728549),(1086,199467),(1087,201515),(1096,39919647),(1097,213813),(1098,215861),(1100,211767),(1102,50380830),(1103,8322989964814),(1105,203577),(1106,211771),(1107,33322551),(1110,4406377430949944),(1111,7444245549811274778),(1113,8950049094530590),(1115,26130479638588),(1116,20493049027627),(1117,3699591022661129),(1118,203589),(1119,207685),(1120,166665),(1121,4406026307663410),(1123,215881),(1124,13218600484383),(1125,219977),(1127,213837),(1128,7507623408116362),(1129,217933),(1130,2272956331814239162006),(1131,211791),(1133,4620675452820610713),(1134,1580335181673888581194308),(1135,12942525406859),(1136,208721),(1138,196437),(1139,316270551882420174925797862545),(1140,6777820217000372809),(1141,8670227180917398),(1143,7444104811786046486),(1144,7516303143849202714),(1145,215929),(1146,1155104560490687788570),(1147,9023586195264049),(1148,29031211655),(1149,199535),(1150,208745),(1151,2021525393109437967),(1155,2039504472368259120),(1156,220001),(1157,22279762250253),(1158,201581),(1159,52221988367),(1160,7155734524663464994),(1161,17143546867353),(1162,539329297474673007414818),(1165,203625),(1169,8495403609958545),(1172,6561506421713979435),(1173,1178133293932505732580506),(1174,30646815373),(1175,17068231541312),(1177,8318176627595403),(1178,217969),(1179,13356179985540),(1181,33480354509),(1182,4439367835569164935),(1185,4439367835577029255),(1186,108628),(1187,16800328251),(1188,17143959761079),(1191,2256065243977381432),(1192,24275050591791),(1196,195387),(1197,100463189),(1201,5913550749368884809),(1206,3500186778604999812),(1209,8777846038549145),(1210,2292092597885236783),(1211,39922311),(1215,17616626802708),(1216,98456),(1217,4548368742997065758),(1218,2021205844322180135),(1219,1163753641889510270259350),(1223,2021135820517558800),(1227,17136699139225),(1229,17143954774724),(1230,8743636203055),(1231,62740111),(1232,3363796834714441271372),(1233,39220169225),(1234,26130208037435),(1237,4511353541383494276),(1238,14114515919496),(1239,86160),(1243,591339711614090814191130),(1244,2217325329197302061584),(1245,16792832002105),(1246,28642194053),(1247,8425243860378803),(1249,20493046666767),(1250,39220169220),(1251,16517131429406),(1252,32122162831),(1253,2165675696026820617),(1254,3522154244885003),(1257,32795871380),(1259,17549418646681),(1261,2165675699791482383),(1262,88216),(1263,34290893502),(1273,2255887531376406042),(1282,15351332020305),(1283,32123213455),(1290,4330505730185798208),(1296,8742248285556901),(1298,2217217242806245169680),(1302,14175569224269),(1303,9059733204205721),(1304,1155014416064855172122),(1321,1116160266116333684199558),(1324,13216728019513),(1326,8601228505280549),(1328,13449174320455215),(1331,17625670315673),(1334,6767926818668601),(1335,17625670313625),(1337,16793100385328),(1339,14594338750485),(1342,8738942885097529),(1346,4494292637438005913),(1347,6697284814273593),(1352,88232),(1353,11979766653455),(1354,2365749661753853435561),(1360,8777914769573037),(1369,50419776),(1371,8777497073758865),(1375,66148476),(1393,16589229740697),(1395,4620604464796104876),(1403,26199195940399),(1419,65073179),(1425,7260026192600708),(1437,4265433111767625),(1438,17419498516121),(1439,34291970773),(1440,14320815146638),(1441,603208913375366601148550806),(1452,51304494647),(1454,16522650669167),(1455,17557086397135),(1457,16035036089990),(1459,34423785620),(1474,20440229001),(1475,25803128375),(1476,10527832438758416),(1477,4405824854202939),(1479,7436156620010020),(1482,63000688),(1486,26267915415087),(1487,4406374609231892),(1491,4620602327095081010),(1496,8986886527348377),(1497,55650955),(1499,10219457061),(1503,17350645345376),(1505,23123008137),(1507,2346201392622937601567),(1508,8989227292389039),(1512,17350626701409),(1513,34406484116),(1515,22962928652814),(1516,17419512439497),(1518,4330223564931235897),(1519,15695473642133),(1522,8601230134270014),(1523,7984500742729),(1525,32260022326),(1532,4582417027366936095),(1535,4620463726096658626),(1536,605617366651361624988160170),(1541,16593130151505),(1542,17488066179169),(1544,1903624281370101055505),(1560,7262026296771153),(1561,8177095811617433),(1562,8601228505281061),(1564,8458432946422353),(1565,8598067424033848),(1566,14251955401361),(1567,4620076147969417790),(1573,31182834185),(1576,55654037),(1578,16863704746637),(1579,4618595092899598908),(1580,34290918063),(1583,13081308385945),(1585,2291988142534982670),(1586,65097848),(1587,26198914135602),(1588,8989433312675004),(1589,8739907365277214),(1590,620167088555584389355503805),(1591,2291809883942841887),(1592,4330717392616596032),(1595,8142461599575702),(1600,8741766837915785),(1608,17414661163673),(1623,8495681051632267),(1633,45701166),(1640,8106588688430738),(1651,8671255282409110),(1656,34022458029),(1666,14114515923601),(1669,2364648421759799553583),(1676,4620675245857407158),(1678,15962819579965),(1691,8175713487212604),(1698,16662522611887),(1702,8493546444509329),(1705,4439366590967124612),(1708,20426552350),(1718,16452050296461),(1720,1118157698477461639736),(1721,23384642853449),(1722,3811454391244736469530),(1723,55650951),(1725,17625666899609),(1727,595927079815679605542837398),(1729,17617465714745),(1732,4620604808123483289),(1733,3591766132924431),(1734,8071331965388945),(1735,3983406228347465),(1737,5316995104567464966),(1739,17075106320552),(1742,17616652759090),(1743,34131213409),(1744,3948286138666511),(1750,8989158441343184),(1751,8918855859934362),(1752,34020360877),(1754,4548406269091883175),(1772,17557489052401),(1773,34290893495),(1774,44118112),(1776,2291744926631234708065),(1779,8386961191525438),(1783,34290918126),(1786,8774196117724822),(1788,31327619725),(1789,1737062235410834150415),(1790,2365533029304061204616),(1792,10492439893397005),(1793,9018903860634159),(1802,2273100447004600392871),(1818,16317296233608),(1828,2255782325351905339),(1829,17626206939836),(1831,39219120653),(1833,21601973468219),(1835,7259957337591941),(1841,17556946911897),(1842,22279761463817),(1843,39219120649),(1844,45137981),(1862,7084655027174416),(1863,17557486935697),(1865,156431),(1866,5497139089662284806),(1868,17623505515029),(1869,40947699215),(1872,17625670849193),(1878,1034912703361480397316),(1890,7082592211319824),(1895,39922315),(1897,2021311396764721167),(1899,4583267579354180638),(1920,3753832567200621198),(1921,8953974057430190),(1926,8672010252659861),(1927,4295746327935242320),(1928,22185847442),(1936,2365785408599701429954),(1937,14038809516682),(1938,39217809924),(1939,32528492181),(1940,4331669437093847689),(1941,16588953952904),(1943,10915478741216790),(1945,32125832847),(1946,12815647716460587),(1948,33460399240),(1949,33202208430),(1951,14292153034888743),(1953,534366708037426626704406),(1954,27017948296),(1956,32936921749),(1957,8460704180427947),(1958,8742243840086558),(1960,31854513807),(1961,4511425704489727115),(1962,4476030912020434056),(1963,20217631100425),(1965,64317074),(1967,11841933744778),(1969,6449274208981124),(1970,28506688165),(1971,9059458332065983),(1972,27432946341),(1973,8178604277584548),(1974,17693852422845),(1975,16930540704391),(1976,8494304110138001),(1977,20287294825006),(1979,199463),(1980,4620675175792346302),(1982,2021135474903752708),(1983,1034388489611934700548),(1984,15828877659791),(1985,187185),(1986,8460704588861608),(1987,9058839049895598),(1988,2365749697146938036377),(1989,16864779537037),(1990,10387094950403088),(1991,12674429056479793),(1992,12674635214932017),(1993,26671759776784),(1994,20280848440336),(1995,10700453750251021),(1996,32123738283),(1997,7297966034447),(1999,16449638321798),(2000,64318643),(2001,2273154701721228365991),(2002,32935062162),(2003,2365677286745356193945),(2004,8670639898856598),(2005,53304491),(2006,13839362495620),(2007,8706651596096695),(2008,12815647305127461),(2009,24064895629),(2010,3595685158734345),(2011,794233480274078956794188358),(2012,17144231334569),(2014,11759150178277958),(2015,64317077),(2016,40026002959),(2018,17556950864025),(2019,16036111404687),(2020,17133872687239),(2021,581386830296207356271087766),(2022,11979641134730),(2023,62215821),(2024,16455825725612),(2025,12814753958240844),(2026,17551303466641),(2027,15828877659785),(2029,8953355323399339),(2030,28642218644),(2031,17625670871253),(2032,13378805574973500),(2033,17549015999641),(2035,8918790232984770),(2037,29039080084),(2038,17626478013678),(2039,17626477220583),(2040,196477),(2042,215893),(2045,64828052),(2046,213885),(2047,9293628614382084),(2049,17557486934716),(2051,211839),(2052,196449),(2053,16309915047562),(2055,33468265108),(2057,33460399252),(2059,2292234987870929470),(2064,185097),(2066,32805067465),(2068,16796599294612),(2069,34289608370),(2070,17557215627458),(2071,17144362944706),(2072,2038411621419466262),(2074,34022468244),(2076,17625670332599),(2077,3681987733367379076),(2079,24204447889481),(2080,6777679272678298168),(2082,21594306541111),(2083,7611804286005905),(2085,34291942071),(2086,4330219646306261568),(2087,12814753958238257),(2088,17556679805122),(2090,26267918560799),(2092,17061146137),(2094,295535712162958065967576086),(2096,6836301899043977),(2098,27017948305),(2099,13219820810903),(2100,28636426900),(2101,26130208831547),(2102,26130210142267),(2103,4406026038945804),(2106,3843903184819522692),(2110,8918789697165520),(2113,28628559496),(2115,17625670300308),(2116,89190997),(2118,219989),(2119,26749511816),(2123,2365677497923269665942),(2124,34288797329),(2128,17625667169945),(2130,8918308660563138),(2131,98476),(2132,17419776673986),(2133,32128194186),(2135,15970888659592),(2136,51730597),(2137,3898442266683978385),(2138,31762999),(2139,8460291861991589),(2141,4602589857029126319),(2142,17548074373785),(2143,4638616728295019148),(2145,8177645567419016),(2146,4169151857939541654),(2147,33468265096),(2148,20217633197574),(2149,51035564091),(2150,16039743163012),(2152,8328098127892),(2153,47270111824),(2154,39219120644),(2155,11761421947805257),(2156,16383207119558),(2157,14313149501455),(2159,16863704746628),(2160,5913549028156804164),(2163,6677217972756),(2165,7504124464655),(2167,4565996803046603418),(2170,11757088458445326),(2171,98448),(2172,2365749485080650286268),(2173,2291987043023354927),(2174,26267917808190),(2175,26267917515835),(2177,6903811391202546714),(2182,24473304639),(2183,2291987044768715311),(2188,26267918593134),(2189,26267915417135),(2190,1196884210842746260915354),(2191,1043666891110413513750),(2194,8389854532038313),(2197,6803733840183342),(2198,17557086397166),(2199,15695473642125),(2201,16588959996561),(2203,13245351814817880),(2205,64828040),(2206,8918789687431833),(2207,28507736741),(2209,27835835019),(2210,26267918564407),(2211,17552106155673),(2212,14866129955985),(2214,17626477228782),(2215,34291970798),(2216,22722979985),(2217,17557489045720),(2218,17556950077656),(2219,20218437193225),(2220,17625670345385),(2221,7296516234747524),(2222,15965644468881),(2223,16271321625),(2224,9024343485272729),(2225,22967089928777),(2228,17213353486002),(2229,8883532838831769),(2230,8989227832680129),(2231,27017947281),(2232,8460704180426383),(2233,29039080072),(2234,28103220877),(2235,8706511870202504),(2236,25854794051639),(2237,8918789690590361),(2240,33888004839),(2241,8883537142993608),(2242,6903672856501586966),(2243,2292232715553500703),(2244,13378805574976060),(2249,16313948932740),(2250,8606200395319),(2252,10703550426407437),(2253,9024343474786969),(2254,8989227823758511),(2255,39217809929),(2257,12048634286215),(2259,4620674970305546434),(2263,23123247135),(2265,53310671373),(2266,17144230548161),(2267,33612740803),(2268,2272956331818542517910),(2269,26267916727855),(2270,8986473002528409),(2271,17078464597),(2272,8460701360267407),(2273,17626204326588),(2274,6837538849098884),(2276,17618139442863),(2277,6415535634976902),(2278,1985003053085659662),(2280,17143548969655),(2281,17557084275375),(2282,16040144767620),(2284,9024755802143919),(2285,14327750679119948),(2286,27025822361),(2287,8494304916230792),(2289,33350342356),(2290,16262657591),(2291,31855302285),(2293,8390129283606186),(2294,2183901960056381496),(2297,8328098115092),(2299,17693038444175),(2300,23380216818196),(2301,8213862748890262),(2302,1173497824663765557310),(2304,15696548432533),(2305,34107846191),(2306,9293628612807684),(2307,14045646463567),(2308,8988608013636778),(2313,17556950045337),(2315,32257400929),(2316,8425104672366735),(2318,34136456289),(2320,9024755129766063),(2321,7425033918024812552),(2322,8460701361315983),(2324,9024618890623149),(2325,65089656),(2326,591413968163010435381304),(2327,8606190431775),(2329,4258763493333869193),(2332,14321487258247),(2333,8177439140557457),(2335,1173497366922792041531),(2336,185125),(2338,8353017402565256),(2339,13378666921752635),(2340,6837813727534724),(2343,15147331820165),(2344,12674084645129765),(2345,3529349403372005657662),(2346,20217631886863),(2347,33855423034),(2348,8600134121514648),(2349,17626461465779),(2351,4261440124638239),(2352,4602480794114018959),(2353,8460704186473646),(2354,32931145362),(2355,15147331832453),(2356,9023792384941711),(2357,1211152911850723541590159),(2359,14038138165892),(2360,28505885257),(2361,24202298038857),(2362,24204447887437),(2363,2201175560589974042),(2365,9024754724996286),(2366,15146913442949),(2368,14252096446097),(2369,28493292685),(2370,33331146849),(2371,3909869935271945),(2372,34291942078),(2374,17066889363507),(2375,37798458),(2376,32123213479),(2378,20493315102218),(2381,8460565802719881),(2382,3909869936320522),(2383,20218438509095),(2384,2183901962205174328),(2385,13766483585673),(2386,11413562613336580),(2388,17416687291012),(2389,17062862832158),(2390,33325903969),(2391,16513104921118),(2394,16524537583269),(2395,31326309001),(2396,8319617449155236),(2397,1173570164832963957310),(2398,15828877396617),(2399,3500960628496994436),(2400,24206058496073),(2401,6836439740124292),(2402,24202299088457),(2403,9024343484254936),(2406,16592185695949),(2407,34022468292),(2408,8882986581084364),(2409,1911781415258429962),(2410,27417975433),(2411,11758256689549838),(2412,13449173906783279),(2413,10492233734966797),(2414,11439870881041412),(2415,25028950543948),(2416,3947665647476751),(2417,3947871805906959),(2418,1911781415258431498),(2419,3948284123815946),(2420,14389802781321),(2421,39217809933),(2422,31183686820),(2423,17625670865049),(2424,32122949799),(2425,50417728),(2426,3733948075876367),(2427,44089914),(2430,156425),(2432,6561154026616152589),(2433,17480549957663),(2434,3948284123815951),(2435,20218436406790),(2436,9292593391471620),(2437,20910199300654),(2438,32140284639),(2439,12674015933009969),(2440,12814753950097933),(2441,11970670339854868),(2442,9442616063300612),(2443,20149851937808),(2444,16447352950406),(2445,8950041578339895),(2446,20218436406793),(2447,17068231524383),(2448,33336389696),(2449,14868013200017),(2450,44073502),(2451,16243057787449),(2453,16520780025933),(2454,10383794401451533),(2455,20905770115597),(2459,33873262656),(2460,25815449646),(2461,20493045880330),(2462,31320526473),(2464,3826102562920366110),(2466,3947665647476237),(2467,16036109831814),(2469,51216448),(2470,25953398447),(2471,33317503546),(2472,2292127780511710255),(2473,4204719950711295108),(2474,17337741787167),(2475,16448426692230),(2477,17337741787678),(2478,10313970974198788),(2479,10310672439315460),(2481,23130361487),(2483,16036111405223),(2486,13288242442288),(2487,21594709194290),(2488,6766964731048457),(2489,10464713260056),(2491,32262643776),(2492,4584325795690402454),(2494,23123247632),(2495,17549418652825),(2496,34022458044),(2503,34426159789),(2504,1173551410118320487483),(2506,15969947824776),(2507,34410426031),(2510,17556950844057),(2512,8883533780453017),(2513,31316855445),(2514,34290893487),(2515,17556947698329),(2516,67207743),(2518,13484220849641564),(2522,16799277074540),(2523,12599598592648),(2524,33483489980),(2526,13766481484425),(2527,67205185),(2528,17074032578728),(2529,9023443394665016),(2530,6837676288580230),(2531,17557479561867),(2535,17413864512145),(2536,13378805572876348),(2540,34291942063),(2542,2356508170046437431486),(2543,34276210863),(2545,2217327018047162325568),(2546,26267917514287),(2547,8531211309384877),(2548,8600134121509029),(2549,16933634019990),(2553,4584325795690402457),(2554,32927468164),(2557,7189385120389764),(2558,24202298039885),(2559,2217868441569631215756),(2562,34276210871),(2563,17349986081484),(2565,6768341562759232),(2566,17626474052791),(2569,17626477200055),(2570,8883537142995660),(2571,33888004843),(2574,31853726340),(2575,4476207521075644552),(2577,12598390104711),(2578,12048634290823),(2579,9023723931524264),(2582,17480430474895),(2583,11976553863814),(2584,9023997977326128),(2585,32927468181),(2587,17556950057647),(2589,6415535634980488),(2590,1173364702432691474763926),(2591,2273317254342767111855),(2594,16451776092296),(2598,8949350357302815),(2599,8742248823246024),(2601,17626477223095),(2603,12599196731528),(2604,17626474835631),(2605,17557083483823),(2606,3970782161138690180),(2608,13837221048980),(2611,8670639898833543),(2613,9023792384938641),(2614,195441),(2615,17557084270255),(2618,17480567042711),(2619,14661854769809),(2621,2019515962593386502),(2623,32935873173),(2624,8318657934729868),(2628,14596633102989),(2629,17337741787672),(2632,29495847598153),(2634,3970676264559809164),(2635,577245857934388036908054),(2637,34426684087),(2638,14316374139532),(2639,9019729568097318),(2640,34288796343),(2641,10066998415078414),(2647,25855332233271),(2649,3500890259753341062),(2651,19498866769),(2652,17143954774676),(2654,16247378249356),(2655,3681987379683697216),(2656,14114515931793),(2657,4602273200239379634),(2658,17139651916434),(2659,17625667194584),(2660,6626573283301508),(2662,17419503764151),(2664,8812479994763946),(2666,16449637535375),(2667,22279223282185),(2668,16589230792337),(2670,17066897736249),(2671,33855422489),(2673,20217229233679),(2674,9434636551461380),(2675,17625670871193),(2676,4294759446740541578),(2678,55388804),(2680,17336668045854),(2681,31316855428),(2682,61164169),(2683,6626366855649412),(2684,17066889364022),(2687,2292093906378340425),(2688,26267917802567),(2691,39895610),(2693,27022144150),(2694,4620072841106716719),(2696,39895098),(2698,8953355317894287),(2701,16451657373322),(2705,34288796335),(2706,11634164964492),(2707,33483489982),(2708,17133872688273),(2709,16313948932745),(2710,17694254546624),(2711,16797136160921),(2712,7011549311978216494),(2713,16039071025805),(2716,5553685817881030711),(2717,104106533),(2720,16314620021380),(2723,34290363571),(2724,24472764982),(2727,14038809517709),(2730,50364474),(2731,17625669553880),(2732,29031207047),(2734,32931145365),(2735,8672216411090069),(2738,16039743163029),(2740,9024342812893353),(2741,8918854247750298),(2742,9023792647084717),(2744,4618595093437520444),(2746,17694120313015),(2747,17418833472196),(2748,13449172698823739)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30213,get4 s30213 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30213 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7329bc643b9dc1064cdba73082067778e2e3878bd2064888e0469a76548847e075a68a6b2411b0468199223dcc2015952211d81d66b287d71279ee692a41930819dde77a8b7a2f48e2e36e9a2e2b58192079a8d625e9ed277098ae515419336e82067778e2e2f49cc22b59a2e024890277a8b7a66e99c2015819269d820201094065009d5a14a8af229887b24458b36417907a480a1923a380cd064dcc27779dea2de8bd238b8dba06487aa25c8c2206791fa720848a4e0419301c9cc27779dea2de8bd22239aca06491b211388561f5488f45a849e215888e3fdd1767704ad768b9dea2de9cc20159bc60119cce5489efa438848207c91fa6b28c228ba98ad081dcc277a8056548820668b8bda2f88e066409dce770886207e9aca4188ff62b5a26604397060d594b5418d52277a9bc612092ba1eaa7792f6dcc25488dba0158e2677c880e6d09aca2f6a77a0198481081d52236e80922279df23819dce085852a445910e436907a43e93466f18ff61ea82060359a76001844e720848a99d44b741884b551cc0669fa54570129d594eac7265bb4ad71c993a92aecaba2b54d630248d613f4cab63f4544b0b4930150fc0565bb53ff01598494eac0565ba835e4ff53a302f9f954e7cbaa7c2538b952898d250c94e25053833239e7d156d31a6dd855a6b7531b15585866be51f72f48b86307a482975518b13885d545ccbd23074aa39fa8aa226f506f32d9e968a184453cbcd9e02a84e27bc4bf339d9fbd2f9cbe22fc8f2d10fc44e10f48b32f988b1418d0626a8848a6a750631249bf53fdcbe22ea8c793d2c7c27ff4db732d8bfa36d4eb349b85fd359c07202088ad2b3ca262b3900d358c0420354b471b5a819296c1f20809a351fbd05e1fb489f8ab84a27b947bf1ef92424929eee43683764e29c3600087ef128a60d1efcb9282741f71f081f51ebc4d21c6472b2f58d6698e4693149911618cd07a984437b0849ef9081c7aa45e907a278820677087fa773413f16e83ad047c1ee971411b77a9dde215888e0de822a2de9cc237688560469c462f485ce720844e10f84e204f411b01999be02b83ee9ab8bfa047811a7eb89721fba37a13b9dba8e486310deddc277a9dde73099ba6709df23fd9c46128837a2f38c8a1ca8b7a376889e29687be1eb9242492906a7bb91f62d19236447a53e0ed8d623ac8f4a307851a1a4809e8c2a1f93fdc22a0199dea02b83ee04787aa2274bdb029906d204c80e3fd47d772085cf323848a8ed9e7d07ecdde07e849e970851e7c1a5bd04ecb927e984a2490924a7bb90da98380024e240a36f1805a77a9cc22e499ba6708c0a2a99c464e2976e20490d24388a527bb90fa41aa09e77c85ce720848a99d80a2002813a75f45cf24080ca66e99c205281d66b2849e025a9c602883ae2f687d646291de173a15676e4aa702b83f64c6474f36a84ee17845cb4cf9ac9171e09e8ab8a5a2e38b8a7119dde7709df60fc80829fa413f73090621c6956504ecc8e2e390d243790e27bb90fa45f906a0eba67645c874e33b85ca171813a04f8afa3d18aa54dcc88e7708b8e215a09e490924a7bb917a8aba9ae7119dde0fc85ed4d3de926ca533321b9dc2458c7fa7b44ff73818ff5410e15e4a54bdf0798c8e0889aca023938604d849244190a206a834a97a4b273789da50e6da2e77098ae07dc04a2e09ffe810a61d066dcc20179dea08aa7f6720839a1ea880e0669dde6b28dda04d81f6458439b017822a9fd9c827309dea264898622d90426b2839a4e19dde387910235e8d8a417a57a2c9439b36e83fa0e6931a381844e02b9df2a868bdd4c6c05e08aa6a54aec8625db4f8b3e281cf24f81cd4a5dd7e1c9a77e0b094f53bdded23bd9dc2012a5ba732527f4dc9455066ddea7778b7a7308dda01c8142088819a1139c82323923e7119ada77c8e1e9878bce125898a48b88b6a98523f1228bd230891ff47e9e7d46cc222935899145ac0722648dba0cda7f672051639739df2458851e445910e48d90fa1098b3e2d08c21458c4921229aca71183ee4e4514304ba4aa0259b2541bc226047504301980a693483fa0474ff72f883fa85b4f8b3e2893a5124f8b515894650f4ea37739dea38b88623a84ef71f187ba7778ea3a999dc12fdc16a77a848221b8bf534fcb267774cf32fba16d2fdded27704bdf7118c8a47f40a32f780a20ed4b2792a9c452c8c8da8b846c3a2698561b097b52b2cb829874a9762b9ddd27ce40e61b8932623468b24c94510d8c48a12484960d8461318498511a0d60a337962118cc68a18c8682617468b58696a21a195f518cc69e1ad97e9176c5da55f46138269835176d752337974512cc4b23fd4577246a1e9142e68258240e33d380e24af8cf1141cb2647891b24afaa0223044c32f8840912cc32634f43db6bd9f4d0e5c32a51b43533b799cd0d3e37e52a42b36ef855674b429b093a50505ed03e2a18e822fd94de2f1411305e91a20a982aa29041070418326044418f0e085a1) (ReplayFast.packedGroup 6 0x68b84ae07c85224459112417921a17188560679162ab8437b9789cc20159dea77c8dc65bb9dea7309df237180563878e262139aca55984ae1139a7607b85224459112417921aa7a9a2e17188564cc413f1c980d201580a2559848205286320159bc677a9cc2559848204f8b9203480a277c8dc60de984a1a3978a12b9aca0d79efa50d80460879a2d1a3c0560ef84d25f59dba1a396190deddea7309df2371813e6f18b9201580a238783f668b80460de413f03480a21c9813d166c7ae5b0413f6f1a5e201595661209dea7308b920159df237196ee3878e262139bf22a99aca7709a2e07c931d034ddea67199be0289c821ef8dba04f9cc23778dda3719dce7779df220483f24e7811a1669a2e1ea87fa1219aca0239dc204d938607c804a440910641e90a2034832606a413f1ef8dba0159dea0289cc211d8dde3768dc65599dce7779df254883f61c69a2e13b813e6b29f8e1b3aa291efc7261ef47f744590da8cf411b2ea811a9b347bf720805602887f61ef83f20fb9dde68b9d7e559813e11f9aca2279ada38b9dce1f1904260a489f77a9dde2de9cc20159df238784962f3851a06691160ef92365ee8c1d1fddc820159dea0289cc21fd93926b284924e190fa44385191fdc7be015956611f9c8201596ee77c8072730805677a80a23878e262a99a2e4dc96ea0cd8bde9379ac91efc05611d956518cc4da36c45cb2fe84da7ed413b6bb9f91046cbee5b180c24e840a31c980567119dea028813a7778bd22de9cc2376811a69d811e5599aca11f85ca1ca9d7e082852a0649116042923653d862230745cb0479aca0159a2e227933e77c411b04e9dde77a9cc237680567118632172811a38b9dce4ff87be1138ad65e181e67699ac91efddea7308dda2de8bd27208c8e173892e48f45cb18c813a7779dea7308dda0159c4655984761f59aca08785ca1cace2e0758e1d18cc9e204ec0567119dea02886323188c3e31a9cc204e8dc63779df2773872a69d9566120847e0fe8b2268b9aca29680421278516444908aa7287472158bf51caddea730813a3779dce3719df2028863231a8c5630f8c6225c83fa68b872a04f9aca088a3811cacad60678cb610f89623cb8da104fdcc20159dea7208c8e0ee413b73080a218c8c620159c464ff813a69d956612083fa68b8092080804214a911641e87f504ecc6a0158c6260a9cc27119dea358813a6b283fa75f9a2e04f844e2b5940e0889df277384a232289161ca413f0249cc20159c82122889e146819a77c911613d905e04f9db918cc0567119dea0289cc21d19a76559848211f83fa68b82020819df22f88632445a33214a85167738dba1278b226b246330159cc2711874669d80a255984820fe9a2e0108202024863275f474773080567119dea02887be36e8dc63779df27738be26fc9dc22e389720fe9a2e7aa804a1ea8ef66b282222c8a44a7208856122874645f911a08485153bdc04a12781f27ff8ea341f8e8f446851525cdbf27708be273080567119bc6016956611d8b222ab9ac91efc056711813a0fe8baa68b9d7e02487be6168972113925925cdcc20159c82122851a445905e18383ad1efc3fa68b9dea7308d626b28c661ef844e2b5940e0888e251efc092730805677a9c8212282061469df24459112381905e4869dce0ed821625c8ef504eddea7119cc23589aca0159bc655984763a39a2e96a88564cf9df21ef813a6fc9dcd3a3cb9201580460819efa77c82161399dce3818361358c056025849e3589bc60fe9a2e75f833607c9c821499116417a2ae0eb9df216e843e1389db9358c49e0158b92146911644490da417921a8cf8376a719a2e770a5be215a56d332df1a8ab4bdb4879f252b5c14a1139ebd278c40a0284973215a5bd223cf5a91445cb064835e4ff43632f888da7a541fb011a6be4d1419b0159789064c05650d40a371181920289dde730805677a8dda4ea40a371181927309dea015819a68b80a24ea8dde3719dce2049df1028c19a68b9dea73081925489bc612081fa773880e08a9bf23329dc221580a107ecdde5c681fa1ea88064ae9dc107ecdde5bfa77a24b81fa6b2419b0649cc277a80560668362773820677c939e1ea87fa77085ee69d8202358918227843bb07ca5e90d8c05637782165c6889e14a9df2445939e41e87aa0d580dd066ddea73095220159bc611d819a4d187aa43490de4359eee45f91128ab9df22f89f0a2e99dc27329dce2c89aca07c849e1454207371889d066c0927309dea6f18476011934643490de7bb907e8ab80d67ff9df20859aca2f88b2277341937309dea36e81923b8819a7778e2e3878bd22de93b63079aca48b91fa7bb90fa447820622381d60469c827009a75081dcc22f4805668b8ad60ee9eae16c84860d89c8210f9a760808529066dcc277a805631795220669a2e2f68e06773820669d847e21a81fa17242077739cc277aa77a6b281fa2158ea1066cdba2279df23819dce085852a44590da45e9346)) (q (ReplayFast.packedGroup 6 0x1c6cebe1c64bf33af8bf1197cf5e1974f374b682813cbc0225294f1f40e95292e5cb4e60048434de884126ac9aa2e54ef70189aa53b1d03a6c44ea33b1a12d0adc6ce0ad4e333b19b6938ac6564614e27152937d14ecb6e14e4dff195a0dd358cc1a6b845834098f5a1609015290c83a258a90291c8a4134ed2267814d373cd968d34ac0565ed4d270159625348c7822b54cf70cc835e4fe4cd75aca1fea7c468725e8e2638a8c2e33d439b1a18399332c056296ca5a6134cab57283265384bf701597e52f7d2a281f4bdb9d4a02d2f5c3329574bcf40195212edc35e9be48972488d56483436f0db889602a4b470d5a6e52d0c356a454ad729d9f6e4cd4ab74cf84792a9c97aab64a5b0158a172d5961527cc332a7849738e985d62ada741241cb024db48b33608e25175d036361a3a61b4a3b21758ab624148973678b45222cf460bd915d1fedae60b447f70589b5d169c2ae16985fd1ebceca165436f1b585d5055c36e055477f1df8f8113ec4fa00e477b01593d51d3c05658140e30be80e11a3df7231a9e929ca467f29088a5178d4da53e454f5bc800e54c443b0ba95dd0e6c6b61ac958d07fc1fe082821267e41ff69581fe68342173d3a20507cdfe29e84157055a6365f041574648155066e28619f41575c395b5034c7c69ae9ccd028c7261f89cc268b821203481567739cc27778de21c9805668b87c660a881a50d984a028819a610890a9229839066ddce7309dde37880561f1982a6199295034c0d2028819a0fc9d7e7a89bc673087260159c82a0581f2435911214584961239df276ea9aa10e41f302883761629dc21619df6226934d066c15677380d2730872668b8056711821677c9566066933e720419b0248056028848a14583b6445910e2ce8b4243690fa8cfa5b66f1846a69d41570349cc21c98056028815637f9df20669dde373a6ed066c0d202881567a881560fc80d20288dfe77c9cc21c99a2e0159c82a05849694e85160888896002911641e87f9055c0d27309a2e0289c46024819a77784062f481f2055a56a114a016215888a1218ff507cc056720848a0ed419b68b9c4602480a271a80d273080560669df22f584a20ed419b3278be223685e236a40d3730872668b80560289aca07c80d2777819a7738de21f1984a50d982a08d881a226877a60e878e9f1419b0349dde7309a2e6b281f2023872601580a20669df237384ae0e6984a149888a445910e43690962f39c8204d833206a419b06680d268b9aca028854e13685ca25c88b1153cbfa0288c9e73081f20239c8215384922ed8aa622d874d066c0d27779cc268b9aca07c808e0159c461278bd20ed40d36b29cc21c99a2e01580d277c84ae06683f215387ae7738dd21a397891ebc0a21538caa2e787ae225845e34e47af6f1804673081f2023805669d812e7cb8ad6445911222d907a4228a169958171066dcc26b29df212b9a2e07c808e0159c462f583b5034dcc268b9aca07c808e1c9805602880d271183f20669dce15384da200a3ce08d943650c942a24e895a50b454f6f19cc207c8056720849297a85162cf87f5066dd7e6f180a2730805606684da200a3ce22d9a762b584a676e854e10ec55674e419b6f19cc20159c82a0584926fc8516770aa7644540d32f880a23278b9e7309a2e6b281f2023849e034860a27c8bda2dc8d367e895ce0668d2210e895a1eb8da1034dcc21278be20288c9e2e79a2e07c808e1c980562968c6e27c8bda34d9fa22c5889622280d202a8d2a4b54bdb01580a211784520ed851669d9bc62cea36644549f327c9cc12f3c0a295a9cce6f14ad704b9d2a7cb4aa77308056720813606b90967c943b77ca83b5296c49e07c80563a88a15085c2161288a591fec9921ea87fa770804a9024a5b3748cc9285c7aa1fe9ffe0129dc127cc49e0158bda72049e3832930125cc4521034907286900123bd27e519436b0da96dd227ca1628ea58d204c3ee08b47e3015a5e5178c4f617847bf01598591ebcd9e02a91891e6d872620989a24198b51dbc25214f47477f397fd1b0c6c2585473361889f11c6ca7639d8f1d182c7321cd9681171c05660f459b201806a31d876e95187e112ac60a033437b23b900a1e6a34d066ce72573413f3498cd5034dfce87c40a30289dea01580d204f9cc20de83f20fb9dde68b8dda06684da10f9a76080852a445911241e908a4cf9aca9488042730820207aa9ca1ea8745066c72604f80a20de83f27779df22f39dea32280d23878b7a7308dda75f83ee68b80564da93664d8819a6b284d602d81565e284aa76e854e74ea6c60e3838a113803a69d855e6c1820277d824650d852a44592224a58e32a9491a23a5419b015936a0fc9dde77c83ee73084ae0e6819a2f083be134a4f65f59dba61786aa5fa437b02880d297880a204f80d20de9dea77c85c61669aca1359f022d68cd9166dcc237184ae16646332e384ae37181ee9809f0614845c777a9cc277c8dc60158e1e389884ea7a9aca) (ReplayFast.packedGroup 6 0x2fcaaae394a1964ab92120d5948e1a18b729628d6e46044fb13e981a13e904a1d583320768af257e93f20218bde9cb86a91d5e55a13ecaf20768e0613e87560cc8b0e5a896025ab93fa06280865908a5e81f894619492064828cc67fe918ea40a0d659c8e521e093362b5873a870a2751d5db3e13ec33238181da29d8b0e2bc84fa4f495fe57d818a3ceaa0e02195e21988a5e81f89464809206482a00e7fe918e8c4a7a23948cc64cda9021ce95ea1f68ae256c44fb38181da29d875613e93f60ea8d23991955113ec1da13ea04a394a1964a6a00e5ac90ae34880864fb4d2388d8d762ec93c913ec4fa4fb914e430954913ec6560768b0e0bd8a762bc914e13e93da4f38a5e81f89468349206482865209790aa7fe918e331831a835816a394a7fe1ce87d913ed37a29d8b0e06291f23488a5e81f8946480920648286528039ffa4638cc688da0d6a40a97a394a0524cd827a1ce87da56195c2924aaf2a92867613e47db3b287da8b94d2329d95ba1e4e64654d47579ad8e06957919206281da22f8b0e0d5918a3b28d225238752812879225d8e761d54d232c38af2297a07e251920648286527fe918e331a0d6a408e523489181381e43a0cc956219c8af24f1a42e0d5914eaa4947a2ec956a9a6a07e8048e0542bdfba7df8f8202193cd3e0c2ae6fa4e9b521947e52ba2365284e0755d9582558a2365564d773cea21a35d41db0d781d935dcfe28a28d525614cd718f831a05a823a090810a4e44ab75a7a07e58f434f353a3f9076c0ea076834e0cc8a4e4f492f206195fe335960240d801e09d8e6ea09a3f256c8c2a4a083565218ab6a5795f92adc01e2cc81863b09bde2a1a73a9d3a4268daa2da35d8dfa38189aa2ad4cd706195fe2dbca4e8df434f0cc81da335834e07680ea2db9036007a8262938e9a4a3a16a5754b6f2938b6e3a68f824a383a93e0ca4e42b86ca62f8f8255450af4a396ae4ce95a93a6d28e5a94cd70619b624f1434f0cc81da0d380e92adca869dc91f219c8bce9e28ab6780434f411834e007a8262dba4264f081860d94bcfa1994720b44b6f4648f82061a6b50d3c34e4898f820ea81864fe870f45393cd0ead1b25ab434f6cf9192061834d076c0ea07683aaa83833257d93d257e827685aa1a256c894633543ab0ea801e07680ea40caa0e9ce8a86731a74e7f7a51e3948a4e2bc9e520b482e20978a3e0a9a3f27d2833230a95f64818b3681f890220595e1076c3321c383aa00780ea29381da4fb928e5a7902a825a5125f5a16a5a68a862f3a299076c70e0ea81da2db902a03aa71e3a6a16a55e4e9b825955d2dbc2f603a8f824fd96a609d864e383a1a2554816a225c902a4e41db1c383aa00780ea01590329ce8a86731a74e6ed93be8a68e463029fde3e08b6e2f38e721b490324b493ce4f29fce36585323218cb64f881da71c889697a9ab92f3e71e47c9f3e2f34b6f0ea86d20079fde3a68b662db8daa4fd9e5219391f202882e219c82a69e2a8891c3c3aa1c3833203aa55a3e0a6b6825835685a94811c3c33240c80ea3e0a6b6461864e1c34f83293928d3bfd02a1c94e6b3e09d7d38ce2a239943ab0cc83aa38c80ea2bc95f657e96024f48ea639aa16a8afa9fe56c9486335cbb257843ab38c80ea0cc92964a883aa4fe96a209da16a86895da25188a32ec96410ead2a24a58af23a983aa4fba11209d8e6a85a91c63bf97d68038c0a552a37642b95a10ead2a24a5925a33583aa85a9d890eac8a261e827685a83aa8684cd733591ca4f24cd72eca21a4ad8cd5496d2a24a592ba49688a31b292d6228a699496caf2496a16a56e52d71b298be54852bb2bc925a56491cb84491ca88d52a34a58a4e2bc93f25aa86aa8df8bb25a98bde9a6866655e52970cc9b3e464a55e95692960bd835609d864e383a1a205a9476240875d4a5caf20d5948e496ce6aa7f46ab3d38af25a695d23ae86aa95d920f58e87fe55e4bdf5a695a62f79639400c92224e91829e7949138cc33238c80ea29396028df95fe40fa71e5584e330cc900203a8a4e38c93fa8df914e4fd967a4f34e3303a8a4e38c928e5ab903e9c7958138cce3240f967a9c7914eaa44e3303a8a4e38ca37e46c416f1e3a28605b51b345395d538cca8647ca6460aba98a3b2a01e00b801a00d824e6fa8eb238c83e1464c3564ec50030cc90026cf518b0d5914e520500303a834e40f918a0d5a71e400870d462c34e461c6660d594790d3ca4e0d5834d460c3560cc949545de336542a2b145ac92e96051633b297b1231c93a248808660c40272318481004c0120098f35450c31269e510736f9ce1418e16210350433949fbd35ecd7a35b856d405c906402c9e6724500719397ed16aca6216a500319394c53fdc97e317871a9f38e2d3d5ded23d541f307c9739222c312692484369a8eea6a1479b2c28889046c3f204641ef07b91411cdc73621045e3a6e85e11ccc7321e6494307989410d8c4e60d8457b15e93193e0c712728479329f8791))) (q (q (ReplayFast.packedGroup 6 0x52b94963a9862e8dd947d0cfc1da044a4560d783324fc932203f96520c08f46195833e5a69bc258e8a5e45a892e4809206482865245290aa463831a574914e82296aa1a885d6569431b24b8a5e0768a7a19582f62bc8b1e8b9a0d2032825e0c6886e21783521f4433f7248a5e48343030cc811203f95e657e8e620d594860d793d20c095b23aa860e456a54224b95f66f095e10c0c35652181da29e835e0d993d10aed3ae3b68b320ab8bb2991a37236791a9066c96a1e38e36066411303f81da07c801e40c8ec28a68d4a0ae833259593269ad9cc60448bf2365969e59b95528cd9b1e58f42bb07c80fe0c081da0079032404a8263b0a74a0cc82ba9ce8e520cf803204442bb0cc8f46076801e40c901219da8260ae84fa0d594828228a8a455921212e45ab0d5949113ecf469578356520949282292b24d2430307c9032076801ea098ec29d2901229d80fe267833257992f256c9ab29d38e460449fde32895f670a8cde76a9d5e16d9c5507cc30292b83020768a7603f84faa8381f2411aaae0cc95e658092f256c8f3a3ae835e4f4a7721c8867219d8ff63f795e24b2921245a41f32bc8332579960256c95f60d78f3a3378ae619893d23df81f257a92ae562921261ea07e57844fb0c083320768a760d793d213e9ab10d4c9fa1e643030cc830227c83025ab80fe0768af22d083aa2ec92262ad969e0d4920227f95a90c0c3320d780fe0c085aa19590460bd8af21aa95daa93853219d9462394a2b255546ab03f830216a868636e914e4f390c239946870d5918a52b45ab41181da29da3a281c8e5286592ae484835648984bb524916a523430312e86860d585aa0c046875f5914e5a845ab19582f616a868659693fa4059c9259c8a5e61e96411a1c65645395be4f38ae672495c2297987a56e45ab16a965a57695ae4d2853290198cd16ad14e35d8df656f44bb3b283563d181da29d899e0c082ae0d484ba4fb96a259395a29918bb21ac96369a8916a59992022cb914a729930d0d4c2ae29da2e68348eca26786ca0d48f8262f9f7e0f78f2a2d4a56e31d87f22aaaa5d12ec6562bc84ba297a07e724920259689fe56544bb12e88a24fe44bb0ab81da26784ba2ec91d64f78ae64f844bb58a959257b93490c0c6562c791929579b3e5249c924d28ae62798a5e4a694961e6948e803882a9408e9903fc35e03f4113192a73903fc33204481da0c080fe29e8a622bc93d257f808657884ba57d897a1988e6213e95b216a8eaa1839602456a45a40d891633188b257a44fb991952d12ec1da02195e229e8a622bca07e48291e6a5795b20d9e64697b41130cc81da0c080fe2bc81124fd836612e83aa575903618385326ce8e3112eca7a3484367021963e29e8b0e5a78ab6251920a3c1860e34895d5044c0fe0c0836612e84f60768ee28b5897a0448e6512ec36607680fe0c08a622c38af2834825e12e8e628658dfe4ab816a4848b3624084fa4f68736a4a44fb96293e22578d1e4f144bb0768a7a834827a0978ee28b5937a2bc897a9918bb254da0da39892ae37f921205aa58a08ea2b654f436703f83020d984ba13de32a4f344bb0768af20218386836a32a4aba9225f543878ca95b90d9c1da03f8a7a0c08f462bca2e60d993ee83692ae484a07e4f681164f0436707685b229e8a623b8899e9918bb27a6868676b8ea634240ffa8383562d0833203f830207693b20d98b7652393b24b781da2bca0da4a692ae80392129629182a6ca59a51f83869f294ad0d9c752899947903fea0e0cc8b420d98b320c081da2c39192007a36e9578a620768af20d5a0da8ca92ae52092123b6a07e2cd948e24880fe06691810d9c3320c08b429578ee24129b3e3988bd90c0c332076830212e836613da2d64fc897a5538113044a93913dc1da12e8302915836740da86e00c801ea0984f6909836513dd2762c39bde29d864a92ca9850c0c4ba0c084f69a797a20cc84f91a1cb320ab93ae3b6a64647391a913ecf4619581da2c38af25a693f2021963a297a07e2519202481920a46b9ffa463a1963df8e5255e8cc6a97818a1cea90259a98d61f487ce0328dbe86b822d13dc4ba95683032cc81da2c39032007a29a13da36e9cea74e7f783020cc937a49d8a762c393d279491f2021925604482d27c2a586a92430307693be40c801ea098ec213da74e7f7a73a2c38b328dba29a0cc8e5207692762c3833e4fd9e520219256044a1067c28302054aa490cfc2f619d8af21959462865938e4ab921281f84fa8cd833d13ed3e656e44f7a8383329ad82f607693be19d9032007a8263b08af20d5948241093e512ec4fa12e981a13e84ba9a781da13e84ba13da2d64de8b0e0cc96a64fc808625e963a297914e57482ae8348112468827a08e995e8ad8cc659a891619444f713ea55a12ec4f61a184ba33d46876cf84f71a184ba947833245392264f344bb4118d3a9dc86721c884ba13d8aa51a1c332a83a6b6464918a07688be411927629d8af28e8a072) (ReplayFast.packedGroup 6 0x544949e3d182f618f80f207986ee535826e1ab8dea0c8841a0e1419b4b8a98206695026ba9505078c02a03f9bb902ac02a02a90323b093be19d81e109bccc603c949e54494fe5358e9e3378366541950209b80e9078c0fe2c2aa220bd81e24f98ca9078ce5239b873502ac02a03f84f60c985e900ac32e00780f200a90329d2a29a2a19cc69cea74e47c8be679482d20b88a3e0a99f4a0319f0a195935a41b8816328896a11e80aa9e240c72a182e20a982d247c8c6a8238466118838aa22824208b828a2609266078402b0078b3203c802a1b3a9369bf93ae233854a0ae8a7a130818206281762c6a36e4df80c60f38cba0958039031cbfa03c8daa174a2a209380c5174cbfa98c9fae18244c303c802a9bf854a0ae8a7a03a8a4a00786ce23393ae3b6840a13c822e0b380fe3a4928e42395f1102c0f2102a2a20429edea929766174440b2fe93927eb822d00ac0f21ff801e130802a1b48652042a2764078d9e36689827aa9e6608f402b03c832e194a2a2042840a11881768e5802a00444c303c87fe007818a13086d2194810aa92a2764078d9a13c9ea9130c0f2062832e194840b03c87fe007810aa92a27613087124039e667aa9fde10244c3407a4c21309ea9141cd4e141403700680360938eb115fc0f21c5aa4a15f822d175c1ca591452f0baa945063c22a087818d0cbc32e14b872515fe99210a84de13888fe830457b54181a6535432f1c9904aa02832d0e1e5ea18d432f0cb80fe5df432f03f832e17585e90cbc0fe0e1904a2cc80f21ff87169ef86763ff8ffa0cb8e528c08e927d0a3062678a7a70a857a63d962e5f6980a2c293e515ec57a5f5976a5f18c1a72d9dd61289c3915ec60e39a9d767419d6e708853237384a25de432f03c871619d87fe03f8386144857a63d962e94698ea5e5968e5f698866028b0a4f9a6de0a78e6e455914a81880ea431929a62e83224d281a262798ca03ca2a2042827a0cb457b15e97de5f5976a5f18e6230699b672f9dee77684a20469c4115ec60e75e8e6a75d8e6260396925e6849692f41cf0738f8a511868a5194553159857a15f85526b546ab12e98091a8c2a6932462f12e94e912cc4ba604435f2bf96765fd429329e862d03cc292199a7020d78fd603c84b212e95f10d7c0f212c82921998efe5a540f30d780f212c93e903cc6a212c829219980f29a6870e4f440f30a486661c986a212c82926d893f24fb93ca4f48ea60768af21ac8f4e4baa5762d18902248893a4f693e24f780f285f46a31a893fa12cc32a1a884b20cc84b91a8c29216dd02a9c741cf0738942620893662643970e186a90a4c2920e5452f40c85b5144c56204a85690d1cc3ea6340ef03baab10a4c2920d19bb603f833d0d1c0fe19882920d1a74a04143470c0829203f85121baa73a39484fa2c283460ca95f20bd93e657243470d18791144d3be1a8429316d82924d7a94203f83021b3801e3b6901e352a17a7f1a3ba14b8d362c28e621e4832a57c968a567963283685122538c1a1d547934fa942250586ae38a42930a485b50d9cb0a09d8e6e989429303f87920c08366007a3a613e832a198968e57c95ca398860e3aaa3ca0bd8f46822853282e80ea454829229e912aa9c82d91e4c0fe0d9832a13dc6622c2968e57c93164c4968a572879239882f63d1a0da14c860e3aa84f51e4cb0a5a395f25728e6238f4757a368df11cddfbe03a47232a8a5711aac0fe04144fb13e95f213e97761ae97a91a8c63a1c5439727c8395195ca862f38f223c9a9ea89d43970e59691194c0fe3d4463b18f810518bcbce9f4460b6bb82d103cc0f2a1789590d9c36651a45eb53a951a52794e29179515177d02a6cf45d703faa2217aa9bd16dc0fe0ea45ab35895e113ec4fa57286ae5da44fb1a98d3113dc5f64a7929a1a88c0e30489ea27d89e644c914a26685de18e8c9648a44bb193810512ce51e50843ab0418387198864e6034367508946e4faa45e506435301f8f550cfc662041430344883010c6cbd63da43032d184b1063c60a9e240ff07681120c0831a03f83325a9864e0cf8a7a0d495d618385320ea897256a89f20d9913644995528a8a08e097818d0d9c6a279782928a4955103fc30204480fe2bc83520cc965657596a65a78eaa298a4ea48291e6554833e183835e3c08d624fd8c0a58f810a1ff90629ca43530c081da0cca6b629e835e34893f50cfc3022d042bb1b3801e0ae88cd0c6e4ae0c0c11203f83320c083560d7833e0d4836612e831a13d835e0d583520d984ba0c68af26f0838634391690c6c31a13e9d1a4f644fb0768a7a6f087910c6cf461958af245a9202481920a42a9ffa463831a3df44bb07683560d7835229e93de8ca95be99195390d9c3560d7835229886562bc836672493ee836a32a4ab97d64848bb245a96350d9c1da0d5835e0d48a7a2bc964e4f7a0da8ca92ae56f92129918bb281f95350d4ca621958af216a9192724a0da8ca94a24a692ae520a00e484a94212ea7fa)) (q (ReplayFast.packedGroup 6 0x27642b708ca1ed09bc99e29e976203187a62cc8eda4a1a2e5077e28e031826a3d6a0962c4899e29e97623b68b320779fda0db826e32b8d8e0ad89aa66842b73d68b123b69fda8a3899e29e9762031a09609a81de0db826e2cc937e0aba3ba4c3429702c82d109bcdaa1e38a7a0778b727258e7a19a8a927c4426b3d6a096409a8de16098d235a98d9066cb123e78d2e1dcaa5d03dcede2d79e19036e64a54c40c703682ae29e899e03d8bfe2fe83d20f583ca2fb8b3206689da09e80c5078c0565ad40c703186e23d0419b3e98fb2387a84d03dc2ae3b78b5e17f83de83440db0ab8a7a26780da64880f6066a3f6976419b3b782ae2678a7a03d860263b8b32548a5da0ff8c3e30d8be2310810a502898e67a99e6658994641584a200ca25503dc3ca54840db3b78b5e0ab8a7a2c4899e03680f62768fce0f78ac62ff85fd03dc19a2cc802a3b782ae03d85fa17f83d21b841d3042a1ed066ca7a0ab899e2ff8ede17f9f7e7f541930649cda73a8dc273b41930648dd63729cf5064d106737418f7878dd23779e35061cdce3789e29036c2ae3b78b12036829211a83ca06385fe03ddf7e83440db34b8d1a00a8ede03c82ae29e8b1226780f611780daa97818681d40db03d8d2e3468ede2d880f20ab8a7a0af8b122678f9e3e480da053a18a291a8ba1e8827a9e29e45036c45e2f285b26719942659995606499f21258c920668bee65283b27cd90ea43c991643590fe41f81d20dd842664199de001800a81d87aa036419b67c8a2e3b7a24a30183d25ae419365999422f2871e9868bfa12199ee6528b867da939a641841e074a53664599ea190816337887d503dcd2e3468ede2d88b5e2d68b4a03c8b1211c818e3e480f6058871e138a87d058cb1203c8d2e11c818e3e480f63e78d1a00a8a7a26782ae63b82be26b81622628982079810e1ea99426449906037874a41d99de435a19a72799ed063cd2e346802a3b782ae29e8b1226789daa978352061e18a2b18fc630eaa59058ca7a26782ae63b80f22c48f9e3e480f628b996667c99ea6719912374873208381620c59919058ca7a273a16606440f729e899e0ab98ee0588ede2d8a18a2918adea2e87a2057a0e903ccb120aba4f900cc0c6076802a00c8bb5031c02a5484033a3b93b900ac0f603c802a06180c65a480f603c802a061839603d80f200a818603180329aa40c706381e206680f603180f200a9036a91a132a5084fa09ba2b219280ea0c9826aa88426f1988326a88968e5728f460bd86220a5a92d078c19a03d94ea3d1833e03d94ea52780f200a8186a91a94200784fa53885ea896a08a360915615e90c614b419b00c818f03d833d00cc02a03180f2042a2764b99e568a881862ccaa4640d8032a50801e403864603e812aa76a9863a489ca270827a47ca96696187e5031c0f606380c606680f1063c0f603c818e066c02a06183a9063c0f200a818640d82b619440f703c802a06180fd031ea4600ac02a678818e00a80f682580c612e90ba18b418f03c802a03da09603187fe06380ea07886a9063c0f21ff802a9c786662c48a7a834819a47ca6468b9827a0a4818e0d484823e7aaed078c4b23a984ba0d7980503dc0f6031826e18b84b20b180c682caa2103dc02a031a71e40a80f60cb86a903dc0f21ff80f229e91f200a8b1203186669c7902a04187161ba819a03d827e09e864e03c802a03186664d4a78a078432f031802a9c7902a0b1a16a03a42c712e97a909bc5b600a41e3924857d031c02a07680c63f581e209b8332099a99a955426f07880c63f5802a19980f20cc82669a683562bc948651f94a240092e9099c6866ac41e3031802a19980f29c7871640f87fe07883322bc95fa453a9f21b28bdd078c332076802a2c480f29c7903e1ff819a03d827a199871619d8a7a47c80c62bc81e2099a2e6991829206384820d48f9ea9742672988ea656c97d656e894691f41e33a98af2453860e16a95f5031c02a9c780c61778029031c02a0768b1219980f29c78a7a1c5903e40a87fe06680c603d8352a978f9e11f84820a4a646a16aa4903dca7a03c80f6a2e40c729e8182a2e827a031419b03ca71e40a86661c58a7a2c4818a34b937aa5e84820a4a2a2042a64609ea57e1ba40c705d83324ca8f3502aceca0ab83daaaf94cd00ac0fe00a863a0cb402b0cb80aa00a80fe5a4a6aa5a482ea1b393be63d801e2338eda18f80f29bf93ae15282ba29e80ea383816a5c883be10240ab00a832e03c865203f96925f7980e0c986a614c951a8a880aa04a98f63fb860e1c49d2102acec240c9d42007a29a9d280f28a8810a9cea74ea3f80c500ac32e02a802a07880fe18f86ce4efaa22066a4560998b0a3cf8e621888a6e4ab92a617d929e429912a3028a060b1989616b419b1b393bea888f460bd8b0a00788ce3528eda03c95125458f3e398929a4ab92a64aa90b645291ae465a11a479926a84480ea06694fe29a8c1a3bc8a0609b8d9a36783be54192c67aa426f) (ReplayFast.packedGroup 6 0x3a475722380e91d2de5603a465319480e9192c64a03a413f04f80e91d1cada03a473726f80e90a8c2a203a472734180e91c7da9a03a47176c680e91c4cf2e03a47079e780e91c0cfea03a46eb91980e91b4d1be03a46cf26c80e9174c5d203a46cb34080e9119c46603a446b11a80e90e2c38a03a446311880e9113c44e03a445711580e9116c45a03a445311480e9112c44a03a442f10b80e910ac42a03a443310c80e91adccfa03a46af34780e911ec47a03a438f0e380e91aacd1203a447311c80e905dc17603a418306080e91a9cd2e03a418b06280e902aca860aba01e991a0ca02a469b2b78ca62144697066868b4ff83321a1c056066961919fc19a4ff467b1908f290dbcbee51042fb0db9b4e6d5855e6d4415b0be8159077ccb613d417f077817d19cc1de35e466b0778a410dec1de0de46670778745195c1de93d4653077a965192c1de550413f077813d15bc1de15b46470778ec5190c1de81746370778f1d18bc1de7d746130778f35182c1de85246030778cfd17dc1de8ad45eb0779355177c1de79045db0778c31175c1de85d45d3077a789171c1de49b45b70778f8516bc1de88e45ab077a585164c1de1e2457f0778d9115ec1de8bd455b07791a1154c1de85445470779fcd14ec1de495452f077a0a113ec1de81644f70778b7100ec1de00e44eb0b09d71130c2a679c44bb077867d12cc4d20f844830a0828601faaed11fd6de5b98af65b8447712080e9117c056582402b176802a01586110e6c39a5e39625110d8e2609983e24698490a5c29619b44370a08062103839352c83925bc43db0f6999d107c41a64a999615c9969106c41a5c79939106c556162997d102d99e650855666243db650858a67d43d76f9858a78c43cf6db9cb21629d010f2c2ae4c043c72a18f290e5c39669985726974397155858a69843877efa9ce0a1436f0db9c761559c6d0dbc58a15c9c650d7c056609432f6e09be21579ba50cac32e0ca835e2448926626435f23b832f516832e248892a514432f516944e254988d0cad8b649f893e624432734680e90c5c55215642bb11d80e90a5c02a19c426f2d2a4c509ac1de8e2421703982d2004c1de008801107cc1f21c1870a75c41f372e870272a41df06680569a541db297a4e5066c02a03a418711f80e905ec31e6c54167059958a5e0869e5dc416705986965fc4167580869a5774113175822d03fca629c840eb03a80fe05940eb015956607680ea04481f200c817a0cc8265044c1da59f811103fc0ea01595665cd90323b0801ea4d93be9d2a29a5cc972e7cc957214c832615194ca2a1a74e3918be671c9c2a7079d3212292fd03ac0fe066957e0cf801e066957e2c281860ba80fe01595665d58e62198832653281de03aa11285a8a5609d91c64768c2a7fa97320ca89b646b90b24a092a61b3a9424eb94122a78f7623397522ec85da35287165d08cd647489022588a022309749077c0fe061819a0c994ca01595662678a7a07797320aea35d077d57e5d5a45e5cd419b06180fe01595665d5819a944a09640aa7b219d97325cd9cd2661860e85a853244fa4be03a84929b6974d066c0fe059418703f9571059dcd204140ff015956607680329428332557860e03f8166560914e55841675578056559a51240aa7b219d9562661864e14c974e9b69d22a4f848a1109c7903fc05603f9565056c6b6085a1fd03ac05603a956503cceaa82040c7061818d02cc0c62c4899e29e97623b682ae066a7d603c80b2284829627540b3825a1ee2678a7a5d8819a2c4a28e03181de03c815e09a8ffe054a78e059aa5e1f78eda0aba7d602c823103cc1de09a8ffe1b58eda0ab819a9f58a7a8a380c63d680f22c4899e5d88b326d79f5609b9f5a9e3815a059aa5e02ca2e50adc2b60b1890e17142c701598350adc056231426f0318b120ab8a7a09e89d602c82dd09acf5a2338eda2cc819aa3382ae9f589d229ea28e031826a82580f22c4899e5d8826e19e84eaa97a04a14e80b21f7a78e0b187e60ad42c703c8eda2cc819aa338f5a8a380c609a82ae9f5826e19e89d223384ea14ea78e2678a7a5d88b12a9787de02c8e86825a5860ad426f3d688ce0318b122cc8daa3899fc5066c1de29e8f5a82580f22c4899e5d88b3209b83163ff88d22378ade7f1819a09582c5066cb322678f5a2c48ade09e8a129e39eb60f7aa5e2d497be2c488aa1d8819a8534317077826e8a3899e29e976203c80c61e783163d68b122cca0d209e803a23ea78e2128ade0578166a97aa822c4a28e03181de09b899e29e976203ca0961e78316834827a00ea78e2cc8f5a2128ade0578166a9788fa0cb8b525ef896287b432f82580f22678a7a5d8826e1e7a28e03181de0c5a0d209e803a9e38b323d68b122128ade05781663f3866a2e5aa5e2dc8bc211e41673a28e7a3e781662dc431703c899e29e97621e78f5a0318b128a388ea23588e2164a586054a8b6a7489da0f1a8ba39e8f9e9e78b7210d8cc10b1deb6)))) (q (q (q (ReplayFast.packedGroup 6 0xdf838641a911e99743873229b922e293a633aa622215886a6dfaaca0cb437f1c28a990a8df1e47e820f44781d71c2a65d065c0a64dd8a9a0139b9204f9b8a2e2819a0659b863ba8bc6083832e38280565bb840e10081d617284da6a38ffe5e284a66de420f21a820e0a8836301585290a8d11644492364869341065cbc60298e021a540a74dd8a9a013813e6e28dba3778dc63769b960cb9b8e6e18cb60d89a8e029819a06584e21369b7a6d186f602585ba99683ad065ccb60d89a8e0299f0e6de86f699c40a712184a67c39b79013d376162855604f986a2e480a60b2804e36e819671b8a9a3778dc6376a5d67599d5275883864358cb60d891126ad80567cb84861299f0e75141974dd813e1048479013c0a60b2937604f986a155858a726820a2e4804e06540a74dd819a029866d065c70a7be40a716285564dd813e61a8a9a11582fa02982a2323806e2e4841a3db8ce63778dda7599d520e18f8e3eb9bf20539d4e065805a0df81e61ba82224379a226ad907e0b08c990a8cb92490924a43e90da4e1a33e6ada5aa68840a74dd813e61a84560be8c8e2a6806e4e98b920668556162841a215866e3db8b167d8924249290fa436938679283768cf9ab60019d4e688a2ea029842694a888675485aa1229d623778ade7068cae3e38f5e4e48bfa1a582a213d42df0b7858a15599810b7d93e15799250b2c3960e64207666857264b41fb3779c8d02ac0aa07e82ca99e82050b2c1fa04e8bce066866e39f8f963e98fb63a080aa2a1813e977a2a62898a327fd86421b781566288cae16b8ade7a4a1ee32f884620786ea386883e77f420707e813a2f3819a19b8f963e98fb63a080aa7d08a8604f8f0a08186da2ee83d20e882ca628a1ee83283ce49e82dd0f3d93665e855666442df0b28a863bd8ea22b787a61519f562378a65081c1fa04e8bce066866e39f8fa63ed8e8239c80aa7d08a8615f86de05583d20e882ca628843610b83cd07ec13a2f3819a19b8f963e98fb63a080aa7d08a860af813e89d8a0e0b882d29778a360a982aa628a68e9418ade119857e1b7815687b81e60f582de07e9bce0159b666809bca0819b49119c13e116df5611e443715f86de05582de13f41fb04f85567059a1e07e9d3d0f5db9e7609a2670981fb02481f90e8d50e0e843d365d998e15599310f3c4f6676a3f50b7cbe215199da32b40ab2a1813a06682ae0b7866e39c8e823e98f9639fa142066866e0ab8eca04fa01e0f79aee5d9859617e96c613483d213ba9a211e85a602a9e450b7e86651c82dd04ec3ce06693022a1819a87ba6461f4813a19b43cf0f3813e066930287b8a8603ba2a2a94810a991a2ba0f582a6118838aa3f828a00e811209092661e789810f5ea1604582a67d2a7290f3c19a0f393023c487223c5a0267f586a10f3c19a14f83ce8a8a1ed0f3c53e31a819aa3f83ce119a59e19b43cf14f819a19b84363188c3e3c28f163c48c560668e823ed8f9619998a211686969f986de055a1ee0f583cd119c38aa7a828a0919e71116cb3232ba29910dcf0a06693022af8a2228aa0263bd9e710f5c13e67599da10b810a2a1845a32b82a610d83d611e445b6768cae61f8a6613f8f0a5a1443761f83f213f43d7118a346174413b2a1903a15e8636aab81390f3c19a4c0a08e87b439b68f855e6914387155858a755432b509941e300943904fc8aa04f42b7066a1ed059c166015839904fc13e0a5428324c9825078c54a107413f04f845a119819a3ec8f9a1a98faa1b296ce2f183da15283de04a8b5e3b483860a082ae10d8a46078aaee7c4888e47587de0f582b60ca41e33ec8faa5b38bc60f78b5e04a8ed20e184360ab854a09383da0f397660a2806207891d62148a1287744370f396ce2a08a7a0b381e3a27840e632943e078850e11f42833ea8fb22f196ce09383ce12082864bb828229c8062a27840e10d81e20f89c051afc0561af984504fc85e04f469b224888104fc8aa04f43d70f59d9904fc13e0a5453f066930104fc13e1198fb23ea8bc504fc466066854a1a6853e150802e095a80e3928fba3ea813e1b788c11a6c466066866e3ec8f9a3ea869a5b3825e87b93021f682ae832845e44e874e7c4a1ce208469b533930104fcb3204f8d9e1a648c304a9f4292d81567849bd61679b3522fdd126e988b315c9d9522ac19a0c9866d228c332117488f0c98695217c6a60a5484b585960e248961920fc05611047ff01585151f9d5b685a961d1f6c056003a63d1f5c7be2d58685169c3263b2903a2a19162191a9ce977aaae2d38f6210b8d722998ac28f5a0fa26a9eb6169413b04e83e91f4cc622eb47cf09e80391e8c10e2a1896a05b479f2a1810a1d7de7203b80fa0a985f619441932be9fc1063c97e1d740c706480c6376818d16bcb5a20f85ad1e4cb821f09d590b1c45e0cc82c50f4ceca19785fe0f484f51c8c12a7df94cd03ac72203a40fb03e80e91e2da0a03a43530d480e905fc17e03a402700980e91d8cf56) (ReplayFast.packedGroup 6 0x4078216094ccbe10c8359085e056081841e4e984f62fa8bee4c08ef60ff8c7e2a0a3f6154a0cd07ec216174415f2a08a720a14147066814640e866d051cf1a3c4802e066832a051829609481fa1db82ae1204147066866e0ca82e23c68f1200b819a0338faa3eb8f8e4088396093812a12082de284814605784790b7c1e230fa1ee794a8aea1182de174845a2b7432b0b88f0e3c4802e066832a19b90220f2c2069bc86de055432b0b8819a19b8f1200b93a60918f1a0668faa197848216d82aa0caa1ed0e2c06e17a432b82385d210b8479055c596055846601385566f442e306687e10b7c6e20599936664858a67441ff2d7a3f60f7841d07ec1fa4e9407b44e893a117402fa7a802ea79807a0fa402f07f838a00ba9ea15c824e7b19e2107fc02ea7a819a04a944907ec3ca1db403340788ceaa3402f066866e15c807aa7983f20668fa63eb8f8e07e8f1a3c3903a40880321eb802e78840331a5807aa79a2d216d8c6a04f844aa7a86de05597ca5398dc6377803215e9df900cc13e01e86de05593025f286965398ddea76846232c80327b298a222b8cae2cb8982672403305586de09e82e203b81fe28d803a6d7815219480320ca41fb066930215c807aa7983f2118844aa7a819a30283e207e82aeaba85fd07ec056990805604f81fa2fd8d2a18385327459c8e6869a5e7199c120808c8e04c82dd07ec0562bc833256d95de1a1860e14c828e07e9d150f8c57201ea9e60fca9ea06690269db805618e850e0cc95b60f895dd15ecc6a16da9a229989810dbc3f20db4573a7a83eb06694490f8c5b218385321b7815674242df122a5c9081c2de08140cf06680ce2e98b9e2ea8b522d283ea3158c5215c8056097863e0a583de96790220a19aee041932e1eb83e20cc84d2584960611ea1ce87b818a58245738079301036e1ee1f6a2a203643eb4c0863e0fa8c4e19b9026041833203643eb01580ce415905a02c928a2bf83ea8448c2a481856a1a19616036a07e316874d15acb560fac05699042fb87b87da01587e50b2c67e5f587be8f99289033c19a0338c561f84207081996d033c59a2ea8ba215a8ba62e78c0aa96905a3db8fae1f88c5a033a1ed09cc99207388bd033cb527938b4a03383ea15c8376437917e52e857a0be84560b292160158272990457b52e8a9a104857a11e45737638572743457b0dd90d243890fa41a93867d88862169822215e45a76b085726ab43eb0798b527938a9a2d39ba26ea83ea0be847a1c58c8e015a5ea6a48222087832ea1d81ca1cc43eb2a684560b280566ea81e60fa810a0a19d9e26b8446485848645f8e8d0fadbaa0ff871211184d61369a9218c9bad033c1e62a68466178804e01582be042aa5e15583fe6819aee6fb9bda01283ea1218516445910e41e90fa033800a023a6766a584d60be459b2ea8ba22d4856a7938c46313819a13f866e40985971b7815661d456b2e88baa2d4856915fc19a416457b22c9d1115ac5424e942130608211159d306582960658497ce585455f015854d119c58a1578465031c0c61a545630579ea5154c552137c4de1399019154c22e87b454b0cc8d25143c05649743472a1834513ec4fa904852e40344ff13f861e18196d113fd6f218396c913cc91e2529821056d6f25bd953205696d5125c03250e43170c58565123ccb632782b900cc48e00c84961c3448f947848d00cc0321de84970cc848d00cc032123cfd618e447f32d8e1d0d0c1160d0439780993010b2c2ca0e59a4111cc56a0938561119db72649804d10dc2ae1fc441b2109a7d0f5c90a21c437f2d68b660df43d30c98c6240e8e1d0ded6be2b4902e360896e2169b5a22783790f3d0221d543c7498927246b921218a8a8e81f43bb2d385ad00dc05699c402f00b80350ebe9ee11c43a3012879107bc49e07b439b066800d0e1ce4213d437b0de86550dfc60a1548fc90a8c0b608f421b015982d084c38a11d41df1a988a5050c092439a2ad049cbe207740a73b283c5013c04e6e4937604f9b8a2e280a60b284562a682fa0498dba3778dc6376832e6e39b866fc9b7e05099fe0128212445910e45e90fa4e19a8e088a43223688564e2421367f8dc66e39b96323870a08483ba1459a8e123a3ee6de414306686ea87b41274dd80a60b284560be8a9a4e9804e6e481266e1937611582fa2a69b9204f9b8a2e281426d182a212584926e39a8e6b69392799832e0fd85b267f870a08682c214a91164449146486925218942a30df906a4478f31050c13e6e28c8e122837e490906a7bb90fa4478426146800a18183ad049c13e6e28c8e2e28eea0a89b8e0499b4612291722f491fd049cc0a04f9b8a05081e60e181266a34387087840e4e4414304f9b8a0df924243e93866a3814213c9f990dfc13e6e2819a79a8f6e19b42a33238b8a1259f1e48b923247e90fa486911e4e18cea1479a8e21581e6aa740a74dd813e05a80a611e41972e98599029c04e4dd813e6e29b922a680a60659b8e0a89b86)) (q (ReplayFast.packedGroup 6 0xe790ee2d29d92351848a1219fae70b415b76a8b7a3768c8e0fb9c2e2f4923e17387aa2159ed29e1403300c853e013844a115819a87b810a08b933e004820500cc03214f804e066841218f805605640330b88032085853e112819a078403308580321368db2008a63214f844a06681d2103421714f804e112801100cc0160a58f5aa29900e3b385423b58ace2cc853e013844a04f819a0048bc65e98e1e0738fb6097943e00c82ca1009ed60f080cd081c13e0058e1e1a581cf0739e3e78e8dc673c41ff129831e1bf958d078e1ee0428405073d1ee73e8dbe3769cfd06cc66240140d301180d1060ca1a8bb416311f818504ed0263f04103066a1ee4c0a2a21f840ab4c0804f02a804d031da823769a7d013c04e00594cea738f223af9ff69d19e4e2f1404f005804e04ea10d013c16289d82960588ebe3b29e4e28c80160d1810a0458102031a2b23c88c560fe860209c899201340c728c8a260058f0a3a08fb61518fb20a2824a32b83ba3878992031416704282b5058c0162a1813a3c9415f0c79619055c1b200281b5053ccb67c3414772e9dd26b1816270f40ff72e9dd23739de1029cdd63789cb900bc0ce29e80ed005c29601580fe115819a3e9802e18f930287b801604183325778d2645395b6029961e05180da29ea64615341470158276868889654c4017066a1ee4c0805603f84563e38b32408902600587da58796162bc814e02c88ce4a281464cfa96e868414f066a1ee1f696164c087d658780fe1128faa3e38fae3e9802e56d87e6055860e3aa80da358899e58180328128f7228487f503fc0fe015853e05a819a3e38fae3e9802e03da1ee05d818217a81660539022057414f00b8fa606680fe05a805614f80f687b81763eb8f8e06085ea05987da1f9814d059e1ee18f80a61f6961e383814f15680d903fc0560538faa11e83820668fae3e9853e03f90224098a5a18f8af242f81661438a620cc87e658695b6208860e14c8eaaa978d62168874e44b8752484a4ea58241670ab80b2990928a15aa1a2586a1ee251a0ca1d340ff0668faa3eb8fa600b863e041815e0299056152863e04190be03f863e0418af20cc8f4e5878a623a9816648192be2cd98163f6416705986760578c2a84480da62f829103fcaf20cca64257780fe87b8902a4e855d057c63e041833245995dd055cfa62769289053cfa6097853e2768147066827603640170669022409801504ac93a0a040db2088056098406f086800e1d3406304b81a9005d05a3eb8fa6005aa5e1ce905602c81e67b382be00b8056990800e1a1913a4be92f656d8af2298860e3aa8d621d38f7291d810e212960e117828e8f68b363038e56481919e0f58dbe3768cce68490760374017015a6ee990928a15a827644e87e68688946153a3ba1d3401300b819a01b80627dfa1ee00580da4c0840a2e880121f680ce2088e960be89a638e84366cb40170a580623e5813e00b806e7df840a3ed8016a768031036c02e01b8296018819a7df93021028f963ed813e87b87da004810a283a27600c8a120338ade20882faa2b82ae9bca3ba7d5a83e0368479049c13e11e4063066a1ee01b802e2f1824e0a5813e0f78e4a3ef8b120a2806204a82860ab829a5d98b662d78b520f6847a111a8ae0498c7a25f9bf903dc2f610e40db0669d1e0628852a8da3c6160a84a4c080cf09f87cd01bc02e5b3819a01b8ba239085423a5a0d24c0406f00b97a5013c1ce01385560cb402f01b802e3909ed900bc19a19b806e00b812a0ad806e00b814606680ce150876e2d780da31b8b6a4c040db40987da18e80da0994033053803100bc19a87b802e03d853d00bc19a00b930100cc56211e402f066802e0788f8e3eb8faa01b81460338156385803241541578a8a84609383de05585d22d9810a11e8236a2b8cd9055c24e7d983de767970a11e8b66a2b844500cceda2cc810a0aba17a0ff8bee1798c6e00ca8c2057937e6bf40f701b81460668bb26cb83de036406f051802e06680ce0a58faa3e98fae3e3841e08180f611e806e053815640981fe87b8252085a78201b85c6278421718b85c617f8e4e2fb84f507fc29605590263808e163e3802e3e9841e0818fae03d8faa11e814e4e9819a0338c6630d81fe791a9a213d8e4e28e862e86c8596119804e015855612584f26f841ff05582964098fa603d802e3ea8f8e3eb819a11e841e081814e01b93a618482464c0810a89d83c9055c2963e3802e3e9841e0818fae03d8faa11e93a6051819a033815614f838aa85a87a31b82ce2fb83fd055c2064e981260e29301049cc7231f815e07f40f700b82963e98f8e3eb814606680ce04990560558e4e03d82de08584f50b7cc362fb85f2094c4fe16540f70558e4e4e986de09484f62fb80f6a3a9301094c42e1b8415705586de18b842e79d4157081821618b8155085c20610782524e941270a58fa600b820610793a63e38fae051819a0339026049825214b41278158126115820610793a6) (ReplayFast.packedGroup 6 0x2da897e29c89c606682560e48e222ff8539048c00a02a8bee0568c5e0488d1606686fa1534123014811208f40af01482a20024063000805200280aa02b806277480d70008186213823502bc002049897e7b48475018c002302800a02a80626b19392388406386d805300080d672e806277882266b184ae0668036000800a03580aa25f80ae08a84760488066049805276f82266b1819a0619cba134842a76c803a1bf831e0a9855a14240d7000806238880d6a7a8475035c00200280ae02a806238896c61218bee7719de272e8dba079821e6b188ba03584b276c86fe0c785227498155035c0026b184867789cba71f9f8207c9711018c00272e800a02b80aa049939298c9ac613b84da3629db2061822a771831e1bf819a583960a2429139002c0020498dba0799c3e0359a2a0029dbe95b9dd272e8062087819d018c0020499c3e0359a2a0029dbe95b80523889dd272e8bd236e81e6061a5c24cf9ac5014c00208aa5d211d400b0009c3e002800277480d668a80aa0499cba0149ac6087822669c9dc6219819a01596e1014c0022e08bd20359a2a36e81e6025849e92a9da64ed90f243d86ee42891fa30887b6771822a69c800e018400b0009c3e0359a2a36e81e60029bbe72e84760879ac6127a62e0dd400b000811270f80d668a8dba0799cba0029a72087844e6b184b671f81f274d8519002c0027718dba21980520408e0277884a27bf851e00287ee44540d700080aa0498dba079813e03587aa0509dbe7b4815a77487c67719cba11d8222067e5c66b1415b00081267b4aa6611d41430008dba07983a21ee9dd20449dc504fc002012804676f90ee6ef40d7000809202a8dba07980d642091fa04f9dd20e8a4a27569dbe6ef8b7e020a7ea779413f00081e677a80023809de20509cb902ac00202a81f205641130008e1677a40ab00080aa0619a7272e8dba066811268a83ee0fe9c3e774811e6b1872a07c813d044c0020e3821272e812636e81e6067852a445923641e9d7206c9dd20449de906cc18e0378622309419f000821272e81260799d72000838e36e861a1879dea0449dd2063939502ac00207c80a9051c49205140ab0008126056819e71f9cba36e81e614a911641e80aa31983fa0fcaa6668a9c3e75c9dbe122809201284aaa3d40ab0009cba36e81e614a911641e9236056838e01c812677480aa68a818e30980de1889d71063c0021ea87c21dc9dbd02ac00208a821e0fb80a9056c00272e8dba0799bbe0569dd22e19efa0119a2a042853d05cc1f6778415b00084766ef9cba0498dba0798c4e319a25e76f8b9a4c74147149a5fa7ff413f0009cba36e81e614a911648d8212049818e1d89dbe04f8e1638282267749de268a87c22b2413f0009a72771824221983fa60787b6774412700086ce0009cba14f80020af897a7719dea36e81e61c7810a68a811277487c6037907e4468361044c00236e8e020fc9de275c9c3e94384a20248606a3d41030009de9036c65a06c40c71c2869102ac146771409f01fa3a9017c00211d40170008185004ca7a92785e9000c19a02a819a015803228580320048462015819a0ad80022bc8a624c0833209089022cd920630aa1120368a7a000a106118819a0ad80160a595de2c48292933a64604495b63799a16563404f8bc95b500cc056066a641004c012066800210387e1000c2b60668002040803201780160628176184824a0938bc64c082c6394804e043825a1f6874e03697ce44e403311880030008032005990a6439a5269a809e019a9ea6969a7e04f9a82031812669383ee9fa841a3c898c9049cb7a323848a2f4821a79f85ce99d842241a91fa20c82fe33991722c091e9000c00205a809f00c8125000c2e205a813ea7a80ca00c80160fb815a0739c8665399527229c626ff8b7a3768bd2082870a14a91164449236417908a3078c221838eee3b9a192000800a027878605c91de21a886e91141cf05a815a0fb813ea7a801608181ce73c9c0e73e8bd232381d22de81e233a924a075923630887aaa3f830a6bc41cf36e83ee0058206703a9ea73c8bd2066813e73e81ce8758dd66aa9ce608988da0d0898d081c16a056a9ea005819a04f8206122820e1c282163768de278b820a145910e4879ace089a1ed085c48a04f81320059e3a323a5a5083c206122813e04c816a056a9ea005820e78e8bd208684262cf8215086d10243e905e44383b21818519085cbd2015851a4c29116183923645c420f081848a05a815a0fba9ea00581d2700910244290fa417906a443851a18183b22ce81e296f420704f816a05683eea7a80167149c563768b7a32381d20788cea41a820d075c01607541e3323885621a9ed297487aa7899c4e48f9ce5075d24a41a923644781d673ca86245c9c0d074e9ea00583ee0749cd67859c4a2de9c02122910243e923644391721878519074c19a32381322e3805221b8cea493909298a415b00c801672c9c7a04f847a76a8066a7a9da2376815a))) (q (q (ReplayFast.packedGroup 6 0x24c00266e408b0009c8101dc00269d40730009dcd01bc00277740630009c45016c00268b40530009df5012c0026b240470009cc1010cf6668c402f00093860cd910268b905e0fb83fa34f40230008139004c2a60b6400f00082b9002c19a87b8042002800e0ff800200480420089de272e806208a8dd2771400f000800e6b18022778800a70f84ca43a90fe0129f8271f4013000800a0119c3d002c19a000802e004800e6b19cba0089de212b800a07c978900bc0020039ac60149a2a010801272e802277884ae03f83f20ae847675c814a06681f20b094d28a8802e0a682b1014c00201080220fd80fe018404711d804a061404300080120039ac672e80225499de1004c00272e800e6b180420ae819a016801270f84d276c86fe0c79531004c0020109bbe11d80227789cba0148dd2771822a68a80460798011016c002010802201484767789cba3749dc608a83fe0009bbe0ef9d729da82b2161aaba6c8405301080520009bbe0189a2a011800e6b1808e72e802277884ae0798059018c00a0428319016c0c675c40530029729010c00200380220109c3e140804b000800e6b19cba0089de212b84ca7bb910e1139a7207c9f2d010c00272e800a01281861349db2010805206686fe5bb4053012800e20440430009a720039ac672e802277884ae00281e637480fe77183f233c87aa2039a2a01081e9012c002008804a03f80020089de272e800e6b181e6113a60a71f404b00080720089de272e800a66a99b20db83f22ea8bee31d819a05d8a7e0408f0e7d1943e1718dd21fa9dc5008c00200299aa66c802270f8052012811a0fc84da17b8185012c0027748002014802270f8bfa72e800e6b1800a0168186012822a95e9dc613b8de20669db21bf815d012c002014800a0089c3e016800e6b19c7e04d9cba12481e666999ae68a823e023804a01884ee76c86fe0c781aa426909e41e90ce066960e54c83be75c95b60b085be17080de0dc87ca1ec8af228240630009cba014800a0089c3e0169c7e68a800e08f804a6b18dae77a819a3ff81fe76c404b000800e6b1808e04d849207988b625a896206b9ed24269dbe41e804a3d2405b2fe84da200843e95ea889014c0020089c3e0ae8476052848e1368445008c00272e800e6b180220149bbe0ae847606280622ab80460169a2a95b9dbd018c0021bf9dea76c84e20534053000800e6b19cba12781e6014822e1139c7e487910e07c8515014e9ea008404341f911a1ff4023000800e6b19cba1278096774a4aa43c90a2079802271f813606b88b62f49b1606182ba01c9eee443907e43a90fe002817a76c804208a9a2a77a8ffe0628516109833a32180de3688b4a06340430009cba0039ac600281e601440230009cba0039ac6774800a079802268a804208a80537718b263788415010c00272e800e6b1a4aa43c90a2127809600281e669c812e07b81aa22d831e76c84e236b8ffe77a402300080ca72e800e6b1a4aa43a90d608b80221bf9db2138843e7339bbd008c0020039ac692a9eee443849e985400f000800a0799cba00382260889a2a06181020088b228fb88da2008bca76c9c3e1bf809212683b5008c002003822668a822269c8042061847672e800a07999aa66c9de201480fe0089c3e004c4ea00440231358119004c0921288809003c002003819a7719cba002868a37480a67789dd22f88ba60048c7620f81be071853e8a880ce0274013000800e771800a066868a0299dd2201824206280020039dc60028102066868a0299dd2201824272e8dd277880224158ff24168002002819a1a280a67748ba601da5523f38fa27a49f1629c853e00482d9008c002066a56e31a9a2a11b9d7207c872e9b8400f000802277180520299dd272e8dd27788102066800a66a8062415905a7b38ff276c86fe990800e212807a2aeaad5018cc6a1f840230009dc601480a67749cba3749de276f8102066800a66a99b202e883e071853e0088f1a3c38a4607c82a604a84baa5f9835008c02201b40530028695008c00200287ba1ed9a2a774821e31f83fa11d400b0009cba000805268a802276f808a77187ba018804a00280aa07980ae6b180be02d9de902fc00268a808e76f9dc61ee804a36e881a388a6327ff848613b84da361907276c9c7e5c0909604d81461a781a902dc0020238dba38096c6778848622e9ffe41c908241f9096470911a06d89560d2852502bc002022805200280aa4e48e22035884e17b82b9022c0020089dbe0149a2a02a81e625f811277a9dd238287c22e09cba77896fa987923a41f819a0da80dd018c0020089dbe0149a2a00280b66b180ae0449dea7748e0a05c9cb9008c0020149a2a0489dd2018800a02a812607999aa66c9d7204f802202280c202f814277181560349bbd055ded289f81827d441430009d72018805268a80aa25fa912066855a993a6e104fc07604fa6ae0f98e222d2897e1dc413f000807643b82ba052803a17184727a498aa7c58316) (ReplayFast.packedGroup 6 0x3fc69606780fe058804d067c06e298839a027804e067920a479a95d067c39a2bb869614f819a006a58a0369faa056419b043874903dc19a03d418f06686bd061c19a1b0418306682c5057c19a13740370668035052c19a2fd413b066845d04dc19a44e4133066884904bc19a110412b0668d29048c19a349411f0669305046c19a4be410306692f503ac19a5ba40df0669835036c19a58340d7066983d034c19a61140cb066904d030c19a41440af066905502ac19a585409f06695b5026c19a584409306695dd023c19a589408b066948901ec19a1b94073066985500bc19a5ed40073a98e5e2be8f3a9d6a231000c19a4c082b6000903a0c980ba39f800600b805e0e7947272b40030c9903a31880021914067350a5b1013c19a011930287b913a003804e0b88072006807a5848a7a99195b6022868a4098066349408b2c48a7a00681da482892e022830600c408b042a1068a8a59e07e814901ec2768734073066a1ee4c082e20428046003804e2a0a3ba56d80721a2807a02387e60229611023c10a8a8a2761a3408b0668b1244e8af200c9056298860e3aa8f5a93aa5420a392063948c0a467aaee02fa1861ce8cc60f5960d01cc19a8ee8a82042a27a25f9ee21f9846e1e5a11e0339611013c06e01c808a0b8819a44e8032298a1ee4c08046023801a159916a29e920a99191e6398804d023c19a87b9302042897e319a15d022c19a01ca1ee4c0808a006810e317a276491868e0b8408b066806e01c93020088d2644ea1ee011916a19892067fe916e3948a1e0b84073066806e44ea1ee4c080461a29052416945e01c808a1e8801a5778a5e5c5408b06680465838ec22cc868201b913a87b9302024819a011882e1a0806e44e8b06022887a46992aa023408b0668b1e0c4808a5774093066882e2c1919a480929a0f5887a86981da1ce816a0c496120068f76a33810e394822e8419f72277810209f8039023d34a016408b402879901fc19a40880760429e720a98a8647ca646011903a1a2833234a86c23ae807e60f865207280fa17d407f63181a21944077066a60501cc19a04a893a24387a260f4067453805b066aaa9011c19a2289835003c19a003864e2fd819a003864e42f400f0118b0621580660cc8076006800e29e805a00ca59e3a0a06a01fa32602e405b06681da481919e48091ae24b80720b8810a99180a201695b625b860e583828e1f091b901dc19a2158a8204380a225f8072242960e2598f721e38c4a176a2de2058122900400f0038821019c19a01181065858b5600c802259f80a2611800e012c10e0064047066806e198806601181060088cc9011c19a019806e1988b060cc8046589802200c8a623988052a0ba302012a7fa076960e00685de2e88f71012c19a39892067fea48e577404706683321988b062db8f3a5848a7a011804a006897e01c890a583a3be0b8404b06686620168f3a4be92f60248b0624b8a5e0768072480920625b91ae4679ffa5838f7e3dea4ee8b197ae46e8cd23388e5a0bc82ee356808e1d0404706680ca043801a24b8a5e07680724809206482896e089822a46b9ffa463960e01280760118f7e8b18632026406f066a66d019c0ea028810a0b84063245a399010cf3a0a7a30e3ae877d00fc19a0c98d86a2c9fda037a4420108ed62ac80d213d842e13e401b015819a1d6801900bc96e40e8326051a0f9006c19a0d7400f1ea88561cf80d603040070b8819a31880060038e1e35f8d7204680d9003c19a00183260364007318801a36e8ee202a804601b800e19286b61aaa2c200b808a00180ae35f9a8a1c682865e9809e0e1859e01440072e19f2248b923243e90d694a800686a402f2e19f9e01d9c9e47d90e201891fa1369f2202b400f01b80aa2e1804636e800e38784da13980624ed8049006cdba00f801a3878e2e35f8d720468066005811e0e386428b080ea011800a022830200b8222012411f00f8dba0068e1e35f8d72046806604d8f21019c19a11384da13980da011806e01d80620478049006c19a00f8c6230b813a9d1a9e610b801a04680da04b403f06683263b8864a06080daa0e806600f90ee114846a36e804601d808a030805a04c820214f82be0578dfa38480ae01ca52a2199085057c05a01b815e4e54183066a2c24c040eb06680d9008c02240b8ec26f798b235aa2aa3c98c6237e80e9008c9a2008902e29d8a86066828603694ee02740230c99bb200841630668b55000c002058417b00083cd05cc0020df415f0008a95056c0021c040eb00080e9055c002185414f0008511052c0020d440270008025051c00219c40a300080a1050c00269b413f000875504ec0021d14137000873504bc00216341270008725048c002725411b000856d044c0020eb410300086d103fc00280140df00085d5035c0021da40d3000a385031c00270c40c30009dc102fc0023f340bb0008fc102dc00277240af0009df102ac0026f140a70009971027c0026ca40970009d05)) (q (ReplayFast.packedGroup 6 0x9ee8b9e7e2406b01e805600b866200780060bd85323d1934a150929a029914a24182e603586768ce405b00d809e00ec00600098b20ea4037015803629e833202640370cc882202e80134de80060248036059805a01a803a033801101ac0924de842a0444037841806a06b803600e40bf2f0802100fd02600f401b00680bd030c09207740bf02480ad01ec07a0cc814901ac06a06b40b70599e7102bc2420ad40ab08e82b5028c23e0ad401b00682b5003c00e0ad404b01282b5024c18a0ad408b25e82b5021c9620ad407707282b501ac1c20ad405b03982b500dc1ba0ad40070018035008c7aa1dd401b25d8019003c96a0064007001805601a80aa00383560228a7a00882b5001c006015806a20880aa293806e4a38059001c07601a800603b819d01dc056013806b0ad800e14f82ae0e68032a9482e1019c1061938149018c96e0ad40070ad806602e806601580061a583322488af2003853e0ab806201b806a006a58a4818c2a0b8a6468a8aa5229e825e4a2811e8fc406b0ab810e2a0808686382d64a28032097973d018c53e22d8006121806214d826e01a800e3d6817a1a980b23a580bd018c0061a580662488af2355809214f8076062801a01881a2a9282e1024c0ba019406b01980061a5892235588b61218dae01a801a02e807725d818a45080b501ac0061a580660cc812222d848636b805604681022488af23559b1e1e0a58a01883c688792023ad8eae46ba00e239a4a620d84a61338df23059222492806a0309cfd01acf6e33b4067027800e14f8a86008e6460b84007015800600880fa02a40230018dba0158022071400703a80762bc8006006a58a480a00e46b89161e088b635788ca2399f7a0698a9e04e806625e806901dc05601d80a9001c092001806e000809f00c816204d409301583560cc808a1e280b901ac4a612f84c67389c5e36d9c09001c05602b80064a2833e3ce8d5e0cc89ee04e808614f400703a800601a8a4e0cf406b3178a7e3ce8d5e0039292394806a3f886c61ac807b015809101acb0a4af8c2a7fe89ba0c38191001cd5e3db80320328a563978ea653080064b08cc6479a26ea35400f003805604282b601a82b60b880a214f87d20e9807901ac03203f80f20278eaa0428af2028806a14fa406048a1f6887813a066801901ec0a203c810a2bc809e01a853e121802201ea4060488eba37ba21e04e801a55b882606280c5042c13603cc2ea07380a2015833201a86ba069829e0c890ca4b380f203e807103ccd5e3f940a3003869501ac00e1a580a2006806a14f95c60b840a302880ea003805603c80aa19f80fb00881d503cc0a203a800e01586960cc82b606780fe0de803103ac05602b40a31ea80a203a40ef1c182b503ac056121800e1a5804e05682b5028c00e1a583323f580770ea8002075406b06d8332067400f01d833201580ea14f806a01d829e0ba86ba0038056037a23e06d82b6121810a05880322a1875d003c06a01d800e121816200c80a20cc853e0ad80ee8a8aa520a980fa0a240ef01580e9031c88a03140a3058803205e806e02883323948b0a1ae82ea4f98149028c16200c86ba0a78dba812833203b853ea5c93362c3827a0ad866a22680a103bc01a0ba8dba01581b604b9e85028e97209e93361d9927629d8b3220e896217d81be08c8d8e042819619e407f2c586a606c407714f813601d8a6206a8af201a807e2408b3648291e60ad8976006860e03c407f06a82e20ad810a062824101dc2e200381aa00c82b62cc848614faa528a8810a28a82aa0a9817e19480fa090801e16a869a028400f01a80560038122013805604d973a4b292120d5808a0ad8af281f801a0438a8236e88560218976063a1a605b8131003c48601e806a01582ea0a786ba00380765ce92ca43181620cc853e0ad832200c81a206981b620e896223c8a3ea9480e901dc05601d400f01580761ae8dba1218d520cc818214f82b600380c200a9e0e7828da6968400f058803201582e201f800d01ac12a0cc809d009c53e009806a0b440a3005826a06b406b89f80822f0a5520a49ed229c80ee89f80ce7a480822f0a5520a49ed229c80267a28a3601a80a206b81523be40a389d9f723d88f5a3d7859285789020ada18625f80a101ae27e03381760ad402701a853e0098bc289f9ed295481160a4402714f806a009814686f402714f8026a95814704582e1009c53e01a81460438025051c06a1dc8b5205540bb01581d101bc05601b4003000903a0c980ba0b8aad208a853e13081f902ec2e202e8b160c9903a31883d238b814626191760c040bb40e80ba39f8172191830102ed03a0c980b902bc076048409f015809d028c69600c80ae0e680a204e813601381220678aea29886f23a9834d075c16200c41d30cc804d073c33204a41c703f803106fc5f623d41b701580d502fcb1602f41b33d680bd06bc22e0ad41ab015804d067c05603640ff03f853e2ec86960cc804e25e86ae056818a3f4a8dd) (ReplayFast.packedGroup 4 0x82aa30e4af878247880d620a8062010400300881360038056008801e037801601c853e001816200c80021a58036863802600b807663780d500dc53e00ac1660b840270038056008801e037816200c80021a58932004873e005807214f8afe86381ae00b818605a8eba21d87f9003c056008801e037801601c853e004800604d816200c804a000869600380d60388079003c07600380a1007c53e00686a60158016008807214f80122bf89ae2658092007807a01786960bd8f4e93880922c586a603088ae240808620a85060354023005853e0048afe26b89960158b1e0cc80ba02386a62c5809201e80f60178f4e0078696006a07e480915e20a88ae35980bd006c04a006401f1a98092017801e0228bc202080ae0088049005c53e001803e1a5802600c802a02e86a601f813e024801601781262ef852e05781ae02a81660128c82a198c1a68e814100ac09e009c00614fa29e40891b5007c08a030401314f805600d80d2016806600480b259f802e0078e7a00c860e01e85421938532025401f29e807eabb80260534013019800a29e8011002c06e198802a002801e00c857ea0a8e62014401f015806e198802a002a80e037801e1a580063b0806a1b59792))))) (q (ReplayFast.packedGroup 3 0x806e14f800e0cc803a0cf801a002401300c8162003c00614f8056006804d001c012294800201b8006015800e0688076005803200780d60d989b600e91c62a7869646b8575007c0060038076000806e0048afe0158332036a58a4818c2a0d94017001800e01d81a2000806e0048afe015816204d80da962920248191ae30a9ffa419a5ad003c056003804614f809200a81ad003c85602e800201b8012001805604d816200c800e01c98b21a5887e3d18079003c53e04d816200c82ea0048a52000806e2bf89960158f3a21f869600382ae02d82e1003cf3a3f58b2a00b8186) (ReplayFast.packedGroup 0 0x48006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z625:=zu 12 0 [13,8,44] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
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
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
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
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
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
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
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
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  intro h14 h16 h20 h22 h26 h64 h78 h79 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u90 := (R u26 (m.sepC 25 (by decide)) 26)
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
  have good : Claims4 f s30213 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 62 1 [60,58,30] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u20 20) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1877,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z181,(zb 20 2 (by decide)),Z181,Z181⟩,⟨(R Z1197 u88 88),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,(zp true [55,59,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2769,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z365,(zb 47 0 (by decide)),Z365,Z365⟩,⟨(R Z1411 u92 92),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2871,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u16 Z1637 16),(R (zp true [19,35,62] [] 0 0 (by decide)) u20 20),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 63 1 [61,55,31] (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨bk109.1.1.2.1.2,(zp true [31,38,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2664,(zp false [18,29,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 26 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (zp true [14,19,41] [] 0 0 (by decide)) u20 20) u79 79),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2065,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2065,Z2065⟩,⟨Z2785,(zp false [24,30,54] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 53 0 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u26 Z1520 26),(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1744,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),Z1744,Z1744⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,bk45.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 3 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1147 u88 88),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1972,Z1972⟩,⟨Z2680,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨Z285,(zb 33 5 (by decide)),Z285,Z285⟩,⟨(R u26 Z1320 26),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2096 u112 112),(zp false [24,57] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2821,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zb 59 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1575,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z1575,Z1575⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z883,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z883,Z883⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1164,(R (zp true [11,19,59] [] 0 0 (by decide)) u20 20),Z1164,Z1164⟩,⟨Z2017,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2731,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z332,(zb 39 5 (by decide)),Z332,Z332⟩,⟨Z1367,(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),Z1367,Z1367⟩,⟨Z2197,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,⟨Z2843,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z582 16),(zb 62 2 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R (zp true [19,22,55] [] 0 0 (by decide)) u20 20),Z1591,Z1591⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z968,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u20 20) u79 79),Z968,Z968⟩,⟨Z1853,(zp true [26,31,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zl 62 1 [63,60,58,46,30] (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1042,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1042,Z1042⟩,⟨Z1884,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1884,Z1884⟩,⟨Z2639,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2639,Z2639⟩⟩,⟨⟨Z186,(zb 23 1 (by decide)),Z186,Z186⟩,⟨Z1211,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1211,Z1211⟩,⟨Z2053,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z2053,Z2053⟩,⟨Z2773,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z370 16),(zb 47 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1420,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1420,Z1420⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2878,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (zp true [14,47] [16] 0 0 (by decide)) u79 79) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1655,(R (zp true [19,38,62] [] 0 0 (by decide)) u20 20),Z1655,Z1655⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1128,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨Z1939,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨Z2668,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z2668,Z2668⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 28 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1308 26),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u20 20) u79 79),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2069,(R (zp false [20,63] [46] 0 0 (by decide)) u64 64),Z2069,Z2069⟩,⟨Z2796,(zp false [24,39,57] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 53 5 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1526 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1768,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,bk45.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 5 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1151,(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),Z1151,Z1151⟩,⟨Z1983,(zp true [37,38,55] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 35 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1324 26),(R (zp true [14,22,35] [] 0 0 (by decide)) u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2101 u112 112),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2828,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z512,(m.conC 0 (by decide)),Z512,Z512⟩,⟨Z1579,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Z1579,Z1579⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp true [41,62] [32] 0 1 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Z163,(zb 17 0 (by decide)),Z163,Z163⟩,⟨Z1185,(zp true [11,22,31] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2028,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2028,Z2028⟩,⟨Z2742,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z348 u79 79),(zb 41 3 (by decide)),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1381,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1381,Z1381⟩,⟨Z2202,(zp false [30,57] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2850,(zp false [29,51,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,14] [32] 0 1 (by decide)) u79 79),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1607,(R (zp true [19,26,59] [] 0 0 (by decide)) u20 20),Z1607,Z1607⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z980,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z980,Z980⟩,⟨Z1859,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [62,61,59] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1888,(zp true [31,35,38] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2651 u20 20),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z191,(zb 25 0 (by decide)),Z191,Z191⟩,⟨(R Z1225 u22 22),(R (R (R (zp true [14,19,21] [] 0 0 (by decide)) u20 20) u22 22) u79 79),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2057,(zp false [17,24] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2777,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z383,(zb 48 2 (by decide)),Z383,Z383⟩,⟨(R u26 Z1429 26),(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2889 u88 88),(zp false [39,51,54] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),Z750,Z750⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u20 20) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 0 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1138,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1138,Z1138⟩,⟨Z1955,(zp true [35,37,38] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2672,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2672,Z2672⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 31 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1312 26),(R (R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u79 79) u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2079,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2079,Z2079⟩,⟨Z2809,(zp false [24,54,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u14 Z466 14),(zb 55 0 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u26 (R u14 Z1538 14) 26),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u26 (zu 57 0 [59,61,25] (by decide)) 26)⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(zp true [31,55] [16] 0 0 (by decide)),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1774,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 6 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1155,(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),Z1155,Z1155⟩,⟨Z1991,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1991,Z1991⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z300,(zb 37 2 (by decide)),Z300,Z300⟩,⟨(R u26 Z1328 26),(R (zp true [14,22,55] [] 0 0 (by decide)) u79 79),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,39] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2834,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(m.conC 7 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1583,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1583,Z1583⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨bk107.1.2.1.1.1,(zp true [22,59,61] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 17 5 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1189,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z2035,(zp true [41,59,61] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2751,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z352 u79 79),(zb 42 1 (by decide)),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1385,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),Z1385,Z1385⟩,⟨Z2206,(zp false [39,53] [40] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2859,(zp false [29,53,54] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1622 u79 79) u93 93),(R (zp true [19,31,37] [] 0 0 (by decide)) u20 20),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨Z2329,(zp false [9,17,30] [] 0 0 (by decide)),Z2329,Z2329⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z985 u81 81),(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1866,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zu 63 1 [62,59,31] (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1078,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z1078,Z1078⟩,⟨bk45.1.1.2.2.2.1,(zp true [31,37,38] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2660,(zp false [18,29,30] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u26 Z1255 26),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u20 20) u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,(zp false [17,30] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2781,(zp false [24,29,54] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R Z401 u80 80),(zb 51 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1489,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2893,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (zp true [19,37] [32] 0 1 (by decide)) u20 20),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 3 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1142 u88 88),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1964,(zp true [35,38,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2676,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2676,Z2676⟩⟩,⟨⟨(R Z270 u22 22),(m.conC 11 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1316 26),(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u79 79) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2087,(zp false [24,29] [40] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2817,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u14 Z477 14),(zb 55 4 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u16 Z802 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1780,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1780,Z1780⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 13 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1159,(R (zp true [11,19,31] [] 0 0 (by decide)) u20 20),Z1159,Z1159⟩,⟨Z1995,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1995,Z1995⟩,⟨bk113.2.2.1.2.2.2,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z324,(zb 38 1 (by decide)),Z324,Z324⟩,⟨Z1360,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),Z1360,Z1360⟩,⟨Z2176,(zp false [29,53] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2838,(zp false [29,30,53] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 5 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1587,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u20 20) u22 22) u112 112),Z1587,Z1587⟩,⟨bk109.1.2.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R Z958 u20 20),(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1847,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1847,Z1847⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 18 4 (by decide)),Z176,Z176⟩,⟨Z1193,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2044,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2044,Z2044⟩,⟨Z2762,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z359,(zb 44 1 (by decide)),Z359,Z359⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2865 u64 64),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u16 Z1628 16),(R (zp true [19,31,59] [] 0 0 (by decide)) u20 20),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z1019,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z1019,Z1019⟩,⟨Z1873,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 62 1 [60,54,30] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1038 u88 88),(R (zp true [7,19,59] [] 0 0 (by decide)) u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1879,Z1879⟩,⟨Z2626,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z183,(zb 20 4 (by decide)),Z183,Z183⟩,⟨(R Z1198 u88 88),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2050,Z2050⟩,⟨Z2770,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z366,(zb 47 1 (by decide)),Z366,Z366⟩,⟨(R u26 Z1414 26),(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,57] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2872,(zp false [30,53,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z679 14),(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u16 Z1639 16),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u20 20) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 63 1 [59,55,31] (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2665,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2665,Z2665⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 27 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u20 20) u79 79) u112 112),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2066,(zp false [18,39] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2786,(zp false [24,30,57] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u14 Z1522 14),(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2241 107),(zp false [5,17,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u16 Z786 16),(zp true [26,35] [32] 0 1 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1754,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(zp false [17,18,24] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨Z87,(zb 5 0 (by decide)),Z87,Z87⟩,⟨Z1148,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z1148,Z1148⟩,⟨Z1976,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1976,Z1976⟩,⟨Z2681,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨Z286,(zb 34 5 (by decide)),Z286,Z286⟩,⟨(R u26 Z1321 26),(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2097 u112 112),(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2822,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2822,Z2822⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zb 59 2 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1576,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1576,Z1576⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z139,(zb 14 4 (by decide)),Z139,Z139⟩,⟨Z1165,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1165,Z1165⟩,⟨Z2018,(zp true [38,55,59] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2734,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z333,(zb 41 0 (by decide)),Z333,Z333⟩,⟨Z1368,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z1368,Z1368⟩,⟨Z2198,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2198,Z2198⟩,⟨Z2844,(zp false [29,39,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z589,(zb 62 3 (by decide)),Z589,Z589⟩,⟨Z1592,(R (zp true [19,22,62] [] 0 0 (by decide)) u20 20),Z1592,Z1592⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z970,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u22 22) u79 79),Z970,Z970⟩,⟨Z1856,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨Z2574,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2574,Z2574⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zl 62 1 [63,60,54,46,30] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1056,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1056,Z1056⟩,⟨Z1885,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z1885,Z1885⟩,⟨Z2640,(zp false [18,24,30] [] 0 0 (by decide)),Z2640,Z2640⟩⟩,⟨⟨Z187,(zb 23 2 (by decide)),Z187,Z187⟩,⟨(R (R Z1222 u20 20) u22 22),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2054,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2054,Z2054⟩,⟨Z2774,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z372,(m.conC 10 (by decide)),Z372,Z372⟩,⟨Z1423,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u79 79) u112 112),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2883,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u14 Z688 14),(R (R (zp true [14,47] [32] 0 0 (by decide)) u79 79) u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u20 20) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1129,(zp true [7,37,55] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1943,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨Z2669,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 28 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1309 26),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u20 20) u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2074,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2074,Z2074⟩,⟨Z2797,(zp false [24,51,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 54 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u14 Z1529 14),(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u26 (zu 57 0 [56,59,25] (by decide)) 26)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1769,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),Z1769,Z1769⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,bk45.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 6 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1152,(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),Z1152,Z1152⟩,⟨Z1985,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1985,Z1985⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 35 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1325 26),(R (zp true [14,22,37] [] 0 0 (by decide)) u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2830,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1580,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),Z1580,Z1580⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,17,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 17 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1186,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z2029,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z2029,Z2029⟩,⟨Z2745,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z349,(zb 41 4 (by decide)),Z349,Z349⟩,⟨Z1382,(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),Z1382,Z1382⟩,⟨Z2203,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z2852,(zp false [29,51,54] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,31] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1616,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u20 20) u93 93),Z1616,Z1616⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z982,(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),Z982,Z982⟩,⟨Z1862,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [62,61,55] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1065 u22 22),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1889,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1889,Z1889⟩,⟨(R Z2653 u20 20),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z192,(zb 25 1 (by decide)),Z192,Z192⟩,⟨(R Z1226 u20 20),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u20 20) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2058,(zp false [17,24] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨Z2778,(zp false [24,29,30] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z386,(zb 48 4 (by decide)),Z386,Z386⟩,⟨(R Z1438 u20 20),(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z2890 u88 88),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (zp true [14,61] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u20 20) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 0 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1139,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1139,Z1139⟩,⟨Z1956,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨Z2673,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩⟩,⟨⟨Z244,(zb 31 1 (by decide)),Z244,Z244⟩,⟨(R u26 Z1313 26),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2081,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z2081,Z2081⟩,⟨Z2810,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),(zb 55 2 (by decide)),(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨Z1560,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1560,Z1560⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u26 (zu 57 0 [59,49,25] (by decide)) 26)⟩,⟨⟨(R u16 Z795 16),(zp true [31,55] [32] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1775,(zp true [22,26,31] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1156,(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),Z1156,Z1156⟩,⟨Z1992,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1992,Z1992⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z320,(zb 37 3 (by decide)),Z320,Z320⟩,⟨(R u26 Z1330 26),(R (zp true [14,22,59] [] 0 0 (by decide)) u79 79),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,53] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2835,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 61 2 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1584,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z936,(zp true [55,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1833,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 18 0 (by decide)),Z172,Z172⟩,⟨Z1190,(zp true [11,26,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2038,(zp true [41,61,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2756 u22 22),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z353,(zb 42 2 (by decide)),Z353,Z353⟩,⟨Z1397,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2861 u64 64),(zp false [29,53,57] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [14,19] [32] 0 1 (by decide)) u20 20) u79 79),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1623 u79 79),(R (zp true [19,31,41] [] 0 0 (by decide)) u20 20),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨(R Z986 u81 81),(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1867,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1867,Z1867⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zu 63 1 [62,55,31] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z1089 u81 81) u93 93),(zp true [7,31,55] [] 0 0 (by decide)),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2661,(zp false [18,29,33] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1258 26),(R (R (zp true [14,19,35] [] 0 0 (by decide)) u20 20) u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2062,(zp false [17,30] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2782,(zp false [24,29,57] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R Z402 u88 88),(zb 51 2 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1490,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z1490,Z1490⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2916,(zp false [51,53,54] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [19,47] [32] 0 1 (by decide)) u20 20) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u93 93) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2456 u64 64),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 3 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1143 u88 88),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u20 20) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨Z2677,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z276,(zb 33 1 (by decide)),Z276,Z276⟩,⟨(R u26 Z1317 26),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2088,(zp false [24,30] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2818,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(zb 56 0 (by decide)),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1572,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z1572,Z1572⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1781,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1781,Z1781⟩,⟨Z2522,(zp false [17,24,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 14 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1160,(R (zp true [11,19,37] [] 0 0 (by decide)) u20 20),Z1160,Z1160⟩,⟨Z1996,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z325,(zb 38 3 (by decide)),Z325,Z325⟩,⟨Z1362,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨Z2177,(zp false [29,57] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2839,(zp false [29,30,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1588,(R (zp true [19,22,31] [] 0 0 (by decide)) u20 20),Z1588,Z1588⟩,⟨bk109.2.1.1.1.1,(zp false [6,24,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk43.2.2.2.2.2.2⟩,⟨⟨(R Z959 u20 20),(R (zp true [7,11,19] [] 0 0 (by decide)) u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1849,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨Z178,(zb 18 5 (by decide)),Z178,Z178⟩,⟨Z1194,(zp true [11,31,55] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2046,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2763,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z361 16),(zb 44 2 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1408 u92 92),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2866 u64 64),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [14,31] [16] 0 0 (by decide)) u79 79),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1630,(R (zp true [19,31,62] [] 0 0 (by decide)) u20 20),Z1630,Z1630⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z1025,(R (zp true [7,14,61] [] 0 0 (by decide)) u79 79),Z1025,Z1025⟩,⟨Z1874,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z1874,Z1874⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 62 1 [58,54,30] (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1880,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1880,Z1880⟩,⟨Z2628,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z184,(zb 20 5 (by decide)),Z184,Z184⟩,⟨(R Z1199 u88 88),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2051,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Z2051,Z2051⟩,⟨Z2771,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z367 16),(zb 47 2 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u26 Z1416 26),(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2225 43),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u16 Z1642 16),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u20 20) u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1126,(zp true [7,35,55] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2666,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 28 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u20 20) u79 79),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2067,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z2067,Z2067⟩,⟨Z2787,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 53 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1523,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),Z1523,Z1523⟩,⟨Z2242,(zp false [5,18,30] [] 0 0 (by decide)),Z2242,Z2242⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u16 Z787 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1755,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Z1755,Z1755⟩,⟨bk113.1.1.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,bk45.2.2.2.2.2.2⟩⟩,⟨⟨⟨Z88,(zb 5 1 (by decide)),Z88,Z88⟩,⟨Z1149,(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),Z1149,Z1149⟩,⟨Z1981,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z289,(zb 35 0 (by decide)),Z289,Z289⟩,⟨(R u26 Z1322 26),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2099 u112 112),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2823,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2823,Z2823⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(m.conC 8 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1577,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1577,Z1577⟩,⟨(R Z2294 u112 112),(zp false [6,9,57] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z921,(zp true [41,59] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1807,(zp true [22,31,55] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 14 5 (by decide)),Z141,Z141⟩,⟨Z1167,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1167,Z1167⟩,⟨Z2020,(zp true [38,59,61] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2736,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z336,(zb 41 1 (by decide)),Z336,Z336⟩,⟨Z1369,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z1369,Z1369⟩,⟨Z2200,(zp false [30,39] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z2846,(zp false [29,39,54] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z593,(zb 62 4 (by decide)),Z593,Z593⟩,⟨Z1603,(R (zp true [19,26,31] [] 0 0 (by decide)) u20 20),Z1603,Z1603⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z971,(R (zp true [7,14,22] [] 0 0 (by decide)) u79 79),Z971,Z971⟩,⟨Z1857,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1857,Z1857⟩,⟨Z2575,(zp false [17,30,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zl 62 1 [63,58,54,46,30] (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1057,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1057,Z1057⟩,⟨Z1886,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z1886,Z1886⟩,⟨Z2645,(zp false [18,24,57] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z188,(zb 23 4 (by decide)),Z188,Z188⟩,⟨(R (R Z1223 u20 20) u22 22),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2055,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2055,Z2055⟩,⟨Z2775,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z373 16),(zb 48 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u26 Z1425 26),(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2887,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u14 Z696 14),(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u20 20) u112 112),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [9,29,30] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 59 1 [63,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1130,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z1949,(zp true [31,55,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2670,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 28 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1310 26),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z2076,Z2076⟩,⟨Z2804,(zp false [24,53,57] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z455,(m.conC 3 (by decide)),Z455,Z455⟩,⟨(R u26 (R u14 Z1531 14) 26),(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u26 (zu 57 0 [56,61,25] (by decide)) 26)⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1771,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1771,Z1771⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 6 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1153,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Z1153,Z1153⟩,⟨Z1988,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1988,Z1988⟩,⟨bk49.2.1.2.2.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z296,(zb 37 0 (by decide)),Z296,Z296⟩,⟨(R u26 Z1326 26),(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2831,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 61 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1581,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1581,Z1581⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R Z932 u81 81),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zu 61 1 [60,53,29] (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 17 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1187,(zp true [11,26,31] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2032,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2032,Z2032⟩,⟨Z2746,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R Z350 u79 79),(zb 41 5 (by decide)),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1383,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1383,Z1383⟩,⟨Z2204,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2204,Z2204⟩,⟨Z2853,(zp false [29,51,57] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1619 u79 79) u93 93),(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u20 20) u93 93) u112 112),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z983 u81 81),(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1863,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [62,61,31] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1071,(zp true [7,31,35] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1890,(zp true [31,35,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2654 u20 20),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z193,(zb 25 2 (by decide)),Z193,Z193⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R (zp true [14,19,26] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2059,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2059,Z2059⟩,⟨Z2779,(zp false [24,29,39] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z392,(zb 48 5 (by decide)),Z392,Z392⟩,⟨Z1487,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1487,Z1487⟩,⟨bk107.1.2.2.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2891 u88 88),(zp false [39,53,54] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,55,62] [] 0 0 (by decide)) u20 20),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1140,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1140,Z1140⟩,⟨Z1959,(zp true [35,37,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2674,(zp false [20,24,29] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z247,(zb 31 2 (by decide)),Z247,Z247⟩,⟨(R u26 Z1314 26),(R (R (zp true [14,21,35] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2082,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2082,Z2082⟩,⟨Z2815,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z475 26),(zb 55 3 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨(R u16 Z796 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1778,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 13 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1157,(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),Z1157,Z1157⟩,⟨Z1993,(zp true [37,55,59] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z321,(zb 37 4 (by decide)),Z321,Z321⟩,⟨(R u26 Z1332 26),(R (zp true [14,22,61] [] 0 0 (by decide)) u79 79),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2836,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 61 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1585,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1585,Z1585⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z954,(zp true [59,61] [32] 0 1 (by decide)),Z954,Z954⟩,⟨Z1837,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 18 1 (by decide)),Z173,Z173⟩,⟨Z1191,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1191,Z1191⟩,⟨Z2041,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z2041,Z2041⟩,⟨(R Z2757 u22 22),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z354,(zb 42 4 (by decide)),Z354,Z354⟩,⟨Z1400,(R (R (zp true [14,28,38] [] 0 0 (by decide)) u79 79) u93 93),Z1400,Z1400⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z2862 u64 64),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1624 u79 79) u93 93),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u20 20) u112 112),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u79 79) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zu 63 1 [61,59,55] (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1090 u81 81) u93 93),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨bk109.1.1.2.1.1,(zp true [31,37,55] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2662,(zp false [18,29,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 26 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1296,(R (R (zp true [14,19,37] [] 0 0 (by decide)) u20 20) u79 79),Z1296,Z1296⟩,⟨Z2063,(zp false [17,57] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2783,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 51 4 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1491,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1491,Z1491⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [19,55] [32] 0 1 (by decide)) u20 20),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1731,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u112 112),Z1731,Z1731⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 3 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1144 u88 88),(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(zp true [35,41,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2678,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z277,(zb 33 2 (by decide)),Z277,Z277⟩,⟨(R u26 Z1318 26),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2091,(zp false [24,30] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨Z2819,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z489,(m.conC 2 (by decide)),Z489,Z489⟩,⟨Z1573,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1573,Z1573⟩,⟨bk107.2.1.2.1.1,(zp false [5,39,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1782,(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 14 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1161,(R (zp true [11,19,41] [] 0 0 (by decide)) u20 20),Z1161,Z1161⟩,⟨Z2006,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z329,(zb 38 4 (by decide)),Z329,Z329⟩,⟨Z1365,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z1365,Z1365⟩,⟨Z2178,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,⟨Z2840,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z559 u79 79),(m.conC 6 (by decide)),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1589,(R (zp true [19,22,38] [] 0 0 (by decide)) u20 20),Z1589,Z1589⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z960 u20 20),(zp true [7,11,31] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,(zp true [26,31,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zu 61 1 [53,45,29] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 20 0 (by decide)),Z179,Z179⟩,⟨(R Z1195 u88 88),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2047,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨Z2764,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z363,(zb 44 4 (by decide)),Z363,Z363⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2867,(zp false [30,39,54] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [14,31] [32] 0 0 (by decide)) u79 79),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u16 Z1631 16),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u20 20) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z1031,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z1031,Z1031⟩,⟨Z1875,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1875,Z1875⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zl 62 1 [63,60,58,54,46] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1882,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z1882,Z1882⟩,⟨Z2633,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z185,(zb 23 0 (by decide)),Z185,Z185⟩,⟨Z1210,(zp true [11,41,59] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2052,(R (zp false [5,63] [46] 0 0 (by decide)) u64 64),Z2052,Z2052⟩,⟨Z2772,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z2772,Z2772⟩⟩,⟨⟨Z369,(zb 47 3 (by decide)),Z369,Z369⟩,⟨(R u26 Z1417 26),(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2877,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1647 u64 64),(R (zp true [19,38,55] [] 0 0 (by decide)) u20 20),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1127,(zp true [7,37,38] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨bk109.1.2.1.1.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2667,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2667,Z2667⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 28 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2068,(R (zp false [20,63] [40] 0 0 (by decide)) u64 64),Z2068,Z2068⟩,⟨Z2795,(zp false [24,33,57] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 (R u14 Z1525 14) 26),(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),(R u26 (R u14 Z1525 14) 26),(R u26 (R u14 Z1525 14) 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1756,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 5 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1150,(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),Z1150,Z1150⟩,⟨Z1982,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1982,Z1982⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z292,(zb 35 2 (by decide)),Z292,Z292⟩,⟨(R u26 Z1323 26),(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2100 u112 112),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2827,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zb 59 4 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1578,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1578,Z1578⟩,⟨bk45.1.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90)⟩,⟨⟨Z922,(zp true [41,61] [32] 0 1 (by decide)),Z922,Z922⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,31,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 61 1 [60,63,29] (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 15 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1168,(zp true [11,22,26] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2021,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2021,Z2021⟩,⟨Z2737,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z347 u79 79),(zb 41 2 (by decide)),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1377,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1377,Z1377⟩,⟨Z2201,(zp false [30,53] [40] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2847,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z606,(zb 62 5 (by decide)),Z606,Z606⟩,⟨Z1605,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u20 20) u112 112),Z1605,Z1605⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z979,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z979,Z979⟩,⟨Z1858,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,30,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zl 62 1 [60,58,54,46,30] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1063 u22 22),(zp true [7,26,62] [] 0 0 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1887,(zp true [31,35,37] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2650 u20 20),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z190,(zb 23 5 (by decide)),Z190,Z190⟩,⟨(R (R Z1224 u20 20) u22 22),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z2056,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2056,Z2056⟩,⟨Z2776,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z380,(zb 48 1 (by decide)),Z380,Z380⟩,⟨(R u26 Z1426 26),(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,24,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2888 u88 88),(zp false [39,51,53] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [19,47,59] [] 0 0 (by decide)) u20 20) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1131,(zp true [7,38,55] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1953,(zp true [31,55,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2671,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z2671,Z2671⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1311 26),(R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2078,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z2078,Z2078⟩,⟨Z2807,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨Z459,(zb 54 5 (by decide)),Z459,Z459⟩,⟨(R u26 Z1532 26),(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1772,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),Z1772,Z1772⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 6 3 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1154,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u79 79) u112 112),Z1154,Z1154⟩,⟨Z1990,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 37 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1327 26),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2833,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1582,(R (zp true [14,55,61] [] 0 0 (by decide)) u79 79),Z1582,Z1582⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 17 4 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1188,(zp true [11,26,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2034,(zp true [41,55,59] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2748,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z351 u79 79),(zb 42 0 (by decide)),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1384,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),Z1384,Z1384⟩,⟨Z2205,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z2205,Z2205⟩,⟨Z2856,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (zp true [19,31,35] [] 0 0 (by decide)) u20 20),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2328 109),(zp false [9,17,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z984 u81 81),(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1864,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [62,59,55] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1072,(zp true [7,31,37] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨bk45.1.1.2.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2659,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2659,Z2659⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 25 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1254,(R (R (R (zp true [14,19,28] [] 0 0 (by decide)) u20 20) u79 79) u93 93),Z1254,Z1254⟩,⟨Z2060,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2060,Z2060⟩,⟨Z2780,(zp false [24,29,53] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 51 0 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1488,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1488,Z1488⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z2892 u88 88),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [19,22] [32] 0 1 (by decide)) u20 20),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 10 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1141,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1141,Z1141⟩,⟨Z1962,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2675,(zp false [20,24,57] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R u14 Z262 14),(zb 31 5 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u26 Z1315 26),(R (R (zp true [14,21,41] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2085,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2085,Z2085⟩,⟨Z2816,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),(m.conC 9 (by decide)),(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨bk43.2.2.1.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u26 (zu 57 0 [61,41,25] (by decide)) 26)⟩,⟨⟨(R u16 Z797 16),(zp true [31,59] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1779,(zp true [22,26,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 13 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1158,(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),Z1158,Z1158⟩,⟨Z1994,(zp true [37,59,61] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z323,(zb 38 0 (by decide)),Z323,Z323⟩,⟨(R u26 Z1333 26),(R (zp true [14,22,62] [] 0 0 (by decide)) u79 79),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,(zp false [29,53] [46] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2837,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z2837,Z2837⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 61 4 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1586,(R (zp true [14,61,62] [] 0 0 (by decide)) u79 79),Z1586,Z1586⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk43.2.2.2.1.1⟩,⟨⟨(R Z957 u20 20),(zp true [61,62] [32] 0 1 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1840,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1840,Z1840⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 18 2 (by decide)),Z175,Z175⟩,⟨Z1192,(zp true [11,31,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2043,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨(R Z2759 u22 22),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z356,(zb 44 0 (by decide)),Z356,Z356⟩,⟨Z1403,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z1403,Z1403⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2864 u64 64),(zp false [29,54,57] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1625,(R (zp true [19,31,55] [] 0 0 (by decide)) u20 20),Z1625,Z1625⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 59 0 [51,43,27] (by decide))⟩,⟨⟨Z1018,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z1018,Z1018⟩,⟨Z1870,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 63 1 [61,59,31] (by decide)),Z35,Z35⟩,⟨(R Z1091 u81 81),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2663,(zp false [18,29,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 26 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (zp true [14,19,38] [] 0 0 (by decide)) u20 20) u79 79),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2064,(zp false [17,57] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2784,(zp false [24,30,53] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 51 5 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1519,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),Z1519,Z1519⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1742,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk49.1.1.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,bk45.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 3 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1145 u88 88),(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(zp true [35,41,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2679,(zp false [20,29,53] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z283,(zb 33 4 (by decide)),Z283,Z283⟩,⟨(R u26 Z1319 26),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u79 79),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2094,(zp false [24,57] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨Z2820,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z500,(zb 59 0 (by decide)),Z500,Z500⟩,⟨Z1574,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1574,Z1574⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1784,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨bk49.1.2.2.1.1,(zp false [17,24,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1162,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u20 20) u112 112),Z1162,Z1162⟩,⟨Z2008,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z2008,Z2008⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z330,(zb 38 5 (by decide)),Z330,Z330⟩,⟨Z1366,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),Z1366,Z1366⟩,⟨Z2180,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2180,Z2180⟩,⟨Z2841,(zp false [29,33,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z565,(zb 62 1 (by decide)),Z565,Z565⟩,⟨Z1590,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u20 20) u112 112),Z1590,Z1590⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z967,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨Z1851,(zp true [26,31,59] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 20 1 (by decide)),Z180,Z180⟩,⟨(R Z1196 u88 88),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2768,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z364 16),(m.conC 4 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1410 u92 92),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2869,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z2869,Z2869⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u16 Z1633 16),(R (zp true [19,35,55] [] 0 0 (by decide)) u20 20),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [9,24,30] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (zp true [7,19,31] [] 0 0 (by decide)) u20 20),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1876,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
