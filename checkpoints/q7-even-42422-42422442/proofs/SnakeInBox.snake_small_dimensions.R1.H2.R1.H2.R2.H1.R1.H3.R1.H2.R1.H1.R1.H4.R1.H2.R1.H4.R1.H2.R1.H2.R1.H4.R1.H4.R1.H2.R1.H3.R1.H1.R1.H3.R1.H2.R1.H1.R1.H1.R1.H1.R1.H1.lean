import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163071557696) (lf 57349) (lf 57349)) (lf 16040468651) (lf 2023623) (lf 1153061709118619870)) (node (node (lf 10403045515) (lf 11409817642) (lf 10403045515) (lf 10403045515)) (lf 12416606375) (lf 1585320401457348688) (lf 3227955)) (node (lf 101715094462601) (lf 1026932878649892996) (lf 7449960491) (lf 3416479)) (node (lf 15503532199) (lf 100949364644900102929465358) (lf 7852679219) (lf 9371810764144247308312))) (node (node (node (lf 4630618117) (lf 131955623329876) (lf 4630618117) (lf 4630618117)) (lf 1369155863667154984) (lf 14564270233) (lf 1157564759124213952)) (node (node (lf 13892837519) (lf 8560036937906308562980) (lf 13892837519) (lf 13892837519)) (lf 12416622761) (lf 133056612319460) (lf 3178821)) (node (lf 221195) (lf 99135754527527676485861384) (lf 16980484331) (lf 1245208)) (node (lf 26940786647049) (lf 53331750395977) (lf 1135041812513980628) (lf 8855301933377975222302))) (node (node (node (lf 2617319431) (lf 792721504474628104) (lf 2617319431) (lf 2617319431)) (lf 16308936883) (lf 2056403) (lf 3293461)) (node (node (lf 5704687637) (lf 17181327410) (lf 5704687637) (lf 5704687637)) (lf 137451504287898) (lf 16443547813) (lf 3490139)) (node (lf 10551960982613777399830) (lf 8560262138234951729288) (lf 16175194347) (lf 131954281152576)) (node (lf 128105521160357) (lf 1080987069898670280) (lf 8389615675) (lf 8265006128515753967656))) (node (node (node (lf 110511187370117) (lf 792721505279934484) (lf 110511187370117) (lf 110511187370117)) (lf 11363716797751741530132) (lf 16980386013) (lf 3227941)) (node (node (lf 1677910023) (lf 17181573200) (lf 1677910023) (lf 1677910023)) (lf 106115221553312) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 123158188531870) (lf 100344827939109294114947140) (lf 62129722695761) (lf 1966192)) (node (lf 15772115115) (lf 729159) (lf 1711436585663037532) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (lf 11476983951) (lf 1777753) (lf 141304359002353)) (node (node (lf 5167489035) (lf 11946688562) (lf 5167489035) (lf 5167489035)) (lf 101167016493206) (lf 9445746397716005191888) (lf 3506485)) (node (lf 101715631349897) (lf 5302198343) (lf 15906726091) (lf 3359103)) (node (lf 1384489) (lf 8781650092566125297862) (lf 9224480056519836713138) (lf 113259898847256))) (node (node (node (lf 9463472261) (lf 139653010145376) (lf 9463472261) (lf 9463472261)) (lf 1369155863667154984) (lf 761883) (lf 3227907)) (node (node (lf 10403094675) (lf 101166076067876) (lf 10403094675) (lf 10403094675)) (lf 12416524441) (lf 7852630117) (lf 3424585)) (node (lf 10671579275) (lf 114912455614601) (lf 16980517101) (lf 105564391079976)) (node (lf 31339370061833) (lf 114912858317001) (lf 1135041811574325428) (lf 113260301500446))) (node (node (node (lf 11208302727) (lf 6493992579054663139336) (lf 11208302727) (lf 11208302727)) (lf 1089973376486105234) (lf 2056347) (lf 3375389)) (node (node (lf 117110136283283) (lf 134152767569976) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956091) (lf 7449927719) (lf 3440993)) (node (lf 88521357582479) (lf 5302231115) (lf 16175194319) (lf 131954818023496)) (node (lf 8560118009301034123428) (lf 1990867) (lf 16980598971) (lf 8265096200508301541416))) (node (node (node (lf 900803497552822404) (lf 90169885884436) (lf 900803497552822404) (lf 900803497552822404)) (lf 134702591025331) (lf 794719) (lf 3211559)) (node (node (lf 1253527) (lf 130857722298476) (lf 1253527) (lf 1253527)) (lf 1153027619828400288) (lf 132506789388489) (lf 3309933)) (node (lf 1315106070263537668) (lf 121510062301325) (lf 132507192107241) (lf 2080894)) (node (lf 11476967565) (lf 974931) (lf 1153060609606975708) (lf 105565599039546)))) (node (node (node (node (lf 1204359) (lf 8855355999663247949896) (lf 1204359) (lf 1204359)) (lf 96768433111182) (lf 6510288969) (lf 141304358904001)) (node (node (lf 13758472325) (lf 13154648132) (lf 13758472325) (lf 13758472325)) (lf 135252279607446) (lf 876647) (lf 3506491)) (node (lf 7969714099905612644488) (lf 13893165191) (lf 15772246187) (lf 3506559)) (node (lf 57727112241189) (lf 8781650092016033906830) (lf 68727329169461) (lf 131951596797976))) (node (node (node (lf 10000375941) (lf 16375513171) (lf 10000375941) (lf 10000375941)) (lf 12953460905) (lf 1007643) (lf 3350935)) (node (node (lf 1220629) (lf 8560081975002093977638) (lf 1220629) (lf 1220629)) (lf 864792845361676440) (lf 15906709733) (lf 3359055)) (node (lf 156132396138508) (lf 128106595131529) (lf 16980484301) (lf 102266661453876)) (node (lf 101716168335525) (lf 123709085556937) (lf 17114783987) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 96766150443016) (lf 13355835527) (lf 13355835527)) (lf 29140480991253) (lf 8389402717) (lf 3490077)) (node (node (lf 117110136283269) (lf 16375513150) (lf 117110136283269) (lf 117110136283269)) (lf 35738356228145) (lf 15638257831) (lf 3539297)) (node (lf 999886538786652302) (lf 1053955576194228362) (lf 9372026984762366017742) (lf 1671244)) (node (lf 1400875) (lf 102762974726248130400632852) (lf 16846315707) (lf 138549740404776))) (node (node (node (lf 1006739467) (lf 101165002326036) (lf 1006739467) (lf 1006739467)) (lf 134702591025317) (lf 1843423) (lf 3195179)) (node (node (lf 1302679) (lf 17181818990) (lf 1302679) (lf 1302679)) (lf 11953940565911115702276) (lf 1080992019110461608) (lf 3408241)) (node (lf 15369412773) (lf 8707800064226900869260) (lf 132507191877809) (lf 92369177608216)) (node (lf 96768433094796) (lf 581655) (lf 69826975227967) (lf 116560715481146)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 130853696225422) (lf 14564368585) (lf 141304224555201)) (node (node (lf 1216014781350232070) (lf 2097312) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 35737953542169) (lf 1990885) (lf 3440961)) (node (lf 7969822190145161560200) (lf 57729259970569) (lf 13429734148749317144652) (lf 102264782405656)) (node (lf 31338833174537) (lf 62127843434573) (lf 139104664461525) (lf 92369580261406))) (node (node (node (lf 13221666949) (lf 2097247) (lf 13221666949) (lf 13221666949)) (lf 1466419) (lf 2056413) (lf 3162383)) (node (node (lf 5704458261) (lf 127555160834096) (lf 5704458261) (lf 5704458261)) (lf 11585104751532957843482) (lf 16443613413) (lf 3424597)) (node (lf 1279072873453092876) (lf 128107668906121) (lf 69826438324303) (lf 138550545711156)) (node (lf 128105521160359) (lf 8855446076609906966728) (lf 2023655) (lf 98967321215016))) (node (node (node (lf 9740205143286557491204) (lf 10738565132) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 64325255864357) (lf 761933) (lf 3490079)) (node (node (lf 954862087049461892) (lf 127557308317776) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115288670369) (lf 15503777959) (lf 3342691)) (node (lf 123708011454617) (lf 59928551710733) (lf 62129856946225) (lf 139651802185806)) (node (lf 1532075) (lf 9003002018649834406036) (lf 1711436586065756268) (lf 116560312827956))) (node (node (node (lf 9597722763) (lf 11007164452) (lf 9597722763) (lf 9597722763)) (lf 1098979476296319140) (lf 1843297) (lf 3178801)) (node (lf 10330573028832560988180) (lf 117111478853765) (lf 1080992018976014504) (lf 3187075)) (node (lf 161635054714919) (lf 1695823) (lf 9445818464107210014896) (lf 102264782405656)) (node (lf 129753781928076) (lf 2023641) (lf 14093884494345342271550) (lf 9298239979323086733370))))) (node (node (node (node (node (lf 90117) (lf 116561118134336) (lf 90117) (lf 90117)) (lf 11879637135) (lf 1630359) (lf 1153061709118554334)) (node (node (lf 11476787339) (lf 11812470832) (lf 11476787339) (lf 11476787339)) (lf 16577405107) (lf 1585320401457315920) (lf 3309875)) (node (lf 88520954912905) (lf 1026937276696404100) (lf 7181262891) (lf 3441021)) (node (lf 1368199) (lf 100949364644900102929432590) (lf 16846332147) (lf 8265042148516679974936))) (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 167133284016168) (lf 1008925627771322520) (lf 1157564758318907584)) (node (node (lf 927828394254614662) (lf 96768029491236) (lf 927828394254614662) (lf 927828394254614662)) (lf 12416622745) (lf 7315726437) (lf 3227973)) (node (lf 483355) (lf 128106595147973) (lf 15906726093) (lf 138548666662936)) (node (lf 57727649128485) (lf 62127843418185) (lf 1135041812513980596) (lf 105563719991326))) (node (node (node (lf 2617368583) (lf 10738532360) (lf 2617368583) (lf 2617368583)) (lf 102816485367955) (lf 1728667) (lf 3375385)) (node (node (lf 83418980840614172431630340) (lf 12348538936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 137451504222362) (lf 15369543845) (lf 3318163)) (node (lf 10551960982613777399822) (lf 8560262142083443769480) (lf 140203907735783) (lf 1572928)) (node (lf 128104447385737) (lf 1080987069898653896) (lf 8523833403) (lf 8855301938875533361192))) (node (node (node (lf 110512261111941) (lf 10738630676) (lf 110512261111941) (lf 110512261111941)) (lf 11363716797751741415444) (lf 14832804045) (lf 3309861)) (node (node (lf 2080563207) (lf 129757942218856) (lf 2080563207) (lf 2080563207)) (lf 140750441873584) (lf 132506789404873) (lf 3178861)) (node (lf 123158188531864) (lf 100344827939107644646129676) (lf 62129722695729) (lf 138554572243056)) (node (lf 15772115115) (lf 974937) (lf 141304224719085) (lf 139650057355316)))) (node (node (node (node (lf 1138821) (lf 9372026958916594040896) (lf 1138821) (lf 1138821)) (lf 16040419495) (lf 6510288981) (lf 141304359002337)) (node (node (lf 5167489029) (lf 12349341752) (lf 5167489029) (lf 5167489029)) (lf 135252279705766) (lf 8302034753247350751392) (lf 3359035)) (node (lf 119309428072601) (lf 13893181639) (lf 15906726059) (lf 3383707)) (node (lf 26940786663461) (lf 8191291231262545068174) (lf 2007157) (lf 116558433779736))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 1450153) (lf 679963) (lf 3252619)) (node (node (lf 12013707411) (lf 134151425392676) (lf 12013707411) (lf 12013707411)) (lf 106115288703145) (lf 7315693637) (lf 3375437)) (node (lf 12550660251) (lf 128107132035269) (lf 139104127590605) (lf 131952670539816)) (node (lf 57728186064937) (lf 123709085573325) (lf 2023543) (lf 8265096195010743402526))) (node (node (node (lf 13355786375) (lf 8560027915313891016712) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 9224371956932425629850) (lf 3391773)) (node (node (lf 99516071190661) (lf 17181376568) (lf 99516071190661) (lf 99516071190661)) (lf 69823350956063) (lf 16040927463) (lf 3473761)) (node (lf 999887088878043286) (lf 5167996939) (lf 17114718443) (lf 1638472)) (node (lf 8560081976655523119240) (lf 1728659) (lf 17114816755) (lf 116559507521576))) (node (node (node (lf 900812293645844612) (lf 93468420816916) (lf 900812293645844612) (lf 900812293645844612)) (lf 134702322573477) (lf 778319) (lf 3227943)) (node (node (lf 10671546515) (lf 134156257230956) (lf 10671546515) (lf 10671546515)) (lf 1613893) (lf 132506789388457) (lf 3342701)) (node (lf 12148088997) (lf 130305886822541) (lf 132507192107217) (lf 7822131139562495524888)) (node (lf 15906201765) (lf 679959) (lf 1153060609606910172) (lf 9371810782835944980538)))) (node (node (node (node (lf 1204363) (lf 7822347338732888768584) (lf 1204363) (lf 1204363)) (lf 130853696258214) (lf 6510288921) (lf 141304358772929)) (node (node (lf 112159649513604) (lf 13959954512) (lf 112159649513604) (lf 112159649513604)) (lf 135251876954262) (lf 1594336947366314084) (lf 3350935)) (node (lf 7969822190145161576596) (lf 1035941177416278150) (lf 1941613) (lf 3539327)) (node (lf 31339370061863) (lf 1712209) (lf 139104664576213) (lf 138548666662936))) (node (node (node (lf 11074117765) (lf 16375513183) (lf 11074117765) (lf 11074117765)) (lf 16174817457) (lf 104576584825608356753915930) (lf 3227913)) (node (node (lf 3556941843) (lf 107763280150566) (lf 3556941843) (lf 3556941843)) (lf 1531963) (lf 16443580645) (lf 3408207)) (node (lf 1279072873453092876) (lf 128107668971721) (lf 9298240007368016167116) (lf 113261777895476)) (node (lf 92919941079177) (lf 132505178579145) (lf 2023667) (lf 9372026940224896368670))) (node (node (node (lf 1122313) (lf 8560081958509419560968) (lf 1122313) (lf 1122313)) (lf 64324987412517) (lf 794717) (lf 3522845)) (node (node (lf 810731505810817156) (lf 2097214) (lf 810731505810817156) (lf 810731505810817156)) (lf 175926223028280) (lf 16040911047) (lf 3162467)) (node (lf 106113677910169) (lf 1679437) (lf 1974385) (lf 139651667968076)) (node (lf 163831125205002) (lf 134704470204565) (lf 16846250171) (lf 102266661453876))) (node (node (node (lf 2885787659) (lf 9932619796) (lf 2885787659) (lf 2885787659)) (lf 134702591025301) (lf 1827023) (lf 3244331)) (node (node (lf 1237127) (lf 17181868148) (lf 1237127) (lf 1237127)) (lf 117111747322053) (lf 8855486620552901755048) (lf 3482023)) (node (lf 15369281669) (lf 8707854109071898132620) (lf 132507057856721) (lf 98966247473176)) (node (lf 129754184630436) (lf 974871) (lf 14093884496544902529118) (lf 9298113878533520130106)))) (node (node (node (node (lf 4630585349) (lf 8855365009061525962828) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 14564368537) (lf 141303419248833)) (node (node (lf 10671480971) (lf 17181179966) (lf 10671480971) (lf 10671480971)) (lf 31339638497305) (lf 1925351) (lf 3506497)) (node (lf 1269787) (lf 57729796874249) (lf 13429788191944845590604) (lf 112160387203096)) (node (lf 57728185999399) (lf 53331750412361) (lf 139104664461493) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 2097375) (lf 13221798021) (lf 13221798021)) (lf 1378164161628233746) (lf 1810587) (lf 3244303)) (node (node (lf 46732801155093) (lf 134152230699056) (lf 46732801155093) (lf 46732801155093)) (lf 11585104749883086422042) (lf 15906676933) (lf 3473751)) (node (lf 156136825323532) (lf 8560262142083443769540) (lf 69826438291535) (lf 139650057355316)) (node (lf 128104447402121) (lf 1008921229322191048) (lf 2056315) (lf 8855274917277769089064))) (node (node (node (lf 9740205152082650513412) (lf 17181016076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 64325255864341) (lf 1024093) (lf 3522847)) (node (node (lf 954862087250813060) (lf 129756331606096) (lf 954862087250813060) (lf 954862087250813060)) (lf 141300197695665) (lf 9076870068535266164902) (lf 3178857)) (node (lf 105563922088088) (lf 59928820162629) (lf 62129856913489) (lf 1736788)) (node (lf 1400971) (lf 9002984002601856041108) (lf 1711436586065756252) (lf 123157382692916))) (node (node (node (lf 10403029131) (lf 792724804620124198) (lf 10403029131) (lf 10403029131)) (lf 1098979476296319124) (lf 12986944728738600517712) (lf 3211569)) (node (lf 10330573028832560971784) (lf 125908377247941) (lf 7449976939) (lf 3219847)) (node (lf 1324114368224616454) (lf 61028331806735) (lf 8892402629997261095088) (lf 7527136356769936703512)) (node (lf 129754184581260) (lf 1777815) (lf 141304358985975) (lf 9372026955618059157562))))) (node (node (node (node (node (lf 90119) (lf 8855446067257749012544) (lf 90119) (lf 90119)) (lf 16040468647) (lf 2023575) (lf 1153061708850118878)) (node (node (lf 13624500363) (lf 936845490254381104) (lf 13624500363) (lf 13624500363)) (lf 12416508055) (lf 141302345441441) (lf 3391797)) (node (lf 101715631349909) (lf 1026937276964839556) (lf 16040960235) (lf 3506557)) (node (lf 1892519) (lf 131405666967695) (lf 16443662515) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 131956428636256) (lf 4630683653) (lf 4630683653)) (lf 167133284139057) (lf 761931) (lf 1157563658807279808)) (node (node (lf 3422724115) (lf 8560081973902582349860) (lf 3422724115) (lf 3422724115)) (lf 12953526441) (lf 7047258181) (lf 3293509)) (node (lf 3959676955) (lf 110514274869385) (lf 139104396091621) (lf 139648178307096)) (node (lf 31338833158153) (lf 62128917192781) (lf 1135041812513849524) (lf 109961766567966))) (node (node (node (lf 9597689991) (lf 1044923083607834632) (lf 9597689991) (lf 9597689991)) (lf 12550824083) (lf 2056395) (lf 3408153)) (node (node (lf 99516071190675) (lf 107764488110136) (lf 99516071190675) (lf 99516071190675)) (lf 1126002723126591642) (lf 7449944167) (lf 3375457)) (node (lf 10551960982613777367054) (lf 8560262142083443753096) (lf 16175194343) (lf 112163608428616)) (node (lf 128105521160329) (lf 696403) (lf 17114833147) (lf 8855337967672552390696))) (node (node (node (lf 110512261243017) (lf 1044923084413141012) (lf 110512261243017) (lf 110512261243017)) (lf 101716973740197) (lf 16980353237) (lf 3326245)) (node (node (lf 10268893331) (lf 130857453863016) (lf 10268893331) (lf 10268893331)) (lf 140750441808032) (lf 132506789404841) (lf 3195245)) (node (lf 1351717) (lf 130306155323589) (lf 62129722499121) (lf 139654083887216)) (node (lf 11879669925) (lf 729111) (lf 9445872513900345131228) (lf 7822284280641524072506)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 16040419471) (lf 5973385289) (lf 141304359002305)) (node (node (lf 1207006482449645572) (lf 140749837697080) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 135252279705750) (lf 9445746397716005191840) (lf 3391803)) (node (lf 119309428007049) (lf 15503794375) (lf 16846282987) (lf 3408255)) (node (lf 31338833174565) (lf 8781650092566125297806) (lf 68727329415221) (lf 9298113859841822457880))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 1581233) (lf 1007691) (lf 3293443)) (node (node (lf 12013723795) (lf 17181212708) (lf 12013723795) (lf 12013723795)) (lf 106115288703129) (lf 7315693605) (lf 3391821)) (node (lf 12550627475) (lf 114912455598217) (lf 16980484325) (lf 1376296)) (node (lf 57727649128457) (lf 123709085573321) (lf 8523800691) (lf 116558836432926))) (node (node (node (lf 10134610055) (lf 6494001586253917896712) (lf 10134610055) (lf 10134610055)) (lf 31339638579221) (lf 6510321749) (lf 3440925)) (node (node (lf 117108257235077) (lf 13959299134) (lf 117108257235077) (lf 117108257235077)) (lf 69823216705567) (lf 16577798375) (lf 3490145)) (node (lf 999887088878043278) (lf 13893214411) (lf 17114718439) (lf 113263388508236)) (node (lf 8560118009301034123400) (lf 1744981) (lf 17114816747) (lf 8855446054063609479208))) (node (node (node (lf 900812294652502150) (lf 96766955749396) (lf 900812294652502150) (lf 900812294652502150)) (lf 134702322573461) (lf 1040479) (lf 3326247)) (node (node (lf 1237139) (lf 17181802604) (lf 1237139) (lf 1237139)) (lf 11953940561512800755716) (lf 128108474212521) (lf 3162479)) (node (lf 15369314469) (lf 8707854109071898132676) (lf 141303419363561) (lf 86871619387416)) (node (lf 11879620749) (lf 778263) (lf 1139548161054703836) (lf 109963645616186)))) (node (node (node (node (lf 80273610948740) (lf 8855365006862502707272) (lf 80273610948740) (lf 80273610948740)) (lf 1071953479747289230) (lf 5973286937) (lf 141304224686305)) (node (node (lf 1171471) (lf 15570567272) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 1892581) (lf 3375425)) (node (lf 7969822186296669536392) (lf 1646665) (lf 68727060930637) (lf 86871619387416)) (node (lf 26940786663433) (lf 44535523156041) (lf 139104664576181) (lf 139648178307096))) (node (node (node (lf 13221601413) (lf 2097235) (lf 13221601413) (lf 13221601413)) (lf 12953460905) (lf 1827037) (lf 3293449)) (node (node (lf 5704425491) (lf 17181229094) (lf 5704425491) (lf 5704425491)) (lf 34638576115755) (lf 15638241477) (lf 3457359)) (node (lf 156136825372692) (lf 119311039013001) (lf 1957999) (lf 131953475846196)) (node (lf 128104447402149) (lf 132506252353741) (lf 17114783975) (lf 138549069316126))) (node (node (node (lf 40134926082057) (lf 101164197019656) (lf 40134926082057) (lf 40134926082057)) (lf 64324987412501) (lf 761941) (lf 3359007)) (node (node (lf 954846693886673028) (lf 134153572876356) (lf 954846693886673028) (lf 954846693886673028)) (lf 175926223028272) (lf 16040911015) (lf 3228003)) (node (lf 123705863954585) (lf 59928820162635) (lf 62129856946281) (lf 131955220676686)) (node (lf 163834346553387) (lf 9003002018649834406084) (lf 2072701) (lf 105565196386356))) (node (node (node (lf 5033271307) (lf 134150351650836) (lf 5033271307) (lf 5033271307)) (lf 134702322458773) (lf 2089183) (lf 3309867)) (node (lf 1253401) (lf 125907840344261) (lf 1049465172316979368) (lf 3252619)) (node (lf 1026919682362613892) (lf 8707854107422429315212) (lf 141303419347153) (lf 7084387477402337886232)) (node (lf 1062946280492531852) (lf 103367511432038938879508502) (lf 14093884496544902398014) (lf 123157785346106)))) (node (node (node (node (lf 1409392645) (lf 8855392031758801862734) (lf 1409392645) (lf 1409392645)) (lf 62126769446953) (lf 15101272265) (lf 1157564759124345056)) (node (node (lf 10671480967) (lf 1044949473497514064) (lf 10671480967) (lf 10671480967)) (lf 35737953443865) (lf 1990887) (lf 3522881)) (node (lf 253979) (lf 99135754527527676485877828) (lf 16175177963) (lf 123155503644696)) (node (lf 57727112241161) (lf 62127843434569) (lf 139104664330421) (lf 8855274911780210950174))) (node (node (node (lf 7231862348606289805445) (lf 17180549182) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550840499) (lf 2056415) (lf 3293455)) (node (node (lf 3556941829) (lf 17181311024) (lf 3556941829) (lf 3556941829)) (lf 102816283967642) (lf 15906676901) (lf 3359067)) (node (lf 1302559) (lf 7969930299079227113608) (lf 13503521126143666995278) (lf 1523770)) (node (lf 128104984289445) (lf 1080978823360118984) (lf 8523849851) (lf 102265856147496))) (node (node (node (lf 92919001325703) (lf 17181032462) (lf 92919001325703) (lf 92919001325703)) (lf 64324987297813) (lf 15101305045) (lf 3178789)) (node (node (lf 1237015) (lf 130855843250256) (lf 1237015) (lf 1237015)) (lf 141300197695649) (lf 62129453998121) (lf 3211625)) (node (lf 123156108132504) (lf 59928820162573) (lf 62129856913457) (lf 1835104)) (node (lf 1925291) (lf 9003002017000365523092) (lf 1711436586065690716) (lf 9371954894725486215220))) (node (node (node (lf 11476770955) (lf 11141382182) (lf 11476770955) (lf 11476770955)) (lf 1098977826827436180) (lf 12986944728738600517712) (lf 3244337)) (node (lf 88520954929289) (lf 117111747289221) (lf 7315742795) (lf 3375485)) (node (lf 1324114368224616454) (lf 100949364644900102929465414) (lf 9445818464107209818288) (lf 7600923333064909127704)) (node (lf 11879669927) (lf 2023635) (lf 141304358985967) (lf 138550948364346))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123158187999296) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 16040468623) (lf 9076798002143725928598) (lf 1148555360443678942)) (node (node (lf 1155085) (lf 1044931881311469616) (lf 1155085) (lf 1155085)) (lf 16577405095) (lf 141302345375905) (lf 3424565)) (node (lf 101715094446217) (lf 1630279) (lf 16846266603) (lf 3539325)) (node (lf 15503515783) (lf 131405532684431) (lf 16846315699) (lf 112160387203096))) (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 1369155863667154984) (lf 1007709) (lf 3187075)) (node (node (lf 10134659219) (lf 97867541135396) (lf 10134659219) (lf 10134659219)) (lf 12953526425) (lf 7047258149) (lf 3342661)) (node (lf 10671579283) (lf 128107132035271) (lf 16175177957) (lf 1294366)) (node (lf 57727112224777) (lf 62128917192777) (lf 1103514964915290292) (lf 112160789856286))) (node (node (node (lf 10134560903) (lf 6125057697579801018376) (lf 10134560903) (lf 10134560903)) (lf 16308986035) (lf 1663131) (lf 3424537)) (node (node (lf 117108257235091) (lf 127555697705016) (lf 117108257235091) (lf 117108257235091)) (lf 35738356244511) (lf 7047274535) (lf 3408225)) (node (lf 88521357615247) (lf 1663051) (lf 17114734831) (lf 113263120072776)) (node (lf 6789194545579406164104) (lf 1745107) (lf 16980599027) (lf 8855355982071061905448))) (node (node (node (lf 756688309476966532) (lf 1098966279941685268) (lf 756688309476966532) (lf 756688309476966532)) (lf 101716973740181) (lf 16980353229) (lf 3162407)) (node (node (lf 10671562903) (lf 17181769832) (lf 10671562903) (lf 10671562903)) (lf 1153027619828400288) (lf 128108608430249) (lf 3244397)) (node (lf 1315106069458231300) (lf 114912724033677) (lf 13577312605488510795824) (lf 2064508)) (node (lf 11879669901) (lf 680007) (lf 1153060609606975724) (lf 8855301948771138011194)))) (node (node (node (node (lf 1138823) (lf 7600977402648716738632) (lf 1138823) (lf 1138823)) (lf 16040386703) (lf 5973385241) (lf 141304358904033)) (node (node (lf 13758472331) (lf 1310782) (lf 13758472331) (lf 13758472331)) (lf 1107986675349635222) (lf 843877) (lf 3440955)) (node (lf 6789122479188201341064) (lf 13490512007) (lf 16040943819) (lf 3473791)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 68727329300533) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 11811840048) (lf 13221568645) (lf 13221568645)) (lf 1974449) (lf 614427) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 96768163708966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288604825) (lf 6778560549) (lf 3457357)) (node (lf 12550627467) (lf 128107668906181) (lf 15906676941) (lf 138549740404776)) (node (lf 97318121824421) (lf 132506252353743) (lf 8523800679) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 8560036922513145774088) (lf 11208351879) (lf 11208351879)) (lf 64325255864371) (lf 6510321741) (lf 3473693)) (node (node (lf 117110136316053) (lf 15838576702) (lf 117110136316053) (lf 117110136316053)) (lf 1581121) (lf 15638257863) (lf 3514795)) (node (lf 999887088878010510) (lf 13893197963) (lf 17114718415) (lf 131955086458956)) (node (lf 8560118009301034107016) (lf 64327135043605) (lf 17114816699) (lf 123156577386536))) (node (node (node (lf 900812294652502148) (lf 97866467393556) (lf 900812294652502148) (lf 900812294652502148)) (lf 101716973625493) (lf 778271) (lf 3162411)) (node (node (lf 10671546503) (lf 134156391448686) (lf 10671546503) (lf 10671546503)) (lf 11953940565910847266820) (lf 1080992019110461640) (lf 3342703)) (node (lf 12148056197) (lf 8117504253868195217548) (lf 132507192074449) (lf 6641584554839210524696)) (node (lf 15906152589) (lf 974919) (lf 1153060609204256988) (lf 113262180548666)))) (node (node (node (node (lf 872488965) (lf 8855392028460266979400) (lf 872488965) (lf 872488965)) (lf 130853696258190) (lf 15101272277) (lf 141304224686273)) (node (node (lf 1215988393071165446) (lf 16375873652) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 35737953542185) (lf 1925349) (lf 3408193)) (node (lf 7969822190145161576584) (lf 44535120437257) (lf 13429788193594314408036) (lf 92369177608216)) (node (lf 57727649128487) (lf 53331750412365) (lf 134706483601589) (lf 6641584558137745408030))) (node (node (node (lf 11074183301) (lf 2097363) (lf 11074183301) (lf 11074183301)) (lf 16174817457) (lf 1810635) (lf 3178765)) (node (node (lf 3556974613) (lf 17181261866) (lf 3556974613) (lf 3556974613)) (lf 11585104751532957909018) (lf 15638241445) (lf 3391829)) (node (lf 156136825372684) (lf 128107132035209) (lf 69826572574799) (lf 1474612)) (node (lf 128104984289447) (lf 132506252353737) (lf 2089207) (lf 139648580960286))) (node (node (node (lf 9740061028098481635332) (lf 17180983304) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 31339638464533) (lf 8389369933) (lf 3408159)) (node (node (lf 954862087250813074) (lf 17181474884) (lf 954862087250813074) (lf 954862087250813074)) (lf 175926222979120) (lf 16577781927) (lf 3309923)) (node (lf 123708011454623) (lf 59928551710789) (lf 62129856946257) (lf 1687630)) (node (lf 163834346430474) (lf 8117540287063797563540) (lf 14020088513050675347548) (lf 109963242962996))) (node (node (node (lf 2885804043) (lf 17181081620) (lf 2885804043) (lf 2885804043)) (lf 828761849185206420) (lf 1826975) (lf 3326251)) (node (lf 10330428896601853558792) (lf 125908377215173) (lf 1080992019110232232) (lf 3449251)) (node (lf 161630893957126) (lf 8707854109071898083468) (lf 132506789224625) (lf 7822257240352062128152)) (node (lf 129754184630412) (lf 1777863) (lf 14093884496544365527102) (lf 9371954898024021098554)))) (node (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (lf 167130062790696) (lf 15101272217) (lf 1157564759124345024)) (node (node (lf 13892706439) (lf 6494001601647080685604) (lf 13892706439) (lf 13892706439)) (lf 12953526453) (lf 1990891) (lf 3547567)) (node (lf 221203) (lf 99135164195684672269221896) (lf 139104127639757) (lf 131951596797976)) (node (lf 31339370061861) (lf 62128917192783) (lf 134705544077493) (lf 102265185058846))) (node (node (node (lf 1006706695) (lf 747685508200841224) (lf 1006706695) (lf 1006706695)) (lf 12148170899) (lf 1826971) (lf 3326223)) (node (node (lf 5704425477) (lf 134152364916786) (lf 5704425477) (lf 5704425477)) (lf 137451504287914) (lf 16443547845) (lf 3391835)) (node (lf 10551960965571011592206) (lf 8560226109437932765320) (lf 140203907735787) (lf 138550948364346)) (node (lf 101716168319113) (lf 1080987069898670284) (lf 8389615731) (lf 7527136365566029725736))) (node (node (node (lf 110511187370119) (lf 747685509006147604) (lf 110511187370119) (lf 110511187370119)) (lf 11363716797751741530148) (lf 15101305037) (lf 3195173)) (node (node (lf 2080579607) (lf 134154378182736) (lf 2080579607) (lf 2080579607)) (lf 141300197630113) (lf 13282160193960349040680) (lf 3228009)) (node (lf 1008911880453079192) (lf 59928551661581) (lf 62129856716849) (lf 138553498501216)) (node (lf 12550758539) (lf 729171) (lf 14020088513050675347548) (lf 131953475846196))) (node (node (node (lf 13624254603) (lf 936839992696242214) (lf 13624254603) (lf 13624254603)) (lf 1098979476296204436) (lf 1585320401457348696) (lf 3309873)) (node (lf 101715631349911) (lf 954875284611965060) (lf 7315742763) (lf 3391869)) (node (lf 1384615) (lf 100948774286038799349235726) (lf 9445818463007429755056) (lf 105563317338136)) (node (lf 11879669903) (lf 1728663) (lf 140204578889967) (lf 139650460008506))))))
set_option maxRecDepth 524288 in
private def p16789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2402500c5c50c1227ea4ffc5c5129f11d44a7414b88ee052a4fec5c513f526ee20d89ba93f711dc4a749f98c961a5a4fbc0c1026925a606089688c5b001c361862c936b114c08e846f136926ee2ce89ba93eb037c07c43d9878e11941ec495188ea25424f9c3c501620f424f8c0e9080d1ac605b80f681f71c2c35840f781f60f9407b495588e205544aa49ef8862109c09a49ed84aa04d234cc0f90c8e1a624d0c3c7134113661e384d893d7151c30149e9847a27921eac2f707a9238e07888e293cf046c09a48e388ee058c47149bf881e26fa4ddc3c708ca26ea366c6cd0d9e1a6c16b49e5854625824b1c2c701be0b4c4b1897093c7116c05b89930c8a03e24f0c12b120f241c4ed49df859a2406236890092e711b44b949dd81a2032400a49db88ee03c4095815093b3048c4c949d78806100414649d588ca17b24e9c61704660b8a4e8c34d089509f613f828104f9273e2a38624851711c4309895085130a24202828a939b194436787048d6f115405c80df0d6d240648081408c0316dc300460d81d2106c089460188ea183430049cb887210ec16049c98a8e11d42db85c50c0d26160588134886b10ec21a89848d1b1c04346454b8a9627124e3c079002927162d885b509410f6620d83d8938711c41db841d09111a7634f869c93831c3c35ac6f30d6918062e28600937f02e407c49bd8c32118424649bb819e0f6223dc411074e11ea4dcc3c9089526de22f83b50911264e05b813492af04742de82cd0e1304d44ab8708825311dc0948045029d04a623b89870252049c00a497588a625d232ac6950d361c2c36786550d9a264c0a04941878e25024dac97501be1b440a0865b8d3e196a4d9c4490bd126c6229841312ea03e436486478dee191a4d7c6950d361c2c36786550d9a0504214847e935b11dc4714989931219524d5c5cd0b9612824d4c3c90b9616224d3c4750b9e181a4d2c3c708c60f624d1c3c707b1268617983d4933f0f1c1ea499d8d9e1b324cdc1230269256e09a86458c961912037c11d01be256c0a0406d81be25c2004c06d001201ba4ccc4750c01265e32a870b132b1a5416a499387ca11fa4c8c54b0a9a12824c7c0b912d30f144b4498d847a0af24c5c5c10bb5150e11e82c08a7f14fc2a184a092d711b44b549898e161b12384c46d0e11261e23b898581e2052a4b5c47f0d8a1c2c384c6550e1225aa4aec45b12b9260e367865102691ade20783c50d6d260616986cd0d9e1a6a4bfc70b0e1125f611e828c92f311dc4bc497b8d8a23da4bcc0f111c52576165895c92ef06141494975882611fa4b9c5f50e121c2c34a82d28dff1c0437f497188de0b1c09281408e071c0c35c83d092df1b1c47b46b98dee1ae24b6c455078a102c1e8891b923623da35bc3d101f21adc380864492bb11b42de895d0dfe1c0432b870d12d705041f985f492d30f4435c86f70c9a04d24b3c5db08fe244e48986fe92cb162c2ed46598d9e1962325c7010c95258e32a870b0d292586074895f8b6e0a324aec5bd0bb5256e09a89598caa255e385864892ab039c471475588e21d52094c1290295254e013816689b3118c17983d689af136426b840692a3173c4a7c5b70c0112fe25f83d30b51253625984f09297087c375c6eb0cbd252625f85a2928f14044a14945815609b4497494380ee075a4a0c45d07b11a9636186a48a3713fc28d430f861e005249fc419080d24f625884f08dbf1bd436f412f825e04b400a493b899205e2333c6670df219e410f45ef8d021bd433945e78bce10e42f7405180a2101a49cc4cb09e5145e28b8221126f1bac372462789fe189a337c66f0df21a82375c6fb0cf5189e039835f0a321b8c313866f03ad18c631886ea926b1be433349338076130c0ba46d9899613c2335c6e30a3118ae315866a89a7142427f8677092618c436c438780a20e1c26983128a1313fc0ea45078a66141c284844a92630884338c6670df219e2320c4a1002a061c25080150b7203cc14846378df619c2317c3770c6d10de01d84c30601030e061862f0c810dde37c866e86e30ddc21b83708d471bd4351492f8b0a0922496c6e70cc31bd43304023895a008c0b446d58c561b54249475588ba105c245417b808605ea3a7c70b0ca91d2625a84ee8e8f12ec2f247458b0a09ac2d343a38e8e1d141d183950ea91d1e3a2874907321d1a3a6c7370eb616443b347458e9a1d3c1ce8744925707340e384b709dd13e62c284b30b4113de27c849509ed24a623883c7082e101a425c1970316212a493c47107560d341c54925865e0c8c20349238a1a15422e9c5d30ba21282490c8fb02a2247e0948014868b131c0be433f868a0fdc19f450d8a1e1434225491d8842045248dc6c712331c0435b491788a604cc23e89158c96244e38086c6922311d420385fb08950fb61f983ed0be9243e2e4890d83b20b0a1d6c30b08e20eb41c5490b88e20ec422f8488921317242f6490788ea16dc2e78607041a0b0a2c3c5cf0b0e0922482c6550e16190a481c46f024a170c0a189018bea23fe32c86cf0e210afe09182b682331444225410f82320fec08742bd857e112415e48fd898a140429e48fb81d6049c0a8452b896613ba28fc51f0a56128247cc5210a5a1282471c12b0295156e2ad855711c523de234840b089a11fa03fc07b00fe112a47ac0310125) (ReplayFast.packedGroup 6 0x162c13089830d1103664cf80d88277117420b848c826304c4214813a8e371c7c1d2871a8bcb119429285990bc92b1e227847c958b01e40494ac38afe0e142bc4ac1806e0f7255fc03700760f5a1c7c4b90b450d3e4cf834f13450e2e4d1899f01560d3e01c80d2862310e421d82c281df23ec07781510dda111c188838a81df100c077838b069e00521c6c38f071a100c55ec44702a1136620c84d8923f00c401a83d6829b03ac0a7814d01de247a4e2c9c508392aee4d5854b9332152c3014a1f825605324b6ca1f056d03ae09380eb029524662c8896c889b113448c4ab98d4e0bb235ec1270d792ade06f86f2956b07640fb4ab38d8e25d2558c385077d2abe29485ea955b076415e4aab888a180a554c0b710c52a9e05c8862945f03bc51748678182219a3acc46d08d61d62507c11d141d179e29485e6954b14542e085dc954710cc3824aa18a5207ea54fc52903e52a76213847e864f0ccc19384069537133c26684068f072a64206c40b081e10343c14a998f16104c40f4a8589662a1254bc8f31182094c4564a939526225a54ac07703a52a4e444825310f12a4601881fa951f078425046378c6e19ea546c12308b604da50cc45314311bce05b86f29517166c2f34a898c621462539c123026d272e11e89ca93131944348496f931229ca06dc64b12dd035e06d800d01ad2a1e05c86f294f3115453c88f684630a941184a858962179a541c29f13b608f4144820905792a062de870294ff286c53ec91512e929ee05c845512ea29e6363864b143129de2db8a74944b012451245a18982168253ac547083929ce226847c94e3153c20e4a6f880a0542536c183002925f61fd83f912f913b60bf81c889cf139c27684a0846308c41714a55824a2952353c6a70cc90c0625d830094d704740a04a698626101a533c0c110ed29962d28a638b22030443a409f8622027c4934321879e0c82530c13f07e617ca24ec49d0b45297e4ce847e8b07160c2d1491d81d2045a032c065055224722d4c64b0dfe16a252ec705133a120252dc3490d75246648c83d094b30544335c09b013a0052249c4930cd50f2612383c889f309dc27c827e8d971ad436549fd80920722305c60b13f9295e200839094ab0b345074a53806a0c024e0c37d138217ca528c70b039d0c7e354831e92bf03c44af4a4f8b6e1812526c04500d127ce2c589f2949716f42f94a498542264a523c02f00520dc2522c5b304820f22521c42d0be5290621885f493ff182c4ff46f9882e1be251fc4fb0946138428c86c30db928f60958150947700ac034438981da0e22505c58b141528e6184837e946f00bc17f4a3581be047409f4a3388a611fc08e86c50e9e04fa518c959027d246648c86c708fd28be0758014945b16f42fa4a2b888e0e422d4c9ef0bb50e2611f80ae869b0d341c445a58b5212642d246eb82ce1bac11449df86920dfa35ec0eb015d18b631686bc937b182c4a849b1896a0c024d7c45b131526960bf8218932705fc148498f8c4a25424b4c67f043d255e1a4837c91eb114c47a4953847a0a22490c99f13460344180491786c210b42ee490382fe0a22425c0b113491c2e015802f07ad1c06079804b080d1bee05883da8df3117424446f788aa25a2094c0f102511bd622d89568de711a44d8446f88d226ba037c46f00dd1bbe22a898e8cab11a432a46ed88ee2482372c469122d1b8622d89928daf0b3448146d3895e254a367c1951095050e2378142890711a4241437f88d60dfa1e8c3c507a1120623484808beb11b42fa413f88de04fa0a2c46f028917de23685f68be711b42f9438388d60e0a1bec46b06f90e06235838088671b3c21946518d9e1942003c6f5000d18ce37a86328cbf1bec32f46c38df61b92357c6f30d5d1a1e37b86868c531c0431446ad8e021ab2342c7010d091aee38586ba8d171c2c34546938d261bba360c6930dc11a9e34986a68c7b1b0c31e46358d8618d2249c6f909251afe37c86ec8c731be431c44938da6124a35ec6d7092510ce36084328d771af421946298d7e10ca1fac6bb07e9001e31480069343170c09289de88f711a423d414188de050247ac41308fb11a423e47458832118c4d045f988da17e21eac46507a9162623889bc879713043a243c987921622057c3cb015d1236238848c891711c4245448988e212221eec3c707b90f5e1e383d687b70f1c1ed460780f623d21c5c47307150e36239838c871311cc1c4438f88e60e3a1c8c4730721181623a86068c0711d4301414f88ee053a0a6c4770299107623a8604876310741d849a98b6226a2485c41d121523ee23b88fa82a311dc0a84a29861a101a513c18509b5289601480669447127427843d5878e16641ea4a2184b609744544a1f8d1a195a50ec0f105191c0e2c88702876311c422f83b109152476074891c9437116c4cd495b8b22256a381c3c508b61c0a4dbc471136d286608e8134942f12dc2794a158b7a116c2ed496788d2259a381c5db01821c0a4bac46912e9284e307895092b7116c4b4447f88d211fa07bc95b01ed284615180cf0c19283e23780df0281283622a80b91335282e05889a2941302c40894a07887611242f646a98dee1aa2502c53504251a7e368899b0ca71a7c3294a0382c610d24f5c47513d51a0637a868092d7114c2e1890182460b344b583e507c6)) (q (ReplayFast.packedGroup 6 0xf2252bca5708392c1e2288b1d17052a76092897f0e9e170c58344318b221fc20a2c143028a10c41f645f98e9e25fc2fb85f9086227c2237c2cb0d2a1a6c237897f133a2a741f64b5983ee142c0f84b578b7a17724f5c61113d513a62e28a4f16ae15345ac44e389d2138a5d8c2950519138e27184a096d30bec4d541cd820607322d0c5a104ed0a3e07482a9051d017602e8b6893a3091405749b98a6217b24ccc233156911ce23989d085fb0bf41eb4609801213dc344447d82e207ea1cdc4a10ba626e218fc39b063e11f2121c2430521179654d84f087a302e41e8453f8b8a18242f2853f13312ea65d482d289070e9c24146718ce205da5d7c6930cd92eb652f869a81cb03140724bab884203343854985930a268a5d4c6970c9627ba5d3c59d12812e9611e8aac9747162c4a045938b260f2257cc19515f12e863118898973f0b444414b9d8b262e2a4eac59d13a92e6e25d84b9133d20764e685dc902f29f4546481390260e9c1cd881c9027205c1cf881297330a845c449f985aa27e409b40e5825a03925cbc239056d2e561638846972711244e74b91824a1962061c0a50185273e2db89ce971f173c5c0468388be0ed424540c381861a0a5c6c91f0125175e1b08b5b0bad1c2e17c870b123e2afc01e4997932e05025c5c991149d2e260bf8b878b6e0a42306c295016218321d5c3ab09152e1617d86ce863f0c7c36445838b4a111421c858305f612e41b64b8388a211fa5c0c547149d2dfe310889892930f5c4a489a2931f0b3c4c7491788ae245a5bec9cd026d2dee2a4857896f305fc1584b7783b207d25bac387080d2dce4fc82d696e30b2c44d4b6f843a0b5a5b6c1d90621277e1cb89de945316e45144b6b8b6e269a5b4c0e9055204525b3c59b0b2a12825b2c615075e1be25b1c5b716b914462888350863b0bac18e436396b60d8a4a0c41712812d8630a8aae96bf05fc15081c696bb183c53a4b1984562c625adc2eb0b161b3a3f5c5bd0b821faa5acc5ed148a23e25abc59b0b2a26424e7c999139e18125aac59913452d4e19384f496a30d2407d86bb07ce255a5a7c34b15b12d3629384c103e92d2e0198b26893b125424e4b49953613ba5a3c2a705c12d161378b43806e05d25a0c33709ed2cfe0558248936316e42d988f88a57073c0e384d10a5514ce19589b0858302ac160450b897a05d224fc50b0a65125e24b849f0b452cf602280669677184c4a74b398b6e2cde0bf8b3585120a440768248966716dc20e4b318b0a2c5a597c4b909760f72596c22d05c10d561aa86ba9657077c1614b298a2607da593c4c102e92c962c5823904f52c8e0ec8216940b17cc0ec817f14092c86239830b06492c7e0ec821293fb27f40e74b1d9226262a28ec51d09412046408816b13fb27f40344b1b8432076c10b4b1982d613b253bc61114ed04fe09f809507212c5e26085a2962b0af414082128a1b112c286854f06a12c4e2c185a3048e0b02588c70b02212c3e10e872e919b223c24388cc8e2f087438b4b0d8a2a17621a1c2a102d6071a121c2050c09039612180af81ca02ba182c343067a12d41824b09808a00a40354b038b6e264e07482a913252b86078814e9593065c56a4aa588ae2a92408c2ab1605203e407881094f3096c570495d823a257249ec4cb1279260e0738ac892fb0a7c4be45b181ce16c2377c4170ddd24fe20f898287ab10641ea48a184720aec0e881f690930a9c074884890a7030453c4659856e1a4434686590e1a2c22427c9970285180e0ac813a8b63054c4d6453f8b6a16c44d5853f0c050c961e3893e8097012c19283128e07256c2188702909b0d2442646cf882e11744cf45eb889217aa344c68910a61b3c45081a1109d2c2e11682e296130494583c2cd0bea27c61f98140916317242f548a58b6e27c2429c68910a622940c788b091eb23d448a89d892df25bc0a04b0581e20a42581c16b046a073a580c16b04f11bbe22e83d68bc3103c37745d98bb2109c2f04545853e0b822a0c5450a821282147c17f051d2b460218ad095db0124033443f887e10f44864a6d866e01aa0edc1db14d917a62f48aed0bd9189e25586268bdf17bc11d4aff89fe075a57ec4fb0a31150e21f843d0a852bee31b8224830f061c1474179844219f431581789203116c2e0890095f301045784af78aba13142704af580862bc2579c93502ed2bc6264817c95df140457245238a461282576c5290c4513b615084ec868b010c1a24aeb823a114c0994ae98c6619f2573c6c10cd92b9603b8ad795ae087a571c41f09192b8612b88aa95bf00640b34add80e62b6200fc01f02cd2b6e196843695b314041118ad78c6e075a56ac04315a7131c568c2230ce205f2247c48f09221462567c07303ad2136184839b06fd212620f81590225206e05089da902b00a45624811902a20441cd881a901f0e941cf83a7101d20561cb83a110291b2e17d836c88fb10441cd847c810302a4040801487c30e7c29b83e10be60f8c1f7847d0d960df21f0c70f0e221ad44ce837d07c211f2423c453130211fa344c6890346065c0d688468d131a240d3819110991a263448848959b06440cb88a2927b15a449e4acb856a22da564c153029525be205896e930705642c4489f849a1cda3a3c4650b321d1c4cf46f782461bda344c19d113d10a653e89d884c3) (ReplayFast.packedGroup 6 0x2bd45d7853c8ae305c413c4259944229e4434825910e9035602180710c7d02ae05580d488df15c45584083859611ba03cc079010526560138ab8889b102c226488188b62d5a353c0270d4d174607489948a3712ac44044af895a146a178c4af05e10f4620783d0821b071408645938ba2164a288c02d182102160428510902308d44084b5188d62d42241c4110905164e2d9859292ef16e44bb42f1804e0bc2611c8f913622d860c28290879317441e44ab9895e2ae4369471d895a059a17ec46305f91c6e38d871c95bf12b456f4a238932288a4d6c9ad080a269a201c54f080529be552808c94af153c0508a57080617ec5374a2b8a9e039c050840302a2100451544f982d613e2230c4610b922d82522c6ef04e61b3a504c2951411113605c844c8b4308f414f85a0943f291450f4aab9556083c0a74c218162162c60f4a7d94fa283260fc45b1317286c3298707131525662e0846b0692256260dca0117250dfe1bf8535183530762108802983702545f04c1981e22e624fdc9fb17bf03c45ef4c17841e0542450c2df114118be2c5898a811b170422d8a8d1436177400e8073011a18bc57f4c158592304e2e185370bed2dbe14e8b6e979b070c5e6443d888210f42034a31816228c22f5c43b0bd523d602a80f68ff7114c47a4527858e1fea28ec5270a3918fe27d863e982306fc5934c0f97060f8c5164c0d92662a4a605c2c911a5302630a89b68b8f16542e34c078b862e425c9c0f11726250a602c5b3048e0a3248ec2a7123925ee2fc897a848716dc1214aa388fe0f944b8495995462a9246ec23d053e237205dc299017627d2162c11d0bc1050608e8a1912b2050208cc1190589300e50689bf8c8a26fa252c01b09490bfe01c82fe9803055c4bc4bb588aa2ed24f1c11d01be278a5ffc15b027514ce1b3853295cf12d45294693850e101a0bdc4c709c22b9c0bd463f8aae13241bd80990a7a1a4c31f4bfd8d7e14f25fdc41b133d0406023810100cd137e26384de916314a44584bc183062f025fcc8cd11a52fde33586ec97eb0a6437945f9859617e21f6c70d0cae170c1f689708d3b048c34e46a7895e0bbc35386d2970f0b2444d4ac180762b02557c617155d2aae4c38449149d29160b18a3d02c101be22a80b9058e01ba4cac2a7170d1abe1658a9d1329193e08e899705aa0fcc34a869712fe192c4f785f48b8f171c52245d988ce14c4458442d859626d21b1c64f0ca61abc38385dd0bb210b41b143d188aa0f4252bcaab14ad2f8e05881309773115405c81328b13055c2c44b2b8c92192c4bf86c714d717d41f1847e8c77001c31d8098947b039c51e49cd823a0b2c09b86490e9e25fc53583f3145904e64e681389483039c52045e5896e179213ac4c104e912962528bb8930304ac2e782c291d313242808be289bf05f457384de88070284302844508920e44201815091cb0b8c1028b3291bb254c5fa82bc91b726044ba407b80f6024a218c4310ff922963cd87ad8f6a16443d6480388ea22923eac80d100616443ea482b90561f7c2c888208a1b11d42fe850c91b3133449284f68ab723742ad88d90aaa236a46ec8dd11ca1584474418d919622b40c688b4944321c451088c8951700544fbc12f165514962928a8a92af11544fb40ff821603fc203401f895a007a1f7c0fb12fe255c1f785f28757117c1d54bf583fa0b82563c29f05c5244e4898ac697e703c40a9898305c2053c040820307f20a4232cc5c3024a0b3432c4a7f816e29fa5f8c45b14852fbe2e082be97db04ac4874bad975a0b5252fc3e314bd2fae16789ce9483055420f8bbd0102052a32ac29716dd11be34a846f0caa25fc1f18a4094df29bc3024be9859617e44ca431f88220c2418f4b9f81e2250a227c397158e113c362494382c6052a496c88f173e222a45fc2210cfa18ac57a48ab90c6225c12d888a914f13fc4a1488186b60c5c17642b5911e0ad4440486f84ba008a12ac92d02d1094e198830e84a3094443488ab04aa229a128c25110de094c43a425184ba094445f4be78ab22bf25f2c55715f90436086833900110cce19984f68b03160411d466d8cda19dc5f1c17d000a075a5f0c0f1149e2f7e224815097bb0b2c037430f896a13d202fc421061e005402f833c97b702845ecc16315c12f5e0ac8ae297ab22b443b825111812f4e25985a28107002c0414b59926607c2041c08316b12bae2c886f6946304745188aea97a3192c363848092cb25944a04bcf8a1607da08bc9151435020608b8113008a00ac0404bcd805a2f2e25b81749687039c0a9814e9623106c0668b1084eb09d45a14bc9802e016a5e3c4a3098e0c6c2b084e093bb0424033470b93ba2502368c4190e151a7636286d10d161a7415b82d304722ec21c0c0fb12fe0e025d1c45b0c961bfc50d8ba313152f1632486fd143626bc5d1c0b117452f0e47b8913135d2c9e1388b269783135c5344bbf845e15042bc4a43816e01ba227c46b089e296a054c0a901a50e061c1838107de290a423c9750da21a74363864b0d8a25fc34584530826170c16481230bee0ae442382d5026e0a7456e4bbd81ce05540a74bbb8966127427a4bb986320bb22d0c5a104f52ede229847e976b02e403741458596051209fc0dd080604fa5d9c9ab171505164bf874f02892c7614c896293a304b44e843c98b66))) (q (q (ReplayFast.packedGroup 6 0xa9c2e8820505cd004624a844108720d3c4cf8011014e0bdc53441738b8a1d9a0b2c453085104f61908864818716dc53840a588322522025c15515c500c61678b928027004c39b401d814a007406185808027004c02585c500620f342c88176806304f40b9878b009600c4009816505a61a5c167813d0b8a173c0b9877917462e4c0af41738096004c018816505a61a5c32582cf0b96173c22d8bf1016e236c4ec879f10e61fd459f855a82cb04f42e785cb052a0a5c14c8b390ee104f60188013009617142e785cb0b7610e409e88c30b8a05940b981778b4a23420b9c5cb0b8a173c2208439083605d459f89d7100505962e585c50b9e10e412d824f02ca1fc40ba85b703b5059650d898917dd04f614a810505a605d434a86970fe21a2c32586ff02460adc22d89ed135d00c644780138b9e004c163873c8027012c22d85cf0b96059459f80b1027a1124009898702e616dc16785bb08721db414c888b056206243cf8123143603dc326865302fe1a1c383887d052601041fd80ed02ee0d3c06986690b1600c432f82630bbe007c42c41658892004c4c381730b9e218c05b876d058e1de209ec4490026261c0b9804b0b8a173c06b8a6515521dac16387768027004c0b281730a8e11241678b330c1e2e7a009c165027a0aa41678173056a004c2fe8487090a17142e782cf0b9610e42ad8b3f12920c0c11585a50e9a22ea181c5a50e9a23bc2af88de80270594167817301e211240a8813d0b962ccc1068acd0b0e004c0068991040e2eba15ac449173d0aa60b2844902e60b3c1548b9f02e6171416785cb08720ad412f85a5105623ca15ac0f10b96173c59f8acc8553059407881730b8a173c16785cb0872189424282b5167e0aa215ac9490b4a1e4441580b710e90aa61678acc82cb05cc167815a827b05cc2db804b0b8a173c2e5813d079a164406b82cf05621694154413d82e6173c16785cb056a04f4163815f02ca172c2e285cf08720c0c05b825f0eed0c0e16785cf05621de414c8870856b172c2e7831306060ad40b2cb3f059e05cc0af85b70b8a172c21c80d7082e035c16782b1051a03b4069834f0056162c0b2829705321dc215ac2cf02e60cfc15a430382e6173c16785cb0632156c59f8303067f0a641588870863311240b982cf173d0c4e0b982cf089202c405b82b506062e7a186c20f16650c0e22480f102a205cc2db85c50b9e0b3c2e5843905622cd41078b33090a25243c542b5859e172c2e2843902be1dac12fc417129105ce2db804b0b8a173c2e5843902e6076c12f81750b4a21d4060875a855321d459a825911920a5c16888bb035e03043e5425f8b22173c2e585b703b6171421c81750eb5076e0748b3f020a0a320b9c5c50b9e172c21c817316061ef414b888b03b6225c2d285a3162e12cc0ba8879112a041c0d3884283b7162c218841b02ea267c59f8c0c82e711244c385c50b9e172c21c82c702e62cfc0ba85a50f5a225a0bac41b129105ce1638449130e03a42db85c50b9610e41468173052504e622d8123027226ba0b9c2a901d2222415a8173112e169420d89491622031c0ed41738b161eb4549841b1266267a0b2c855119212fc2d18b170966231445488c70632069c353414b81ce05540a5410b841e22d2057c45b0b7610e432586ff026a282c2ed404b8096171405787b50b8a173c16387fc815f173c2e287fd00960594447810b0b96171421c8b0309ce230c08280af10e6030441141658b8a1ed2085cb1d0f2502be08581051291012e0258479089203c40a885c5059e0c3416785c50b9e297c025847901e211244a180af0b0e00342e58b3f04722c0c52b8151013a026c2db844108ea05cc59a810b021203fc0b283030e5d05962db85cb0b9e2cd42e685c5088210e423a84b902ca1f4434484e315360c4a0b2c29508a605945938a21126605d41ee849506260cfc1c984810d8e1a143a6825e89732c3c3b141738b0e00342e785cb167e114c2e685c5088a10e40c28281041212840b981f309822f3c49983dd010e024c1b6839309021b1c32581370262048c06087f282e712f425c8258815f112452b80f102a216dc2e585cd0b8a110421c8475051a0a4c0858105030a2f0405784a10cd61b442d2817304a1012e52f85c5059e012c3af855b81e20554566404b8b8a173c52f80f10b962cfc0258b890ebe05542738af510e1139e14b87d080971714025875e861b081c599822f0c490c0e2c3800d0b9e172c59f886d10a222bc0ce88a3144222e2025ca5f059e055415885b716ba297c0aa8281052a161c00685cf0b962cfc11c844914ae03c40a8809d013617142e684450b76110421c822b182207441068b33090a121c488804b1356168c267830d0716293418181cb03d207ac1b7855b074620ac46f404b892a05b418984e70396014c02586ef0e7e048c15d868f0d22191c32889570d621e32608c587001a172c1098991175f05b40f881f30a5e024a5bcc69705a92bd605b8722959b16dc1468b790525297e22489869147172c2e288a3159a097445c8bd3117527c616589f114591a6e2e182c905a625cc52f869a94cf035c5334255895a095428c4ab98546045253cc55909f60d7c28c4345832e0d124eec02d037e27724b4c63512d128860e08bca90d3129c0c884c709c118fe01f805a815700ac055453d8992) (ReplayFast.packedGroup 6 0x2eda218c513133110a60ae88dc84bb14c412e8aad045a0764206c3cb03e50ffe0ac822d168d04a650788ff04b100ae0aa841f123a04a40158848803b048c5f7845b135e286c54689ed00390ff60fd81f11736127a1f7cabf14a10f0629b85bd08ae14541a483ef0d561bf42eb43bd859a304a088c41f02aa039c08843a788be11ca1d1c0331795069e42b88ad034e239a109c54104250dd604c863d0cfd0dce2be84cb0afd0d9608e80df137e2ee20a6c66b02990d365118248864f11941ee431d859a2ed2092c5c3024a0b344b68a5486330ffc1fe828c85cf13c436c82e6860712dc27842f58a9a0b9e2da89a681870e4c061429b8b6e03c4555829084bb172412dc467137109661658a2d0b5a16bc1f485bd08da116c08e895d04b2273432b86ff0c52220427e84a906b2124a12cc11d13e109462288aa5074a29720dec2ad04f5061634f88f682e708743b0414988ca2d5209fc0f114b104f622d85a88273155457e402189560084176410f8aaa28fa07bc75505ba1be2076c4a7034e059a061c46706e502b625b81bd09e5029625b81bd09e1024e55d855080a7229c31b82228027114c5e881308023167c4d1400d801a153c2248a5701861cdc009810f00a605cc18c812308b6172c2e28445087200442148a7f0f161db43c885b7012604d454680b1010e03b44a48b07015a0fdc2c5834d07ba0d9420640938c92192c3a786c7027e11ec59087848023030c3ae400d81861cdc0098053063205cc2e585c50b9e10e42db8303002203b407b8093052a10e42e285cb00a6030c2e780130b6e0c0c00880ed001a1cdc087831902e6252420c80a502721e3c4f187ae82732e0c5838a7f0d92162c3c287710f121aa41ee83a70612137418e40a58f62278c3c840938b9e172c00985b7060600442e284390126029421c85c50b96014c06180ed0e6e0c640b980f78246256c40f8a7f0f1503b62048949014f2a64205840f0f1d024e2db80130b96173c59a818513560c0c0088093001a030c39b810f00a60c640b985c5060610e40538949081203b41e0848481db048c22d80ad016e2764326864701da1f3c14d80f681db203c3fd40ad8f0e1e3c2188790814f048c09e8783077a1e2a008c05301ae173c2e58b3f016216dc0b9831908b610e4008828d07f603b41a7858b1315004602980d70162030c0b983190246116c14a80110812106450d864b0d8e2e0c3c787cf11ea2062008c05301ae173c2e58b3f0b6e17342e2843908ea029c0088b170b9e05cc18c801300a6172c59f843901ae17142e685b7014e08b423a80110b1602c40568087027102b604981fa814f035c25085a3030a0d3c0538292812716dc39b801300a6172c2e685c508720e3c0568093094226440c2822d0526084c1fd80ed03d609441a780d68127144c0b983190246116c04980b1026a05cc22d85bb103903de07b805513ea1e92049c51302e6116c2dd8439012502b6289817308b6172c2e785bb08722cfc056899101272cbc40e8092815b004c2c380ad05ce173c2e58b3f0b8a0e3c28985b7021e014c0b9845b0b9a16ec220843908ea1774382865101260e2c59783dd07ee128446c8a2681271cdc029831902e6048c4ab86e10f15003639b80130b9617142e784490292024c1c7825b130e03c45998587167e0b7400682591712142a049c14904ba112400980c30e6e05cc18c845b0b96173c22284390b6e096c4c38b3317c2161c59f82dd0136003459a8209030a26ac0fb81f3010e024c26084c3151a0db41ee8a630c960e4c3638481103d09760098449130e0b7c59941498e6e0c642e585c50b9e17f44c88bdf041a05241c784bd02ee23cc4568b3f04ba21da0a4cbdf040e17f41068737021e014c18c81490b96173c0bb88bd11da2cfc2b28877016e1c7a0a4c1730632004c029810f0186172c4c88bdf040e17f41728149074617fc22d8445088210e423a88e1077e0c9c17a8375010e2a3432586c711ce22f447684810ac620921d1c5ff0bfa0f041c3843d084612141d188e0890b111421c86ca877b0ef43d587c90536278a1dec8130ff5030e00986130186004c309810f00a605cc18c812308b6108424280b101ae1be409a86530e0e18bc3678b8505ee0ef2242c4850b96171421c825f0eb5121639b805302e60c6409185910bc21c82210c5cb0b9a26444e2440d88720f741fc83f70b96173c2228b6906e606142a68b3509b60a941994313811a0aea154c12308b62df44d741db882e0d3a0bbc8d31596230209ec40d12b5044e01386ea821f29dc0094053802629dc0b9801300a6076c2e585c50b9e16dc07482a702260a3420d8b3f0b4a22aa029c1730632004c0ed81770bf60aa402983130836044a029c1db0b96173c07482a702260a3458184090842106c59f87b909ee2edc3eb87d9021e1b241d384dd1786014c354813c88630e944898aa48553004c21c82a90fb505de0b9801303b605da189c1230fbe10a441041db862617ec39b85cb0b8a173c21c81db02ea1694531875a8853102c4ad433f815e2aca190c0e917820a4a009c0130e850c662e7873c82ef05dc59941138b96173c07482a712c22cfc0894313854e23942e84303854a2cda12dc0f1130e16dc12d828d05ba2cca173c2a517110ad65cd82630af10aa63098bd684c712d4259899e84b703c460b829282ef)) (q (ReplayFast.packedGroup 6 0x192c35686ff161a162c28a85dd122e27bc17586fa82870bdc1ed40c189b230843a240bf80aa0c7a03ac4630e8a0d3c1c388fa80771e6c14c876c800f09dc01d80070e6e061439e807512aa1c9c08e82cb079a255c10d86490c961d3c2fc8697028614d41698095052e26943964075800e1cdc13b81850e7a030422a8721081e2f74381855b0e4d001e03a827705960474125846d08aa0f145d280070e7902d6165888e80eb00ec03a87270546290203ac46b04ee0b2c5da811d049611b422a83c5174a1de4003c5c3153a0fb45c886490d1a18a409a8137057201d405f80b50a06075c3398681000e08ec07185ad134111ae13b87270e422e9439e81230b860b2450686490c961a2c4bf869701e20d3615b85f505a608e42d58bb0849f0a7456c414588d6296a01dc03b049e05140c2873c849f093c01d8499028a148c3e9424f807605143fa84990fb606162e182c9018211544cd86490d160afc325869712fe17d416983e3049e1bda01dc499028a00ec22a88290fc606143ff4145869a12643ae88f70d8e192c2af81450b0e214c4ab87b50236243a0a2c8f70d8a102c22a879b059625ec0a28bad0a6a025410d8b228ae3035c553455f8eba126439b85870ab72fb43b3434d893200ec41487e3069a214c3db434d807620a424c87e30b0e2fb44164279887611242f441df869a09e20c3c1e103be128400a85b9030d14be2cd85708933092c13b875d0932148e47b86c70c961b144bf868b08aa048c2e182c914e60ae415b899b0bea17dc039850103ae02d42d685ee89332e9439e448585920b2c3cf447d823a048c3cf427780761da2065c0cb02de09da0c2c0c10309110e09185c30592266c05884848847039c148c28d052208fc0c18bf687a30b2c32743cd85960304327434d93e609da048c08f012228bc52c431392fe292a150c12b1219090e0508a3c8177058c44c406f81e2127a01dc03b00de00345c0403b84860c4c05d89ff0486030403782a1017600ec1e685a5069a05543a68896869b22943da8c1f0f3d0a8605d8a1304860a84189c11d12ae192c34b803b05a32c0c3b086550e590a8601d80bb12aa1c9a05dc243018202ec22a875d11ee1b1c32589571336046c487873c848701bc39b40bb80de00345f5406f80de27fc01d89e9054601bc39e80bb0ecd081e30789b6817716dc5818a410e5a2d7439381730b461d82037c03b054627a4074845500de1d7439e840b08fe1b1c3258a73010e171c2e28a4f04862644611847c80df01bc01d89e90b6e03a422a875d0ece1c9c39e840b08fe1704163869c80df00ec4f483c500de1d743b3873d0ea2102c09185c1089e28ac3ab406f8076279411c89e908aa0d4c3ae87670e7a102c23f81230b820c4a031c52f0a4500f646982d1119500ee390806301760f3401d80b901ae0a84103864d0d720f4420789ff007a2294381806f0fa50a8630585a50e9a21d205dc063007626f44f082a1081e1f843da811d017619144ab42a1881e1c0c39b406380762d8c0318ba50e4e01bc39e4207817211545068135023a1e7a093c0f10b6e17ec133829280c703c45cc89e100c60a7439640638e7a1cb4506817316e500f63da806f0ff900ee390803d00760f340538b8f00c500f601d82cf183500ee1e6803b007a035c093820684931ebc3cd847f05321b32103c78f0eda214c3b94127859e057c5534063840e11543d7879f0b0211fa01ec5b700760b3c2ad854f007a0804102898d024e0a5414880dd00c61e3c3c8876d0f121de408e839f058e25ba031c29d0456018a103c06f14f61fd2093c2cf02be0f340538249040e02e409380dd0526099c4314249879a029c148895301ba049c103c78f0eda2e543bc4127950e177a01ec2cf0076057c01e82a11106049c38b8790824f018c10e87b114f62092031c7cf14f61e6201ec2cf0076057c496403b80760b3c2af8163040e2b8201dc5b7059e2e7c09384430876157c5c980f10bfa00f423a83cd02c62b840a6820f052617ec124834d0542018c06b892f007617821a6c4e90561018e03181ca8493108c5ba403d859e157c26582cf0bda0f3406b84750bfa16dc5cf80f10886049c1a682b1037207141498249093213bc49281c1059e2e7c0938bd90cd600f404385d70c961b1c47b875c869b16dc5c4834d051917f616788e28bdb0b3c2af82cf02c6306449e84cb129a2e4c21a85c50bd917ee2db8b04829b03ac0a645e190c622441e788968ab710742ad86048bbf300c3fa45d788aa04c453980b90ef1172e43d8887033a21022dac1f3169607da2d4c12314de170415d45a3858e170409182d50d2a1a5c345864b0dfe29bc15c4587818224622c0c915141913ae1a9881489cb05fc11782a11632240c27284eb048212840ee821281c30384316455f949e2ccc2adc5c50c490eb60508abd0759154650184e8803b1a3400e454d8b660a32206c40d121113e6153896084fb162c13e40ab815613e227ec095146913ce3098b0a89cf074459444dd8c322c2a0a7c0eb0cd6053a26dc09102de2a82260c6490c961d3c3638aa2897f00344e743138d8a1b1c345864b0dfe0c4a25cc00d13d512ce1538bf2893f1b144bf85c3059217d42d5869c892705745964485972e09ea239c6c50d8e1a2c325801d8dfe0072233c2dd111d115e0438b2888830e7c1c0443d8d8e) (ReplayFast.packedGroup 6 0x15944674115955a243c11c838b0236098207dc0b1174d018609b829d00c1019600380650f6e1e5405f87fe80cb11f400384850b7a03ec5d18bc501ce1a5c38683ed0d160b5416985f70f4e1db4032829d169d03ee242879f02521de2073c5bd08da116c5d18bc50e1a0e0c35d40cd858e2e8c5bc40bf9746195c03640838a2a116c2b381850de1019623e82b90f3d01862e182b915ba17da01dc45b0c961bfc5f18964805f18545ff401d8e4202dc39b40078eba001c3ad8061003a1cf2008c0110941007601d801d0106039c20d82cf00ca16dc05f89cf087200341eb82a3084600bc08a40bf81060194066801c80cb007401d80f5073d00ee030873d010600ec500806505921da2032c01d010600ec50080bf13760184229801d0e6e109c3b485c30d36093414b82bf0e5a1a44032899d0abe1d2a05fc0610a05020e04182cf02c2007450884bf059e2dfa041c061003a0b3c0b08453007602fc3cf853f0ffe020c24281410c1a0b4a05fc03b1392007420d82cf02c203a43b484530d3628242354061817e01841678161016a1c9a030c75d08a600740188ba50486276c04a812b08ee03a420d83c70eae0d1c4e8813f05fa1d441cb84810d8a03ec4ef884d060e1d2c20382f900c21b442d983db068211945e940bf80762e3c3b4406f8692156a018c0070eb500761678031003a057c037876d016a1e52037c01d00de02fc1dc801d00de0bd405fc06f003a00ec2a980bf024a10b4423879e824b001c3ad803b0aa602fc00e87af00de1fd4036865b0e260964413859d024a08e44b18295053a2c043e740bf80de007401888290f6e12643ff406f803a01bc05f842d0e4d02fe5d2806f003a1f6c18f87ae80df007401888290f6e2e94124401d806201bc3c7879508a617f43bc869b0592170c235801d0ee6093415f86910d1a26743868a6a803b114c3bc82c90b862cac23580b10d360a54003875b003a11942ce89a3081211fc362868b088500763bc8007003a1e4a037c0310bfa01bc3ae89750d8e192c05f85fd01e2001c3ad82cf0292127c5ed8b9f0236114c2ce80f1026a101422a80b11492106419382eb056105260188768817f17f401880bf00df01bc01888290fea0e943ed40bf817e25d436386ff0c96114c2fe80f10062001c3ad82cf173e10ec08d813501621da424f87fd142a162c4d1840507ba10641758a4917b60ac205fc5fd0fea00c441482c9059e1884469403180620524003875b007608ec2a38b8113921c84222847d12ea1b143a783fb067e02fc1fb8391012a28d439343fb8ffa01b43da40bf8b7610e4229847d12ea1b1c325813501621bfc362874f07720cfc2ed83fb0832162c5cc83dd05d60ac403687a90f4a02fc3cc42b18fde1fb405f87bc84772e3c01d414980621ebc167815f00762e3c27487f480771d840a482cf0c4600ec0b0889b0ed20b2c393403b859e052431180070eb600ec073842104760ac428184530e7a1cdc3b4869b093e0a5c241872d00ca1d2a281c0b1084f1cf42358768856320a460587f48477001c3ad803b0eba0ac44e88bed01ce106c095823b05fa2962210c0f513761d745d2873d073f001c3b4801d0ecd0ac61a38a3c82931d8415880070eb600ec20d84210b8a293c2a781490162033423e875d08a604d432586c709020e7c3d484270fdd05262e2846502922e744d140cd81d203341a386ed029a060c08285fa88430b3c25f82cf0c4a001c3ad803b0836033c4e7843900220f36210854a8563001c3ad898f0076119420d85b70b2610f42cc8b9b121108ee3b3823b0ea100ee167803b079a057c5d0403b80760f3415882f5059e057c1dc876d0ef213a6163888e8773114c23e89750d8a1b1c3a7864b026a02dc3cd806d0fa50bd63c787af0fea2c743ed42b1879a0b3c0af80070eb613a4312889880770b3c17a8623079a057c01d876d16e21e5201dc3cd05ea0b3c31183b9174a00ec21682498a061f8a01dc2cf02be25d4363864b0d8a25fc2098453007609243cd87b7111a086c5fa80b705620fcc4f78a048a3f1ec45b7879887730b3c17a8623079a057c3d78b7110510bd64a883cd0eba0b3c0af80070eb60b3c312859308ca2dac2a785b705ea10f42cc83d51212147c40783b911250f3639082cf02c600c431185fd079a25d4078859b093e1da22cdc5fd0e790f363fa8b87105100c63908031059e166c3ae845312ea1b1c32583cd13b21cda2cdc163143e26b4106898080df114c16789750d8e192c1e6816500de1f8a1e6c3cd0fa500c6003875b006213a623284e8880b0fe4202845512850d8628a86ad0dfe0d845ad8b0c8b0f0f24260c9770233174c08c84a0874f027c09783a6884f114c260899a863f0b2c5218299016e109c18f45818b16212a2afc41108fd156e1ca8a388477114c11d4523819a0bf2283c299082a278a21ec991134d050650c81410c960f9421e450381be2fd224cc2c713690fa614c83e287070fa45164381861202be2de838307021acc32180af01f20fcc4e04347818e033433540af878e10bc1a380af089511ce17c83da88d70b2422985c31656266a00ec5bd08a60b242398b2b181e007438644558876046c4c243a58b860b241d243e397520c7a1e6cb9f016e279a1d2c0b7070f0a6418fc97305a60fcc1f1869884ef0f1c5cd850684770e9424086c7030b)))) (q (q (q (ReplayFast.packedGroup 6 0x55420f845f0d06187c02540b5951e0b0a059c4a3027102be0ce8bc6813f0064076402186be0082045c26b1661022600d851a80ff00d4299407d85562042037c4c5021d01b622e841703f607cc03e8b8c80cb16140ba406180fe2e3201dc22f163d00c60748ab8805f26a45c5401d8b3e2e12003c031007600bc003841700c20074032807500de01b4604859d174e1d14064800701e21cf43b487610e962fdc164809f0eae0e745fc408584c613ba037c41700ea03c41e384710b6e01bc1488a4505e62f04149812704d2250203ac0d105f901b60328007005e00ec03080f108ba105c39e87210ece01b45d18207010a1a5c3b08b6f0e590196003802f007601845d2801c80c3105c0aa8523177a03ac335401d800e018403289ff0e7a1c843b48737003a0b242e1838680db001c044803a80cb0184003803b01e200bc20b873d01161d9c00e85b7001a307c4948a4f0b1601d2030c03b17da00ec4ed812b01e200bc003845d082e01841da80650b062c4c1618263173608340ff857a80cb117420b83c708e22e141c5858680c300ec40d8757000e0b3c017803b13c2187c48589db012a04ac003841708ba0b3c30f8489072611c439087670ed21d8439b801d0e96105429b8299070100ee01d80610b92001c0178417078e01942918727074e001c20b802f18121d5c003876113fe1da41658537024a2fa2032c061059e056c393800713fe02d2030c00700c22d8c032872680c31c9c03080658ed2001c0a4876680c300ec5d2803b16d6153c2db802f000e117420b847100ca01842c5806d01621d9c09e869705a21cda036c3c709b205d42c2832080cb1c9c0178007059e056c1d887670e421cdc283874a80c316dc5c283c9087900ee39e8007005e105c01d8c0913fe01844dd87270ed2001c163847d0b860fb454e8b910d5e192c34686950472086c0b982b905a61cdc396853103a209340bf828f026204d420085ab0b7216cc04384250dae26842fa81f5012a0fc4387816d124e085435a84a10eae14d428780c306f90186003841718120b3c0ad83ab0e4e1d843b487210eae01b447f83bc80770194030803b1606033439340658e7a1d9c1678061000e056c09d861f0b6e11f45d18bc50b82195c34b868b00ca0b1c393408582fe16dc1498b99071616144a2894880cb0b4c15b829504720a3448180dd12e2147c3b64061800e2d8c01dc0650e4d00be003802f08ba0f1c2388061103604ac01d85c908960214161403b878e001c22e8061005e04ac4ed809b015e206c01d82cf082e117430f848907261d443b087570ece0f043b440af92a214345b540618076001c05789ff00c21d4439e87610eae1d643b484590246170c1cc83490a6e3054386870f0c521ad41f3837c80c302bc003802f01422ef44ff873d0ed21c8416480610e6e00741f4406181422b8407883ad174e0184068848701dd02be057803b000e00bc3a8873d0ec21d5c3b3808b08b2048c5d18bc507320d244ac85c10d662d441f3837e815f00bc037808b800e0226078873d0ece02cc3b4406f8b6e100a030c45d082e16745d3892101a203243a38449027d00ee01780070106018422e84170ea21c8422c80bf0e6e007414c8115000e00bc041808900c202fc00e872116c61da439b829907c61d4422c8757082e11744ed809b171a025409580f1078e11c43b385bd017a10ac08f8121011600ec09886970d66194c1b182d700de1c1c289821b0e962854514858b16ee1b3c1e4838b09860462045c767003a1cdc3908b630eb21d5c3b48751082e11745c683c708e2022c11781d9015e1d2c51480e10d9e0f241c582f7023103865a6849706a20e6a057c415072a0c2403780af0d661ad429d85390be204f41fa858f0b1a038205fc9db013a026c09580f108ba0f1c238823d0e16165c2cf84c0817b11643908ba50e6e007414c86e10c9219340a2864707d60f7c07c408381e211740414061805e03c40038b6300c102ce16485c302462e8c5e286970e1a1a2c1a64089814215241d7838c80c3001c22e87510e7a1da4030872101070554588814e80c30b2423685c3024611642a9800701061d9c30a8b65107a1d5c1a4814508661a5432486910e220b5403082d281070b242e1812317462f1407386970e1a1a2c1a582d505a617dc12782b8805f00bc05f872701f6047400387510ec21164041876713fe26ec3b48737059604941e88be9132e27e442780b3017a14dc07180890c75049610e872d1326234c4d881248107001c20b81490ed22dac58185350a9e1cb43ab821d0732020a07dc2cf02b61c9c05f802f000e1d541c984170ea21c843b08459016a27fc5b587670a6a153c0418757043608741a4872d03b20d840bf82110cae13f205ac0b50ed102fe01780070e4e03ec4ff80bf1606033600387670e7a1d84396821d019902fe00387670e7a02fc39040fb8e4e050407d406580ca1d9a07dc2cf005e001c0ad813b0c3e1c9c3b4847d090a1d4422c80070e7a1c8409480fb17b900be0038b63005e11843b38727000e2d8c3b4814988b60474165895d0b7a162c4a080b10e11031e06389d0805f1c9c017814180ca1d9c4dd87690e7a11f424287510253116454e8c070d2a1924169889f026901963b4800712ba162c4a080b10dea1cf2017c553000e0b3c0178bff0c1e01943b34125919a) (ReplayFast.packedGroup 6 0x29641d8837031e06740cc88ad11ce232c05284cf099a226416c80ff02c5054e11688b503da22b40a5818d031e215c0a7c1191131052e0038728829303ac0c64145896e24e20a0c1b105c503f625b86d88147132c033c4b709e901460168aec809b028c0268050808f011c080806701fa0ba2026c04d014504be4988af8823f1344142828716a5000608f86e30dce24d433086d30e3a22cc0008af0823f12b45f3410f862a18cc5e44107803212b41a98203036e21744a386730cee1984351863102d22f94257824b11c217541b388d705e20bb42c88315177623ca012c8ed11ce0d4c1b3802506d2128c45e856306a6041c45a8197098e04fc0874107805a20dc41d80490366083c26a806b00ce03a41d983a906520cd460e84071246234c3768287025e2c2c054402591ae23b447388bd11e2009445a81970166047c3714025805a23b445e8049036601ac0338315094601bc05981ab0dce232c351810700490116022806a81130cdc044413f89fe2a24336413d8aca2b441118937091d04ee0c584ad17ca1b8c37389350cc22bc4000871c827301240dd813882532f9c57c80b3095622d447388d709a206d4195830e809f0d9c46b84ab00660d4c5f386e30dce24d41bb86a315f2129445a88e7036a0e8c04781e9116e229c42e8509009e005411f8176823f24d449d41198212058a081c35f11ae0cac21b40898ade046201ac1ed115a079c45b847910ae00d447080af15be19741bb808903da22b456f865d06ee24d40f388b708de23c4474810281f3129c26388690db61b7449a865f02fa00040b3402585da009443b403d917a23b456d88d7095607a445b80f9062a0cdc09488e710ba158c453817b06ee22d433c8049113208844ee803c81f323b41e183bb06f2047c42e8b7b0aa6070c09c856f009203e209cc02914d904d61ad8994825323b447384a3117a158c0f488b709fe049c45a820f11e215e457b84c5077e1b6c1bc8bfc824f131c27086c10cd9043e0f488b6815f22b442b8837107606240d3818f034a15dc45a88cb077e0f0c199828506161a4a044c8a710b900d6456885710760e4c04488d7006a02bc0d3818f034a2b9c1978323116a232c1828285050e0c92057c4ad10ae006456f86630cca18d4360810f096a239c18d8561015e138445a84c50249043e42b8a53062a016c01f8041021d022645684ad10ae0c5c1ad8089132a1a940c786e9116a2f94092c20511e1048610688f0823f00b40228ac3038601aa08cc4cb0386285a08ac4bb14a503ee04388ed03f60d7c07d411186ba0d7c470832d11ad043e42e8103840622d2011c1090206232c43b82570045042e478820d10b9001649a8377152a074c0ea885d000a1244280817d021623c207dc43711ad03e647888b509f614f2071c029167903760cb818b032a239c06e88ac81a72cec14f800c8153034c05485271015034e3d087b305921e72054c2cb059a1f9a045c4a309bd020606980a9058101862dc8b60805700ac07d80bd0ed202043ed810f00c21f8430c8b0b01f20b34398406180c2038c30c873880c3018407a845d082e022a030c471016202e43ad845d082e2504377822d03b20af42c2825f0c3217242ec82e300c20a945ac410f821e044437a87d2822302e43ad80830fa5043e08e85bd08b603d4159810f026a1924329874f12fe1c1c51a8a150bba02542548513045a076410b82bd03ee07cc29a80330be616b42d7824509a6034c435410f8baa02c405c875b08ba2504087825e810300ac07d80bd0ed21d7404081110eb60b1407186190e99044608887670c32234c166873c8223105c22e80b701ea022e11681d9011618642e4890f05c608c443b85d90e8e181c0884081816e175404086f50eb6105c22e80f50e7a022e116808a82232d140f840fb81f61d72032c41b00ca268a087c585155901861e38060820b001c40440fb817a0ffc390408b83b20af4123838b01160e3c0f940d18c3626da041ca9d178900ae0158083017a1d7430c80d101c6105c2c4879a81c703d407140d18c3203d406884170b121c9a07cc46711a502d62e980b481db021c27340eb85b22262041c02b017a020c3ae40e38eb6035c05c887681071c9c0ab80f5010615c43ad40839802020a040c40f0e05012e2d98247143900ae015808101c6012c25987ae809700ac040804a81c700ac3c78081810224fc05ec0070e8502060778619045a1db40ab82e4805700ac05e804b01021eba070c41b01d205d44d185b30b0a0a32040c0f10f1e0a9c4c18b4302a603843ad80810812209c0718a810fb5038e3fb8aeb0fb902f601587af0056012c2d8878e8097001c403402b81c6012c07681570056020c3ad80d70b4a1e4c3b9859110cd020e0ab8ae101d610d401580f1045a105c09d81db029e186c24e892f123e2afc0f883fd03f6082403185b30525012e00387a3000e2034003845b0fd603bc20f81550096052c21a848d0916046c30f8575076e020c05e87d50b4a23542ed8831106623ac37e86bb06ae2002077c0070efd038e0718c0101db0ffc3b640e7871e16d2071c0070f46001c4aa877e81c3106c04040dd979a215a068ca670eb503360ec8aad121e091c47c85b5140d0316062823f0d79032618081fa818704140e640118b9a10e420d80cf002102fe29b8440817b28dc17f81108097)) (q (ReplayFast.packedGroup 6 0xcdc004401f915a082c0fd88ed117a12b400388f10ab2007c3e180218af215f403f811311ad007e47688bd11e215640cf81a10346232c42b88e700920a1c10481390052234c20e8b23050a15f437680a88037005c0fe8000802f001c4768001116e13fc00b8553003e00d445e85650ac6156447088e711e202240da8145041e215c18a832b10ba00fc46b8077114e2b94255801b0ce619d40d486a30c6618f401082ef00b20d9404b4035803e005c45b88ed000204942a984ff0aaa155c47388e109a2080c0f680ad10ba216c18a832b00ee235c0eb866f0041007e0f98001003e23b40db88e7002e1554092401f845a22dc47688ad002e001c00081f9003e1f0409285550aae239c470813910ae041c01a401f83f2000409288b711da22b400b80010aaa155c47388e1027202bc0838856802f000400f8017008a06bc0a0402383720b8a00bc8b7000e23b40008023117a07dc01e820f10ba229c021837711ce19e411081ab035a232c42b8017113100f601188ed116e007c02288bd007a13fc003883511e2010c47384a3098a011c3e68517044219f433c867b0dbe1b5435f80050d8613842df88fd02462f9c208844e808f22f40d581ad1196215c15380510001010e0008045005a00f601188bd008a007c45b800711da0004021803d05c501160f98023845a007e000817f116e001c4768001004622f400f8043841e217457d88a6804b19e4112401f800e000400f8023116e07dc01288cb0e8200f641d88370af215f425b811e804b001c45e8001004a1f0c0d588e7005b1344181402591e200cc45e88ed000215e42be813910ae06a40278053158a2172011c22f0209007e00081f3040a22dc45681f303f223c400388ed095a0004101822f003e21743e188cb114e0694339889910ae19840118162803f001c47684ff0002080c117885d100a251c33b88990c62046428c83530069005e0848a24800706d426880668003000c0c488ed116a001c000802d117a005c01e804311ce158c051885d003e00940234043917a0624021885d00ae007e47688bd10b6001c456801f041a197c478867b0ab20882021c0070312010c338821e807b22f445a88ed031200f4473856315aa21740f488e7116a062445681cb039200a415780f9062a293201ec8bd11da0624022856511c207a445e807f11ae001c01e4045917a0624022885d00de215c0e282e2802f00b445e800711da000c0c488b709fe005c42d807315ad005e01688b7117a001c45a88ed0006062402f88e7098e128c2b18017014604fc42b84eb10b9017e01681f30002000c02bc1c105c5000645a88ed0006062400088e7098e00b445e8563000e05e2023cac910ba001c42b812f0241005e47688bd0ac6017a000c0070006062401688bd000219f410f4001805a22d4000885b000606240fd81c310ae005c020863300ae03d405d4001805a22f400388b511da000c0c480010aa615642b288f111c2132c03f88d70956022c0e181c110ae24ac020801b062a011c00d89690c7d022e03f88d7117a001c0018189007b22b44a586d2800322d400081c310ae010445e8007031200f2000c8ed116a22f4022885d031222b40f9806f10ae20541a9820d11e2000409d807f11c101be00380c5024101160038189008600f63388226805b08ac0014025837e0b8a001c0a511da22d445e803d11ce158c0cb808b01aa00b4001885b03ee2b2442e820d008a23c418a811100dd000e45e88e7032e000c4768563011603543e684a3004a07a447088b7011e13fc18a812681ab22f40cb88ed0ac6001c45681fb01f2088418a867d161218ac1a2885c811722f442b8197008223b42b1808a807b029445a80030079023e2b287c516120e8409e885c808f21741c283bf06a60bb457986a0807b23b445e803d107620dc00384f7062a023c42b8b4106620ce447088d70aca0d6c09a87c30f8e22b452380470bc9023e27b831511da22f401e8007011e03f447880c58ab204ba047c8bd11da22b40f9801915be197433189350c6a2be431f810a807b062c0ca8193115a215c46584b70a222d1443b88f309ee0cc407540038aa622f400188e70afe15e42638197011e031401281f7041a2b4442e4025804a00f2062c8bd032e001c0f9820d10ba028e4988344811f154c00188e7117a065c42b805f80822b4a001c8bd11da001c06a800310ae0374265856f04a6238446b835b027a21742b788e10996094c46b80ff01462f340168b3d00be0ab4171405f8ade238447684cb04a6235c1ad80070f7e0dc4047889900be03140b040ff91da22b40fd8135062a2c2206ec8bd0aa6001c2be88f1066e22fc42e8045161200b40fd40038aa6010409788f1045219f433c86610c660ddc56f88ad01460c54087805b10b6000c0f48aff116d035645e818b032a064c06e88ad10ae232c137802d096e144443b88f301aa0dcc12984f501d7235c19c83cf07b61d6a06ac83b106e0cdc27a810d02022a6a052c0a5045a052a052c22f02a6216c45a88ed014a215c06a80ff0292239c0cd80eb119505265a080fd09ee079447088f1066222dc2ab862711ad03fe0a988b50292035642d80a510ae23b406a814f03ca232c45b819b00e613fc0eb88e70ce613dc35183150662008446b40d590b623b445681f9032208040ff88e711e221745a080d511c1) (ReplayFast.packedGroup 6 0x16a417d8239005d006e014847d0f22006c3ef404f853e11e40148492808f2c1c2c08026808325ac39e403f879203a4153806100c500de37f864b006d00d628e817102de15042508b1b03ba084c0fb8183138d008e3ad803510a6008c39b403796ae115c09b4023806a00dc020803f055a254c4c680e9004a07f4171861700461682020c75b006e00fc205845308f227a448d82ad047a25f44a9854313962634074831903be135c0fe82e30c3a078c0f58b67121100fe0148479085100de39e803f14ee00da01fc73d0ec200f4300803d007e1d6c47b86c70c961b1434586ff09f208e42d48766807f1d6c53e8720807b1cf401bc03512d61da201ac7270053000405e400784ea24cc01b80d8800312cc000847902c6001c029802912f200fa014c0ef00030004095890700510006390804f00520004006894f0e42180401e8041047225d436386ff0c961b1434584530fa600d43f0403d85b600f2020c5b701e2257c14982dd008d00a602a804100a200a439040418e4225d4362805113b6025440d876100821da2014c6170bce22c42c58465005101563b3805100aa014c39089750d8e192c05b8131010e114c4f786ff0862177202ac0510e4225d4363864b08a6015405b86e113de10bc40d87690ec20f843ab40558e4225d436280010e761cd44ed881b012a02fc399405380021cda028c72100021cdc027c1650e7900fe0b287e8803725d4363864b02ca1b843fc40018036000423c804f0aa20004027803f000e1dd4028847904f22e7a028c0070b16167422687e4807f013c00084790aa2048c027800108f2001c01f8529173e08bc224827913aa162c053875b078a11343c085c302c62f6c0a6877d09b6113c3bd403f809e000423c80070c462e7c009803f0efd013e00084791726188423c80ba808710dc064401b8256000423c8b9e802710ec4d94001800211e411b80130c2e274c29285290bce17ac2ca827304e209a45508a9f0d7a07740488541177e2d9c2be84d109c6006c10c40138002004c0278ba508a625d4363864b0086048c3fe4043853e03c403080250a3a08dc2a2804302e207ec0438133177202c43ad859f04fd010e28e84a10a820774021404f80261e4a021c1f303ee085c0b78087028e19ac09980b107110096120854c80272a0c000855304661c8439e829f08a617044ba86c70dfe177432586c50d16104c01380b1004a162c40b812308d2001c13d8239057601cc0468aff06b20ddc0098679044a20ba01ec5fb05360b7c18689fa806b048c54685c10bba03b415d4001807a278439e803d0e4218042db80f1053e2cb42fd828d0ece048c4ba86c70dfe1b14345841308a611e440b85c1006a021c2ee804f0a262284000403d8ec21da4390803d007e25d402186c4807b11e401e401388b6004a00bc233002d013e0d9805080930dac08a404781e22aaa022c0cf0379010e2e3829f01e2018447c8a0702a202540508041817e1d5a01fc58b0b3a00a201ec61d045a2b1a01ac027160e02c413e4029889a1d6a013c11717050096228896680430f1c20d80cf00422f02011c0b1019e286406d875a8043106423940178c22151c4f58a75079a10e400b401f8832050a00cc31d0eb5004e2e081230d75001629586cf039e071c19584d10e91000e3a580550e410006116801310ae001c00088bd0006154c00281a1035a22b447381ef0ad215cc42d88f111c2006442e8209116e140457d8ace8033154c003803f00e20dec04c8639004900160018013003221742a988bd000e082445b82e3044e0a0433c8177000900660018553117a215c0038001004223c400f82270cfa19e433086330c72006447381eb0069006601f8001096215cc470837b0032026418a831700e2235c42d836b14a5008601f8553000e00042b5856911c200844734003917a004c42b802311ce06b40148003041e009a016c0df082628ca001c029117a215c01188e7035a004c42e8003004f23c42ae872a800722f401f81ad000e135410588b700ee009c45e80070002000c1bc802c806b027c456402990ae008c0148012805b0dd410f4029917a239c0d680070282009e456894b013d008e00084b10026134427880230025007e45e800715de22da009c22d116a215c00988f10992007c45e4013916a215c45e801311ce131c00f4021863608a45748018803f065402080070cce05f2009c013000100660008bc900b6216c00c81ef1159006e05083ba802f0fe415a401385c60a9449e40038a0a12f40494001800205fc0008017041623b40008017002607f445e88f1000e000c0f4885b0036235c5638932803712ac2ac8a79126e0892001c20b03d2216c00388ed03fa22f4478855900061f0c112867b0d8600b447381ad0166215c1a9811101f5000e47681fd117a23c42ac80070af215f40f4885b044a19f433d862b0d86000c42b812906a6040a001c3370005004e009817f0001004e45688ed003622f400b8001041623c42ac801f03f6021c01087cd08a622f4256820b11e213ec2ac8007106a20e4110851703b219f433d87bb0cc21b0c09185c1151a0aa44378be70c920d54009402191da22f4256820b11e215640038020803f007c47688ad117a082c47884fb0ab2067c0d081a31196215c47382a709a20a0412988d7004e00a4470857d06b6253454b82548053))) (q (q (ReplayFast.packedGroup 5 0x1cf43b4802b12d6009a00bc601002e006c14f801e805b05bc005841708ba01d4017401f88f200aa00dc0d3002f1d7400180108027111c21d836f03de0db2004c5c904b611945fd83d91212012401c804280070a7c11680030b92003c15382a5052a2fb448781d9155a2c541418281042200240188619002e004c2f5852d003d00260ec8003155a0a041088283162a243c5f685c9001e0a9c152801b0c32005c00480128037076410885c9121e10ec557812d155a2fb40ae82e5003600b42f185b4805b10ec503834f08321824560850a80372fb40ae85c9155e07643ad825d01ae1034558893d00361c6c05c886110be065c432401f8b161d6c06b85a7048e0af40f58bd50ede1adc3cb40098b0a0f2c2d38a850a5a1a2407181fa80071d9c0018c0103b20af41168003054a0a54153829f162a0a0c1408211012a01e400b875b003e103c00480b90f3627d44828a34803f00243b9401788e20f1c20b80f7070a0132004c75b01ae2992001c0030012005c541802a802f00a4004c00303b208b400b82bd052a00b4015801f04ca1d6c0f88087001100b60018017055a00aa00bc00300460a9c00f81d9057a08b414a8b15050214d41088095002e1ed40168792802f005c01a879b0eda1bcc4ba83f306261b1201ac5bd08a6047401b86570e1a298200bc7b7005a1e52001c00312a1002601187af06ca1e3a001c5cf0542184416d82dd0b9e003c23a82a5052a0a7c15385b716d600c400483c7002e07642a782bd050208440018419009900263ad85a501ae008c00440318f9e1e643dc8ab70ee100264138a630fb5000e00480030b9621140cb883e801f003c00589f6802f173c00b82e7096e24f45488080803f08b400f402f971a0ff2012c43f03b20c4415e824701ce076420d8bfb134624cc01c81f103e600fc010c07b04ed005e27b82e7092a005a00fc1d9155a2db4134826704ca268c1ee81f303e21064024401b913a21fc0cb8884802f0b9c4a6801e80231d9c01487270e7a004400b8901003612e43b4401b8ea209443b04011809e005c01180110e7a006c480802e803703a4156802500c208cc00d851d0b3e150425081dd03e607dc10b816f1589006e15680e900c2033c0128237008a09fc11f803480230ab42e880e9004a033c20d8475078e135c0088a4f006216dc380801b1606153c2cf801f004201aa017c76504a21d4a013c0290f3605943b6401b80c22eca00bc0230036005c01e401b80361cf43b380230836030402384110e95006e39e803d009e006c013879302ca1f82013c02301821d2c006846308a6104423d8027160e1b1436380b10b161a2c32586ff07ba) (ReplayFast.packedGroup 4 0xb4005801d0c3605ac22e8417078e11c411a800305c205642438017003227f40428b49030203cc034834280331d14179826d0512275c19e81bb0675005e1e3827f09b214ac4fe806901e62d2200ac001000e00440b582350006240c59684ed16be05640554011800208c400384790c2600aa006c6f908ba105c0b5823501a2270c036857300f9002e22e8417001a002c017400d88ba11c4036802107f9001e00082350006001c00682e31832139430e400d8002001c00684e50c3a08c2006c001000e08d400c8544800f003400b800d000208d4003861d002a000411a800305c20034003861d02ba00ac11a800305c2001c01181d902fe0c4401d80e10ada030a006c00d00221d72006c00d000208d400f82a100332c0c0ae400780060b8a000c01b0002055c39380030036000423c815902ae009400380270ece1da439e80830031009e39287150e461c6437a8a9d01621bf40158659164a26ba003c00700010096000828b08f20092003c00309e5000600380010eb900965d2802a800f1d7400d815d01d2000c00880230836031c1168061174a076455680250622091c032851d000e07ca00ac9db013a026c00180f100c2012c556824503b208b428e8015133200cc0f9401f80060b8200dc0031659005e008802a80070a7c00b8003054e)) (q (ReplayFast.packedGroup 3 0x106c00084650006001c0748c050b92003c171800d00120e4c2f1859900162a2c320849b03c202d40f981f70b6a01ec00983d300b9003601180c708361194001800701d230142e4800f05c600242f1859900162a2c320849b03c202d40fb85b5010e0174058811b0dc9002e55f891f03f50026063846501d230142e4800f001224241ea8bab0a421902003c0e9180a08f44c680e50a5e032c0c3400580521d72000c001046a000c0038015082e1174008816b0032180c37c800501a20034036857307dd001637c816b082e0f1c238802d0016242c00e89fd000a005c5a480f314750066000801102d608d400380150c36) (ReplayFast.packedGroup 2 0xbd0002000c26e8005000e1d74000860100121da2003c01b02ba1d74011841b0002243c21d800301d230142e4800f03b22e94030822d0e4e001c0668c2307ca10440bf8ab50e9608440438b8d09b20254518400980821c9a003c023018e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16789 : (runProg 6 (evenMask 217) (s16789,get4 s16789 0) p16789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u14 := (R (R (R (R (R Z4765 u8 8) u60 60) u72 72) u78 78) u124 124)
  have u86 := (R (R (R (R (R Z4810 u8 8) u22 22) u60 60) u72 72) u124 124)
  have good : Claims4 f s16789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5765 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u87 Z1178 87),(R u107 Z2238 107),(R Z3260 u95 95)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u91 Z1388 91),(R (R Z2459 u16 16) u64 64),Z3557⟩,⟨Z599,(R Z1780 u97 97),(R u49 Z2694 49),Z3875⟩,⟨(R u91 Z971 91),Z2020,(R u49 Z2902 49),Z5020⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5857 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1223 u22 22) u23 23),(R u107 Z2277 107),(R Z3313 u124 124)⟩,⟨⟨(R u87 Z346 87),Z7406,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u91 Z1441 91),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3632⟩,⟨(R u45 (R u14 Z627 14) 45),Z1863,(R u86 Z2769 86),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1001,Z2060,(R Z2993 u124 124),Z5273⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6767 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1284 91),(R u109 Z2323 109),Z3418⟩,⟨⟨(R u14 Z478 14),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1515 u94 94) u95 95),(R u113 Z2557 113),Z3739⟩,⟨(R Z747 u16 16),Z1887,(R u87 Z2817 87),(R (R Z4864 u8 8) u72 72)⟩,⟨Z1030,(R Z2100 u72 72),(R u45 Z3115 45),Z5377⟩⟩,⟨⟨⟨Z182,(R Z7176 u16 16),Z182,Z182⟩,(R Z1330 u30 30),(R u109 Z2358 109),Z3491⟩,⟨⟨(R u43 Z521 43),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1672 u94 94) u95 95),Z2651,Z3800⟩,⟨(R (R Z827 u72 72) u78 78),Z1964,Z2852,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R u86 Z1077 86),(R u43 Z2212 43),(R (R Z3184 u30 30) u64 64),(R (R Z5650 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5783 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1186 87),Z2242,Z3292⟩,⟨⟨(R u14 Z256 14),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u14 Z256 14),(R u14 Z256 14)⟩,(R (R u91 Z1407 91) u95 95),Z2482,Z3569⟩,⟨Z608,(R u43 Z1789 43),(R u113 Z2713 113),Z3880⟩,⟨Z989,Z2043,Z2942,(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5867 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1227 u8 8) u22 22),(R u45 Z2301 45),Z3321⟩,⟨⟨(R u65 Z437 65),(R (R Z7444 u30 30) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1447 91),(R u49 Z2527 49),Z3654⟩,⟨(R u109 Z659 109),Z1870,(R u86 Z2775 86),(R (R Z4789 u8 8) u72 72)⟩,⟨Z1006,Z2076,(R Z2998 u124 124),(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6781,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1305 u81 81),(R u109 Z2327 109),Z3451⟩,⟨⟨Z495,(R (R Z7739 u30 30) u94 94),Z495,Z495⟩,Z1576,(R u49 Z2588 49),Z3760⟩,⟨Z755,(R u45 Z1892 45),(R u87 Z2823 87),(R (R Z4872 u8 8) u72 72)⟩,⟨Z1037,(R u109 (R u107 Z2140 107) 109),(R u109 Z3141 109),Z5403⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7193 u30 30) u94 94),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1337,(R u45 (R u43 Z2383 43) 45),Z3500⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z7791 u30 30) u94 94),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R Z1677 u94 94),Z2666,Z3816⟩,⟨(R (R Z908 u17 17) u22 22),Z1984,Z2867,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R u86 Z1127 86),(R u43 Z2217 43),(R Z3207 u94 94),(R (R Z5714 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5792,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u87 Z1195 87) u95 95),(R u43 Z2247 43),Z3299⟩,⟨⟨(R u86 Z292 86),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u86 Z292 86),(R u86 Z292 86)⟩,(R (R u91 Z1411 91) u95 95),(R u49 Z2495 49),Z3595⟩,⟨Z613,(R u107 Z1828 107),(R u113 Z2726 113),Z3885⟩,⟨Z993,Z2048,Z2965,(R (R Z5051 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6593 u30 30) u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u87 Z1232 87),(R u45 Z2311 45),Z3328⟩,⟨⟨Z459,Z7507,Z459,Z459⟩,(R Z1465 u124 124),(R u113 Z2549 113),Z3680⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z1879,(R u86 Z2780 86),(R (R Z4827 u8 8) u72 72)⟩,⟨Z1017,Z2086,(R u107 Z3037 107),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6820 u30 30) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1315,(R u45 Z2332 45),Z3456⟩,⟨⟨Z505,(R (R (R Z7774 u30 30) u94 94) u95 95),Z505,Z505⟩,Z1630,(R u113 Z2605 113),Z3764⟩,⟨(R Z776 u95 95),(R Z1939 u97 97),Z2834,(R (R (R (R Z4880 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1042,Z2178,(R u109 Z3150 109),(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7248 u30 30) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1348,(R u109 (R u107 Z2409 107) 109),Z3519⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R Z1756 u33 33),(R Z2676 u124 124),Z3827⟩,⟨(R u86 Z927 86),Z1992,Z2876,(R (R Z4949 u60 60) u124 124)⟩,⟨(R (R u86 Z1142 86) u94 94),(R u43 Z2223 43),Z3229,(R (R Z5740 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5808 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u87 Z1199 87) u95 95),(R u107 Z2270 107),Z3306⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1425,(R u113 Z2508 113),Z3616⟩,⟨Z617,Z1853,(R Z2757 u22 22),(R (R Z4740 u8 8) u72 72)⟩,⟨Z997,Z2052,Z2989,(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1254,(R u109 Z2316 109),Z3382⟩,⟨⟨(R u14 Z472 14),(R (R Z7655 u30 30) u94 94),(R u14 Z472 14),(R u14 Z472 14)⟩,(R Z1490 u30 30),(R u113 Z2553 113),Z3710⟩,⟨(R (R u14 Z696 14) u30 30),Z1883,Z2801,(R (R Z4836 u8 8) u72 72)⟩,⟨Z1024,Z2096,(R u107 (R u91 Z3045 91) 107),(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1322,(R u45 (R u14 Z2338 14) 45),Z3465⟩,⟨⟨(R Z510 u78 78),(R (R Z7782 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1668,(R u113 Z2617 113),Z3774⟩,⟨Z822,Z1953,Z2844,(R (R Z4888 u8 8) u72 72)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z2204,(R (R Z3180 u30 30) u64 64),(R (R Z5640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1355 u94 94),Z2435,Z3545⟩,⟨(R Z588 u16 16),Z1772,(R Z2680 u124 124),Z3866⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),Z1996,Z2888,(R (R Z5009 u60 60) u124 124)⟩,⟨(R (R u86 Z1146 86) u94 94),(R u107 Z2229 107),(R Z3236 u64 64),Z5748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5776 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1180 87),(R u107 Z2239 107),(R Z3261 u95 95)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 Z1390 91),(R (R Z2460 u16 16) u64 64),Z3560⟩,⟨Z602,(R Z1781 u97 97),(R u49 Z2700 49),Z3876⟩,⟨(R u91 (R u87 Z979 87) 91),Z2021,(R u113 Z2924 113),Z5024⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5860 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z2294 u124 124),(R Z3315 u124 124)⟩,⟨⟨(R Z348 u72 72),(R (R Z7425 u30 30) u94 94),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u91 Z1442 91),(R u49 Z2523 49),Z3635⟩,⟨(R u45 (R u14 Z628 14) 45),Z1866,(R u86 Z2770 86),(R (R Z4749 u8 8) u72 72)⟩,⟨Z1002,Z2061,(R Z2994 u124 124),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1286,(R u109 Z2324 109),Z3432⟩,⟨⟨Z483,(R (R (R Z7733 u30 30) u94 94) u95 95),Z483,Z483⟩,(R (R Z1516 u94 94) u95 95),(R u113 Z2558 113),Z3756⟩,⟨(R Z748 u16 16),Z1888,Z2818,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1031,(R Z2101 u72 72),(R u45 Z3121 45),Z5378⟩⟩,⟨⟨⟨Z183,(R (R (R Z7179 u16 16) u30 30) u94 94),Z183,Z183⟩,(R Z1333 u30 30),(R u109 Z2360 109),Z3495⟩,⟨⟨(R u43 Z530 43),(R (R Z7787 u30 30) u94 94),(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1673 u94 94) u95 95),Z2660,Z3810⟩,⟨(R (R Z829 u72 72) u78 78),Z1968,Z2853,(R (R Z4899 u8 8) u72 72)⟩,⟨(R u87 Z1083 87),(R u43 Z2213 43),Z3195,(R (R Z5651 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5785,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1187 87),(R u43 Z2243 43),Z3293⟩,⟨⟨(R u14 Z265 14),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u14 Z265 14),(R u14 Z265 14)⟩,(R (R u91 Z1408 91) u95 95),Z2483,Z3589⟩,⟨Z610,(R u107 Z1815 107),(R u113 Z2714 113),Z3881⟩,⟨Z990,Z2044,Z2946,(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5869 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u87 (R u86 Z1228 86) 87),(R u45 Z2308 45),Z3322⟩,⟨⟨(R u65 Z440 65),(R (R Z7459 u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1450,(R u49 Z2528 49),Z3671⟩,⟨(R u109 Z660 109),Z1875,Z2777,(R (R Z4795 u8 8) u72 72)⟩,⟨Z1007,Z2077,Z2999,Z5298⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6788,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1307,(R u109 Z2328 109),Z3452⟩,⟨⟨Z499,(R (R (R Z7740 u30 30) u64 64) u94 94),Z499,Z499⟩,Z1582,(R u113 Z2602 113),Z3761⟩,⟨(R Z773 u95 95),(R u45 Z1899 45),(R u87 Z2828 87),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1038,(R u109 (R u107 Z2141 107) 109),(R u109 Z3143 109),(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7218 u30 30) u94 94),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1342,(R u45 (R u43 Z2393 43) 45),Z3501⟩,⟨⟨(R u107 Z551 107),(R (R Z7792 u30 30) u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1731,Z2667,Z3817⟩,⟨(R u86 Z920 86),Z1988,Z2869,Z4931⟩,⟨(R u86 Z1128 86),(R u43 Z2218 43),(R Z3208 u94 94),Z5716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5796,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u87 Z1196 87) u95 95),(R u43 Z2249 43),Z3300⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z7364 u16 16) u30 30) u94 94),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R (R u91 Z1412 91) u95 95),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3613⟩,⟨Z614,(R Z1833 u97 97),Z2734,Z3886⟩,⟨Z994,Z2049,Z2978,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6595 u30 30) u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u87 Z1236 87),(R u45 Z2312 45),Z3353⟩,⟨⟨(R u14 Z465 14),(R (R Z7532 u30 30) u94 94),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1466,(R u113 Z2550 113),Z3682⟩,⟨(R (R u14 Z693 14) u16 16),Z1880,Z2781,(R (R Z4831 u8 8) u72 72)⟩,⟨Z1018,Z2087,(R u107 (R u91 Z3041 91) 107),Z5309⟩⟩,⟨⟨⟨Z141,Z6824,Z141,Z141⟩,Z1316,(R u45 (R u14 Z2333 14) 45),Z3458⟩,⟨⟨(R Z506 u78 78),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2613 113),Z3765⟩,⟨Z809,Z1943,Z2840,(R (R Z4882 u8 8) u72 72)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z2201,(R u109 Z3151 109),(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7257 u30 30) u94 94) u95 95),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1349,(R u109 (R u107 Z2419 107) 109),Z3521⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1768,Z2677,Z3830⟩,⟨(R u86 Z928 86),Z1993,Z2878,(R (R Z4988 u60 60) u124 124)⟩,⟨(R (R u86 Z1143 86) u94 94),(R u43 Z2224 43),(R Z3232 u64 64),Z5741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5819,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,(R u107 Z2272 107),Z3310⟩,⟨⟨(R u87 Z340 87),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1427,(R u113 Z2511 113),Z3618⟩,⟨Z618,Z1856,(R Z2759 u22 22),(R (R Z4743 u8 8) u72 72)⟩,⟨Z998,Z2054,Z2990,(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1278 u17 17) u27 27),(R u109 Z2317 109),Z3385⟩,⟨⟨Z475,(R (R Z7658 u30 30) u94 94),Z475,Z475⟩,(R Z1491 u30 30),(R u113 Z2554 113),Z3721⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z1884,Z2804,(R (R Z4837 u8 8) u72 72)⟩,⟨Z1025,(R Z2097 u72 72),Z3105,Z5369⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z7008 u30 30) u64 64) u94 94),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1323,(R u45 (R u14 Z2339 14) 45),Z3467⟩,⟨⟨(R Z511 u78 78),(R (R Z7783 u30 30) u94 94),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1669,Z2626,Z3793⟩,⟨(R (R Z824 u72 72) u78 78),Z1955,Z2846,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z2205,(R (R Z3181 u30 30) u64 64),(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7308 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1356 u94 94),(R Z2456 u64 64),Z3546⟩,⟨(R Z591 u16 16),Z1774,(R u49 Z2682 49),Z3868⟩,⟨(R (R Z959 u17 17) u23 23),Z2006,Z2889,Z5013⟩,⟨(R (R u86 Z1147 86) u94 94),(R u107 Z2230 107),Z3238,Z5749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5779,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1181 87),(R u107 Z2240 107),(R Z3262 u95 95)⟩,⟨⟨(R u65 Z239 65),(R Z7337 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1394 91),Z2480,Z3564⟩,⟨Z603,(R Z1782 u97 97),(R u113 Z2708 113),Z3878⟩,⟨(R u91 (R u87 Z980 87) 91),Z2032,(R u113 Z2928 113),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5863 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1225 u8 8) u22 22) u23 23),(R u45 Z2299 45),(R Z3316 u124 124)⟩,⟨⟨(R u1 Z414 1),Z7429,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1444 91),(R u49 Z2525 49),Z3639⟩,⟨(R u45 Z634 45),Z1867,Z2771,(R (R Z4750 u8 8) u72 72)⟩,⟨Z1003,Z2063,(R Z2995 u124 124),(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6774 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1292 91),(R u109 Z2325 109),Z3433⟩,⟨⟨Z488,(R (R Z7734 u30 30) u94 94),Z488,Z488⟩,(R Z1518 u95 95),(R u49 Z2576 49),Z3758⟩,⟨(R Z749 u16 16),Z1889,(R u87 Z2820 87),(R (R Z4868 u8 8) u72 72)⟩,⟨Z1035,(R u45 (R u43 Z2103 43) 45),(R u109 Z3134 109),Z5386⟩⟩,⟨⟨⟨Z187,(R Z7183 u16 16),Z187,Z187⟩,Z1335,(R u109 Z2361 109),Z3496⟩,⟨⟨(R u107 Z542 107),(R (R Z7788 u30 30) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1675 u94 94) u95 95),Z2661,Z3811⟩,⟨Z883,Z1981,Z2856,(R (R Z4900 u8 8) u72 72)⟩,⟨(R u86 Z1122 86),(R u43 Z2214 43),Z3205,Z5711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5786 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1190 87),(R u43 Z2244 43),Z3294⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z7361 u16 16) u64 64),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,(R (R u91 Z1409 91) u95 95),Z2484,Z3591⟩,⟨Z611,(R u107 Z1818 107),(R u113 Z2718 113),Z3882⟩,⟨Z991,Z2046,Z2953,Z5045⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5872 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u87 (R u86 Z1229 86) 87),(R u45 Z2309 45),Z3325⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1451,(R u49 Z2529 49),Z3672⟩,⟨(R u109 Z663 109),Z1876,(R u86 Z2778 86),(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1008,Z2080,(R u43 Z3011 43),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6794,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1310,(R u45 Z2330 45),Z3454⟩,⟨⟨Z500,(R (R (R Z7770 u30 30) u94 94) u95 95),Z500,Z500⟩,Z1588,(R u113 Z2603 113),Z3762⟩,⟨(R Z774 u95 95),(R u109 Z1918 109),(R u87 Z2831 87),(R (R Z4876 u8 8) u72 72)⟩,⟨Z1040,Z2155,(R u109 Z3145 109),Z5408⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7229 u30 30) u94 94),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1343,(R u45 (R u43 Z2394 43) 45),Z3506⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R Z1754 u33 33),Z2670,Z3818⟩,⟨(R u86 Z922 86),Z1990,Z2871,(R (R Z4934 u60 60) u124 124)⟩,⟨(R u86 Z1133 86),(R u43 Z2221 43),(R Z3209 u94 94),(R (R Z5722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5798,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u87 Z1197 87),(R u43 Z2251 43),Z3304⟩,⟨⟨Z300,(R (R (R Z7365 u16 16) u30 30) u94 94),Z300,Z300⟩,Z1413,(R u113 Z2506 113),Z3614⟩,⟨Z615,Z1837,Z2748,(R (R Z4734 u8 8) u72 72)⟩,⟨Z995,Z2050,Z2979,(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u86 Z1238 86),(R u109 Z2313 109),Z3357⟩,⟨⟨(R u14 Z466 14),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1477,(R u113 Z2551 113),Z3684⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z1881,Z2787,(R (R Z4834 u8 8) u72 72)⟩,⟨Z1019,Z2089,(R u107 Z3042 107),(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z6839 u30 30) u94 94),Z161,Z161⟩,Z1317,(R u45 (R u14 Z2336 14) 45),Z3460⟩,⟨⟨(R Z507 u78 78),(R (R Z7780 u30 30) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2614 113),Z3769⟩,⟨Z810,Z1946,Z2841,(R (R Z4885 u8 8) u72 72)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z2202,Z3158,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7263 u30 30) u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1353,(R u109 (R u107 Z2420 107) 109),Z3524⟩,⟨Z565,Z1769,(R Z2678 u124 124),Z3854⟩,⟨(R Z933 u81 81),Z1994,Z2880,Z5002⟩,⟨(R u86 Z1144 86),(R u43 Z2225 43),(R Z3234 u64 64),(R (R Z5744 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5839,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1219,(R u107 Z2273 107),(R Z3311 u124 124)⟩,⟨⟨(R u87 Z343 87),(R Z7383 u16 16),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1430,(R u113 Z2512 113),Z3619⟩,⟨(R u45 (R u14 Z622 14) 45),Z1858,(R u86 Z2764 86),(R (R Z4746 u8 8) u72 72)⟩,⟨Z999,Z2055,Z2991,Z5264⟩⟩,⟨⟨⟨Z87,(R (R Z6625 u64 64) u95 95),Z87,Z87⟩,(R u91 Z1281 91),(R u109 Z2320 109),Z3388⟩,⟨⟨(R u14 Z476 14),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1513 u94 94) u95 95),(R u113 Z2555 113),Z3733⟩,⟨Z724,Z1885,(R Z2810 u23 23),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1028,(R Z2098 u72 72),(R u45 Z3108 45),(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z7144 u30 30) u64 64) u94 94),Z175,Z175⟩,Z1327,(R u109 Z2356 109),Z3488⟩,⟨⟨Z512,(R (R Z7784 u30 30) u94 94),Z512,Z512⟩,Z1670,Z2647,Z3794⟩,⟨(R (R Z825 u72 72) u78 78),Z1959,Z2847,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z2206,(R (R Z3182 u30 30) u64 64),Z5646⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1358 u94 94),(R Z2457 u16 16),Z3547⟩,⟨Z596,Z1775,(R u49 Z2687 49),Z3873⟩,⟨(R (R Z960 u17 17) u27 27),Z2017,Z2890,Z5014⟩,⟨(R u87 Z1175 87),(R u107 Z2233 107),Z3239,(R (R Z5750 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5780 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u87 Z1184 87),(R u107 Z2241 107),(R Z3263 u95 95)⟩,⟨⟨Z247,(R Z7338 u16 16),Z247,Z247⟩,(R u91 Z1395 91),Z2481,Z3566⟩,⟨Z605,Z1784,(R u113 Z2712 113),Z3879⟩,⟨(R u91 Z982 91),Z2041,(R u113 Z2937 113),(R (R Z5033 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5866 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1226 u8 8) u23 23),(R u45 Z2300 45),Z3318⟩,⟨⟨(R u65 Z434 65),(R (R Z7435 u30 30) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1445 91),(R u49 Z2526 49),Z3641⟩,⟨(R u109 Z657 109),Z1869,(R u86 Z2773 86),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1005,Z2066,(R Z2996 u124 124),(R (R Z5289 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6779,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1293 91),(R u109 Z2326 109),Z3434⟩,⟨⟨Z489,(R (R Z7736 u30 30) u94 94),Z489,Z489⟩,Z1575,(R u49 Z2579 49),Z3759⟩,⟨Z752,Z1890,(R u87 Z2822 87),(R (R Z4869 u8 8) u72 72)⟩,⟨Z1036,(R u109 (R u107 Z2129 107) 109),(R u109 Z3137 109),Z5393⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7186 u16 16),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1336,(R u109 Z2363 109),Z3498⟩,⟨⟨(R u107 Z545 107),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1676 u95 95),Z2664,Z3813⟩,⟨(R (R Z906 u17 17) u22 22),Z1982,(R Z2864 u64 64),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R u86 Z1124 86),(R u43 Z2216 43),(R Z3206 u94 94),Z5713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5789,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1193 87),(R u43 Z2246 43),Z3298⟩,⟨⟨(R u86 Z283 86),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u86 Z283 86),(R u86 Z283 86)⟩,(R u91 Z1410 91),(R u49 Z2490 49),Z3593⟩,⟨Z612,(R u107 Z1819 107),(R u113 Z2719 113),Z3884⟩,⟨Z992,Z2047,Z2964,(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6457 u30 30) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 (R u86 Z1231 86) 87),(R u45 Z2310 45),Z3326⟩,⟨⟨Z455,(R (R Z7503 u30 30) u94 94),Z455,Z455⟩,Z1456,(R u49 Z2532 49),Z3675⟩,⟨(R u109 Z664 109),Z1877,(R u86 Z2779 86),(R (R Z4797 u8 8) u72 72)⟩,⟨Z1016,Z2083,(R u43 Z3016 43),(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6801,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1311,(R u45 Z2331 45),Z3455⟩,⟨⟨Z501,(R (R (R Z7772 u30 30) u94 94) u95 95),Z501,Z501⟩,Z1625,(R u113 Z2604 113),Z3763⟩,⟨(R Z775 u95 95),(R u109 Z1931 109),(R u87 Z2833 87),(R (R Z4879 u8 8) u72 72)⟩,⟨Z1041,Z2175,(R u109 Z3147 109),(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7239 u30 30) u94 94),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1347,(R u45 (R u43 Z2395 43) 45),Z3517⟩,⟨⟨(R u107 Z556 107),(R (R Z7794 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1755 u33 33),(R Z2675 u124 124),Z3825⟩,⟨(R u86 Z926 86),Z1991,Z2872,Z4939⟩,⟨(R u86 Z1140 86),(R u43 Z2222 43),(R Z3210 u94 94),(R (R Z5735 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5803,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u87 Z1198 87) u95 95),(R u107 Z2269 107),Z3305⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,Z1424,(R u113 Z2507 113),Z3615⟩,⟨Z616,Z1850,(R Z2756 u22 22),(R (R Z4735 u8 8) u72 72)⟩,⟨Z996,Z2051,Z2982,Z5195⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u86 Z1242 86),(R u109 Z2315 109),Z3372⟩,⟨⟨(R u14 Z471 14),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u14 Z471 14),(R u14 Z471 14)⟩,(R Z1489 u30 30),(R u113 Z2552 113),Z3708⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z1882,Z2795,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩,⟨Z1022,Z2092,(R u107 (R u91 Z3044 91) 107),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6855 u30 30) u64 64) u94 94),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1321,(R u45 Z2337 45),Z3462⟩,⟨⟨(R Z508 u78 78),(R (R (R Z7781 u30 30) u64 64) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2616 113),Z3773⟩,⟨Z813,Z1949,Z2843,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z2203,(R Z3179 u64 64),(R (R Z5622 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1354 u94 94),(R u109 (R u107 Z2421 107) 109),Z3525⟩,⟨(R Z586 u16 16),Z1771,(R Z2679 u124 124),Z3861⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),Z1995,Z2885,Z5006⟩,⟨(R (R u86 Z1145 86) u94 94),(R u107 Z2228 107),(R Z3235 u64 64),Z5746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5854 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1222 u8 8) u22 22) u23 23),(R u107 Z2275 107),(R Z3312 u124 124)⟩,⟨⟨(R u87 Z345 87),Z7399,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u91 Z1440 91),(R u113 Z2515 113),Z3620⟩,⟨(R u45 (R u14 Z625 14) 45),Z1859,Z2768,(R (R Z4747 u8 8) u72 72)⟩,⟨Z1000,Z2057,Z2992,(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6765 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1283 91),(R u109 Z2321 109),Z3390⟩,⟨⟨(R u14 Z477 14),(R (R Z7703 u30 30) u94 94),(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1514 u94 94) u95 95),(R u113 Z2556 113),Z3735⟩,⟨(R Z746 u16 16),Z1886,Z2815,(R (R Z4857 u8 8) u72 72)⟩,⟨Z1029,(R Z2099 u72 72),(R u45 Z3111 45),Z5374⟩⟩,⟨⟨⟨Z176,(R Z7174 u16 16),Z176,Z176⟩,(R Z1329 u30 30),(R u109 Z2357 109),Z3489⟩,⟨⟨(R u43 Z519 43),(R (R Z7785 u30 30) u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1671,(R Z2650 u60 60),Z3795⟩,⟨(R Z826 u78 78),Z1962,Z2850,(R (R Z4896 u8 8) u72 72)⟩,⟨(R u86 Z1076 86),(R u43 Z2210 43),(R Z3183 u30 30),(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7314 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1359 u94 94),(R (R Z2458 u16 16) u64 64),Z3550⟩,⟨Z597,(R Z1779 u97 97),(R u49 Z2688 49),Z3874⟩,⟨(R u91 (R u87 Z967 87) 91),Z2018,Z2892,(R (R Z5018 u60 60) u124 124)⟩,⟨(R u87 Z1177 87),(R u107 Z2234 107),Z3248,(R (R Z5751 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16789 ok16789)
