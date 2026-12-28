import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28683 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205173) (lf 3589) (lf 3589)) (node (lf 14105727497) (lf 7894101596861464) (lf 14105727497) (lf 14105727497)) (node (lf 102985) (lf 29973575716) (lf 102985) (lf 102985)) (node (lf 65920747) (lf 8390120394250276) (lf 65920747) (lf 65920747))) (node (node (lf 22720877189) (lf 21918971934) (lf 22720877189) (lf 22720877189)) (node (lf 31721609898) (lf 7895064474849310) (lf 31721609898) (lf 31721609898)) (node (lf 8389164117101710) (lf 12112896221192) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349909) (lf 16240641865770) (lf 64349909) (lf 64349909))) (node (node (lf 18969802318852) (lf 14596229081166) (lf 18969802318852) (lf 18969802318852)) (node (lf 8470687271) (lf 7050091661656108) (lf 8470687271) (lf 8470687271)) (node (lf 111305) (lf 22295890956) (lf 111305) (lf 111305)) (node (lf 33881697) (lf 17617720998968) (lf 33881697) (lf 33881697))) (node (node (lf 25677344399) (lf 13769702936640) (lf 25677344399) (lf 25677344399)) (node (lf 17062194735) (lf 17479207811126) (lf 17062194735) (lf 17062194735)) (node (lf 124647) (lf 8315625528123406) (lf 124647) (lf 124647)) (lf 210223))) (node (node (node (lf 99979) (lf 219519) (lf 99979) (lf 99979)) (node (lf 15966585310344) (lf 17482167417880) (lf 15966585310344) (lf 15966585310344)) (node (lf 29178038921) (lf 12112894105608) (lf 29178038921) (lf 29178038921)) (node (lf 31869474988) (lf 8174891259944998) (lf 31869474988) (lf 31869474988))) (node (node (lf 19682827) (lf 13426112888876) (lf 19682827) (lf 19682827)) (node (lf 14914706987) (lf 7259822969346088) (lf 14914706987) (lf 14914706987)) (node (lf 7895689420968080) (lf 17610473238536) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 67497717) (lf 13080339181616) (lf 67497717) (lf 67497717))) (node (node (lf 8139287) (lf 13214578409496) (lf 8139287) (lf 8139287)) (node (lf 21449081646120) (lf 8951009841290284) (lf 21449081646120) (lf 21449081646120)) (node (lf 108187) (lf 16240641856524) (lf 108187) (lf 108187)) (node (lf 203659) (lf 17618526308412) (lf 203659) (lf 203659))) (node (node (lf 87715) (lf 30102583392) (lf 87715) (lf 87715)) (node (lf 17480567059614) (lf 14183642995776) (lf 17480567059614) (lf 17480567059614)) (node (lf 28625477) (lf 11702189970452) (lf 28625477) (lf 28625477)) (lf 198973))) (node (node (node (lf 43330181) (lf 51191932) (lf 43330181) (lf 43330181)) (node (lf 16103487915146) (lf 6556134180149278) (lf 16103487915146) (lf 16103487915146)) (node (lf 61710027) (lf 5851894024521736) (lf 61710027) (lf 61710027)) (node (lf 29153873) (lf 16240104994854) (lf 29153873) (lf 29153873))) (node (node (lf 9505146761122822) (lf 28505319470) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 17064489) (lf 7894103744345128) (lf 17064489) (lf 17064489)) (node (lf 8600134121530516) (lf 8177086256685064) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975467) (lf 9020279611227184) (lf 66975467) (lf 66975467))) (node (node (lf 14955029) (lf 14177456397342) (lf 14955029) (lf 14955029)) (node (lf 33737762475) (lf 25802342446) (lf 33737762475) (lf 33737762475)) (node (lf 48719) (lf 34393321484) (lf 48719) (lf 48719)) (node (lf 208141) (lf 9023167708319806) (lf 208141) (lf 208141))) (node (node (lf 7394315783) (lf 6555858496933912) (lf 7394315783) (lf 7394315783)) (node (lf 50691248) (lf 8952250549977160) (lf 50691248) (lf 50691248)) (node (lf 29151847) (lf 11704337454116) (lf 29151847) (lf 29151847)) (lf 212309))) (node (node (node (lf 6977933276680327) (lf 26212366360) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14642600485) (lf 6556821374921758) (lf 14642600485) (lf 14642600485)) (node (lf 10892381711) (lf 7329775102217224) (lf 10892381711) (lf 10892381711)) (node (lf 27566641) (lf 12254899627050) (lf 27566641) (lf 27566641))) (node (node (lf 28097979017) (lf 27431632960) (lf 28097979017) (lf 28097979017)) (node (lf 48064147) (lf 13217241783340) (lf 48064147) (lf 48064147)) (node (lf 126615) (lf 11429454825484) (lf 126615) (lf 126615)) (node (lf 6886012574028577854) (lf 8316592432643122) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 95899) (lf 27425579052) (lf 95899) (lf 95899)) (node (lf 8740697647) (lf 6768205708162102) (lf 8740697647) (lf 8740697647)) (node (lf 17622443339984) (lf 16245742149644) (lf 17622443339984) (lf 17622443339984)) (lf 199973)) (node (node (lf 5513169417) (lf 12802238995480) (lf 5513169417) (lf 5513169417)) (node (lf 30789702341) (lf 14311926571016) (lf 30789702341) (lf 30789702341)) (node (lf 27562537) (lf 16239836557348) (lf 27562537) (lf 27562537)) (lf 202083)))) (node (node (node (node (lf 9739) (lf 199555) (lf 9739) (lf 9739)) (node (lf 31317118629) (lf 14044582936600) (lf 31317118629) (lf 31317118629)) (node (lf 14112033289) (lf 29975148586) (lf 14112033289) (lf 14112033289)) (node (lf 61707947) (lf 11704606938150) (lf 61707947) (lf 61707947))) (node (node (lf 27017945737) (lf 13423427475496) (lf 27017945737) (lf 27017945737)) (node (lf 8468586027) (lf 27421898782) (lf 8468586027) (lf 8468586027)) (node (lf 25469519) (lf 8315624722817032) (lf 25469519) (lf 25469519)) (node (lf 126583) (lf 6909216464862250) (lf 126583) (lf 126583))) (node (node (lf 40184467) (lf 15421668114516) (lf 40184467) (lf 40184467)) (node (lf 25683644055) (lf 7894516598079532) (lf 25683644055) (lf 25683644055)) (node (lf 42571) (lf 15965226028044) (lf 42571) (lf 42571)) (node (lf 33880641) (lf 17623895038008) (lf 33880641) (lf 33880641))) (node (node (lf 15281266961550) (lf 15418970390592) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954186911) (lf 7261749530628154) (lf 25954186911) (lf 25954186911)) (node (lf 120515) (lf 16374323245070) (lf 120515) (lf 120515)) (lf 207153))) (node (node (node (lf 3412485) (lf 26212376600) (lf 3412485) (lf 3412485)) (node (lf 14376786475) (lf 17475181279256) (lf 14376786475) (lf 14376786475)) (node (lf 31327621769) (lf 13487288883208) (lf 31327621769) (lf 31327621769)) (node (lf 29138479) (lf 8386134933005350) (lf 29138479) (lf 29138479))) (node (node (lf 53302923) (lf 14591657289772) (lf 53302923) (lf 53302923)) (node (lf 14910508559) (lf 8948672842192936) (lf 14910508559) (lf 14910508559)) (node (lf 43603) (lf 15961199507464) (lf 43603) (lf 43603)) (node (lf 64344793) (lf 16791205081136) (lf 64344793) (lf 64344793))) (node (node (lf 41759383) (lf 14588967954456) (lf 41759383) (lf 41759383)) (node (lf 8471737907) (lf 17477865633836) (lf 8471737907) (lf 8471737907)) (node (lf 8811378329097370) (lf 23638073356) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 211867) (lf 17620136927292) (lf 211867) (lf 211867))) (node (node (lf 10280714513697314) (lf 6062590089247768) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740698681) (lf 17482177903680) (lf 8740698681) (lf 8740698681)) (node (lf 26511909) (lf 16237689075732) (lf 26511909) (lf 26511909)) (lf 209815))) (node (node (node (lf 3936775) (lf 13423423281176) (lf 3936775) (lf 3936775)) (node (lf 6588487205) (lf 7259821627168798) (lf 6588487205) (lf 6588487205)) (node (lf 31863445189) (lf 11288263542792) (lf 31863445189) (lf 31863445189)) (node (lf 29151793) (lf 8386959566732326) (lf 29151793) (lf 29151793))) (node (node (lf 27821153927) (lf 13218609922102) (lf 27821153927) (lf 27821153927)) (node (lf 25950509713) (lf 7261197358891048) (lf 25950509713) (lf 25950509713)) (node (lf 45591) (lf 9021511193108488) (lf 45591) (lf 45591)) (node (lf 17488499299514) (lf 8388197859500080) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5047131659050690568) (lf 17475991305246) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17205419660442) (lf 28507678766) (lf 17205419660442) (lf 17205419660442)) (node (lf 114383) (lf 31165806604) (lf 114383) (lf 114383)) (node (lf 206095) (lf 9023443391535172) (lf 206095) (lf 206095))) (node (node (lf 5299825683971458054) (lf 11565305712664) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 67207856) (lf 28507699284) (lf 67207856) (lf 67207856)) (node (lf 62771943) (lf 8174478674646052) (lf 62771943) (lf 62771943)) (lf 214359))) (node (node (node (lf 9293625257364484) (lf 13423424854046) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8199096845) (lf 8949358694788126) (lf 8199096845) (lf 8199096845)) (node (lf 6020121941324106766) (lf 9018624975064072) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12956659812966448) (lf 22832771114) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 27963499150) (lf 25812596800) (lf 27963499150) (lf 27963499150)) (node (lf 8527424342803602) (lf 17477865593900) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23374409) (lf 22026405900) (lf 23374409) (lf 23374409)) (node (lf 34560929471) (lf 25517652024) (lf 34560929471) (lf 34560929471))) (node (node (lf 49100435) (lf 25002275886) (lf 49100435) (lf 49100435)) (node (lf 8740695583) (lf 14044590800950) (lf 8740695583) (lf 8740695583)) (node (lf 51747) (lf 16386939738124) (lf 51747) (lf 51747)) (lf 197927)) (node (node (lf 14105727527) (lf 14588952206360) (lf 14105727527) (lf 14105727527)) (node (lf 8036082504795268) (lf 28362950668) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197001) (lf 14315683870756) (lf 61197001) (lf 61197001)) (lf 209257)))) (node (node (node (node (lf 75397) (lf 213919) (lf 75397) (lf 75397)) (node (lf 23800924809) (lf 13214573166616) (lf 23800924809) (lf 23800924809)) (node (lf 31325523653) (lf 31730751548) (lf 31325523653) (lf 31325523653)) (node (lf 12815647313020972) (lf 8315216432485414) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 7048438653193348) (lf 15415754145832) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6589009423) (lf 8952244912832542) (lf 6589009423) (lf 6589009423)) (node (lf 28105874065) (lf 6697281033626632) (lf 28105874065) (lf 28105874065)) (node (lf 130807) (lf 9020278805920810) (lf 130807) (lf 130807))) (node (node (lf 40184453) (lf 17484863044704) (lf 40184453) (lf 40184453)) (node (lf 16929599868054) (lf 7261747651579948) (lf 16929599868054) (lf 16929599868054)) (node (lf 113363) (lf 12117457523724) (lf 113363) (lf 113363)) (node (lf 67501761) (lf 15968447265852) (lf 67501761) (lf 67501761))) (node (node (lf 25461279) (lf 15420044132424) (lf 25461279) (lf 25461279)) (node (lf 34276212383) (lf 17482176330810) (lf 34276212383) (lf 34276212383)) (node (lf 100003) (lf 16236883769358) (lf 100003) (lf 100003)) (lf 214327))) (node (node (node (lf 5511685) (lf 26217619500) (lf 5511685) (lf 5511685)) (node (lf 5372024290913567754) (lf 6555859302240286) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177644761352328) (lf 17610473216008) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17486886587598) (lf 16240104992806) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 18422728758276) (lf 23128242220) (lf 18422728758276) (lf 18422728758276)) (node (lf 5444222897720151054) (lf 14178781256744) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 108179) (lf 17610473240584) (lf 108179) (lf 108179)) (node (lf 34424350936) (lf 14317294483504) (lf 34424350936) (lf 34424350936))) (node (node (lf 48049811) (lf 11566116261918) (lf 48049811) (lf 48049811)) (node (lf 16524801579) (lf 15417615608878) (lf 16524801579) (lf 16524801579)) (node (lf 32815701) (lf 17615841943564) (lf 32815701) (lf 32815701)) (node (lf 204041) (lf 16386939738172) (lf 204041) (lf 204041))) (node (node (lf 45437605) (lf 7047752515075096) (lf 45437605) (lf 45437605)) (node (lf 8740172337) (lf 14594331420736) (lf 8740172337) (lf 8740172337)) (node (lf 61196965) (lf 11429459545124) (lf 61196965) (lf 61196965)) (lf 200005))) (node (node (node (lf 39654023) (lf 13425302336536) (lf 39654023) (lf 39654023)) (node (lf 8199099941) (lf 8948671500015646) (lf 8199099941) (lf 8199099941)) (node (lf 31867640517) (lf 8314800089090056) (lf 31867640517) (lf 31867640517)) (node (lf 33872489) (lf 8390120662685734) (lf 33872489) (lf 33872489))) (node (node (lf 10877042234502) (lf 15419383005238) (lf 10877042234502) (lf 10877042234502)) (node (lf 25816291472) (lf 8950047231737896) (lf 25816291472) (lf 25816291472)) (node (lf 111303) (lf 11289062546444) (lf 111303) (lf 111303)) (node (lf 17346902589) (lf 9023440707180592) (lf 17346902589) (lf 17346902589))) (node (node (lf 29031214228) (lf 14178798574632) (lf 29031214228) (lf 29031214228)) (node (lf 16793237037) (lf 14596199980078) (lf 16793237037) (lf 16793237037)) (node (lf 33866321) (lf 34393323532) (lf 33866321) (lf 33866321)) (node (lf 206101) (lf 9023445002147920) (lf 206101) (lf 206101))) (node (node (lf 12529537205382) (lf 6767239608948760) (lf 12529537205382) (lf 12529537205382)) (node (lf 102083) (lf 34144844924) (lf 102083) (lf 102083)) (node (lf 62770887) (lf 12116654317604) (lf 62770887) (lf 62770887)) (lf 207763))) (node (node (node (lf 9293627408781828) (lf 13425303909406) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 5408123594653062180) (lf 8949633572697118) (lf 5408123594653062180) (lf 5408123594653062180)) (node (lf 28105873039) (lf 11700580406280) (lf 28105873039) (lf 28105873039)) (node (lf 64349875) (lf 15965762908202) (lf 64349875) (lf 64349875))) (node (node (lf 39660179) (lf 15420057501768) (lf 39660179) (lf 39660179)) (node (lf 64309909) (lf 14043245997100) (lf 64309909) (lf 64309909)) (node (lf 23368217) (lf 14315683858444) (lf 23368217) (lf 23368217)) (node (lf 9024756340341950) (lf 31703726136) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 57750676) (lf 37812270) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 13218599698486) (lf 17062723103) (lf 17062723103)) (node (lf 58947) (lf 11426506755086) (lf 58947) (lf 58947)) (lf 207143)) (node (node (lf 7663276581) (lf 6767926803721240) (lf 7663276581) (lf 7663276581)) (node (lf 20746823) (lf 29976715276) (lf 20746823) (lf 20746823)) (node (lf 120427) (lf 17614231336996) (lf 120427) (lf 120427)) (lf 205711)))) (node (node (node (node (lf 83591) (lf 211867) (lf 83591) (lf 83591)) (node (lf 12117354301576) (lf 14183632509976) (lf 12117354301576) (lf 12117354301576)) (node (lf 29180138181) (lf 34418262076) (lf 29180138181) (lf 29180138181)) (node (lf 31871060140) (lf 12116922753062) (lf 31871060140) (lf 31871060140))) (node (node (lf 71179) (lf 13424770706476) (lf 71179) (lf 71179)) (node (lf 14911036943) (lf 6556135522326568) (lf 14911036943) (lf 14911036943)) (node (lf 28105347729) (lf 14311925772296) (lf 28105347729) (lf 28105347729)) (node (lf 64874167) (lf 9023439901874218) (lf 64874167) (lf 64874167))) (node (node (lf 55913093) (lf 11840188864536) (lf 55913093) (lf 55913093)) (node (lf 8739122713) (lf 15420588343340) (lf 8739122713) (lf 8739122713)) (node (lf 128735) (lf 13079533868044) (lf 128735) (lf 128735)) (node (lf 197891) (lf 14319978842172) (lf 197891) (lf 197891))) (node (node (lf 22051) (lf 53551228) (lf 22051) (lf 22051)) (node (lf 34275683999) (lf 17479744682042) (lf 34275683999) (lf 34275683999)) (node (lf 30724709) (lf 9020275047824398) (lf 30724709) (lf 30724709)) (lf 205113))) (node (node (node (lf 18106885) (lf 26222862400) (lf 18106885) (lf 18106885)) (node (lf 31586604683) (lf 11566111019038) (lf 31586604683) (lf 31586604683)) (node (lf 28089931) (lf 5991532002289672) (lf 28089931) (lf 28089931)) (node (lf 34154073294) (lf 13078997006374) (lf 34154073294) (lf 34154073294))) (node (node (lf 73231) (lf 26220194862) (lf 73231) (lf 73231)) (node (lf 8737021481) (lf 6767928951204904) (lf 8737021481) (lf 8737021481)) (node (lf 6128138514200037396) (lf 8386955540200456) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33356411) (lf 17615841949744) (lf 33356411) (lf 33356411))) (node (node (lf 6414433838244998) (lf 12803066852382) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684698795) (lf 17479744648238) (lf 25684698795) (lf 25684698795)) (node (lf 58043085) (lf 26324529164) (lf 58043085) (lf 58043085)) (node (lf 199949) (lf 17624968783932) (lf 199949) (lf 199949))) (node (node (lf 60119717) (lf 7892177451498520) (lf 60119717) (lf 60119717)) (node (lf 17068593) (lf 14183645092936) (lf 17068593) (lf 17068593)) (node (lf 64342725) (lf 8314941286140964) (lf 64342725) (lf 64342725)) (lf 214345))) (node (node (node (lf 43851399) (lf 14182424550424) (lf 43851399) (lf 43851399)) (node (lf 14645746219) (lf 27421858846) (lf 14645746219) (lf 14645746219)) (node (lf 16247379040970) (lf 6274243931687944) (lf 16247379040970) (lf 16247379040970)) (node (lf 33872433) (lf 12117460672554) (lf 33872433) (lf 33872433))) (node (node (lf 14177456166022) (lf 14182433463354) (lf 14177456166022) (lf 14177456166022)) (node (lf 10770410849977362) (lf 15415743922216) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 114375) (lf 16236883745804) (lf 114375) (lf 114375)) (node (lf 6849983639570135100) (lf 16241715607602) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 15482395) (lf 12530067991596) (lf 15482395) (lf 15482395)) (node (lf 21732014455354) (lf 17483234322478) (lf 21732014455354) (lf 21732014455354)) (node (lf 9022690991124688) (lf 16243326221324) (lf 9022690991124688) (lf 9022690991124688)) (lf 217375)) (node (node (lf 15829951136902) (lf 7470927055968280) (lf 15829951136902) (lf 15829951136902)) (node (lf 11406618186253316) (lf 8952252160589908) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 8671741968485542) (lf 9019315927932964) (lf 8671741968485542) (lf 8671741968485542)) (lf 217441))) (node (node (node (lf 22722974343) (lf 27431615518) (lf 22722974343) (lf 22722974343)) (node (lf 31855040165) (lf 7894514719031326) (lf 31855040165) (lf 31855040165)) (node (lf 8389164252632262) (lf 8174474916549640) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 125557) (lf 13079533877290) (lf 125557) (lf 125557))) (node (node (lf 47003283) (lf 28507735636) (lf 47003283) (lf 47003283)) (node (lf 64047252) (lf 14043782870060) (lf 64047252) (lf 64047252)) (node (lf 56994457) (lf 17614231324684) (lf 56994457) (lf 56994457)) (node (lf 131713) (lf 15968447265848) (lf 131713) (lf 131713))) (node (node (lf 81439) (lf 15417628213302) (lf 81439) (lf 81439)) (node (lf 8471207455) (lf 27428190262) (lf 8471207455) (lf 8471207455)) (node (lf 124645) (lf 9018625780370446) (lf 124645) (lf 124645)) (lf 203051)) (node (node (lf 14107824677) (lf 6768201681630232) (lf 14107824677) (lf 14107824677)) (node (lf 60661447) (lf 31733897228) (lf 60661447) (lf 60661447)) (node (lf 62773995) (lf 9020278000614436) (lf 62773995) (lf 62773995)) (lf 218023))))) (node (node (node (node (node (lf 5637) (lf 207221) (lf 5637) (lf 5637)) (node (lf 14107824649) (lf 12802256303128) (lf 14107824649) (lf 14107824649)) (node (lf 14112034373) (lf 16246159497252) (lf 14112034373) (lf 14112034373)) (node (lf 62772939) (lf 9023439096567844) (lf 62772939) (lf 62772939))) (node (node (lf 27015844485) (lf 26213939230) (lf 27015844485) (lf 27015844485)) (node (lf 31720821924) (lf 14183634082846) (lf 31720821924) (lf 31720821924)) (node (lf 107089) (lf 12112897269768) (lf 107089) (lf 107089)) (node (lf 125683) (lf 16378081343530) (lf 125683) (lf 125683))) (node (node (lf 9716662359303172) (lf 15420862808142) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 5588619561984085014) (lf 14044588179500) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56988313) (lf 13078996995084) (lf 56988313) (lf 56988313)) (node (lf 33881665) (lf 17620136927288) (lf 33881665) (lf 33881665))) (node (node (lf 15277104901262) (lf 27430821952) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194719) (lf 14044591849530) (lf 17062194719) (lf 17062194719)) (node (lf 118467) (lf 8385994272825358) (lf 118467) (lf 118467)) (lf 216367))) (node (node (node (lf 99987) (lf 221567) (lf 99987) (lf 99987)) (node (lf 15966585309320) (lf 7895888303269912) (lf 15966585309320) (lf 15966585309320)) (node (lf 31325522569) (lf 18268297224) (lf 31325522569) (lf 31325522569)) (node (lf 122479) (lf 8315628749348902) (lf 122479) (lf 122479))) (node (node (lf 40705675) (lf 27425588780) (lf 40705675) (lf 40705675)) (node (lf 14910510607) (lf 7470929203451944) (lf 14910510607) (lf 14910510607)) (node (lf 15421268400272) (lf 13074970474504) (lf 15421268400272) (lf 15421268400272)) (node (lf 67497705) (lf 15966568214576) (lf 67497705) (lf 67497705))) (node (node (lf 14430743) (lf 13764334227480) (lf 14430743) (lf 14430743)) (node (lf 21448141328408) (lf 7895890987624492) (lf 21448141328408) (lf 21448141328408)) (node (lf 128715) (lf 16378081334284) (lf 128715) (lf 128715)) (node (lf 205711) (lf 15970863194172) (lf 205711) (lf 205711))) (node (node (lf 91811) (lf 17484849675360) (lf 91811) (lf 91811)) (node (lf 17480567057566) (lf 14595959859264) (lf 17480567057566) (lf 17480567057566)) (node (lf 28625445) (lf 11702191019028) (lf 28625445) (lf 28625445)) (lf 199997))) (node (node (node (lf 51718789) (lf 34142494846) (lf 51718789) (lf 51718789)) (node (lf 8245948021818506) (lf 6767240414255134) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54367883) (lf 5992631513925640) (lf 54367883) (lf 54367883)) (node (lf 29153841) (lf 16377544472614) (lf 29153841) (lf 29153841))) (node (node (lf 21378702987) (lf 30107549742) (lf 21378702987) (lf 21378702987)) (node (lf 10700453750265896) (lf 8949634914874408) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 8600133718083732) (lf 8317823746088968) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975419) (lf 8317004481071152) (lf 66975419) (lf 66975419))) (node (node (lf 7656974857) (lf 14589773260830) (lf 7656974857) (lf 7656974857)) (node (lf 13081846043802) (lf 17480549957678) (lf 13081846043802) (lf 13081846043802)) (node (lf 65119) (lf 25517651980) (lf 65119) (lf 65119)) (node (lf 197903) (lf 8390123883911230) (lf 197903) (lf 197903))) (node (node (lf 5298136284355380230) (lf 6766964731039768) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 67207870) (lf 14596231440462) (lf 67207870) (lf 67207870)) (node (lf 27577895) (lf 11704338502692) (lf 27577895) (lf 27577895)) (lf 217429))) (node (node (node (lf 70153) (lf 17480959458328) (lf 70153) (lf 70153)) (node (lf 8200149517) (lf 6767927609027614) (lf 8200149517) (lf 8200149517)) (node (lf 14919441935) (lf 8174200038640648) (lf 14919441935) (lf 14919441935)) (node (lf 33858097) (lf 8315766725174314) (lf 33858097) (lf 33858097))) (node (node (lf 23660403848) (lf 14182435036224) (lf 23660403848) (lf 23660403848)) (node (lf 63794867) (lf 27425528876) (lf 63794867) (lf 63794867)) (node (lf 8670640303869078) (lf 11704333781004) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6886012574026480702) (lf 8386961177345074) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 41760403) (lf 14179335445548) (lf 41760403) (lf 41760403)) (node (lf 8740697631) (lf 7471893155181622) (lf 8740697631) (lf 8740697631)) (node (lf 52837) (lf 17620136927244) (lf 52837) (lf 52837)) (lf 202021)) (node (node (lf 14103629349) (lf 13214557428760) (lf 14103629349) (lf 14103629349)) (node (lf 27567426181) (lf 14527762571272) (lf 27567426181) (lf 27567426181)) (node (lf 12673603213496360) (lf 17614231334948) (lf 12673603213496360) (lf 12673603213496360)) (lf 199017)))) (node (node (node (node (lf 4650039322884967428) (lf 201607) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 23800925833) (lf 7261195211407384) (lf 23800925833) (lf 23800925833)) (node (lf 14114132489) (lf 28366108720) (lf 14114132489) (lf 14114132489)) (node (lf 8812479994762410) (lf 6907841538446374) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27022140041) (lf 12804414010408) (lf 27022140041) (lf 27022140041)) (node (lf 6589011471) (lf 17482168990750) (lf 6589011471) (lf 6589011471)) (node (lf 25469513) (lf 8597099701624840) (lf 25469513) (lf 25469513)) (node (lf 33353331) (lf 8175853869497386) (lf 33353331) (lf 33353331))) (node (node (lf 40184467) (lf 28505339988) (lf 40184467) (lf 40184467)) (node (lf 13081309170838) (lf 13217257521196) (lf 13081309170838) (lf 13081309170838)) (node (lf 63051) (lf 16240104983564) (lf 63051) (lf 63051)) (node (lf 17346904641) (lf 17624968783928) (lf 17346904641) (lf 17346904641))) (node (node (lf 7824008685366414) (lf 25807616064) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34276212411) (lf 7895068232945722) (lf 34276212411) (lf 34276212411)) (node (lf 120483) (lf 13075775780878) (lf 120483) (lf 120483)) (lf 197939))) (node (node (node (lf 5509637) (lf 21918982174) (lf 5509637) (lf 5509637)) (node (lf 5370334616419582986) (lf 6063278089326622) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701663940) (lf 14311925749768) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074789935) (lf 22295900198) (lf 17074789935) (lf 17074789935))) (node (node (lf 13904191757451) (lf 14594746656812) (lf 13904191757451) (lf 13904191757451)) (node (lf 14914706959) (lf 12529507523624) (lf 14914706959) (lf 14914706959)) (node (lf 109267) (lf 16236078462984) (lf 109267) (lf 109267)) (node (lf 67490521) (lf 17615841947696) (lf 67490521) (lf 67490521))) (node (node (lf 40185479) (lf 15413601681432) (lf 40185479) (lf 40185479)) (node (lf 8471737899) (lf 12806265531438) (lf 8471737899) (lf 8471737899)) (node (lf 113245) (lf 15966568210444) (lf 113245) (lf 113245)) (node (lf 198921) (lf 16248963387452) (lf 198921) (lf 198921))) (node (node (lf 5263725831013024772) (lf 10878090492952) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17071677) (lf 7895481355115584) (lf 17071677) (lf 17071677)) (node (lf 62247653) (lf 17612083853332) (lf 62247653) (lf 62247653)) (lf 211265))) (node (node (node (lf 10228231) (lf 26212326424) (lf 10228231) (lf 10228231)) (node (lf 8200149547) (lf 7470927861274654) (lf 8200149547) (lf 8200149547)) (node (lf 29717011141) (lf 6696318960945160) (lf 29717011141) (lf 29717011141)) (node (lf 33873489) (lf 9020278269049894) (lf 33873489) (lf 33873489))) (node (node (lf 27824824975) (lf 27431627830) (lf 27824824975) (lf 27824824975)) (node (lf 25950507665) (lf 7472303592996904) (lf 25950507665) (lf 25950507665)) (node (lf 60999) (lf 8319473013542920) (lf 60999) (lf 60999)) (node (lf 16809519677) (lf 8319478382252080) (lf 16809519677) (lf 16809519677))) (node (node (lf 20574972553) (lf 11842336348200) (lf 20574972553) (lf 20574972553)) (node (lf 17205014647962) (lf 30118297646) (lf 17205014647962) (lf 17205014647962)) (node (lf 130783) (lf 31703726092) (lf 130783) (lf 130783)) (node (lf 198933) (lf 8319482677219408) (lf 198933) (lf 198933))) (node (node (lf 24606232199) (lf 11840163174424) (lf 24606232199) (lf 24606232199)) (node (lf 99907) (lf 17483254791252) (lf 99907) (lf 99907)) (node (lf 64869095) (lf 8315216164049956) (lf 64869095) (lf 64869095)) (lf 218455))) (node (node (node (lf 9293627404848132) (lf 26213899294) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14645746213) (lf 6768202486936606) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732878) (lf 6204150064894984) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12956659544530992) (lf 13079533875242) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 27963499144) (lf 26222852160) (lf 27963499144) (lf 27963499144)) (node (lf 47008405) (lf 6556823253969964) (lf 47008405) (lf 47008405)) (node (lf 23374361) (lf 22027454476) (lf 23374361) (lf 23374361)) (node (lf 34560925375) (lf 26324531256) (lf 34560925375) (lf 34560925375))) (node (node (lf 49100427) (lf 25807585326) (lf 49100427) (lf 49100427)) (node (lf 17062723127) (lf 7261199237939254) (lf 17062723127) (lf 17062723127)) (node (lf 54887) (lf 17623895037964) (lf 54887) (lf 54887)) (lf 200999)) (node (node (lf 7661178377) (lf 15413589072920) (lf 7661178377) (lf 7661178377)) (node (lf 8036632260609156) (lf 29973563404) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196969) (lf 15964957603876) (lf 61196969) (lf 61196969)) (lf 200045)))) (node (node (node (node (lf 99973) (lf 217469) (lf 99973) (lf 99973)) (node (lf 31319216805) (lf 14045656682520) (lf 31319216805) (lf 31319216805)) (node (lf 31327621831) (lf 31733897276) (lf 31327621831) (lf 31327621831)) (node (lf 31871310509) (lf 8385585177187366) (lf 31871310509) (lf 31871310509))) (node (node (lf 7048439726935172) (lf 22591371304) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14911036967) (lf 17475986585630) (lf 14911036967) (lf 14911036967)) (node (lf 28105872017) (lf 7330599735944200) (lf 28105872017) (lf 28105872017)) (node (lf 126695) (lf 8317828309491754) (lf 126695) (lf 126695))) (node (node (lf 78485) (lf 34142485628) (lf 78485) (lf 78485)) (node (lf 16930540702870) (lf 7895066353897516) (lf 16930540702870) (lf 16930540702870)) (node (lf 113355) (lf 12254897001484) (lf 113355) (lf 113355)) (node (lf 34560918209) (lf 16243326221372) (lf 34560918209) (lf 34560918209))) (node (node (lf 25461273) (lf 27702403150) (lf 25461273) (lf 25461273)) (node (lf 25684700831) (lf 7895480549809210) (lf 25684700831) (lf 25684700831)) (node (lf 8530729332999330) (lf 16374323247118) (lf 8530729332999330) (lf 8530729332999330)) (lf 220471))) (node (node (node (lf 9705989) (lf 51191854) (lf 9705989) (lf 9705989)) (node (lf 5372024291182003210) (lf 6766965536346142) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701663880) (lf 9776433994760) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34154075366) (lf 16377544470566) (lf 34154075366) (lf 34154075366))) (node (node (lf 35981892106) (lf 26217609260) (lf 35981892106) (lf 35981892106)) (node (lf 90673) (lf 15415736556584) (lf 90673) (lf 90673)) (node (lf 109141) (lf 7331424369671176) (lf 109141) (lf 109141)) (node (lf 33081643224) (lf 15966568216624) (lf 33081643224) (lf 33081643224))) (node (node (lf 41758343) (lf 11840994170910) (lf 41758343) (lf 41758343)) (node (lf 8471209515) (lf 13219120837678) (lf 8471209515) (lf 8471209515)) (node (lf 59095765) (lf 23906509836) (lf 59095765) (lf 59095765)) (node (lf 206089) (lf 16799258171452) (lf 206089) (lf 206089))) (node (node (lf 44386949) (lf 14040019516440) (lf 44386949) (lf 44386949)) (node (lf 17070649) (lf 15418965147712) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 11429460593700) (lf 64346853) (lf 64346853)) (lf 202053))) (node (node (node (lf 43848327) (lf 13426107645976) (lf 43848327) (lf 43848327)) (node (lf 6051088909) (lf 12528165346334) (lf 6051088909) (lf 6051088909)) (node (lf 8318658068976836) (lf 9018487536109576) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28627537) (lf 9023439365003302) (lf 28627537) (lf 28627537))) (node (node (lf 14175577117830) (lf 13426116558906) (lf 14175577117830) (lf 14175577117830)) (node (lf 25816289424) (lf 14595953567784) (lf 25816289424) (lf 25816289424)) (node (lf 126681) (lf 11426502024204) (lf 126681) (lf 126681)) (node (lf 16807942717) (lf 9023578146135088) (lf 16807942717) (lf 16807942717))) (node (node (lf 29031214216) (lf 15415749165096) (lf 29031214216) (lf 29031214216)) (node (lf 16794286637) (lf 15420836846638) (lf 16794286637) (lf 16794286637)) (node (lf 6345578553394901072) (lf 13494536666124) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 214297) (lf 8390129521055848) (lf 214297) (lf 214297))) (node (node (lf 15829951401634) (lf 7048714587756568) (lf 15829951401634) (lf 15829951401634)) (node (lf 104131) (lf 8951426721556558) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 12116655366180) (lf 62770855) (lf 62770855)) (lf 211297))) (node (node (node (lf 20573393543) (lf 13216058474526) (lf 20573393543) (lf 20573393543)) (node (lf 5408123594653059084) (lf 7050089782607902) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 28105870991) (lf 6696731277808648) (lf 28105870991) (lf 28105870991)) (node (lf 64874163) (lf 16240641863722) (lf 64874163) (lf 64874163))) (node (node (lf 40708755) (lf 26894727240) (lf 40708755) (lf 40708755)) (node (lf 46745748) (lf 7260510700989484) (lf 46745748) (lf 46745748)) (node (lf 59093717) (lf 15964957591564) (lf 59093717) (lf 59093717)) (node (lf 9024756338244798) (lf 31972685880) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 112794) (lf 34129116206) (lf 112794) (lf 112794)) (node (lf 8471211567) (lf 8950049110786102) (lf 8471211567) (lf 8471211567)) (node (lf 6381115388755739682) (lf 11426507803662) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208167)) (node (node (lf 6587435529) (lf 14043240754200) (lf 6587435529) (lf 6587435529)) (node (lf 54366919) (lf 55343116) (lf 54366919) (lf 54366919)) (node (lf 28628523) (lf 8175853064191012) (lf 28628523) (lf 28628523)) (lf 211313)))) (node (node (node (node (lf 99975) (lf 213375) (lf 99975) (lf 99975)) (node (lf 15966585310372) (lf 14595949373464) (lf 15966585310372) (lf 15966585310372)) (node (lf 31327621829) (lf 11288257239048) (lf 31327621829) (lf 31327621829)) (node (lf 16317982808236) (lf 12116923801638) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 3938827) (lf 12804950881324) (lf 3938827) (lf 3938827)) (node (lf 8468059687) (lf 6767241756432424) (lf 8468059687) (lf 8468059687)) (node (lf 30253882001) (lf 15961199505416) (lf 30253882001) (lf 30253882001)) (node (lf 66973415) (lf 12255704933424) (lf 66973415) (lf 66973415))) (node (node (lf 109205) (lf 20438866968) (lf 109205) (lf 109205)) (node (lf 7664849433) (lf 27425568812) (lf 7664849433) (lf 7664849433)) (node (lf 114331) (lf 13491852301324) (lf 114331) (lf 114331)) (node (lf 199555) (lf 15969252575292) (lf 199555) (lf 199555))) (node (node (lf 26147) (lf 34144854142) (lf 26147) (lf 26147)) (node (lf 13219823971486) (lf 14045667168320) (lf 13219823971486) (lf 13219823971486)) (node (lf 27576901) (lf 8390117441460238) (lf 27576901) (lf 27576901)) (lf 207161))) (node (node (node (lf 39129733) (lf 53577360) (lf 39129733) (lf 39129733)) (node (lf 31590274699) (lf 8948396622106654) (lf 31590274699) (lf 31590274699)) (node (lf 54368971) (lf 10188751906824) (lf 54368971) (lf 54368971)) (node (lf 17486886587598) (lf 13491315439654) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10615537167) (lf 26221245486) (lf 10615537167) (lf 10615537167)) (node (lf 12869161) (lf 14043244948520) (lf 12869161) (lf 12869161)) (node (lf 6128983214411523092) (lf 9020274242518024) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32831035) (lf 8175854674803760) (lf 32831035) (lf 32831035))) (node (node (lf 78361) (lf 13215383715870) (lf 78361) (lf 78361)) (node (lf 25684694683) (lf 27430780974) (lf 25684694683) (lf 25684694683)) (node (lf 113365) (lf 27938287628) (lf 113365) (lf 113365)) (node (lf 203021) (lf 8317830993846334) (lf 203021) (lf 203021))) (node (node (lf 8033879178167428) (lf 10878110940184) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17331155505) (lf 14595961956424) (lf 17331155505) (lf 17331155505)) (node (lf 64342693) (lf 9018628733160484) (lf 64342693) (lf 64342693)) (lf 210255))) (node (node (node (lf 52240007) (lf 14594741413912) (lf 52240007) (lf 52240007)) (node (lf 14641550861) (lf 14177439079454) (lf 14641550861) (lf 14641550861)) (node (lf 16247378252996) (lf 11425701448712) (lf 16247378252996) (lf 16247378252996)) (node (lf 28615217) (lf 8174891796815914) (lf 28615217) (lf 28615217))) (node (node (lf 23794622089) (lf 15419384053818) (lf 23794622089) (lf 23794622089)) (node (lf 10774259678340642) (lf 8952246255009832) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126687) (lf 16374323223564) (lf 126687) (lf 126687)) (node (lf 6849983639568037948) (lf 17616110385202) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 81563) (lf 12804945900588) (lf 81563) (lf 81563)) (node (lf 21732014455340) (lf 30097326126) (lf 21732014455340) (lf 21732014455340)) (node (lf 15491736383696) (lf 16380765699084) (lf 15491736383696) (lf 15491736383696)) (lf 218399)) (node (node (lf 86569) (lf 7893139524179992) (lf 86569) (lf 86569)) (node (lf 5840189336398889988) (lf 17484844955744) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 119401) (lf 12254094320676) (lf 119401) (lf 119401)) (lf 218465))) (node (node (node (lf 27017941639) (lf 14182426123294) (lf 27017941639) (lf 27017941639)) (node (lf 31856089765) (lf 13215378472990) (lf 31856089765) (lf 31856089765)) (node (lf 7825252091006094) (lf 8315212405953544) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25580319073380) (lf 13491852310570) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 7400970914441363) (lf 30118348384) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 7260785578898476) (lf 93751) (lf 93751)) (node (lf 59093705) (lf 11704602217484) (lf 59093705) (lf 59093705)) (node (lf 33881725) (lf 16243326221368) (lf 33881725) (lf 33881725))) (node (node (lf 16530959) (lf 13219141812282) (lf 16530959) (lf 16530959)) (node (lf 17062196783) (lf 14592989243446) (lf 17062196783) (lf 17062196783)) (node (lf 117443) (lf 11701385712654) (lf 117443) (lf 117443)) (lf 207147)) (node (node (lf 14103628297) (lf 14043777627160) (lf 14103628297) (lf 14103628297)) (node (lf 54365831) (lf 14523474927652) (lf 54365831) (lf 54365831)) (node (lf 65919723) (lf 8317827504185380) (lf 65919723) (lf 65919723)) (lf 199029))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 5639) (lf 5639)) (node (lf 23800925861) (lf 8949632767390744) (lf 23800925861) (lf 23800925861)) (node (lf 14114132549) (lf 16247770109988) (lf 14114132549) (lf 14114132549)) (node (lf 62772907) (lf 6204154091426854) (lf 62772907) (lf 62772907))) (node (node (lf 27022135941) (lf 17480961031198) (lf 27022135941) (lf 27022135941)) (node (lf 31721609892) (lf 14595950946334) (lf 31721609892) (lf 31721609892)) (node (lf 13040393801) (lf 7330462296989704) (lf 13040393801) (lf 13040393801)) (node (lf 125669) (lf 16790399776810) (lf 125669) (lf 125669))) (node (node (lf 18977855382532) (lf 27700033614) (lf 18977855382532) (lf 18977855382532)) (node (lf 5588619561848556566) (lf 7261197895761964) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 111257) (lf 13491315428364) (lf 111257) (lf 111257)) (node (lf 17347428929) (lf 16248963387448) (lf 17347428929) (lf 17347428929))) (node (node (lf 15281266963606) (lf 14182019800128) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062190623) (lf 7894518477127738) (lf 17062190623) (lf 17062190623)) (node (lf 118435) (lf 8386131711779854) (lf 118435) (lf 118435)) (lf 198961))) (node (node (node (lf 6836920372497540) (lf 30115938339) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 87595) (lf 15413596438552) (lf 87595) (lf 87595)) (node (lf 31329723081) (lf 18269345800) (lf 31329723081) (lf 31329723081)) (node (lf 33349199) (lf 8385997494050854) (lf 33349199) (lf 33349199))) (node (node (lf 44899979) (lf 27431622700) (lf 44899979) (lf 44899979)) (node (lf 8468057615) (lf 7893141671663656) (lf 8468057615) (lf 8468057615)) (node (lf 15421268398224) (lf 13487288907784) (lf 15421268398224) (lf 15421268398224)) (node (lf 67496681) (lf 16241447170096) (lf 67496681) (lf 67496681))) (node (node (lf 14433815) (lf 27420336152) (lf 14433815) (lf 14433815)) (node (lf 21449081638936) (lf 15416280793132) (lf 21449081638936) (lf 21449081638936)) (node (lf 104091) (lf 17615036634124) (lf 104091) (lf 104091)) (node (lf 207763) (lf 16245742149692) (lf 207763) (lf 207763))) (node (node (lf 84517) (lf 34129116284) (lf 84517) (lf 84517)) (node (lf 17480431529118) (lf 15420593586240) (lf 17480431529118) (lf 17480431529118)) (node (lf 30722629) (lf 19879981076) (lf 30722629) (lf 30722629)) (lf 203069))) (node (node (node (lf 51726981) (lf 13421544225816) (lf 51726981) (lf 51726981)) (node (lf 16105366963338) (lf 7048715393062942) (lf 16105366963338) (lf 16105366963338)) (node (lf 28105348805) (lf 6203737748031496) (lf 28105348805) (lf 28105348805)) (node (lf 33873513) (lf 17614499772454) (lf 33873513) (lf 33873513))) (node (node (lf 27821153931) (lf 30115938350) (lf 27821153931) (lf 27821153931)) (node (lf 25950509737) (lf 7050091124785192) (lf 25950509737) (lf 25950509737)) (node (lf 45639) (lf 8388192490790920) (lf 45639) (lf 45639)) (node (lf 65922747) (lf 8177091625394224) (lf 65922747) (lf 65922747))) (node (node (lf 14955017) (lf 15414406987806) (lf 14955017) (lf 14955017)) (node (lf 17205419664554) (lf 15420031537198) (lf 17205419664554) (lf 17205419664554)) (node (lf 48671) (lf 26324531212) (lf 48671) (lf 48671)) (node (lf 200975) (lf 8601367556971582) (lf 200975) (lf 200975))) (node (node (lf 5299825684777029154) (lf 14041361698840) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34410429616) (lf 15420865167438) (lf 34410429616) (lf 34410429616)) (node (lf 29150759) (lf 6696735035905060) (lf 29150759) (lf 29150759)) (lf 218453))) (node (node (node (lf 9808654857) (lf 11566791020574) (lf 9808654857) (lf 9808654857)) (node (lf 14645748269) (lf 14043242327070) (lf 14645748269) (lf 14645748269)) (node (lf 10622897679) (lf 8314937528044552) (lf 10622897679) (lf 10622897679)) (node (lf 12956659814027344) (lf 8386135469876266) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 27955371144) (lf 15418975371328) (lf 27955371144) (lf 27955371144)) (node (lf 63796915) (lf 14179318127660) (lf 63796915) (lf 63796915)) (node (lf 111193) (lf 12116652214284) (lf 111193) (lf 111193)) (node (lf 6886012573489609790) (lf 9020279879662642) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 41760395) (lf 15416286036012) (lf 41760395) (lf 41760395)) (node (lf 17062723131) (lf 7894105623393334) (lf 17062723131) (lf 17062723131)) (node (lf 54885) (lf 16248963387404) (lf 54885) (lf 54885)) (lf 207141)) (node (node (lf 7663276583) (lf 13764315339800) (lf 7663276583) (lf 7663276583)) (node (lf 8036632798268098) (lf 14311929716744) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198025) (lf 13078728570916) (lf 61198025) (lf 61198025)) (lf 201065)))) (node (node (node (node (lf 69253) (lf 211325) (lf 69253) (lf 69253)) (node (lf 31319216807) (lf 7472301445513240) (lf 31319216807) (lf 31319216807)) (node (lf 5912387943877872708) (lf 29976721456) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 121453) (lf 7330054006658086) (lf 121453) (lf 121453))) (node (node (lf 5921439234722948) (lf 13216730873896) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14911036971) (lf 7895889108576286) (lf 14911036971) (lf 14911036971)) (node (lf 28105874121) (lf 9019312169836552) (lf 28105874121) (lf 28105874121)) (node (lf 33353271) (lf 8316591358901290) (lf 33353271) (lf 33353271))) (node (node (lf 76435) (lf 30107564128) (lf 76435) (lf 76435)) (node (lf 16930540709030) (lf 8950047768608812) (lf 16930540709030) (lf 16930540709030)) (node (lf 6237280849675981850) (lf 16377544461324) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33866305) (lf 13494536666172) (lf 33866305) (lf 33866305))) (node (node (lf 17055257) (lf 17480554708032) (lf 17055257) (lf 17055257)) (node (lf 25954184863) (lf 14595958286394) (lf 25954184863) (lf 25954184863)) (node (lf 124611) (lf 13488094214158) (lf 124611) (lf 124611)) (lf 199987))) (node (node (node (lf 9703941) (lf 26213949470) (lf 9703941) (lf 9703941)) (node (lf 5372024291182269986) (lf 11566090571806) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 7614145052117128) (lf 15961199482888) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288293583) (lf 13078997004326) (lf 34288293583) (lf 34288293583))) (node (node (lf 18422728758276) (lf 15416291016748) (lf 18422728758276) (lf 18422728758276)) (node (lf 5444222897855681574) (lf 12804386479144) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 108227) (lf 16373517940744) (lf 108227) (lf 108227)) (node (lf 17625267687640) (lf 13080339183664) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 48050839) (lf 20438906904) (lf 48050839) (lf 48050839)) (node (lf 8202774059) (lf 13218583964718) (lf 8202774059) (lf 8202774059)) (node (lf 25475669) (lf 16241447165964) (lf 25475669) (lf 25475669)) (node (lf 200969) (lf 16386402865212) (lf 200969) (lf 200969))) (node (node (lf 10280713976038404) (lf 6414433812757528) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17071673) (lf 8951012525644864) (lf 17071673) (lf 17071673)) (node (lf 64344805) (lf 5992772710976548) (lf 64344805) (lf 64344805)) (lf 222127))) (node (node (node (lf 10231303) (lf 12528862129176) (lf 10231303) (lf 10231303)) (node (lf 6588487181) (lf 7893140329486366) (lf 6588487181) (lf 6588487181)) (node (lf 31864494789) (lf 6907425195051016) (lf 31864494789) (lf 31864494789)) (node (lf 33873457) (lf 8319477040074790) (lf 33873457) (lf 33873457))) (node (node (lf 27824823947) (lf 14182432414774) (lf 27824823947) (lf 27824823947)) (node (lf 25816291496) (lf 7894516061208616) (lf 25816291496) (lf 25816291496)) (node (lf 60951) (lf 9023160460562440) (lf 60951) (lf 60951)) (node (lf 17346914925) (lf 8389847126954032) (lf 17346914925) (lf 17346914925))) (node (node (lf 20574709896) (lf 12529531120680) (lf 20574709896) (lf 20574709896)) (node (lf 8740173357) (lf 53540910) (lf 8740173357) (lf 8740173357)) (node (lf 114335) (lf 31972685836) (lf 114335) (lf 114335)) (node (lf 199957) (lf 8389851421921360) (lf 199957) (lf 199957))) (node (node (lf 31052354215) (lf 6415395885439000) (lf 31052354215) (lf 31052354215)) (node (lf 35395) (lf 30118312032) (lf 35395) (lf 35395)) (node (lf 61198023) (lf 8385584908751908) (lf 61198023) (lf 61198023)) (lf 210267))) (node (node (node (lf 4758337233296296964) (lf 12528863702046) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14641547789) (lf 14043779200030) (lf 14641547789) (lf 14641547789)) (node (lf 6020685853485730830) (lf 6274518809596936) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 124531) (lf 13491852308522) (lf 124531) (lf 124531))) (node (node (lf 75283) (lf 27432945224) (lf 75283) (lf 75283)) (node (lf 64317093) (lf 6767929488075820) (lf 64317093) (lf 64317093)) (node (lf 25473609) (lf 13078728558604) (lf 25473609) (lf 25473609)) (node (lf 34291441343) (lf 27938289720) (lf 34291441343) (lf 34291441343))) (node (node (lf 78996) (lf 53551150) (lf 78996) (lf 78996)) (node (lf 8740691487) (lf 7472305472045110) (lf 8740691487) (lf 8740691487)) (node (lf 58983) (lf 11289068849166) (lf 58983) (lf 58983)) (lf 202023)) (node (node (lf 14107824679) (lf 17475181239320) (lf 14107824679) (lf 14107824679)) (node (lf 8036632797480068) (lf 29975139340) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61182633) (lf 16239836559396) (lf 61182633) (lf 61182633)) (lf 204141)))) (node (node (node (node (lf 71303) (lf 219517) (lf 71303) (lf 71303)) (node (lf 31317117577) (lf 7895063669542936) (lf 31317117577) (lf 31317117577)) (node (lf 28104298121) (lf 32002333756) (lf 28104298121) (lf 28104298121)) (node (lf 31869737645) (lf 9018903879504934) (lf 31869737645) (lf 31869737645))) (node (node (lf 7048439728771718) (lf 23128202284) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468585999) (lf 11842310658088) (lf 8468585999) (lf 8468585999)) (node (lf 30253883025) (lf 18269368328) (lf 30253883025) (lf 30253883025)) (node (lf 126647) (lf 9021515756511274) (lf 126647) (lf 126647))) (node (node (lf 55915157) (lf 10878116183064) (lf 55915157) (lf 55915157)) (node (lf 8668436843023510) (lf 14183637752876) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128733) (lf 22831715340) (lf 128733) (lf 128733)) (node (lf 67486401) (lf 16380765699132) (lf 67486401) (lf 67486401))) (node (node (lf 18979) (lf 28507709524) (lf 18979) (lf 18979)) (node (lf 34275686071) (lf 15418159841338) (lf 34275686071) (lf 34275686071)) (node (lf 117349) (lf 17611278546958) (lf 117349) (lf 117349)) (lf 198969))) (node (node (node (lf 18094597) (lf 26220240950) (lf 18094597) (lf 18094597)) (node (lf 25144153739) (lf 14041363271710) (lf 25144153739) (lf 25144153739)) (node (lf 8177645701662856) (lf 9776435043336) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32139496654) (lf 16789862903846) (lf 32139496654) (lf 32139496654))) (node (node (lf 18422728758276) (lf 17477875334188) (lf 18422728758276) (lf 18422728758276)) (node (lf 6589012521) (lf 22581107752) (lf 6589012521) (lf 6589012521)) (node (lf 15725791765) (lf 8175849306094600) (lf 15725791765) (lf 15725791765)) (node (lf 34424344792) (lf 16241447172144) (lf 34424344792) (lf 34424344792))) (node (node (lf 48053911) (lf 21244173342) (lf 48053911) (lf 48053911)) (node (lf 5660817894048289818) (lf 27429205038) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59095757) (lf 15757324) (lf 59095757) (lf 59095757)) (node (lf 208137) (lf 17623895038012) (lf 208137) (lf 208137))) (node (node (lf 60117669) (lf 7258858749180952) (lf 60117669) (lf 60117669)) (node (lf 17070641) (lf 8952249476235328) (lf 17070641) (lf 17070641)) (node (lf 62245573) (lf 6696460157996068) (lf 62245573) (lf 62245573)) (lf 204101))) (node (node (node (lf 52236935) (lf 13770107686936) (lf 52236935) (lf 52236935)) (node (lf 14641550885) (lf 12803044301854) (lf 14641550885) (lf 14641550885)) (node (lf 15146256012484) (lf 5992768952880136) (lf 15146256012484) (lf 15146256012484)) (node (lf 28627505) (lf 9023576803957798) (lf 28627505) (lf 28627505))) (node (node (lf 14177456430730) (lf 13770116599866) (lf 14177456430730) (lf 14177456430730)) (node (lf 13217941246096) (lf 15420587294760) (lf 13217941246096) (lf 13217941246096)) (node (lf 111255) (lf 12113699413004) (lf 111255) (lf 111255)) (node (lf 16807934525) (lf 13492926052402) (lf 16807934525) (lf 16807934525))) (node (node (lf 29031213192) (lf 17477333482536) (lf 29031213192) (lf 29031213192)) (node (lf 21723960603692) (lf 27681397806) (lf 21723960603692) (lf 21723960603692)) (node (lf 34553051857) (lf 14319173532684) (lf 34553051857) (lf 34553051857)) (node (lf 210207) (lf 9023448223373416) (lf 210207) (lf 210207))) (node (node (lf 15828072088710) (lf 14041898571800) (lf 15828072088710) (lf 15828072088710)) (node (lf 100933) (lf 8952251355283534) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 8174890991509540) (lf 64868007) (lf 64868007)) (lf 213345))) (node (node (node (lf 22720877191) (lf 13426109218846) (lf 22720877191) (lf 22720877191)) (node (lf 23801976485) (lf 14044584509470) (lf 23801976485) (lf 23801976485)) (node (lf 32132931215) (lf 6907837511914504) (lf 32132931215) (lf 32132931215)) (node (lf 65922739) (lf 16378081341482) (lf 65922739) (lf 65922739))) (node (node (lf 47000211) (lf 27702429262) (lf 47000211) (lf 47000211)) (node (lf 64054436) (lf 7893829403307052) (lf 64054436) (lf 64054436)) (node (lf 56994505) (lf 16239836547084) (lf 56994505) (lf 56994505)) (node (lf 9024755801373886) (lf 32779565112) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 57750676) (lf 13218604941366) (lf 57750676) (lf 57750676)) (node (lf 8471211551) (lf 14595957237814) (lf 8471211551) (lf 8471211551)) (node (lf 118501) (lf 8314938333350926) (lf 118501) (lf 118501)) (lf 197931)) (node (node (lf 14105727525) (lf 7893826718952472) (lf 14105727525) (lf 14105727525)) (node (lf 60658375) (lf 58488844) (lf 60658375) (lf 60658375)) (node (lf 29152811) (lf 8316590553594916) (lf 29152811) (lf 29152811)) (lf 213361)))) (node (node (node (node (lf 75403) (lf 215423) (lf 75403) (lf 75403)) (node (lf 8174891678910600) (lf 15420583100440) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28104297097) (lf 11425696716808) (lf 28104297097) (lf 28104297097)) (node (lf 31871047852) (lf 6908253855309862) (lf 31871047852) (lf 31871047852))) (node (node (lf 11278859) (lf 13425307579436) (lf 11278859) (lf 11278859)) (node (lf 6319525391) (lf 7048716735240232) (lf 6319525391) (lf 6319525391)) (node (lf 30253879953) (lf 16236078460936) (lf 30253879953) (lf 30253879953)) (node (lf 66973367) (lf 8386136275182640) (lf 66973367) (lf 66973367))) (node (node (lf 55913093) (lf 12527383637016) (lf 55913093) (lf 55913093)) (node (lf 8739115545) (lf 17482172660780) (lf 8739115545) (lf 8739115545)) (node (lf 108235) (lf 14316489167884) (lf 108235) (lf 108235)) (node (lf 199939) (lf 16244131530812) (lf 199939) (lf 199939))) (node (node (lf 84643) (lf 15420849438798) (lf 84643) (lf 84643)) (node (lf 17480567059638) (lf 7261750335934528) (lf 17480567059638) (lf 17480567059638)) (node (lf 27576869) (lf 5992633124538388) (lf 27576869) (lf 27576869)) (lf 212283))) (node (node (node (lf 43324037) (lf 30107574368) (lf 43324037) (lf 43324037)) (node (lf 12804953031818) (lf 11840968480798) (lf 12804953031818) (lf 12804953031818)) (node (lf 61709003) (lf 7328538151626760) (lf 61709003) (lf 61709003)) (node (lf 29153897) (lf 14315952306214) (lf 29153897) (lf 29153897))) (node (node (lf 9502945590383622) (lf 53560878) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 17064495) (lf 7893828866436136) (lf 17064495) (lf 17064495)) (node (lf 32939281045) (lf 7331836686534664) (lf 32939281045) (lf 32939281045)) (node (lf 33355323) (lf 8316592164207664) (lf 33355323) (lf 33355323))) (node (node (lf 14955031) (lf 13765139533854) (lf 14955031) (lf 14955031)) (node (lf 33738815147) (lf 14182002491438) (lf 33738815147) (lf 33738815147)) (node (lf 113357) (lf 31165804556) (lf 113357) (lf 113357)) (node (lf 204045) (lf 8319480261300286) (lf 204045) (lf 204045))) (node (node (lf 85543) (lf 6063277284020248) (lf 85543) (lf 85543)) (node (lf 5769115597764849712) (lf 15420595683400) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 60132005) (lf 6204153822991396) (lf 60132005) (lf 60132005)) (lf 216399))) (node (node (node (lf 43855495) (lf 15415080173592) (lf 43855495) (lf 43855495)) (node (lf 8200149541) (lf 15414394379294) (lf 8200149541) (lf 8200149541)) (node (lf 16247379040964) (lf 11425702497288) (lf 16247379040964) (lf 16247379040964)) (node (lf 33870417) (lf 8315629286219818) (lf 33870417) (lf 33870417))) (node (node (lf 28089589385) (lf 26221279290) (lf 28089589385) (lf 28089589385)) (node (lf 10774259140674578) (lf 17477328762920) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126663) (lf 19878914060) (lf 126663) (lf 126663)) (node (lf 130687) (lf 6909217538604082) (lf 130687) (lf 130687))) (node (node (lf 79507) (lf 13217262764076) (lf 79507) (lf 79507)) (node (lf 97855) (lf 17484844941358) (lf 97855) (lf 97855)) (node (lf 17622443342040) (lf 17617720998924) (lf 17622443342040) (lf 17622443342040)) (lf 220447)) (node (node (lf 6587436581) (lf 11840183621656) (lf 6587436581) (lf 6587436581)) (node (lf 11406619796866052) (lf 28355622920) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 27577929) (lf 22027464740) (lf 27577929) (lf 27577929)) (lf 220075))) (node (node (node (lf 27022135943) (lf 14594742986782) (lf 27022135943) (lf 27022135943)) (node (lf 23667758244) (lf 8950045889560606) (lf 23667758244) (lf 23667758244)) (node (lf 8389164252632206) (lf 8596687384761352) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25579378755668) (lf 14316489177130) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 76309) (lf 53577340) (lf 76309) (lf 76309)) (node (lf 8470687283) (lf 7894104281216044) (lf 8470687283) (lf 8470687283)) (node (lf 115417) (lf 12116920650764) (lf 115417) (lf 115417)) (node (lf 17347443297) (lf 16380765699128) (lf 17347443297) (lf 17347443297))) (node (node (lf 5155429569463331854) (lf 27429249082) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 15417622970422) (lf 17062196767) (lf 17062196767)) (node (lf 117411) (lf 8385581955961870) (lf 117411) (lf 117411)) (lf 212269)) (node (node (lf 7663276553) (lf 7260782894543896) (lf 7663276553) (lf 7663276553)) (node (lf 60657287) (lf 15348108648484) (lf 60657287) (lf 60657287)) (node (lf 62248651) (lf 8319476771639332) (lf 62248651) (lf 62248651)) (lf 200053))))) (node (node (node (node (node (lf 9735) (lf 215971) (lf 9735) (lf 9735)) (node (lf 22726658697) (lf 7050088977301528) (lf 22726658697) (lf 22726658697)) (node (lf 10890807817) (lf 15348110221354) (lf 10890807817) (lf 10890807817)) (node (lf 65918635) (lf 11704605889574) (lf 65918635) (lf 65918635))) (node (node (lf 22722978441) (lf 11842341328936) (lf 22722978441) (lf 22722978441)) (node (lf 6589011495) (lf 15420584673310) (lf 6589011495) (lf 6589011495)) (node (lf 21274185) (lf 8174887233413128) (lf 21274185) (lf 21274185)) (node (lf 125653) (lf 17615036643370) (lf 125653) (lf 125653))) (node (node (lf 18977856170500) (lf 17482447125582) (lf 18977856170500) (lf 18977856170500)) (node (lf 25683650215) (lf 7472304129867820) (lf 25683650215) (lf 25683650215)) (node (lf 47643) (lf 14315952294924) (lf 47643) (lf 47643)) (node (lf 33880673) (lf 17623358165048) (lf 33880673) (lf 33880673))) (node (node (lf 15281266963598) (lf 14594336663616) (lf 15281266963598) (lf 15281266963598)) (node (lf 25954186935) (lf 8950049647657018) (lf 25954186935) (lf 25954186935)) (node (lf 124651) (lf 19074674702) (lf 124651) (lf 124651)) (lf 203057))) (node (node (node (lf 68101) (lf 21917409304) (lf 68101) (lf 68101)) (node (lf 7931189803) (lf 8952244107526168) (lf 7931189803) (lf 7931189803)) (node (lf 29180138121) (lf 13074970449928) (lf 29180138121) (lf 29180138121)) (node (lf 33349167) (lf 9019316196368422) (lf 33349167) (lf 33349167))) (node (node (lf 44906123) (lf 14179340426284) (lf 44906123) (lf 44906123)) (node (lf 14914706983) (lf 11842331105320) (lf 14914706983) (lf 14914706983)) (node (lf 15421267873936) (lf 14311925774344) (lf 15421267873936) (lf 15421267873936)) (node (lf 67496665) (lf 16378886647856) (lf 67496665) (lf 67496665))) (node (node (lf 40185491) (lf 14176651090968) (lf 40185491) (lf 40185491)) (node (lf 95803) (lf 8952246791880748) (lf 95803) (lf 95803)) (node (lf 128667) (lf 23637024780) (lf 128667) (lf 128667)) (node (lf 213919) (lf 16383181627452) (lf 213919) (lf 213919))) (node (node (lf 10276865685341188) (lf 5921852599843864) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 98881) (lf 27430811712) (lf 98881) (lf 98881)) (node (lf 30722597) (lf 16237689073684) (lf 30722597) (lf 30722597)) (lf 205117))) (node (node (node (lf 69127) (lf 11841667356696) (lf 69127) (lf 69127)) (node (lf 88621) (lf 14041900144670) (lf 88621) (lf 88621)) (node (lf 31864494795) (lf 11288262494216) (lf 31864494795) (lf 31864494795)) (node (lf 29151825) (lf 8175853332626470) (lf 29151825) (lf 29151825))) (node (node (lf 21378702983) (lf 13425310200886) (lf 21378702983) (lf 21378702983)) (node (lf 23801975441) (lf 14044587130920) (lf 23801975441) (lf 23801975441)) (node (lf 61017) (lf 8599298724896776) (lf 61017) (lf 61017)) (node (lf 65918651) (lf 8317829114798128) (lf 65918651) (lf 65918651))) (node (node (lf 23360025) (lf 21244213278) (lf 23360025) (lf 23360025)) (node (lf 17205419664538) (lf 27702369326) (lf 17205419664538) (lf 17205419664538)) (node (lf 115423) (lf 27938289676) (lf 115423) (lf 115423)) (node (lf 203023) (lf 9023580025183294) (lf 203023) (lf 203023))) (node (node (lf 5299825134215644166) (lf 7892864646271000) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34410429616) (lf 15421670473812) (lf 34410429616) (lf 34410429616)) (node (lf 31247911) (lf 7330053738222628) (lf 31247911) (lf 31247911)) (lf 210263))) (node (node (node (lf 9291426234108932) (lf 11841668929566) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14642600461) (lf 7893827524258846) (lf 14642600461) (lf 14642600461)) (node (lf 6020685853485732934) (lf 8596412506852360) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12956659814015024) (lf 9019454172193834) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 14317311564936) (lf 15419385626688) (lf 14317311564936) (lf 14317311564936)) (node (lf 63792787) (lf 15416273427500) (lf 63792787) (lf 63792787)) (node (lf 25473621) (lf 12254091692044) (lf 25473621) (lf 25473621)) (node (lf 6885977045520137278) (lf 8317829383233586) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 49102491) (lf 23123261484) (lf 49102491) (lf 49102491)) (node (lf 8740695599) (lf 8949636793922614) (lf 8740695599) (lf 8740695599)) (node (lf 58981) (lf 17623358165004) (lf 58981) (lf 58981)) (lf 208165)) (node (node (lf 6587436553) (lf 27420285976) (lf 6587436553) (lf 6587436553)) (node (lf 7473132551373956) (lf 15352396292104) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197993) (lf 13491047004196) (lf 61197993) (lf 61197993)) (lf 204137)))) (node (node (node (node (lf 71301) (lf 212349) (lf 71301) (lf 71301)) (node (lf 31317118601) (lf 7894513913724952) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872648) (lf 32002333752) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32823853) (lf 8174478943081510) (lf 32823853) (lf 32823853))) (node (node (lf 7047339141565572) (lf 27431620648) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8468586023) (lf 15414401744926) (lf 8468586023) (lf 8468586023)) (node (lf 30253883085) (lf 12250336224264) (lf 30253883085) (lf 30253883085)) (node (lf 126707) (lf 8386960103603242) (lf 126707) (lf 126707))) (node (node (lf 55913107) (lf 30115952736) (lf 55913107) (lf 55913107)) (node (lf 16930540709014) (lf 14045661925420) (lf 16930540709014) (lf 16930540709014)) (node (lf 114397) (lf 17614499761164) (lf 114397) (lf 114397)) (node (lf 67501793) (lf 14319173532732) (lf 67501793) (lf 67501793))) (node (node (lf 25443865) (lf 27432919112) (lf 25443865) (lf 25443865)) (node (lf 34276212407) (lf 15420592013370) (lf 34276212407) (lf 34276212407)) (node (lf 124579) (lf 15962004813838) (lf 124579) (lf 124579)) (lf 202035))) (node (node (node (lf 18092549) (lf 23128252460) (lf 18092549) (lf 18092549)) (node (lf 5372023466279846922) (lf 6415121812836382) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177095005538440) (lf 16236078438408) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288291535) (lf 15965226037286) (lf 34288291535) (lf 34288291535))) (node (node (lf 35973764100) (lf 15419380383788) (lf 35973764100) (lf 35973764100)) (node (lf 5444222897855679502) (lf 13216704912424) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 124627) (lf 16785836374024) (lf 124627) (lf 124627)) (node (lf 34424350952) (lf 13492657616944) (lf 34424350952) (lf 34424350952))) (node (node (lf 41758355) (lf 17475185998872) (lf 41758355) (lf 41758355)) (node (lf 8202769947) (lf 27428154414) (lf 8202769947) (lf 8202769947)) (node (lf 32817757) (lf 16378886643724) (lf 32817757) (lf 32817757)) (node (lf 201993) (lf 17623358165052) (lf 201993) (lf 201993))) (node (node (lf 10280714512909316) (lf 6555171302161432) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17071665) (lf 7895893671979072) (lf 17071665) (lf 17071665)) (node (lf 61196997) (lf 6203878945082404) (lf 61196997) (lf 61196997)) (lf 198981))) (node (node (node (lf 37556871) (lf 13424765463576) (lf 37556871) (lf 37556871)) (node (lf 14642600491) (lf 11840988928030) (lf 14642600491) (lf 14642600491)) (node (lf 31867642573) (lf 8174062599686152) (lf 31867642573) (lf 31867642573)) (node (lf 29139505) (lf 9023164487094310) (lf 29139505) (lf 29139505))) (node (node (lf 27824823943) (lf 15417633194038) (lf 27824823943) (lf 27824823943)) (node (lf 23801712784) (lf 13216720650280) (lf 23801712784) (lf 23801712784)) (node (lf 6165082517612825622) (lf 9023435338471432) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17346914877) (lf 8390122004863024) (lf 17346914877) (lf 17346914877))) (node (node (lf 14863981684872) (lf 27424530472) (lf 14863981684872) (lf 14863981684872)) (node (lf 16794286651) (lf 34144844846) (lf 16794286651) (lf 16794286651)) (node (lf 115297) (lf 32779565068) (lf 115297) (lf 115297)) (node (lf 202005) (lf 8390126299830352) (lf 202005) (lf 202005))) (node (node (lf 31052353159) (lf 6556133374842904) (lf 31052353159) (lf 31052353159)) (node (lf 101059) (lf 17484865404000) (lf 101059) (lf 101059)) (node (lf 61197991) (lf 9018903611069476) (lf 61197991) (lf 61197991)) (lf 212315))) (node (node (node (lf 9293627408781830) (lf 13424767036446) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 14645746189) (lf 7894102402167838) (lf 14645746189) (lf 14645746189)) (node (lf 32132931275) (lf 11700579357704) (lf 32132931275) (lf 32132931275)) (node (lf 30729779) (lf 14316489175082) (lf 30729779) (lf 30729779))) (node (node (lf 13380115) (lf 14595423774792) (lf 13380115) (lf 13380115)) (node (lf 64317077) (lf 7049404466883628) (lf 64317077) (lf 64317077)) (node (lf 25473561) (lf 13491046991884) (lf 25473561) (lf 25473561)) (node (lf 9024756340350174) (lf 31165806648) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 57750676) (lf 30102569006) (lf 57750676) (lf 57750676)) (node (lf 17062723119) (lf 7894517940256822) (lf 17062723119) (lf 17062723119)) (node (lf 58987) (lf 8314800894396430) (lf 58987) (lf 58987)) (lf 204071)) (node (node (lf 14103629321) (lf 6556820569615384) (lf 14103629321) (lf 14103629321)) (node (lf 101959) (lf 28366102540) (lf 101959) (lf 101959)) (node (lf 16042568028328) (lf 16377276037156) (lf 16042568028328) (lf 16042568028328)) (lf 207213)))) (node (node (node (node (lf 75399) (lf 210303) (lf 75399) (lf 75399)) (node (lf 31319216777) (lf 8950594840072216) (lf 31319216777) (lf 31319216777)) (node (lf 31325523593) (lf 34415116348) (lf 31325523593) (lf 31325523593)) (node (lf 31871060172) (lf 6274935152992294) (lf 31871060172) (lf 31871060172))) (node (node (lf 7048439728771716) (lf 12530072972332) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14914708015) (lf 6415398032922664) (lf 14914708015) (lf 14914708015)) (node (lf 30253882057) (lf 13074970472456) (lf 30253882057) (lf 30253882057)) (node (lf 66973427) (lf 8319477576945706) (lf 66973427) (lf 66973427))) (node (node (lf 76421) (lf 11565310955544) (lf 76421) (lf 76421)) (node (lf 8739122729) (lf 14595954616364) (lf 8739122729) (lf 8739122729)) (node (lf 113307) (lf 22832763916) (lf 113307) (lf 113307)) (node (lf 34560655552) (lf 17617720998972) (lf 34560655552) (lf 34560655552))) (node (node (lf 20003) (lf 30118322272) (lf 20003) (lf 20003)) (node (lf 34275686047) (lf 8952248670928954) (lf 34275686047) (lf 34275686047)) (node (lf 28627557) (lf 8386956345506830) (lf 28627557) (lf 28627557)) (lf 201017))) (node (node (node (lf 18098693) (lf 26221289530) (lf 18098693) (lf 18098693)) (node (lf 31590275755) (lf 7892865451577374) (lf 31590275755) (lf 31590275755)) (node (lf 104011) (lf 7328125834763272) (lf 104011) (lf 104011)) (node (lf 34154075342) (lf 17614499770406) (lf 34154075342) (lf 34154075342))) (node (node (lf 35981892100) (lf 17480964701228) (lf 35981892100) (lf 35981892100)) (node (lf 12869165) (lf 17477328722984) (lf 12869165) (lf 12869165)) (node (lf 6128983214411523140) (lf 8316586795498504) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34423820504) (lf 16378886649904) (lf 34423820504) (lf 34423820504))) (node (node (lf 48049799) (lf 12528188943390) (lf 48049799) (lf 48049799)) (node (lf 5660817893911712794) (lf 15418152481838) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 115421) (lf 25517649932) (lf 115421) (lf 115421)) (node (lf 198925) (lf 17624163474492) (lf 198925) (lf 198925))) (node (node (lf 45435525) (lf 7469964983286808) (lf 45435525) (lf 45435525)) (node (lf 33849917) (lf 17480549988416) (lf 33849917) (lf 33849917)) (node (lf 62245541) (lf 8174203796737060) (lf 62245541) (lf 62245541)) (lf 209221))) (node (node (node (lf 39657095) (lf 27431612440) (lf 39657095) (lf 39657095)) (node (lf 8199099917) (lf 13215362735134) (lf 8199099917) (lf 8199099917)) (node (lf 16245767640260) (lf 6203875186985992) (lf 16245767640260) (lf 16245767640260)) (node (lf 33872465) (lf 12117459623978) (lf 33872465) (lf 33872465))) (node (node (lf 14177456430726) (lf 27431629882) (lf 14177456430726) (lf 14177456430726)) (node (lf 91699) (lf 17482171612200) (lf 91699) (lf 91699)) (node (lf 108231) (lf 19074653196) (lf 108231) (lf 108231)) (node (lf 6849983639570143324) (lf 15966836652082) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 79387) (lf 23123221548) (lf 79387) (lf 79387)) (node (lf 11126791401141292) (lf 15421642156078) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 34553049809) (lf 15968447265804) (lf 34553049809) (lf 34553049809)) (lf 213279)) (node (node (lf 8104935117636742) (lf 7259820821862424) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11405518674625540) (lf 17482429036622) (lf 11405518674625540) (lf 11405518674625540)) (node (lf 60657319) (lf 8315628480913444) (lf 60657319) (lf 60657319)) (lf 215393))) (node (node (node (lf 27015844487) (lf 13770109259806) (lf 27015844487) (lf 27015844487)) (node (lf 31856089771) (lf 7472302250819614) (lf 31856089771) (lf 31856089771)) (node (lf 32132402831) (lf 7330049980126216) (lf 32132402831) (lf 32132402831)) (node (lf 8813030826419378) (lf 17615036641322) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40709779) (lf 28507719252) (lf 40709779) (lf 40709779)) (node (lf 64054420) (lf 7049679344792620) (lf 64054420) (lf 64054420)) (node (lf 111317) (lf 16377276024844) (lf 111317) (lf 111317)) (node (lf 8989227831901374) (lf 34393323576) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 112788) (lf 27428200502) (lf 112788) (lf 112788)) (node (lf 17062196791) (lf 15420590964790) (lf 17062196791) (lf 17062196791)) (node (lf 120549) (lf 8385307078052878) (lf 120549) (lf 120549)) (lf 199979)) (node (node (lf 7661177353) (lf 12527378394136) (lf 7661177353) (lf 7661177353)) (node (lf 52792967) (lf 31730751500) (lf 52792967) (lf 52792967)) (node (lf 28087851) (lf 8386959298296868) (lf 28087851) (lf 28087851)) (lf 216433)))) (node (node (node (node (lf 83595) (lf 217471) (lf 83595) (lf 83595)) (node (lf 15965644998792) (lf 27420325912) (lf 15965644998792) (lf 15965644998792)) (node (lf 31329718981) (lf 11700575672328) (lf 31329718981) (lf 31329718981)) (node (lf 16317982808236) (lf 7330466323521574) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11279883) (lf 13217267744812) (lf 11279883) (lf 11279883)) (node (lf 14910510631) (lf 14041902766120) (lf 14910510631) (lf 14910510631)) (node (lf 15421268400328) (lf 16373517938696) (lf 15421268400328) (lf 15421268400328)) (node (lf 64868023) (lf 23638077488) (lf 64868023) (lf 64868023))) (node (node (lf 77335) (lf 12802261546008) (lf 77335) (lf 77335)) (node (lf 10981929802813464) (lf 7895478670761004) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 128723) (lf 15965762901004) (lf 128723) (lf 128723)) (node (lf 201607) (lf 16381571008572) (lf 201607) (lf 201607))) (node (node (lf 85667) (lf 15421654745172) (lf 85667) (lf 85667)) (node (lf 8950050334534814) (lf 7895069038252096) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30726757) (lf 11289874155540) (lf 30726757) (lf 30726757)) (lf 217403))) (node (node (node (lf 51712645) (lf 30115962976) (lf 51712645) (lf 51712645)) (node (lf 16105367230114) (lf 6415396690745374) (lf 16105367230114) (lf 16105367230114)) (node (lf 53843595) (lf 8313700577454088) (lf 53843595) (lf 53843595)) (node (lf 33873517) (lf 15965226039334) (lf 33873517) (lf 33873517))) (node (node (lf 9505144613639174) (lf 53577262) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 17064493) (lf 8949360036965416) (lf 17064493) (lf 17064493)) (node (lf 7755433910044820) (lf 8387367857063944) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66975475) (lf 8386960908909616) (lf 66975475) (lf 66975475))) (node (node (lf 6564361) (lf 27421909022) (lf 6564361) (lf 6564361)) (node (lf 25145726619) (lf 15418957791278) (lf 25145726619) (lf 25145726619)) (node (lf 49759) (lf 31703724044) (lf 49759) (lf 49759)) (node (lf 206093) (lf 8389849006002238) (lf 206093) (lf 206093))) (node (node (lf 7394316839) (lf 6415121007530008) (lf 7394316839) (lf 7394316839)) (node (lf 34544647857) (lf 27432908872) (lf 34544647857) (lf 34544647857)) (node (lf 118375) (lf 6274522567693348) (lf 118375) (lf 118375)) (lf 211285))) (node (node (node (lf 52252295) (lf 15419375140888) (lf 52252295) (lf 52252295)) (node (lf 6588484109) (lf 17475986545694) (lf 6588484109) (lf 6588484109)) (node (lf 106063) (lf 6696456399899656) (lf 106063) (lf 106063)) (node (lf 33870385) (lf 9019316733239338) (lf 33870385) (lf 33870385))) (node (node (lf 28097979023) (lf 17480968371258) (lf 28097979023) (lf 28097979023)) (node (lf 49114803) (lf 12530044394540) (lf 49114803) (lf 49114803)) (node (lf 102039) (lf 19879962636) (lf 102039) (lf 102039)) (node (lf 6886012574028586078) (lf 8175854943239218) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 79499) (lf 13767018582060) (lf 79499) (lf 79499)) (node (lf 8740697655) (lf 34124396590) (lf 8740697655) (lf 8740697655)) (node (lf 17622443342032) (lf 17618526308364) (lf 17622443342032) (lf 17622443342032)) (lf 198949)) (node (node (lf 7661178405) (lf 8948670694709272) (lf 7661178405) (lf 7661178405)) (node (lf 28642218693) (lf 29966235656) (lf 28642218693) (lf 28642218693)) (node (lf 27576905) (lf 15964957601828) (lf 27576905) (lf 27576905)) (lf 200035))) (node (node (node (lf 20573393541) (lf 15419376713758) (lf 20573393541) (lf 20573393541)) (node (lf 16241464267940) (lf 14045658255390) (lf 16241464267940) (lf 16241464267940)) (node (lf 8389164252630158) (lf 6274931126460424) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25580319066196) (lf 15965762910250) (lf 25580319066196) (lf 25580319066196))) (node (node (lf 11415071251) (lf 34144880254) (lf 11415071251) (lf 11415071251)) (node (lf 7664854567) (lf 8949635451745324) (lf 7664854567) (lf 7664854567)) (node (lf 59093657) (lf 22294842380) (lf 59093657) (lf 59093657)) (node (lf 17347443265) (lf 16793084132408) (lf 17347443265) (lf 17347443265))) (node (node (lf 25677346447) (lf 15418165084218) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 8952248134058038) (lf 8470158879) (lf 8470158879)) (node (lf 120551) (lf 12113702576142) (lf 120551) (lf 120551)) (lf 216365)) (node (node (lf 14107828777) (lf 7471889128649752) (lf 14107828777) (lf 14107828777)) (node (lf 8106588688450694) (lf 28362962980) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248619) (lf 9023164218658852) (lf 62248619) (lf 62248619)) (lf 202101))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce852e0dd83b610985da660992607785fe4018132052986e615809a018886a3b58e3e38e8f1a0058ae216e500761e99260778b860cb97c65f3848211e8b123048c0a193867666285b23c68e3e3b5838a21a8552023986e01281f626f830223c81b114bd9860ce801e022848261588ae30284de14b9989392d94e004998e2dd8fde3929f7a63b84ae6154fd71908f164048f29392cfde004998e2dd8e4a3f3df7a63b4e4b004998e63088ba3f799323929eae0a685da64985fe196939a1c3939d392c8ba3f78e49082c5da649401363088ba61e8fde64c833a0828602659801266084262d89f3a0dd997a013896a7dd877e1664f47056845e3a8df7e39b40133f79932180996665388ba0048da636799866648b6e1df8c322ff98ee392d9326159eae0a684ae1d993a1004d9322cc88ba61e83da2e180122f188021ac8cfe4018e4a3a88f453f1c79e0228b7a1f44f4722e987a61580623cddeae08346b3259896a65e86471e7808a2de87d5004cfde2cc9f7264988ba61e833a3f28e3e39c8e9a3d18fd63fe8cf62b78cda65380126618c221379855004d94e17d985600486b21ad864e12b85d263b803a2ff8485004c06264c86320808012057420b63088ba61e8f360ed84266608b322e1820a259896a65e879e0228b7a1f588022f18fce3918f32191420b6308f3610999822e18b320ed8cf222e987a5f198ea65e879e0228b7a0828bc620087d61f48a7227b8981082c32e3f18fca38d8e3e3b48e9a21a8002003820963ac8ba61e806e1ea879a3cd84266608b862cc83b60cb9f8638d8ed20e286463cb8e3e3d88ffa1ed98ea33f4647191993163acfde63a9986369994d63acb6e30c8bf22ff98e97e1c79a2cc9f893cdc8ba61e8fde7ce997a1e68b4a01b896a7e199823cd8ed238d9f8b3d787b93cdd9320f6832e21a800e3cd42077ab82053cdd87a64c859a1d386427ab8f360818e4a3a85f4b6158b6e65e8b4a3f79f497e1c8ba61e8fde7ce997a25a8b4a7dc992633c8b62615994e58b9f4b7de98ee04e84ae7d2562f61597c666188ae137962e7e0ca762615f7f4048ee97decbfe30c5f776538b4a1e699923678cfe4008e463da87b97dcc32e22e987a3f799320778cde17f85ba3c58e363fd9f727ce997a2d2896a33e5f7364c85fe0cb8cde22e987a07785ba3c58e363ca83b6191deae19148bb3f799320ce808222e99862db83760ed840a10985d617898c2660994e649998e0cb8b8617f8cde30c8bf22ff998a63b853e196838a16d9f6f3b59f674058f1922ed85622e98ee0208fde64c85d6178994e649998e1378da60cd8cde2cf9f667ce83b61028426630998217f8cf63fd8e363b48f1621a9f6b00385b97d9d9263068fde64c833a22b9f660dd840a10998c217f95e234a862226a8d657d9cfde64c833a2ba8aee2d8836a660953e0f698c27d8c3aa7d4c02a12048bb04e84b67d4994d22bc8ba28988ad7d3deea0ba4fdf13d9986653985613a98ee04e8be61239f5261e9f4e64985da6638b3e6638da661e806204e8be61238c2205a8fde7d7cfa239f5f5b27a9f5729d89817d3c06204e83327d35f532f9833217585e2649998e1968b3e3698cde1188eea38d8ff633d5f4f19684627cbdf2e3ba5f4b01a879a17585da61e998e25a816a1ee9f4739d9f434028f657cbce367cb5f3f04e84b605a5f3b0ce808a2de83757cdc13a61551473b48e363ca864114bd5c6451853e15498ee61b852e052847914bcc0a6628c1230397c65f395c614b98c2153996619c86766498a527ce9f365785f3b17f99313b1d00a3b15f371c38726581948e0c88a6e58c452f3028c125719f366628bfe6618afe45180b20ec83aa7ce996614b990a1068c7a6605f3b1c3994e64c87665815f3766297ce61b88fa155962a6598c5605d963a1cb948d7cccc1205484857cbce6e05a4fc33908fc22b95f2b61b998a0528c0a1204c4329989e62ad4c3b30e8aee3104eab0cc809a14e838d06bd0323aa41ab06a802a06b5f270258b860e35f230d19eea01281ea0b75f1f0548a517c6c14a2ff84897c5d8c2642850e63b5f132a389f624e8ab57c3c0360068b721f5597f0639ed163ad8ea14f998a202997d63ad8ee20298e97c2c3d20ee989d7b4c2b60c1483f2a49ed1208c83e20889c57c1cc0a31a5f0319c85d22c384897bfcc0e1205efb1a58d8f3638d8a2c95ec37b083167bdc2ca012486b2e18391217c86a268885d7bcc79e25e8b721f65eef3018c022945eeb0ae82be0125ee728182a57b8d0223e05edf0b281557b6c33a0cf843d7b5ca921f9887624688f57b4c7e623f4de73618de57b3d8ae64083da6434c73302848931bcc722bf8c6d7b2cd3a1d05ec728282a51a2ceb63ee90410aac47a12082c23038c12294429b0aa89aa0a646871a28a4e1a15ec309782c60c55ebf0b383097aec79a24587b17adcc8e3209e557acc2b60c25eaf61e828264c59df66299863219909626c32a0d5585362680660169851626d9de0149899) (ReplayFast.packedGroup 6 0x642833a14a996636598c2391802a05281ce61b92ae4ae85326628c0a2e9847e1c383b1391cd9639198c1365c52a6598cfe64c833a36585fe649867211e852a659993236585fe649867217d8cfe0ce803a1748b0e11f4d9733f83ae004990a365814a073986e14892ad365c52a6598cfe0eb8012642833a11e8482302998a14995c21c395bd14accfe64c820a0ed8012642833a3658e363b4852a630832e14786020e283862e2809a7ca452b391814a14a4e4708284126608cfe004990a0ce8caa14b998538ec0b21208afe0ec452b33f83ae004990a61b81ce14a92ad36ace3e39c8159365cf0a36583ae08283b6004990a052986e14a8585365c0123658daa30299dd36acf4233f83ae0ce848619386aa6534d97082836a7de8cff0d88209308cb923084cdb0cb85fe16d4bef3b490123c285852cfce3a005496b2db8c311abc30206843af004990a1ab8012642896a0eb4ad33038a5125acad261547bb1e68b4a25a87b92b4c48e004990a1268fcd1acc8a22248a51082c012642820a61584c665346af2db83af66184ce615420b08299310dbd0123c5420b653820a663833a5f197ce6158b3e0db8aca2b38ad22cc8b4a660997a7ce84f263b900604e845e3ba8ef238d8e4239b8f1e115987a17599261ab865a36785b666485f617f83ae6304457615813a01881590dbd7c6004990a082998e115808261e808a65e896a1ac9982653879a013802633f8d9e6648b3e2db87620ce97ce0db83ca63083ae2e78bde20087b63d98f6a3b68e4239199263d2900218386aa33e996633686562c98bfe63b436f020808a0db954630e8a7226146b3020808a0ff836e7bf44576538b3e004990a1d89f4a13c98ee40183321ac85d6649865a1158eea38d8f421aa43af2e783ae02e80be3558d4627146b36158b3e7d284f263b813a0cc90066538012642876261e8062392865e3d1985661e8062653813a082998e33f8d9e36a8d962cf8c1a5f297c22b58bea2fb8a1a3e68e523f9816a39c8e7638f8e423f28e9e3cd801264286b22008cca0ff8bc533fcb3e6158012642994e1d886ae33f9f4a13c85d663b987a04e80621ad8f4e3918e7a05a47db1e787d933fc012642994e1d8820a663808a020997a61e896a1ad8f4a3908ffe33f46af08299261ab9f4a02085ed1abc3362cf8012642994e1d884f263b90061ab4cf702f89c5308cdd63194b3f004990a6538762082998e6618da62cf86b63d28f4e3908e463ff8fda3088ade33d4ae32e48bdd1abc65a1158ae21ab5f4b004990a0ce83762d88b6e6608caa6615eff7e095453b6ccde3da8e464008cf9082d94e7bf801208284f23b65f3702c83a93fdc3a20e9802a2bf8489082defe2dd8012642833a0dd85e2176801e61e993264987620cd9f361aa8f4238d8ff63c598c217f82097cdc33a19384797bfc01264298ee0cc90061769932649994e61587621968e49401d8ee004990a7c5851640180b261b500763b8012642833a7c5851a0ea8ba66624fdf4048ed13b6d9866428caa32c9982352999123bce423b648bb1e880b623b8ba21ff486b2fd8bfa2944457004845664247532c9804a0e78b260128d3e17ec26e1894457615813a126845516cced6081d0163bb40133f7833a004840a58b98ee081996616c837600683a2183992617e865a65345fb3f7801258b98ee1028206659833a16c837600683aa2e9998a2fa83a21839926615813a17d900622e987a0828f1e6538e4212b8ef21184207004900621a820516cc8ba61e8b766638fde004840a7ce8b6221786b22ca8aea58b98ee401997a01b879a0ce83a60ea808e02c986e04f85fa1d4996618399260778cde0058cfa16c8e3117ec5f622e987a2dd998e3f780121029f3a2d8885e1ac8b2a4018206659860e17e562f102833a3fd83762ba8aee7d850071028fde0ce83320cd98ee6498ff60dd8aea2bb83a616f847d3fdc01a00783aa2bf848121ac40a3f7833a193875263b847e11e8aee00783751d4c65665345fb6498cde0828cfa3c585b34048ff5081c8ba61e8fde004840a7ce997a16c998e25a833a08185f6653962e2db837600683a1081c8ba61e8fde004840a7ce997a16c998e25a82066539f4a58b420761e998e25a806e64981de0828f1638d8e9608145b3004840a22e987a3f799320ce8b760dd801e1769856649994e077865217e875216c8f1638d8f421aa84de12b998663b852f2ff8481004c012653420b07785b1004c52e6598012663886a194820921acfde14b9f3663b80126639efe6308fde64c852e6598602004998e2dd832e22e987a0ce801e052837661b83b610985da0269982649886a07790057bfc33a11e9efe17682c21a35f3764c852e6598752630832e14d865663ace4a61550077db85b1392c13a12b86aa1158ae37df8f4114bc0126638e4a653998614b98ee12c8be6630832e22e987a64c85da64981de17f865a16c8f1e3908ef27cd846114bc0126638e4a6538b76630832e22e987a3f79932)) (q (ReplayFast.packedGroup 6 0x4449856552812e3809551444cf82552910f2a389fa61e4f8354d910e44483220c994563e093797e1cd2a358552b2a18d1a54a8dc17e0c12e5548a863448d2a26d952e54c8d7a1bb8dc13d6ca9a3d649b726d89c23d6c7127af4ebb3d68eb97deca6a24d8ab57ddd9862a9552b1c095293c8d00e3c85f734038ea57dbcd263478b25087c21e01259df54d99de515831a0c8937a55292962828a8e29b9f722ad59df54d8a9a6779f6e5528a6e2ad92967dcc93654f4fff3ff902d7dbd5367d883264de5f6344391123e0d2960ad8a9a094830664c8f8104bc0fe348812e54d8e2235889aa28289fa4de954a7d89f6b2a587223788a4e0c25f630c794557d4cd8235f8b257d2c54675b5f2b2a58d861cb8ded7c5c19623d5eff255898104bc12e387954a4a5874e2a5910e44483220c994564de99320948a0a7ac9ed23758186065952a1668212550857a0a7891231481ba7645ef329e892221d88a97bbcb5630c5eaf21b88b53edcfba3ed412f04b99df28289fa4de8326552412f34880fe358412b04a801a04b59932e4998f2d58bdd263cd063428b2503fc98e5548a9603f954a27e8e1e61e57c716f868503fc0fe515998e5f19535663c98e55498ef38897cf1c887855f1c98e5548a9644391120c9937a4a5825264c82b67b48f8306182120b6498f263954d36ccc4e371498f33c97c654c8d0e551898e54d98565528dfa35e8a622a180fe51582b6407952e3468db21bb8f823704db3273895225d81fa36c501f2a6871a09a830903fd10e444831e4de9296089829a0b680e703980fe7ba4f6b282900136cc2b663b82e1263ca6225486ca1a78db25f3902a2638fba3e2897607e8a62407952e3da954a0c894560c9826a4de998b28282a165fc2b60b95933099997d630c2ca06183055f1d93251597c654d998a4de82c208998c229b82e1662d7c654d99320c694553c9cf5a3c957c7615954a0b09932515831e4de82260b64f835f18f81615ca8e27e9855661cfa6660d03240b597b16f861d659ca8634686d6370593363b82ce0b9592708982e1642c1fa0b658ef29e953d63aca86346870637058c30c89549407cd1a1b597cd084c22208480493dad8c22a38a6e27e8ab62ae8e1e55395523da86ba1b586e254b945609a9eb13dace1e5548db2407902240d8a863da9542247953d630ca62553587b29b8ab961bd022407585729b8e2a2ae55d328295d11c9c72609a9ebd5f3ca8635c8dfe36c8dc25f2d01e5f1d02240d57c33618d222a58e221c58de1574c2520a850072e48ddd400c25a0a84eb73ee8eb53ffd0323d54db337f8d7236c4fdb0949ebd310ca8e3104fcf3438fcb27b8d610d5c0720d54f6b37c8e1e55395523128d723714f670358ed33b490123954baf2eb8baa2714f4f3028c653d1cd8634e8de13d0cb162bf80a60ea4f3713b9f793cac48e30c435b0ca835935bc6022e28d6d3bacb9e3ba4f1b0538a513c5ca022714ef32e98c0a7d483b13bbcbfe11f4eeb02c83b13b6cd223594e7f0d1860e2e7841a0e94e7b2fc850539ccbea151813e1174e532e7841a7cd4e4f02b89c5392cb923194e4304f853a1174e3f0d1860e0e94e3734a8d972808bda3594d6f0ca83be1538389357c14a1204cff2d58c2d308cfa239f81592e3cfde3af435f0ca835d2b7c1561d8ca260b946b71fb8049198c13a05a465f0d18afe2c383b200b85d1173c34600a803a0ec8b02174452b04d8159116cb5a2f744570ca8b3a0d7420b0219ef1004c20a0d88011050cd5e2698d6d004c20a0da8012642814210499823248caa66299860ebcbf230c42d30b582d2012414314a80127c598c263b83320eb820a0ed9932050845664985fe0e28ed638f8eee3c6994e1968cda2b78459115c01264c990a365814214a80127c598c263b83ae08283b665385da66384566618be636986b6173445708280121108b621158bf233f8c31115d98a004852a7c5820a0eb83b663b98c20508bea11585cf0cc8ed23ba838e002845d07cd01639c41430828362653814208280126308ad664c852a7c598ee0cc83ae0ed990a1d881f2117800a2fb838507cc01264299321d8814208298c214a9f1663b83320ed8eea3bb8e3638f8f2a3b5863e0e1800a39099261759ead050c33a08280121108b626308b8a6628b8e2df8ad664c852a7c598ee0cc83ae64297c65f385fe1809926176994e663876239286621978c2201185ce07c8b262fc9eee6618a563698cb2050845e3ba86b738d8f421ad4143659998a6648dd614a98ee0eb97ca5f081422868f9e39395d240d8dc9308c52a0049f1664c820a11098c22e2998a0ce85fe649994e392864e6428762180996617d83ae1748b0e30887925704e4b004990a1d8852a63b833263a4e472c38c31115ce3639b85d61159879390c52a0049f1663098ee0cc83ae08283b62b58ada1178eee3bc8e3e39099323b58f1e17f9f6a0e14e333bc88ee3aa401738c801514ac012642993214a8d971d8994d14accfe0eb8012) (ReplayFast.packedGroup 6 0x405c88e29450132f6885d36ccd7236c500f21f8049402ceca7d7816d3fec0aa2714ff72d98b6a35689ba2154ff309880492a0ca827ab4fe32fc8c353f4ca9a7b042ab0d082a9181cd1a1814fbf0d19f010d5cb520d54eef0cf8eed3eec3423fd4e3b0d08e393e8c3423bb4e430cb8e413bcc3423bc4f9f0f39f0916ec3de7c943870cb83850cdc33616e45b70cd85b50e3c32e0e3438b0cb8389117c33211744630cc8461119c33211947b31e687b11edc79a1ed47af1e687ad0d4c32a0d448d32a088d125dc95225d496f254896d2a9ca7e2a94dc32a18dc10beca8a0be4dc72a18dc536fca8636f4dcf2a18dcd236ca8223648cf2a088cd235ca82235434f0ca834d3e5cfba3e54e9f4028e9d397d00a3974ae74058ae52cfd0162cf4f9b4058ff93d8d0163d84e9b4058e993b0d0163b04eff3fc8efd267d00e2674f934088f913bed0223be4a1b40c8a193c0d0323c04f533d48fd13dbcf523db4e933e88e91399cfa23994f333f88f31005d0120054e874048e852b9cfbe2b94a1b3e68a193e4cf9e286499f3e4899d3e5cf9626760132e183930cb8391550ca7e550600f0ad9fbf0948309372ca863724d372a58d357deca8e7de5fb72829fb51eeca067ef406f01b87b93bac33e3ba4e730cc8e71357c3423575f370cf9f3564cca9a64c5ed32a69ed17c6c3427c6600b2e99f05379ca963794c730d08c711f2c79e1f247d71e787d533bc95e33b41f725881f50ddc33a0dd43b30cf83b111ec34211e4abf2a38abd2adca8e2ad4ab32a38ab10eac33e0ea43a70cf83a50e8c33e0e84987255898525fc95625f47cf1e787cd1f4c79e1f448f72a488f52b0ca8e2b047ff1e887fd122c342122447f0d0847d121c34212144830d0848123eca9223e48f32a488f123fca9223f49032a4890137bca9637b4ddf2a58ddd174c34617460070969ec50c4ca9a0c443072a683050c2ca9a0c24de32a58de137aca9637a5fc327d9fc1394c33e3945f330d09f3158bc4ea58b55db0128212093829d3a9d5da3a94abb29b8a8e27d8ab97fecdf244355db27e92ba2a39f7a5814ea75849ff64e896120c794862a692ba03f8ea618d95da401826a38b9ed206595c21668c6e58285763149da53a9d6124e892ba0c7948603fa0065769ffa58080ca3a95ffb584831e52192ba80195da7fe8ea5801ca9a03f900609a9ed206595c21668c6e58285763149d4d3a9d6120c794864ae824658596127e782b62778a7e2978aa63eb900e3a98292800c1fa7ffdfb25815ffb4ae80c6581893216681d50c5ca9a0c55ff738396157acca9a7ac498327b8a7625582362605ff328a82e17fbc242091948640195d91fac7ea2715fb329e82dd7e7c9127ec9f9d260cd0e2605feb0ad82dd7f9c31e5215fe363080490c3ca9a0c350072a590057f7d60e0c794860ad9fd9401c26a1cc9eb134dcd364015fdb29d82e57f5ca921f989c5630ca9a6305fd320b89c57f0ca8e7f04f8b3e290297f3cb622f75fcb0df9c897f1c18606380497f0ca6a24b8ab53ffcffe1de4f734038f717efc252044829d40bd0322a1902e3704f1f4028f1d7eecd7a2a186ee3468dc17edcd2a35a5eaf33288ce3069ead7c5ca9a1f989267c55fb306596097ebc87622c497325489717eaca8e2ae4f073fc8f061575fa70ce85e97e8cd223585f9f245891258196027b596097e4c5ea7e485ed1caca961ca5f9b10198a57e5c95207e89757e4c0820dd4f8b3ee8f897e3ca8e27f8ab93ddd0323dd5f8b03299757e0cc4e571452f0d0852d181c7021815f776608fe57d6ca025894fef3fc8fed7d5c9aa2708d613f6ca9a3f65ebf2a69ebd7b3dc421019ecd181c37e181552b3fc8f0508ec21a08b8049087c23a087461b2558a7608d9529185c61627086193d1ca2a28b868d1c9ca9a1c9472b1ca8f4561ec25a61e59df23a81a9554ca9a0ad830664c818606e82120a7554f2559f593ced0223ce554b29b82e554fcd7263a4f8f40c8f8e2674d2f34b8d362c9553b29b997d54bc9567d5552b27c8981515c1fa0b8537b40f8f7b3fc8f794a5ca9a1cb9ebd03fc0fe55298566774db32a1870a36c4f831c3878103fcf8203f952e04b94560c7937a407c2263da412f0ad901d03fc0fe5538a5e04b955235c8df22a19296515952a54f902e280903254e8fa6550529703f954e297812e5548d7237c8a860c798ea4de929640b90323e9954254e9f6304495470898299550c9da2458aa554fc0fe5538a5e04b955235c8df22a1952a40b90323e99f8a4de89de2a992962448916550953a54f81967b555332e78bdd444deea0b940ff54c9456444985655280fe0c7937a54dca0a35889c261e55334a59112615954a7d8937a277812e55482b6407952e3468a9a54d8a8603f9f8235889aa27b8a023d69ed27ac954654e953206586ba2968d7a5508dc22429f757e0d112615954a7d8937a2778a9a54d812e5548a862709f827b4902e06590325508fa65538a5e2448aa57e2c25261ec2260a85537))) (q (q (ReplayFast.packedGroup 6 0x276891640b618f6949ba61369d69862c50a11f61872f58d65336ccde336618301f8b5e21187d185fcbfe2dba17b13c8c3525fc22a25f589f85e9bbe6db83d6627617b85e83be0fb98c585ed9360f09c5d850cfee3ec588b62283ea0f48402620588b62283f60f198ad622e14262261776ec84d26985cc37309bd66a484be7595cc37309a5612e99e5730c4d21319ba96dfc0760495a2723d8c69673d9ce6df9cc21349a256dfc4a21299a65673db7e6ed84ae6735b8f6e39bd21299a8d6e3c4ae12899e168edcfa68e84d26e3617317ca14f07a85d112ae1728539a2e12a99d5853c4b685361736a59bda1299d0185be16e12b84d26e5616f69084a267a616b0f183d26e96167859a16a74684ae6ac616b12c84de68c61677899cf212d9a85858c03200d8d2d857dcf21299a85856e15a24591d9856d1e22439205855daa21299d0d854d2fe48f831e49c614f1369b85852cc0a11f61470df9c6d850c3de6d7613f1c89fc584ec19e066804984dcb062c48c6984ccaee31a612f0b082e584aca16233612728a8a2e1a442ef221804908cca7608c82ed7f1e0fe7f161237ba9fd97f1dfc67bde0fe0c4830e0999ef5847cd2e37a611b04080ea01242db0b68a2e0bb611724c81d5844c196074610f244902d842cd7a40b61070b3830d840c9aa26f8861064c7f606488f583fc2c6097830981be06e1ec5e070b19e0526dcd8626d8de15e9c8ea251561b09996191e2c58a1e24abf24a8abd5acd7a631496b183ec9a626a9f6983dc50a7c684f9807ca2e28a8722807a0f31c88de17fbdfee0be60ef0b082e183acd8237b60e73b18e75836e0da83aa0e672c84d268860eb12484be12e9a2d839c4a21299a51836e0da6e999ca12b9b79836e0da67184c66e160e312484c212e9d01837c4a212a9d69836c49a12599d5835c1e209c60d3834870a1bd94c1834d4a61be9655833e0ce1bb870652a60cf1bf86e61c094e1832c0861f6598737299862a9484b212882627160c72e68b9627160c3296897540bd02e2a960bf2a68a961d260bb25487e281460b729e82e582cc58a1424f273c990457fcca4e7fc60af1c385be3d1502f40b8fa582ac01e04760a7052804938ec14a38e60a32ff89697fbdfee236609f1e98a51826c7aa22a60972f58141824cd6a3788dea342a08f2e49f51822c6f67f960872fc8b25820ce227e8607334e8c5e81c481f007881d81fcd861a3607b7d187b181dcbda35a60731c79f52378606f3db8ecd81ac9fe81660673178c5a2c960632da87d1817c2ca06683051ffc7fe271605b29b9fa9815cd762866053092953e813cd1a2679039812c22a29d82ed80cc7e623c5feb3478ced581ca4a22c52bb06480493cbca7a7bc88763a6c7d62da88b1080c2023a68f2d450c2526309932084513f3488ddd0a4ca7a7fa40e758192ba0a4913e450a0327ec80e60a6500f346900d811cbd62c960432de87d980fc2527b455db09595d980ec7e625160376608f7635c8c4a36f8996236555309495513ebc19206282123eb6033089829180bc0a610d602b1cc8309809c23625f4f8b3e28dad808ca860918d1a3e5904236f42930a492b94dec8ce4de8dbd807c9c20c2601b3488e2d805ca4622d6003027811d7ffc72e7fdcd863785fef3de8eb17e5ccf27e55fe73138dc57f7cd7236f5f9f26e8d697d3c87a2c94d3334c85c633b590b2858dbd585c07604742633618a5107dc26207d56133068ccd583c7e623d560b28089be27088563598b721f6560321f88a9570cb6630c548721e8a510a4c29258153a329b9f113fcc26e3fc42930a4901327e9f790a4d3a258482927e79fe53ebca7a7bc82de1f19ee9207ca7a7d342930a4881e24d96053e3c8da4de8dc5207d90a4e896120c794860a4881e5814ea77f78971207d61629782b664c89de29f913e45089322489fb2580960a1f88e0e2a98fa63ea8fae6609ee23dc8ea6260960e254901225d95c23e38cf22078d122ed822e359804a26a98c1570c9de5858a5e3838aa63ec8fee3ea9ee23e98f761f88a7a25c87aa2048a8231495c1642d3a2584831e52182b66425fdf7b88faa2a9561b0978049403cd723704ea708f899a0909fee521961a7ac8c4a38086ba37242937c993a258482927f748d32ed8d6507dc5c207d42930a496124e889de3a9831e52188d229e9605234c2b623481027ff961664c8a5a4039ee23ea8e0e2a9500f44f914225c87aa581821a40388a9234ca5a2349ff62a942930a482824e842937c982917dccc522365f2727e9f0b29b8ab5781c25e07d50130ad821a7ec429358490124e8831e52182b6800961629789de3838aa63eb9f720a49fee38b9e05404c0c64e896122778ea609f831e404948540ccba60ec50130ad96125858a5e7fd8aa62349fda58348d33e98faa3dd9ee225c87aa40496065808a7a7bc88aa40c81ca582886e05c88d117ec39617e5f0317584121885ec316f86157abc9ba35950331f787e2582819621d88f5408cc4e1c08dc9) (ReplayFast.packedGroup 6 0x1da9dd11d5c75e1d59d3d216c6c653440e3219885a2d787d9037d2860c8933d000c0de00080e1815c2b2815510717c85e633885d1437d0da4378049440d1024418049649c2c2649624307e82d9878c926583426724a8ab626889aa23d8a4a0c141e309981e201254d31af86ca53461bf48aa1b30c8925580dcdf680d4ff72d58ff584acbfe8c346d71b5a241837c70a89c60d3126a1bd833c91286c5023346902182ec25e0c149b71cb89b5124c492837602b8348dba8334db337d8db1479ca964794abf29b8abd2dcca5a8bd497b2dc8979659cd72659461302e8611809c0a2878560329e96010d5c26a80a432b0ca83553bbc4ee3bb58eb0948f59622cc4a84a8dc50bbc8fe23e87f60bb522724287e223352170b38305479c95a1e88a0a34889c5478c59214051df07481c6045893d434d0920c790d1452dd267638496792504b27789d64844d1734591f93f0cb122bd8c323444f0f24188a9345cc1e4524d1329e9e992efca7a22d497f29d897d299c7a62c487a22c1892a8ca49e72798a668094bbb16487912a0ce2a27e8a6a7ea48733488e2287a47973648a510abd8561e78b122bd8c2e29e87a630c88aa24182e60b08a4e0ab848e306874e1e58b1a2c88b062a28d1209d82420c79b8e41291b64879ef224c91d635d920647889e21f891de48886fa3128dc67fb903a40f81763de8fee2a088ce3338bc22ee8bbe2848872161899e3c38d163f04d131e78b122bd8c2e29e82e62938d123709ef2477cd223889889370cdc20b651a3282a081344c2da3448dc30899b8d344c79e2c48af630b8a7a1e98c3222a89060b69ef216489324898b122c68b222c18af647582e60b091de28d82ae0b6895a1e891a23e981ae66098ea3708d1226691e61be8dc60be817207192162828296271521731290b1479d0a28c4918d477cd7a35c91b9370cdc21ae8781468c79e2a2a33625fa312477921e48191e248491a2274a0b9477d1de48291e64858a5a86851df297a19e8bd91dd8cdd0c242fa19e42a63333fb8cc98cbc48a13e5e9b1e787a622d5e977a59d8a3219e998cacc6623c632724c88a98c8cc66240630310883756e3d07e0c79051622e1363774f9f622a3023e79b6e0f998c568edb8e68e631f0d284aa135a16d8c6c67629449f386284fd25fc9f225f6303622990e6ea83c271051d737c8b268c08e0e3868e0247563171099f917daca4e0b9522708990c5475d1d64898d228c589aa28290c20c79f6a44163172a58d2225680461e8803627197ce1e1871e88082718c4ca0a25687a234a825a271630f13b8c358c2c36216284458c0cb268c091ce384921d8c1d7c21c785d18c0cb268c197c28c063078b98b2646d8042462848a8c1915e164907d8c1c44e123921e30c86a23079d018c0d22237d921d8bfc36217a62fb86b8c2e2fd8ddd8bdc9ce2a94f8b2988f8a25d497b25e87d5659cdfe65960472f3a0458bccc1e33362ef052a2eb30284818b9cdf21e462e30c792318b7c7061be95d58b6c89a3f162d71a8a1518b4c01a00781b18b3cb9e1028b620dd801a0ea468f175868d8acd76653d831e508580b11e847e007a2b15fcd466566831e4e157d760297ea5f584d65fc62cb0d183421a562c733b8b2516ecc162c9432f0cb85b92e3cb8e0d662c302981198afc31a4e362bb0c9934d8adcb760dd62b32bb83758abe28e0d662ab0c893e98a9c31a0c893b58a8c852049629f2e783a55fed7fa5f897ea12e97d55fee29e5fe84c6600629f12f84d2606629b2d8842a8a5c07a0dd580b60284da13498258a4ceca39980cd8a3ce663b2628b2bf8c35602d80213798093d2ca962a38e2d3c7cea239c45b73d28f1e16d6287892835d88ee23a53e62831be96c12b3cace0cd627f2f9845d5aacc4a5aa627b2e983a589dc0b20e8570f1c2970d89cc6e21c1965989bc076048626b02983a9899c0a60e86263029a25f2e783a9558cc4e312956155fc092033545f51794761bf957d517c70a1c0945d896c5921e062573b1a1f5894cb8e889624f1b886d61b294c1892e0e605662470e78621890c7061bb94d588fc096885623b1ba970d88dcba60ea62333868e0638497b588bc0960e4622b2fa845d889c09a154a215888c0a6012555b556956e1be9459887c97a869621b0a280cd885cb8a0e362133098b25883c09a2e1838d882c14a31c4ee73d48ee548bd2624a9831e48b6207518831e4e0620308982d987fc5e20b861fb2e99f3587dc0660d361f328d8a1e0b961ef02c81b187aca0a35a61e72808a0a04961e30a5a0d5877c06a1eca1db7d1815d875c05a62661d302f80b223d61cf2ff84ee35761cb2fc8ba623a8c69871c06662661c33db8e6986fc13a143845d86ecc5637161b70c7832250646132708dde3788ba618483b186cc90e5de577324489165dc61af2fc8c2d86ac0a20a59b7d869c8462d7807e1f54d5b2d58b6635661a3276890a2a941e70798146012619f276a19b2978aa5822cd7a822619709a871a0c46193)) (q (ReplayFast.packedGroup 6 0x85b84de12c99c50cdccde0cd6517017a516035653f04f8e720608e923bd653b2ce83592b6c5fe2b665370ef835994cc38e002845d924cdfe92441e707581d20b982da04180ee079588b6608f7631288d60bd9889099c92a099652f48c831a499652b0f083e6713652703983264b2603b947a03a25361bf86f9241948d9622049e41947ca0227e894d946c88224065178a38329944cc4e933650f0528489942c44610d80a60ec4de71cb82ce7fd8de6270a2ee0c54adb3f7836e88b8ada0cd65072cd8812000a50387087b193fc14a11e64fb0ac824a1ba82f993dc09293cc05203559eb2cd832e1ec8f623b559cb67a99c993bc2ce3619f2a8bb869193acc0e121609f2a682b682764e708882d9235cf7666088d52b0c9fa2b047f723c88fa1fd81a1938c3ea87164df02685220e3649f029840e0495ba36e89bbe0f49b61863c2b60c359eb67aa18e12e84be6a5618f67a9a5a134a18d67ac4d613684c269459cb67aa49e67284de863649f132a49d67adbae67a84c66f664db2eb87fd935cc0e11f499734e8ded235c8da235899664264d31ca8d3a1228c0e377426706582662898a2e23d89be0c164cf1c0837e72464cb3618ddd931c8121ec64c319c8c713daca0a096a0063da8d2a7ed9f86177842e898862192fc9fa4ab9f7a5715fab27e8e1e7ea4c13304848192ee2020c7939592dc19657264b327e8e1e81664af09b861d5a0ce0e5a056e338396e18e6c25a34a9d41835cbd22f29f51830c0ae83556cf2978e0e90c485b5b388593fdca023fd60bb273a0c10b1c2c682e465f304a399173c60e19c85ce1978489864ce02864612308ca121814ca86814645391488a992acda66455f9f2689f9d3c1cba63d34eb33c18eb1929c41a16964a30b09fb15d8ce1a5d8649f13399d5926e04611164972f28d69924cd7236d588b3728996622648f35c8dc55dbce02383976d922c7f223d54533808e0e514460718d86058d6c8768d6573b2459739921c9220735f0334a85ea0508d622d889aa28086227c095310bac22e0ba56c31bc96c1827c95a827648322d88ae21d894991fc87623e647b258895e174643335d8c1e90c609b826897107dc21a07d561321d891a91c88b2311961191dca7a30a850a2de88b591cc876246a03191bcd3a1c78de95cec9125ce468b1a282f908ac22a0a6646b16b8609919c7aa07e8971918c9165cd5f1f2da87d9503c31e50356577c7814e120497b02189791b4c6d25954f2f2488f2d917c3460cf86295b3c6e25b3645b8508cd1915c3ce88f542b0d183421a142d70c69429098c87e0b582617fbc90e1f881767fb64532da8c31913c3621638509912c6f25a164470c79411910cafe30c571324589125c4643f242978590eca4a0b964373eda1a17fbc6f23149fed7dcc7e27dc64331a88db5393c0b6393642f581a0b590ac2fa21b817205da1e25e264271609389908c05a0d64e9b3a688a9649ca7a64956571b69655907c87624888b1906cb520d7641702c81a1904c91e2ad640f0b0a0b58d2c57e8bc62831c1a28134fcd3e1fa52bb06b824a0ac86ea4ae82fa21ba349902cb6a1f240e31f98926038640721b8f91900c8ee39d62ff16fa2fd8ffcaea31a63fb0dc84fd1adc7a21ad63f707c8e598fce06637763ef34e8ddd8fac92a06463e7021a0617c7df1e0aa63e30cb80963d963df15e857e57363db15e858255963d71b886da5ae63d31c2967d8f3c6da1b496618e2e38a39563cb31ca39a8f1c2be29463c316384f93e1cf7a3e154030c694018efc1d623a81c58eec3b21fc8ba6240637b2baa3791e5cb1a2c487a61e54eeb10c8eea11163232c187a22c487a68c863b75bf86fe5ae63b313b8c398ebc09e0686043022a0418eac2ba174617385c85e98e9c57670c63a30e883a602e8bad8e7cff2271639b05484898e5cbfe1215b4f0ce834213e587f61f9b4d8e4c9a626a862119bc2b235d866d82cc36282c638f29ba12d8e2cfde0e16387731a1518e0c58a1e4637f2ff8c2d8decafe30b63772ff84898dcc7ee03e88618dbc09e046636b35d8d72561587f0a0828a61f636713d8c398d8cd3a37a635f2bc8b0e30b5b4f6d3827e64e60571a894014aeca8a815418b06292b9553d54e1be870a59b554f5cb86f25ae498729d954e261635b1fd89018d5ca762945fd73fc9fd580be30a0d8a02e04741f70ae81f574ade5274a84b27a8635305ca1e11eed1421ee634f0659ed180ec86280e885d8d2c172240587b28198798d1cb6a8326343105a33f02981218cec8fa24087e625349873f189858cdc906075466b11386698cac6fa842630f1658f81893ddc21f356cf1b486c65b3485b893885a53862f7006801e06862736eb849272e5dc308b82d9746c2be0b95cc77319d1a770865a7895cc789c9d021949cc589cc6661959db1755c7a225689c5448c32244855db26a95d9221c2be2218155750c3460cf8621534d4d21d9877275c54d3755876a77b47571d587661d6877275647571d59d42) (ReplayFast.packedGroup 6 0x3775f8f29a9f8d8b8cbf28ff8fe13acdffa3ac609333da4d9594cd2a27142a7298a619095c2560a94eb33aca0923838e0259460fb0918605824ceb25928df65935c2f8c585e964bc31e4ec51671c38785458e2e24994eb364b8eb270b91624598df2348a4c6527872283ea0927e864c70c7a2024ee592f3ac9649589c05e9314eb33838eb1570c03601182727554eb337c92ca3aca5ee57080e53accdf23ac9fa228096263489f56050a2024ed8f6a03f80ca97b80e65f0a0fa57e949a1bc992e18d95ea71ac71e1e1592f03f9c6a2e783a60ea871e029992d71acf6a71a837e57a871e1895c6b71a8d9e7154eb33ac92c964fcd22280a0d635a4eb33ac9c2d619d93e63785466194eb337c878637c8eb203f95c316587913acc71e57a8eb22bfa2024ed8f6a37c86360df95c2987913e293a62782d9631987cb922e99c5e3289c613accf6a457915a3488df298780fe3428d067d4a5ee44f8de20398576311a0661ae87221c797c258f949a57a95fa05d837e3aca4f9988dc5e0fa9c31987dc2e165a2e5986c9d225d661778598b9984c93222c608f348a55e8238de1983dc366bf853a72c660b2a5a27a8e8a60728f913d70be5ee0395c0b7029c361969c2d980c31e52450cf423831e43365ff0c7949583cc31e4e643130c4830e2708a4e83c65fb0e9a2760e88b060069ef597dd39a092935197cc31a03965ef3848e1a59265eb05e8e923b865e72fc95c11fdc7f606a59eb204805e67a4adb0778ad9978c0962e183de0e4461b869842e211861a04a65df1069531976e5020364cfb2598cf98c0c07a8c05ec7014a4c5261c236261410f0439ec5975ca0234aa075974d61a27165cf34a8a0a7ed845a3584f8f3158f8d235c8d62dc590b64292257fdcd227fd5fff3489ffd96acbda96a65cb3488d957bfc21e7bf65c78318bdd970c4ce655552f08d952d8fcca02348a08235a8d0a341a0d68fc65bf2808d6996eddc27f155db57682a596dca7a0ad91420b765b32928a2e24c87c622a65af1bd8c5635e8dcd96aca02219558723a8c6d51dca7a90e88b5518d4621bc86f651d5463518870a5616127849a12d969c3460cf8615968ce0237d95b1931cb3693146930b38d861cb869194ccb8a2fa853e94c49af3f79f7e3aa8ad6390482f26c89a226f89ae831842e20b8bdd966dcfe71f853a6c758530179851962de6e743853e722658715d8c521575d7f7cc8bfe3c68485530cea211754a709483051b4cb0e17446bf1b486be53086c252946bf1af86ce52a5d7b75d9d7e31e9d797d1df4605a64bf204a1dd439c2b643a90e67ba46d31b186d1910c1368a1c4da2d1a285908caea9105deb2d3a421573d66652b86ea5964f6b92f95cd2e5c72a935a14a37748232e5a0c620889ee1f54f172f78d2a3c54ce33388e7f7ad9e4631e9e49338de4e7968ca67984493338a0e21249cb1338dba66f6849e6e1428f39f828e59b87165ae877e12396b6338a40e30e8df63079e11338c28e59b870e96195665988636968428f77a96621c796ba9608ce296695ce9629dea598871e5ae8d7a1df8f6a4f58cf277b82820a38d0e5ad96ae3078f89964ddee6f883be7225deb968a5925ad9dea1a88e7d77acce21df9dee96696b65738c1e7788b6677a65a388093d5967c4ae12899e5338c77e3388141366c0221744ce3338842646192de1648d99965c7121c685d1366cb627e48ce717582d9338cce63388d9a39fe59a5734ce31df814233985ea17c877e39f8ce26f89c8a0ef956610b99620a282264f54ce317a8ce217c81ea9655e170fb83d66d95cef2e48bf2475553771e83be6f44ce796695361df9dee3399cee7778b5677ad6b630c8df62fd8bf244f96b9339cce677a553778585ea1dfa59a573953636796b573bcbb605055376f184a21359cee54d9e11966c5924b75e1717a8ce217c81ea1df9e16965e3065aea58337d96b554dc6723e84d9b5ad877e1a8966e1c3966254da5924f54ce77788d9a5ad4ce33388ce62c08af21df8d62280a581964c6369619565963d89263884a6612658b1a896b5960e582961c5964b765831df8bde050657f1098bdd468e1ea2d691a195bcb46136a1c5904c252485430b29aa411078c2ce0c2a18e08b81e20b9814a849533f11a80494c3d62e1e052531c48785037d2524cf80de615930d4cad0363ce8669494d2524ca928729e997d494d2860c7a202494466b35d86a219a5fe735c9fe5037e56e037657b0d8a04610d54875218b2565ecd2a65e65770b3954995cc0be0ea656f88092520c6953a4a140df4cf80de0c9a56a4945f0b27f9f0995ac2520899989235c8d63e9656709a9eb103dc25603d9ee5958cd0a2d5814136fcd7237d8dbd38cce32390655f3488de9956cdd631b65572e79f3516ec95a2578a3a28f85b95dbd76e5da8df65d965532d787d5953c80e1ec654b1238c35951cafe2f74d3f0968a0634f44632f98461894e2520d6654300a801e048616f13ca299671c02a007811912ac4aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3825e8638172475891231288d626091811e3cb122c68b222c18af61e38a5e43b478f475a10d181c23e2a091890abc2ae344456309e823e2a0831e462427b08fa202425423f36ea2022a089e62c48b061bd8c5631d8dc208f90be09e8a9a1818172158826a590878e59a8a0237c90b642a890a235456331586f61938b1a0118b0600d85d242783b2346a5ae40f952a158844e42485922649c521969c85264c50e74e85fe75345632c4864e010848a158899273246072c4864e010848a2c680462c1803686585d242783b246c86067329c26264c5fe73a4607113853a14590921649c4909ecb062c48c761938042122a202279803642281b205d827a6cb9afa11390921649b061439aee1839b0a1969b2508fcdba2c18b1231d80422798a8200d860606c823d09ecb12010848a2c180360ec874a6cb9c9214e9d1d08fcc562c4864e010848a08f82826c49cea14e8516719964a753423f08f8606260904a1bd8d7a1e780261e98046010803609e831e4408a5e37ea1ba41090f23ed8a7a3c38aa509ecc561bd8d7a43f921e48482b205d8a620be9b263ab8eba7b8904625d8d9e86e423f1818c561bd8d7a0098046010803608f8992266824209190fe4378d2a406966a09e981d406d0fa296a1f242c8a02755460704b86060919075181d076346a5ae40e8f22181901a2c68dba1938b123648d1a96b90423ed86f635e89de2c48b1a2c88b062bd82b6827a0b629591d61e787a2868902e476911e2418a022f6885541dd2864654dc337090764164dc32a08dc141dcdba2c4864e2c68d9241d8a7a82751b36c29b1217f9aed12ae31e12a519b388a55d43bc026011804200d910142cc026011804200d90ee440890a42c50c30fe83d671350b337e902d2a0cbbe2a098564704a8327e8a827de90712efcbbe42ca20227e90ae7de90512efcbbe42c8db788090bd2efe2022ef90b20c890892efd0b2279919a47991b24308a5e1a78d7646c898242d91ea3ea986e36d8c1a1e787a62ef90ad47ac9122dc51e742c864e2c48b1a364a56a8278a7a42b51c724489e5466ce1642c919a43091b309491e5466ce0a2a690b21d3864e431a3121cea00d42cd0b20c6832641690fe27e9f7a43c50b342c8b1a1938b12364a09e29b8a7a0c991f543dc2468139fb942cc31a42c832692c90fd42ce4b20c9901b0ada0b647d49e7279920e92c9205279d20a481a20242c95c647189e64069982659919a34a89fa43d49e757191c648189e61a7a38e46c49e7279920229895c6471a4924818a6e3069e9a47a49e71e789e648150f757f90f5481e20242c95c648191c559ac9ee34a9d55481c32648150f70c690f51cfc2c21cf564b2c1803659255c757191b290391e9571c95a19395c643d8a9a0ad98ee1e58a7a47a55c761595c51e3cb0600d8d2a09a871a189878e592c5960ea564334a95ff2a6826a75555c7481831e88090b14f4cbfe357517b5ae86c25cb516f5d68c525a14ab329a8ab145ac86a7bb513b205800144ac4ea8c0508f2f9a0d126dcc3a2fc8c322ba8b6a7bc8c69097c25e4a192d90a4c06a05a419b0a4819a0678239097c25e54e82b682d9695097c9b688082b6423912a097879237c912a09782b682d872244e8d1a5a7425f1658592097513b0ada0b61c4872245a967235c913945ac72235d969e44eca5e1ae902e241a112244968d44ddfa67e4512b1c682b682d965d423c9de2739fda4f4425f0ad908e097a0b645e508f0ada0b645f425f09789b70ada0b65a6425f77087220978e0e37d98565ae425f0ada0b61c4855a09786a259a425f64c825e061804a08682d9157c55e6d2828a61d455f0a0827e64a425f17d99320e882b61c4855a7b4825e58682e62899ede11f980a3e88b0e672a5961df9c8a76d85fe77b455b15682b682d95c5156d08e88080fe17d837e156a5fa1579c5a26d855a4238702388916e96e49b703f855a17d908e97e837e3ac9c961b9870226d95fe84181965908c5231b9ca926dc9b644ea5b9157c6361e18e2a38893b64b393be2978c4e35c8d1a1c0a19293393a631b81967c58a4a0c3455b03f837e8808eb21ae87221c4913644a86364ef8d1a7ee903a40f8f2254a855a182823e264916a1e48566313855e05c9ed145aceb21c893be7ee90423ed8e2a1df93b64b38a5e2a98906244a1124eb455b3ac80fe88086ba1c8871244d912a18d93be7ee903e54a837e17d85ae45a877e15d8c4e156844a1969c0a89e9d6d45ac7224ef87921ae8eb21598c4e156865a722a27a79b51373ac939e57f82461818f2240e900e4b3512b03f837e3ac85f644a9c6e1dfa3a544ad9320e8508f03fa20244d908e18d964a0df912944dcb160cf8b0a388916a44d871244a8c66944513742382463ac91367ee903a3c8860644a564b0cf8eb271b410f094810d58dc86621787c61ad549f0ef9d454eec71e34e8e2264f8de14b3e2024ee9636527831e4b3964958dc2b682d96354b3d2ce27e9f7a58d63ff2148d658c5c9a6) (ReplayFast.packedGroup 6 0x5b094c56eae0460505ba386f9ba20c9831a4a25ba34c4831e49d51731cb91716dbc09e23a81ba6d25b5f2d0806a1ec5b4b05281a56cdcb6e13da3022269b353b4c0ce3b4a23d479d1e63965b3713d86467ce84262195b132ce83f66264163058a3f693c5b0b02583c20355b072fa853e1175afb2baa2896bbc13a0f084a616c5aeb2a58a9231b5a5f014a3e14d5c3264d556b75a0967e38496b5696c342930a2c529cca727eb5a2317882d966dcb6295f46af02b86ad5a0ce1a5a059ab104a1f9015c0960cb88160158f65669c4fe1248eb164dc6e652e466778b9db61999d0d5a6d69a62e462b8248629008c022048590f13e990b8368eb15a6d69a71f58c714e8546721585370d855275b581f9148c395d6cd7e3608a3e2a5825a2829fb664fa046831a5cd5a7d9060f79d655a6c3f66d9568f2479fad55bd56e1c19459573c52657355ff14995fd527c3d252756870f4a402527566b3cc8edd592c8ea9565643103a26957fc3ca17f95cf2e28389571c51a88a55c31468bea7cb845d55fcf6e3a0816d54aca42288a1fd527cb86937529701f9f1d489df868a75223035800a056521f149a455256cb9225652133b0a539256c95e2568b56821520f2fc8c69482c28a43a520702480d53a6ca4228882e5255ca3a2558a223a65203025a21947ec09647e4e9b3a687cd47fc09603551fb0f0805a0a1a29294d51eb29e88b1479c1f205751e323191db88991cf3b88e9206051c71259a9546fd1be4719a2212c9a51471c4de12d9cb146fda5a72e84ae75a51bb17884a946dcaea2bb8c6546cc37214151af255a35546ac03601081a1469ca7a3a651a3203931d465c14a068518f1cda3ee1d04e7b3198f4e39e518b7b2873516ccbea14fa23e16c845d460c67a8c6517f105906945dda9a6f784da79851730b3a07d419d066011879e7bc917d447c54694f510b1af95cd440c0668a150ff019a44143ec72e93b50ef017a50541bc07241b50eb014957d0c4c7220c44b9734e8b95439cb4295350e334891a1437c4be938481f010881d435c4f282850c70fb9de942fcbf27bb50b7031985142cc07a92750ab8c88045299ca660114c130548c11429df362bf8d5d428c58a80b47539698751427cc0a8f2509781ca46d422ce128d247972568795207c03e20750871b8a281420ccd28508b7133de0be0ec80ba33d50773498b9e87a47db29e8a761f6506f2d4a06e0ca506b029a235412cb4662650476ef83de6d8501b14f854e7354fc33f0901a7b383fe0fe98c5406cfc262d9c321009c5d3f0cfc240683ce0f49935406cfc264083de7514fc30f283da0f5990d3c3cfc23c39ba20f283da6ea4fc33f0a6220f883f27104fc36d89b5e0ff9b6d3c3c3ba0f1949d3aec34200780420529ef53abe4fe11e82ca0c34dcb2d1a1d5370cdc272885326ba4dc314985226cd4db71338db6149852266d4db768685326694d1367e9a5e15499a931ddc4676785526c04c57074a2a20714ac76268ac69374bbf3a18e6d279c712065a105262ce121b79fe525fc04a1ad80c10abdf2a2709295011c2ae011897e27e906e7de91ad25fe38e0abc2ae26291ce25f8bbe43f498b0ab897e43f831a36d497f0ab897e41f897e011a57641b497f01182ae25f91b690391f525fc9fa7dea38e46b42af0ab897e01189e646b91c61c99196344917e47f8c561c08d1a3708c76372903e4108f7a3ed8aa626289de23690ae05ca411370cdfa47e4c7729791f925fc2ae43c831e235e20242b478f28088610abc2ae42082ae31d878e23590711e3c2ae31d905a1e38a9e27997c2421897e41a9b8e367c70e096997925fcdfa1e7953e4108fb60c7905225f89122dc80dd31dc78e0ab9082010803631d8a5e2798a82414907227797c21c490868418dfa05c89122a9a0363e94a173468d9d1e3c2ae011906d0abe40e01182ae09e91a90abc9e6011a40e2448b1a2c88af62a78b122c191d6370a202428878e46f82ae3dd8fa686791b90abc7e23ab89122c68b222bd8a9e2c48b0647589de236922605c8a16284a022463a1960ab90e13abcc5245d4dc3903804688090a20c991a5367cc4a6424d13348a1367ca4c77069a4112efc2ae47d4a830c99051264c31a41648d70c89059158c2b27fb423f280a075011c56208f80464218a8288090520108036235905a1c881a686348d70c7907d011c56208fa2022a0804643192222648bbe4a188d52efc64e2c480422bd8c2e12291e1264cfc247f48d70c79109011ce222ee8b121938042122878e2c48af630f8d223888a968808a822c6804663b87861c7a30634595c2280a15a24f9d26792865a773478f84d8e22181d13e293a0b5158e2022a08bbe009803647390a6158831e439a0b5158cbbe470427b1e787a629ea32508fcbbe193823e09e90ea36e802600d90e64708a9a2568a7a1e5427b8808bbe08f90a62a0831e473423f08f856209e90d604b917109ec23e158827a18186ee34689de35e8a822798b122c68b222c18af6)) (q (ReplayFast.packedGroup 6 0x1b9d72e5bf86e65ae5f7b0f09c897dcd23605d924d7daca2a7da5f4f1299aa17d2d17e7225f2f2ff865e3c6848939ee20239e5ef72828d5939ece7a6158bbb4cb8bba5d4cc3a7bf9e69284cd229478a1139ece7a5d4a4b254357535d4831a44394395d4d10e5d257237bd97521b1972139ed10e39e5ef71b886fa5c14e7b7bd9f2e39e8bba30e4e7b4d187928de8c3a8d9828239e9e2e79b8c4e0a35f2f7bd9e6a7bf8bba4cb4ad31978ad17caddee6f8a5920fb917e6585eff7bf97997c2cc3a123a17e2db9d0e86b813a5709e6d7bfcc1e58c5ef71d0828278b4e472bc8e457b6da6a6ee84a67345ecf69a9bba1369de17b2c3ce6dd56a731296a5773c7024035d57307943d751cc1e5d35d3b6f79a9a1299d0573bc18a074567b3138c4a59e5cd71bd87025b249f330b89f14dec90e2788d1a31287e24de578f8f5978e5485ccb15e969572ed906758880e7575cab011819642a444709a98c21115ca31b786ca52a5c932dba1ad0bbd7da0bb5c67342a1856c4c1be5e9576f88c976d362c05a6c44cef3628ced439c05e43950e338890e1437cb3a437481f00a881d50ac1be67748232ba8821078d42a078571b5c6a499285ce022855c5f388a3f15ddcb5673b517b5dd91792b6c3d62b648e70148159236c8e627147a31e887a62365c5b7799cd21519b0d614c58e071439709b8396188538f614938d521cd4a7b64d0f27b8d0e7bf4d8f3639485714c11696a5c4f34a8d6570fce1a38497996fec4aa3ac5aff5a596ee0df95a9614c63218e95795f2ce125ca4fcf34a8fcd5e5cc268cb579321a8c315c9d72617a578f1b786e252e57877919bd20f19c795ddc6de1b2966d5d8cbae188574722b88b21f09f4d5c9df961794baf2718bae95c48d32348cd5116cd621168d695c6c33e0ce84315a3cb56977490b30aa211187c90e24245c329a968d111e45e18785c2111571706da1055c4c48200783755bad7e275c56b36bf9f4a72c53eb6149afd4e3d38e4fa4a832a0907d4e3c62e4e3550b2c09509160c57a16094595a8df5244f569371f8ca272055a707088ad554d7125c597122439725542cb0e31a4cd32f08cd12acc9362ac54373868e125be419f817819e01251f3281811203851ef5f2a0893f6d6b23128c4e5a84dc72c28b1631a4d5b3488a13356a2f927fe33a25149db0dea469170c5c2846468b0ac8d7a1be8689242c1767dc48db24080451eecb2630aa3f90a7c12a65042673488ded094ce0e5d8410f099829e542810e5e58dc65e3890a50d812e5ba8d1a5e48a5e37e80de80386ba094810e5e588da5c68d7a371978e47c91ee27687ba8d38a1240b490b0439796236971a0a7950a04b96ea1bb8d1a371978e2778d7a5e48a5e37e900e40b903a03789063c8969283e95a624485968449785236c26647c91ee0a7950a037871296e42675d180de27f950a04397965a482665e4410f043950a0a7cdc65e3831e236410f04398ee5d1410f371978e40196ea47c91ee0c99436037825280f8a0a04387ba45095528d395a689d96925dd829e5e1837e15c890a06d9c3d371cdc654e9509371c9fe6159745276d1f247b89da27797761ee9435284e43e5dd49ff0c688db8809435099cc4e0998a125e3426747c91ee099943627f95527c2426709997864e897761f88dc640f8f7a37f8d7227888da2419f25371cdfe35c996637196ea1aea565284cdfe35c91f247b8a5e0c994360948fda1eea34e37197765e1a43641048db23388da28481728089ed209a96e93f6c6ba1b28fda5c659e76fe9c4e6f584de6795c4f13584da6a45bfb6b29bfa1349e555ebc3c662d4f8f1c281763e3537b4de8a1280856ab5aa97ae31496bd5aacc4e5aa5c4b2c58afa30c5c430f19c5570ad9626f883f67975baf6a89e6a12d9d0d6e5d5a237e95991a5ca2e1a55b7b89da2660715a4326889a62ec581374185326bd580f2898a2e05557eb77083755f8d7e274384c669257e312684966a845135f89c961449c295f8c50e1479d215f6c7a21e988f2011449312497da5f884961329b955f8dbae12c9b795f6c49283884d689c554f55397da69384ca69f57db13784c6752554f74f9a6a1339de1471d1c685d84ba13199f1471daa26f884be75c42830a0954e52e86f654851bf46f981a5f884ae60351bf46f981213197d946fc49a12597e9127d1be1279a4212691c5690c49e74084c6690449f13284ce1279a2d6d0c522704428355394dd09fdb4209f82826375b4361c828a6d04e4b11ea4fe05383051ffcbf239241ef00b81ee1ff5c2748b8781702cd2296f5bbf8c5a3a10a8c2a209391050b2c09e06a81a60b29fbe67156c32eba26948bd22e4a18592162929d48bd856164858a880922d55bc3a60ea8d3a92b555b3488de1518d462556555738395b9517d45e55b9555373ca46376890133bc5ca33b42df0ad9932630823a0b74dbf27e8ab51a2c8f223d8c4605c868a3734ccb36f9f76332510b0a293c11afc6be44296c21b986fe53556c3) (ReplayFast.packedGroup 6 0x571e17e5ba47b76a88016200817e75c99625ea9e6a308806a61487b679795c639d852a0569b2a04e9d0e13ca2ee3249e6d571c4023978c92035920679b80966caa1ca72247b76a8801605f9d722009962308985224197aa79a806a0d58bb685f9d0e04e815a39d8e6e7d09f7e60395c62b287b62dca3323ec585320097aa79a806a1ea885e05b8e7639b9f427df87b22b2980e85f9d0d603c13a834845e72285162e784127cd9b295eac06a133957e6d74c236a89d7201a9be247183e60caa5163b2800a308417f05fa36605f99626a8806a005880279a9b5e3db8e8239a816e12384b6743962e72297aa79783de93d9b2a31ea2ee79b57ab2d8978f10997e9461c0820b6417f6589aa201a80162009be22d4817e79a88de461577f8928d89461c2320568e763b1a1d641bc3ee77b417f6f8996201a9b5e136906e3db9c2a0f08e82722852a3949b29005daa20059d7205f91867908fc68609be24719e5e437c06640290dd473c136527809a473576b06e81215d4dd0e04e95c50d7dbe22d4806a0d751874619aa201a801675c9f0a6a8806a75c9be2471900a0ca90de0ed83ba7979c8a2d59531461daa279a8b420059d72133806a05f816e39d8ec63219e6e46181fe4e3ccaa79741ff2e481fd461daa275c9e6a133835e6f841ff10a9fcd05fc17e79081fe658801675c817e7908fc66f883e64719aa2014982e60c9e6a1428dca3b29f5e056813204e9d0e8938a760aa417f6a8801675c9962461817e79a9e5201483562a7893e22f938e85f9d0e5f8813a0568e6e7df8e865719e6e23a9b2a0248516060538f1ea9aa2658805275c9be247183e62d4989a3b29f5e399815a002813a0359d0e9488bfe33f9e5d05fde5201483562a784ce05b8e7639b8e5e3a18c8679b893e22f88ea6ca809204d817e77b83fa0c790e9461d186005a335461d1860d54b2f289a43923fc80a1eb40170059aa20d58a9e4dc9e525dc8b2e79a8f5608c81b60b6a36601d9be28189e422d4a1de2029e5e10b8b56664882e23f5373070894d2cbc0166a8931e0d58f5606d9b2a04da1827908b42245a1dd1ebcb3687744632cba4bd005d9626a883562a784620059e5e1eb9e5225381be0b69b2a02493728f99e414dce36665888126589be239ea516237c48e30e47af6a8846208c80167979962014815e3238e7679b8ec67d09ec67908fc62da9be23f8848e362423304e81362379d0d005d96201483562a78b5684aa5de7439c8a04e80960059e52253893e06f88be6ca853a0608e8a07c852a12384a66be99b66f840176588b569779c8a025a12a743813a0cc80520578e7639b9f42397801679081ff90282328184017658879a20387ae00587b203580d207f8b4a39e9b561789e71118d9626a883562a791861189e5224f81be22f9b2a4dc9e5e04d996202480520d5815e39d8e6e7d08e5e3a1962605f9e420c78fc670a90e94dcc35646181be6ca8a9e24f88be04d996202480520d5815e39d8e6e3978e86060817e0c8831e43a93721649dee0fb83d66f8a2ce72253730ed982e60c9412282a0068e89fca5b4446379a84624c7cca679744630d597722419e6a118931e12384da12d9be274399b693f9f32922531f014816e39d8ec67d090e67908fc62d79be29778b467dea1c5118de6a0d5864e11889165878c1e5df446379a8052123846205b84ea39d9be23b19f422d1a1c643983c27909c8a2d7a5dd461ca9e2539e523d5c9164c74e7b6589be270a83c22d5a5de72244637439e6a123813a14184623f18ef67909f5e0a44dcf79b9b6e6ca420f0a1820d2efc6028044bbb74384b66a843832e79fcd0d5c3568e383811b3c18660343831b383561c983565d4848e1b382f24cb99327ffa12e6a897aa2898a7622f81967c5a24e6caa3ba790813672296965bb806a0e08bbd237e1ce6ca46cf1b388dd1dec8ea7c147478f6959a15d967d1b3c3564cb975216486ce1d1a20250e831a5d247471ae858e164856652e94f251b87461ca9522880937218e877a3d59982262951d1d1d46e52e982e60c8746533837e722a27a8e889a693246cf78b86ce2ee872a5e3a3d25da4bbb8f3a0de7fd97691b3d4ba53c978e1b3872a53347634b785764a945ab12385a90d5ce7a0ad954a0d54613303a50d0d5ce7a2ee8762184932e4619e520ad835664c80465d2917a373818646bc23a0b651872c2833e0d08b164618c6a9624dcf7b4a03e26a89c2373517b8339789373d38e77b461339e82b61d886120d5c3565ea46131d897aa4cb861206f88df75c9cca23746131d8932e39e893e0ad9ed2237861275ca3da8f7811661446130b98a2a5d486121639afe72248df2ee97491d8ce7a0ad932e8d3819626f876223d8e7a4cb81960ad830e8d3826a2ee82f245e89266ca89c226f88be60c8dce1848dde72288de02691ae8939752790848e6a8806a04d8bbf0568bbe05f538f81d938d45ec73a78b917a1b99cd659f57ab31b9e6e5a9d7aa31396a55ead7aa31496b9))) (q (q (ReplayFast.packedGroup 6 0x12399926a8880221198527904ac74719be275c8ac62b69e5d2b1dbe24719d7227a8b364239c8a0ee8ac67439aa2019816e39d8e6e3b19f7e6268aca8344ac72cd84c227a9d720059aa2019816e39d8ec623b8e9e6ca908e72283ba2b1508f2e4841e89a4e9f0d0982e60c809e8828c861ff9c8a36183ba0ca9e421e7807e0b486b12cdc35e7949d723279e6d0d7c4c227a9d72005889a7909aa201a835e01e8b6e2cd848e5f8a29a0dd9e5e1039c8a3a79e6e8bb9b2a04d904a5274e9f27a835e1308b6e01e8b3612383761039c8a0ed80166a8889a790806a3a79b2a04d906b889904b900815d3a7c4c22cd848e75c93d25f84b37130835e27a807a0059aa22269e4201a9d723a79e6e3089e5e2cd904a743813a05a957e39d880223b906a722949e6ca81ba23aa0027e38949412c9ea0d78e9e79b8c2279784c22db807a0059aa22269e4201a9d7213c9b6e0dd9b2a103852a5a19c893a7c4c20d789ea0059aa22269e4201a9d723a79d0e85b8c927974e9f04e95c10d7c4c200591c66a8889a790806a402835d321c41e95544c375c9e6a4e384c20ce89ea0058b628a685023218b923088c0a22b879e8698b2634089ee7db8d61321de6e79a8c8675c4e970279769373c85254c4c2321481fd2b6d0de6a844c379a9d723a79e6a75c9be26a884c27228c224e344c30199d7213089ea0ee904a3af8eca7df9f5e4238ad9308c9ea0298b9e10783a92b6c52a3218dce74349eb75c996227a8c222b6848e3a59e526a897e22ff92067978402205921e3579b29487c05204d91e693d52076589d7227a8c222b6848e3a59e526a880525f8920672280960f38c9e79ba2ee6ca8136148815e39d8e6e3978e8693c890e06052072ff8b6e1049711444c5da76d4e9712380162269e426a897e20178bfe3a59e6e8bb9b2a02481360578e7639b9f423a1962679791122e49c8a148818222f8c693a5cbfe3249eee7974adb30889ea6589d722b69e523a58f133309e5d3a5c01627a8c2275c99622b69aa2014816e39d88ee39b9f7e3a58f12743980e2b5911272280960f3850e0e351132e48bf266a8412664906f7b58c693c4cc2243589e93a5daa275c9e6e5d49e6e79484f24f49b2a073a47e23192c52b6c0162269e426a8805e05b8e7639b9f5e23b9f423979f7e3c496267978e9672280960f3921e79b8ada743980e1438ad60e34e976a8889a790833a2e78412663880224687b20118aca2d2980e79c9d0e2ff898d308c9ea6589d720059e6a6a88052133816e39d8e6e7d78e5e7df8f123a59d0e3088e9f32d9e513a5c4ce2f9980e4e34c231338c8679b938e2b6ce860148b921de9b2a02481362b69c8a0f3852203385860c681792b6cb922d8a00a1049ed62f749eb6589d726f8805a0f99aa2471816e8958e75261c05a5df43572d0a1dd083e2ae035417f39780d1056c8524dc4017005817e79083562da820e20ea1827949e5e0569f0a261415b05f9e42083a182797801620e9e520d58b6a6f8815a1238fe23239e6d056c17e790820e8609e5e005883a79483564a58a7601f879e05689873309d71056cb3a6a8806608c815a39d8ec662683c6722833e0299111083c17e79083562da89ea0839d722b697e22614adb2ffa179261d9626a8817e7908ada27a420f05f9e4227aa0420229aa265880520d58b6a13d8376261840a08349eb6a89962014817e790835600588026f889ea75c91c60f98c226f8a1f66a847b701487b5372c05214aa3f648149eb6a899622da880227a9be2129a12a74349eb6a882326f880520568e763b18e5e3629e5e27a9b2a3949b0a72249eb6f89aa241ba4f50d5c17e790801679a835620ea1824c79e510d5d9626a8801605f9e4279a835627a9d721338adb372a04127ac01605f9e426a8835681089ea2de808a65880523a7848e0dd840a54b820f08d820e7229dee1769b563a58ada76d522313a814a0aa4e9f05f9e426a880160d5a0426588dcb014816e39d8e9e083c96608d9dee0839b550d5d96201488026f884da0d59d720f98dca308ceca1eddf5e39992210d5dbe2136996201483562a78c2279488367978d8a3b29f5e14a9b2a6c487b5308dbe21368b466588052320816e79b8e763b19f2a626417f005817e2008c227329aa275c97aa5719e6941ac40e41a55c775c9aa2571985301a985205b8aca2cd8e6e7979f7e85b980e74357ab20097a9732cc2205f9cca79a9f7b2db9f0b13da301732cc2205f80162009aa27329e522149e5e7c2848e8c09f472dd81417c2cb420d58a9e55f8c7a04d9e6e6c49b29732dcca12384b68c0a29a7438aee7978d5e6ca9cd704d88fd732cb4255f8c8204e813679b9d0e6ca9afb13aa2ed308daa200588026f88b5230891c6614c06a81e816d308daa20058c2279a9be261484a68ec9d0d614daa20058c2279a82326f88b52200957d5bac3f277b557f01a9f461ec4c236f8806a2009b5e136957d1edcc7a79b417f00588026a8996205f9d7230897aa79a87b6) (ReplayFast.packedGroup 6 0x1459b411a0c4362e9a509174c68233a85d12cfc07a8b0416b05a9d6a0058c7e75b416f3fc8621059c08a22d4007059800605b4b3798489792b6cd863609f52847839a1cd4acb0228ac726087d52aed13e7fc85e2050496b7da913d23fc14a1ab48e3140849e3ac416b05a80151ecca922389182943466381a8aba04a451b10083ce71f44c37dfa531115c45665483fa777445710083fe64a435f0b09ef90cad81214685166c942cb0b298921009bd50b2c3ea0f999510aacb822e29c7d08cca7a0aa41df20087d105fd9ca1428eb105accb2057cc9a798413f0ca9e39005c35e05f813e2fc801601cc4f625a401705f835e04f80166f8815e0ed81de658917e72283c6797999220088522119e52790816a01c8b521ec9d0e3db8e826a884a619841df6f88bf203183c270a8e7a7228b92394906d057dbe204f817e0d7815e65881de794816a7439aa201984a61988e763b1989a0ca8b3a7909e5e10b8846664416b04f817e0d7801660b983213b852e05a9aa204c88a242f9e4223f9e5d077c13e05f835e005982e60c889a2279e426a8816a74384a6198a0e60ca416b2fc84ee3e8965636191b630c415f6f880c6016815e722816a7439aa2129866239d8e5e4809ded05ac13e05f835e13ba1ce6ca9aa242f8bb9057dbe2031817e04f8bf20d780162e9920e3198876057a1d20ea83b2106872a7978eee7439f4e2b1415f0d7813e05f8ba64838016872891a6a89b2a5a38bb904fde6a05a9e5e057817e0d78456658917e72281de04f83b679a9aa207082320b29b2a743813614e84b62cda27d115c13e05a9e5e1019ded04fc1de0d7817e79a816a7979aa204f996245f9c8a2e1815e45f9c8a10881c208c9b2a0b29d0e0bfcbe612d8e310b2c4ea167423307088ea50a958616987220b2413f79a816a797813e057cca6794413f05a9e5e04f9c8a2e180160d7817e79a9aa201481de60b983208c9b2a04d84620579e4239d888a22588ee0cb8eaa1529d0e78b84ea460a14908cc35e05f801679a816a7979aa201481de60b983250a95866be9d0e7cf8e7623b9f420cb962614d9e4278b888a22582fe3768a5104fc35e05f9e6a05a9e5e6a881de102a1fa89e962e6ca9d0e04f84624879e422008fce19141df05a9e5e05f835e6f8845670a83c67d2416b05f835e0058b920779c8a130816a66d8aca2cf416b13083b60d781de7229aa279a9be213683c2658816a74385062f9866239b9f7e3909b2a06d859d05ac1de72284c26f883c265880160d7817e6a8806679a84da0ed8b927c18ada6ca9ed604d8bde05a8b5e39d82327904adb7c188763d381b6027877a05285a6068a01e22c44c3005835e05f81de7229aa22e49e6a1159be22d8842666d8ada74384c22cfd962308884622b44c302580521308e767cf4adb13a8c0a5c444c32008e5e93c44576a89e6a1368066402a56d08cc07237341df05f8b920d7801660b9832106a27a0ea802a02f80ba3c58aee2d891b631a872a21da1d231c8922141859d05fc35e79b84c21159f7a658817e79781de72283de6a8823201487ae6caa1ce962904a88f47af0149069077c17e797835e13084567de84f61029f3a6a89e4294882321eb417f0d784c21159f7a6588b6e13d9e6e1099aa20dd9f3a08c80520209e426d58ada743817e722a58a02581de3b58aca88f41df0cc879a3d88b3e01b81de4449e7105fc456130835e13d8b6e10983760209b567de99626a8805208c8e529779b2a200809277b815e0a1817e39d4adb11590d613044576f884568559be22b684c2005852e2fac14e82d4bbb79780166589c2a4878816948889a79444576f88bba7978b3a1159d0e2fa9c8a0f19aa2198a0e68714beb2b199622b6835e10596ea03f4ac73628ac63b244576f88bba2b684c26f89e5e14b9aa204c806605a8e763b184552eedbe21309e6e0d78bba7438bea3a7a58a6a8823253086613a7c35e79b8e526ca8e723bd8ac77d78ac5373cec69064bbb1309be22b68bfe7bb4adb1309e6e0d7848e13b9aa274382322fa866239d8e6e3b19f7e1178e729629b2a3949e5e2ce96ea87144c379b84c22ee848e79a8dce8a68ad92eec4c21239e6e79a8e9e2ee996279a8ada0d7962e72280161099aa27ce805222b8f126ca81360578e7623b8aca8894f1306f859d3a7c4c2373de6a6f88b471369aa1130de6e79a84c22b6cc7a7974ac76a886630198661130de6a79b835e1308b621099aa22b1996244a9d0e04e8ada7229b062cdcef67d781652b6de6e3738c827944ac70d79aa279b80522b1842658b84ea72280fe2b2c3d677b44c379a9e6e0d79be26a880661308ac7743813a05a8e6e7df8e7289f9b2a394a589130dbe2005835e79a84c26589aa201989ea2b19b2a04d816a39d8ec6964a56d2b1c42e06d809e052a3ae6d2a47289b95d204a49eb10ba261130dbe22d19aa227a84c272249eb01683c2402a1d5130dbe20d78e5243f9b290d7dd720d79e523c48ac62cd84c227a9d728a6842a)) (q (ReplayFast.packedGroup 6 0x5fc11e328835e604835e0478ca205a91b6186816a047835e31b8016360859e123819e32b96925708e3e116891a0f6880238c9e566a49b1e78d8b4205f419f328811e0d791b631b8b922b88c662c4819e38f8c2222182da0ce80821789f56086897d067cb923198b1231b91b62b88a0230187860ce82da02085e27d59f86067435f0478ca2005816a574931e197845a0d78a020b685e27e8465f2d8861b16497e90d7c016574931e047845a20d8bca2808b620ce9a223589f567e18d1e475835e37a92e237d92e50d7cb120ce82da51d808225188828ce819f08685d6067835e1d2445b39e894d047cca2005816a402845a16285963ac88f21868c0a852a2ea00a801e04797c2319411f3498b9208fa1ea047843d186ceb25f583b640295d24c7917610b8bda31f894e6089a96655823204c814a1eb909d116c0164028ca205a861a3c497c231ca14a164845a21c99c6486445b5f0a14a1648c72882865e3488b927c1845a486938f214a541116c8f626887e61164f1318680164028f4e3608b92385461b005900a328816a1868d8248b9685186c0164c795d2328816a4e3815a070861a1674d83968955656d4ca3005816a3608f12109969257081425db8d2235a89aa176862250d85fe76c8ca276b4f13360801605a85a616684ea5ad95c605a8d8216980165db896a3f28a7a7a69745360c01605a900a0d099aa5db8d823028f121638eb285284822e588f27fd8672010976a50d85fe5708342005976e360895e3f2543750d96e25b74f13005900a0d099aa5db8d823028d223c48cae35aa51e29e97522074f13005900a0d099aa5db8d823488a962e48bd63c44d8300595d244f8bce2f58d8235f91d566ac01605a85a666999aa3d681c232b59ab005900a05a85a65db896a2e49f066148fc95a6e12e5a659a76698e1238695b1669d59a383959d614ca7a90757a760b9851571ccae06f95c538fd7a64a199dd378df6a44f8de22e9a27a38f82da1789f01631c0165db896a60bcba689e982e0ea52274898141614ca969819f6a55f583335a8a0204a582f00a872a31c582b0b680821788376606cb6205058130b685e28208142280980f2d88ae15f8d8e265597ab12d9849444c4264445747907833a2d88b922b88c6a24c8b0e5d1577f3d1a12d5daddb269984da6ed575310f814287a8d6a01d89ee280811e7c3a481257cd226ba8c0a0d08b922f5895e31a56eb29ea40e5a6dd1a31c461b164942a4f482da51da21e1865687348906d5a0c55e51355c75719691513d4525128df651355d356e95d1595d82631f9829574de5631f9e59571e59a3289d0214e9b21570dde23289ddd56ecc8a3289e6155fe46e6ef4d3b4c78cae394841a3018c032e9a1fa89e83aa1c78d3a02f8de22918c02689556b4a5922d54dc3be778553354d9dd954bd5663839569301cb9231b8c6646d8c065838ae1530cba223d542b385922d486d3d248b51d371e9cfa14f9e4d472d1ca3848e1a48651cb4728e0e47453d34f4a61671553d34f483c27859bb94f4d8920ef99294e3d37231f9bda72083c265553737219bde0f0995932bccae7928ca27914caf32b8cba795531f4c79e4e31f9e494c7cc9632b9e61481ca7a90b504b21da1d1385d04a4819dde0ef9bd5202c80a78d8816652480b202880e6544e0b3829b963858dfe56d520748190494a5d2966f598921019bb94a5d2960fb83f2654529777783f664a521f7969cfe1519b1d481c3da0f19bb9480c3a60e88aea0068375444da2205050ff08da041437cfba0e883a611ba4ca2baa1613d6cf5a5a6509f6c899ae1369ad9423c4da6a1506f377a4ca93548f323c9c813d6cf5a0f183de6244e0b56c95ba382959d41ad8e2656854661a4f5b6f599520f09c7d37acdea3d69c8614d9d0537adcf278a853e71c49a79818a968d88dea269a3a1412dc7e6d983f27154f5b153854270448f368084da6d941a3304a4fe05281a202b80b623c8f5a06a500b1419bf93a7de4a6f484da6a341a36d281a223c89be3d647771dd9c8670485466b947771dd98c6238c53e6c9477774185526bd417f04d957d05ac792005877675a8e9e005816a1dd817e5db8d222384fcf31691d539eca7a2b2a481238c8e26068e7a2e48b623c4df063c48fcb70f974e38397493c4ca7a7a6895d3a7cca27594e7b0ce83426694e4335489c5340c02a007812529ccfc629c864532ccd023f243eb0fa83ba0f49bd50fadb660fa9c7d257ca7a21d8c5e8199f522578e411ddce9e92c8e9e05a80161e487761d196823868e0e15d959d1dde4b21e488e205f8cb23318e7a7928b92104877a7789c826c88776148968259f450f73e850e71e4e433908de13bbc48e11f4e9f05a8e9e0054ec74c68df64c54e9f2388e7a3a0cb923d34e7b32c8e7732f9e552b2cb7a2b2481f207a4a21224e5f497925a37e9255390d1824274e33260a0412a6ca9a9744dcf5869ed133ac14a0c081b12f9c02a1204bbb2e58ef1145c5166bd850e6b94517) (ReplayFast.packedGroup 6 0x6698cfe4a545172e98bf2319920e1648c022488c390b7c072073811e2fc82de2e98c6a89aa4850b7c2de724990d0b7cba630141cf073858e3ac8072106840a04782de2a883eb3789d390b7c1ce1638eb201c841a102811e2fc8ba631a8c662ee8c960b7892232e9a390b7c1ce1638c3a04741cf07387a205880720cf811e1e48d2244fa5620f48a2a2b68b9e35a89aa0b743d395896a1073c0720478ba62fca56286b8c6a248887607388f61079f9d058c7925db415b1e3893d01cc95e143815a01c816225799a604796b616684ee13d8f5a07081b632c978501cc0722578d2205899a604783ea0f490d6288809e14596b5056c95e05899a6047815a2fc8b9233f999242f88ba13d920e7b581b64f448bb056811e05899922fc8cfe2e48c6a84588467bc45bb04d8985058c95e0568162143811e16389b5143c5ba34f41632848e5e047815a01c89562578d224728a962fc8b562e4895a2f68c6a22e8fce2c68d7e823850e058990e23f814a3909a59058c15a04790be123895e2f696b628491ca0ed90d610a8161143c0720478b5625791ca0568b922fc8c6a3f38b1a33f850e10aa3bd284c95625791ca047815a2fc88ea0118c6a2ba8b0295e8c31255c11e0568bf2255895e0568a125ad96ea1454a1325791ca047815a2fc8c2e8d78af695e496b36a8e59257c11e1e4895e331859e13d80720568bf2284896a50a815a04799922e4920e01c84f61e19ed61c8921a8eb8846580496b13d8c2e7bd8cfe3fd812a25a4a130478792257859e13d80720568a1250a8b92664891a4834cc70478792162815a2fc8c323918af69798afa6ea4cb332ea599257c11e056879216489b5143c95e643416301c8d22056811e5dd850e32c9c3672c9906694864604e80520259cba058450f331850d37acb6e30b40735db879201c976e047815a46d8bf21628c3101ccdea01c815a04787fe5618e5d39ede46653881278c4e5f3978cc632e9d65397dd6232f9e4538fd77245e4deb0478dea01c90d6145882537acdea01c83ea3604deb047815a2fc8b562e499923189ed630b496b3d6922d01cc11e056896a2fc80723858d8125ac11e1ff81591cfc2b61cf415b25a8159146cbfe0d08d2e9329f19056c51a1dd815a04784ee2a8cbfe255e56230c482300aa0a91ebc84601f8bde255a1aa208451b5db851a1e4447f1c3847d12fd7fe60584be5f9451b0478b563cd815b056811e1eb9f7a1e485191ebc7ae047815a1468aa21e447af37a87ae0f4844236047af146811e0568b6e13d8e3e165837602087ad38fc15a37a8142178855e0a68e5d37ac51a1e4811e0568b6e13d978d20bc82e3808e3d326cbb22634a2301e8a21146c11e0568b6e5db913e2938d2282da2f90f4c3d21469c352a8c4f62db8a96981913e28a8a4e5e447771dd9d6e3229d651ddcc9a32f9e59146c3d214698b9056d90e056811e1dd85961638dea5db4777056811e2a887761628de91ddcaa204796b61dd86062844deb44fa5622fd8c312a8c15a5db858a3ac9d3a2098c4e20bd34a3838e3d209c826380a581209d6ba38396bd1ddd1d216e8aa1056d90e0568dea20985923ac952e1dd81be20b482737a815a2094de33228c976f59a921299cfd223e15e6f2415b6438dea05685923ac888e3d6815a37a85923ac888e4dc8c9668e811e2d58de1056c15a38546af3838e024d2415b39e93d237a811e1e1815a3259531056c15a214938e027812a89b86ae6624e7b7219bde0ef9de538fd34637d93410fac3ea70da16a7594deb37a84fa6428deb37a85a65ad81be06d91d26698c964dc4aa32a8931137ac7765ad488f070882f68e8c9674e415b2d5882e05645bb3848e1a4d0415b056885222385b9378cc3a30c89322bf998d34fd312383931534edaf66b684a666b4d1f2d8861b186a29d0cac32a5ac44571159d6674f840664142cb0b29ba664183f67594caf3bc870e8524ca3104885201ea33d186cb9e89780be1864c7f897a29e00aa4d25db4c0760b8f4d2f9caea2bb8be60ea4a9b01e80a62cf8d3e0484a238798d690ecdfb641d83b125fe2263b8894b399920923ccb921de48870288ff9145c51698343d35a783d20f39951220c0aa2a64873025a4f1209d22e167481f8c0a29a7d147af0a69681197c3d677845bb2408949116cc1231b8f4e8bb94c1067ca2a805417f28b960505ad6760df96d1047c16a005811e05f841a1028cae57481424028ba63028f4e3488bba35a858e280a51e29e881e25ea48105fc11e005816a05f900a06785ba2e9a27a34e83aa6ba8d2a00680be02e865e28099b61168142164a2b5197d22654a89c516ec01605f900a047833e05a95d24c796562d88b9e66d85ba209a25e8a7861b02e8f15067c01605f900a047976e3488de105fc11e05f97a63c1816a005811e05f8d3a5749656394a25e8a7802a02e8d2a06785924598479067c19e20d884a2888a3a0d7c8b627f419f252a35a253417f631811f05a811e444811e05a817e13a9829))))) (q (ReplayFast.packedGroup 4 0x1ca9f1a64341cf01c8412047807200d877687281d500dc03601c878e10581ce0ece26a2ea80a689783b260c42df103841e2fc8ba61a08c661ca86827eda5d6208848a64340371e380361e883d2073807204785a616784f620b913e0b7956900dc3d201c8ba60ea803689e811e2fc833e31a8c66145a56242543d301c878e047a56225587a2073833e17383d22bf88b9173c95601c878e102841a04788265db858a3ac8aa2173921d255c11e2fc878e073a56222ecc32162850d1e3c1ce179c79214345cf3229d39145c1ce143432b4a58d810b7c33e2e78b568358bdd073c2de0738072047832a14585ce16696b613b84f615199a644f87a20cf9c5a64fa5620fca5de48745cf9818a96164a46e55f83a628a8a4e2ba9791145c5165db45476f79ada1519b85145c32a16482de0738072047a5622a885162098d8230c9c5a2bf8f420ea906a00680be02e83ee10183765ff98023c59bd5145c32a1648eb20b781ce01ca29e48083e90cac2de07387925ad832a058807231f89a6173811e14587a20cf968644f83d270290de669975a0e792966df85e5145cbfe13c8b6e5c442df01c8ba604781ce0b7920e0ea85161e38922412478f047807216684f645f8bf2) (ReplayFast.packedGroup 3 0x2cb073807200d816239482ca87ea27691b83290b2c1ce01c8036058811e1628eb28738e52050a5e60fa41cf01c81620478b6e13d840a5fa416301c803604781620b29f363d08aea2c187920f4a1fa07343d37cd8baa02ca25e28842cb01c803605880b21e4a25e0f482ca66943d301c8036058a1fa02ca25e2ae807200d816202ca25e1e4845638242df2028e79058c07200d811e058840e0f487925db82de348913e932861264343d301c8162107803606e8e5d073d76e30c851a13e4163179811e00d81ce3ba8162)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(1,70277133),(4,14315832778760),(5,67174460),(8,7048439057683078),(13,17622288106044),(17,105667),(21,1894364944109677065),(27,43517250069),(28,17622294397500),(55,55648340),(56,1996074709655453241476),(57,25814925356),(61,52769415),(63,23129511976),(67,55679060),(71,34421719100),(74,13766483845257),(75,50687647),(79,2697482936376529801253),(80,67234024),(86,2143864905533843146888),(87,8390115696080945),(88,17622297018940),(89,8318657665518213),(90,7190830490079783),(91,2272450765371596149892),(95,31730014875),(98,3735817411837107844),(100,14321487258247),(102,7297278595907215),(103,33750620868),(104,4294758480640549007),(106,27690344591),(107,211743),(115,17622294135356),(119,15695472822345),(120,13357128957589),(121,3970499860179797137),(123,1163827537165161588668051),(124,201485),(125,93843),(127,16455280183945),(128,21512422958084),(129,201515),(130,32936921749),(131,1803975879486082052),(132,6836921314907270),(135,7507624615810182),(138,55915144),(140,7825389253645962),(142,13353360888966),(143,34424328873),(148,14594332738132),(149,29031207047),(151,25954172462),(152,4601497697046066827),(153,34291178686),(158,27567425169),(159,11702210941977),(160,8952248679317567),(163,7894587888943150),(164,18426092329482),(166,40183944),(167,2364792042575951327240),(168,7612630664557204),(169,11971292036370964),(170,15965227896380),(171,34288006815),(177,41756302),(178,9022618357269052),(180,6838640511356036),(181,4042272598806004255),(182,148),(183,8177094318133820),(186,57750661),(187,4294759441364491396),(190,10066995192540174),(191,1967161203803037197),(193,21381065870),(194,30255718093),(195,25543128206),(196,17626462240398),(197,13078081645710),(203,20217631100425),(205,21043877537298),(211,20072003291652),(212,20079520534565),(213,7500104735242),(214,20079519484420),(215,1126103981703890805530766),(219,199475),(221,15691170269828),(224,16038525750949),(225,10347922430381574),(226,10351222040580135),(227,10351220965264902),(228,10351222039006726),(229,16929599869575),(232,24471752326),(233,30917873831),(234,30914203270),(235,32140282028),(236,17614778474633),(273,595888885037785035719130769),(278,17486879742123),(279,10492233332577802),(280,3842321367176201),(281,10492234943714826),(286,25009673866),(287,8246431611443371),(288,31452124810),(289,16105367230090),(290,31455794826),(292,16241463478317),(295,31721608237),(298,31720032301),(303,14523474933805),(304,7017952859361398823),(323,30115176577),(324,4618382753749033519),(330,18422729284100),(331,31854777994),(337,4293419477580668452),(342,3482842190580051500),(343,19899906073),(344,2784589848002070),(352,11566095557150),(362,13217940185133),(364,2001149307240846345),(365,21799390178355),(366,3697387696298505),(368,31734472397),(372,17273063298706),(382,16930540704391),(385,34426707149),(389,25549431974),(390,8213656588865703),(391,22962927590943),(394,595841864648240012910748822),(401,28506688165),(407,8310941580283401),(408,17622429147273),(409,4618383304041723963),(410,5660923447027194394),(411,5660923447027979295),(416,8425032321684132),(417,25550480554),(418,984165112332262958710294),(419,8809174864835733),(420,34274628767),(421,17209580414122),(427,34129117793),(428,4511953607518947994),(429,7085755747341444),(431,13219151821887),(435,15209863127691),(436,16174089332370),(437,6768202503454263),(441,4583551327039701055),(457,49114783),(463,17480567057563),(465,15418976682033),(468,1144975072032787807147140),(469,49897537),(472,15415749165105),(478,16454879893135),(482,17618139962025),(485,8952115813512346),(491,2153160792698064546441),(492,2162239627404446094991),(493,14254624414374409),(494,1144975108448886864565410),(498,15696548434117),(499,14595962014340),(500,15695473642116),(501,15696547383940),(502,30659676804),(506,4439684908055106198),(509,4294759097229713034),(511,34154076905),(519,17615987755657),(520,13764334261897),(523,34150097025),(527,16383207117454),(530,4439755275993715350),(534,8949636802314815),(535,15970888681608),(538,8354875116201114),(540,9293627412716041),(544,595813474819329260897242756),(545,8670640303837831),(547,6696735035914285),(555,31730014916),(563,11759150178276422),(564,3398641051443294937136),(565,53577240),(566,2272956331818946997391),(567,62232621),(568,4292427155581455886),(569,18422728758281),(571,203559),(572,16455282546319),(573,14321487285390),(574,16383207117966),(575,13148410945679),(576,16383071587470),(578,4367838968524921506),(594,14253593078798857),(602,18216570328068),(603,11970670340647492),(604,11969020535539732),(605,11970670340647444),(606,32935873173),(607,2001606497779063305),(608,213),(610,26267918565935),(611,16867739141282),(612,13421542146585),(613,17557083487415),(615,7588219999861902358),(619,13689750181400079),(621,32140253329),(630,5590773032549903894),(633,14250884808337),(634,31319215753),(636,4223405331839015588),(639,4295322534408691854),(645,6893260551313199671),(646,7444245549811274778),(648,4620357339471745670),(665,34150385297),(668,8317833299724965),(672,15419375165505),(678,1092918035609064217845897),(681,12393708111573072),(684,17622441761425),(685,30256771280),(687,34418826897),(688,67224272),(689,30654171780),(690,52529829),(691,21041730053650),(692,4241209726851438234),(695,22857456779),(696,16455287541928),(697,7083676930625537058),(715,203),(717,2263985301754173794961),(719,5922472849383561),(721,9016009993247269),(732,24206461151824),(739,20285677914628),(741,17626459625643),(747,4439367835573112470),(750,9024754844522151),(751,5299931857844981254),(761,15759890534567),(762,53827211),(763,10383794401466408),(772,53303467),(776,16455282543241),(782,62232748),(784,59091664),(789,2152222140164201843844),(795,66707150),(796,32126883466),(797,2199420146695682416687),(801,31316582025),(805,8174478674655277),(806,1163966176610920012795042),(808,8212343525023881),(811,8422353469003431),(818,1182883855498317189200),(820,6633809821015760937),(822,10774465837557287),(824,16386971770940),(825,91813),(826,7261129061244550),(827,33081648827),(829,2273100447004601445543),(830,25592264451172),(831,31871062732),(832,13766483842697),(835,7755225188865158),(836,4293630721249009164),(837,27431622765),(839,8213242650381989),(843,8989020060222626),(844,33618519735),(845,17626477220583),(846,5992632323955214),(854,17626473803980),(855,31452124815),(859,10351841726713381),(864,17484855968296),(866,20080191621641),(867,300138674135202012910626620570),(869,33081627305),(870,16655125669509),(871,25953136281),(876,26267918556703),(877,4293277223831756333),(879,59095248),(880,4295741783590068783),(881,62758051),(882,2536303820020233),(883,6836922118378628),(887,17626477227246),(889,9024747865200287),(890,31871047845),(891,17557085609150),(901,15965241767977),(908,53578405),(909,32801910441),(910,12530075127439),(911,15420865220689),(913,63822508),(914,12804953030294),(915,8670640303840903),(916,31319215759),(921,207625),(924,20493313791503),(925,8319472073996337),(927,16248989605436),(928,34154074795),(929,199439),(932,207631),(933,7367300248048260),(934,211),(935,8317827496835117),(936,153357),(937,1182342260393806694420),(938,10351220562611727),(939,13081710253727),(940,45154860),(941,219935),(942,25546276491),(944,201509),(945,17480554709568),(948,1024624368480483019780),(950,34289602776),(953,185127),(955,31455794733),(958,213805),(959,217901),(960,211759),(963,15966584522793),(966,4511425704497862283),(967,18500448966159),(968,215863),(969,196407),(970,31871060013),(971,7473339381654148),(972,204601),(974,213819),(977,29712021170),(978,67485376),(979,34154073259),(980,208745),(981,14045654598225),(984,201541),(985,10384342939601924),(986,23110638636),(987,208709),(988,215881),(989,211791),(990,217935),(992,25953136304),(993,174927),(994,1182847721010469317140),(995,1182883747329690066463),(996,7516303143849202714),(997,7732335187937758230),(998,201589),(999,8174891275718697),(1000,31858448555),(1003,1912938048735534195343),(1005,220001),(1006,12806295212199),(1007,6732746083607690),(1008,15966584508457),(1009,27432946341),(1010,30118346881),(1012,1792762621681473227908),(1013,21105484262440),(1014,17483255307860),(1015,199463),(1016,16455824414892),(1019,217969),(1020,6838365632402564),(1023,6904022703862214704),(1024,29039080084),(1025,66940575),(1027,13449243309407287),(1028,59087505),(1029,2310120247737570400922),(1030,6696727920795175),(1031,93849),(1032,26268053302831),(1035,605636479971047367548990),(1036,32125832838),(1041,4185192337487710217),(1049,99886),(1051,9024755801348267),(1056,2309720450010488880),(1057,6768205724679711),(1058,12956453648237101),(1059,6692529457093157),(1063,8314800881818126),(1064,2143431994747209719940),(1065,11842745355919),(1066,66684558),(1068,13766353039497),(1069,26349670917),(1071,32140284588),(1072,4617889892542992905),(1073,20081805642249),(1075,6062934520283692),(1076,6872793553617452),(1077,62215845),(1080,34285650585),(1081,22279761463817),(1082,9291426235685385),(1083,7224816578569),(1085,605635974511324186832409),(1086,8988945017814671),(1087,27432143509),(1088,14639438346),(1089,12806293366930),(1090,6554746368580617),(1091,131297),(1092,34406224549),(1095,3910831337905670),(1096,7892866114539551),(1098,15691842144905),(1101,16798200715432),(1102,9295900658642953),(1103,34426713326),(1104,6836922121267857),(1105,20280850541608),(1106,4258728515105497133),(1112,6062590115496492),(1114,4277625690750802074),(1115,8951012525661760),(1116,34274632863),(1119,32124522121),(1120,4006951489216804523),(1121,84613),(1122,16999530722462),(1123,4620498492505027742),(1125,11772274744966),(1126,34288009918),(1128,7191375150090761),(1129,7473408101683332),(1130,26213949583),(1131,26080777350),(1132,31735503530),(1133,66707173),(1134,16867991824941),(1135,29976777773),(1137,17615851421741),(1138,30115186305),(1139,1894259597957144077),(1141,4367733418503521409),(1142,1025201040409753293830),(1143,4042487289214214798),(1144,1025255083605281739782),(1145,35571110916),(1146,31730014922),(1147,26199333828143),(1148,3826349694823768708),(1150,3522359463258633),(1151,9293627412713988),(1153,61972685),(1155,32140283086),(1156,27020857723396),(1157,25140472974),(1160,4006951485856107151),(1163,25950509608),(1172,34410428063),(1185,105119),(1189,15964965992489),(1198,999698563033873587408498207),(1203,45152300),(1219,13288405290661),(1226,6903916944181451290),(1231,1792708966340283141252),(1237,5569589186681886),(1246,2310319818867502617),(1256,59085457),(1262,8985853586402978),(1268,11429480527913),(1274,4293630721252155439),(1280,4041780017594922015),(1283,3609645559735943199),(1293,15418980368950),(1299,17484851773976),(1300,17475182051864),(1301,57750549),(1303,8949360045358632),(1304,8949634923265576),(1309,61971140),(1313,17693833250440),(1319,20217631886863),(1321,21381067406),(1332,34405941313),(1346,63823566),(1357,8310941580283429),(1358,115359),(1359,13449243309403679),(1360,24206461155401),(1361,78472),(1362,115354),(1363,31721549869),(1364,7895482452451898),(1366,34426713278),(1368,14178794135080),(1371,8987845910417575),(1385,8317625658843785),(1390,16386944717372),(1395,10351840516657191),(1398,3897946999360131204),(1407,10351840919839271),(1410,4186813862166998660),(1411,14321487286926),(1412,3398171374514170011696),(1413,7047339814490758),(1414,6836922120737924),(1417,43514104329),(1419,23801450149),(1421,1097585026607238968054920),(1424,30913940105),(1426,17693038444175),(1428,7825802248416918),(1434,160551),(1438,14182015360576),(1441,17626474043563),(1443,16317841236647),(1446,62765227),(1448,4620674419475448994),(1449,17484865920608),(1450,34145368175),(1453,30115168814),(1456,4006810747158736009),(1459,26130203833901),(1466,62757547),(1475,2346201810574659575327),(1476,8248834239844517),(1477,6697905037320841),(1478,4367730937608620168),(1480,8950875102412319),(1481,11974940612931669),(1486,7261750340919872),(1496,2272956331815449743510),(1499,34150121601),(1503,49903282),(1508,4277449768890357914),(1509,4276638048515868810),(1514,4792573091927560),(1515,2995182450250107400),(1520,66945723),(1521,25550483114),(1522,7894098509857338),(1523,34426684063),(1525,31733925933),(1526,62496963),(1528,8315212393372168),(1532,4041992231683391528),(1534,29976774701),(1538,12804953034917),(1539,16455280185509),(1542,34423818917),(1543,8354806125139116),(1556,31729752721),(1557,115393),(1561,4293417964945825288),(1563,213885),(1566,52784793),(1567,16237696440345),(1570,14539958832373279),(1574,10280714513697284),(1575,8174203805159465),(1584,21380014731),(1594,25953123993),(1595,66945695),(1609,53835417),(1611,3825114654411085855),(1612,41755271),(1613,4040791002454978078),(1625,26267918565943),(1630,25550483094),(1631,112799),(1632,211839),(1633,605636407631978352910398),(1635,16317849112744),(1641,15418976698920),(1645,16042560676517),(1649,11565311006345),(1650,31721605165),(1651,12254926890029),(1657,16248978067501),(1658,7224818159113),(1672,125605),(1678,14316511207469),(1680,16386434642598),(1687,1894048284760873481),(1722,122591),(1723,3908425483557385),(1726,16447756389007),(1727,7895342592868391),(1729,10492576661261834),(1741,2189837756013632381605),(1747,46226083),(1751,22279759104525),(1758,12530611211921),(1759,7048439730082438),(1763,15419375165471),(1768,15418974089360),(1771,9023439901849645),(1794,34426704073),(1801,25953917480),(1803,4403726886988241058),(1808,5847829379568165),(1810,62216355),(1811,32810053815),(1812,14320680915601),(1815,8986266843054754),(1817,33077702825),(1818,34426684087),(1832,6555167948570142),(1834,34142502545),(1840,15966583967789),(1841,8316592448919611),(1845,7226434788877),(1851,1922197202041850897028),(1862,112779),(1866,4620003846742122541),(1870,8385584908761133),(1872,33065617046),(1873,14044571664429),(1877,14039202945560),(1886,4295746325535816752),(1887,2310120247737564354731),(1904,133),(1907,13449243309403695),(1914,20081801185801),(1921,23932512403),(1957,4295746327951757392),(1963,32810053831),(1964,49888918),(1965,16248964162108),(1966,11406621544843780),(1967,25550470806),(1968,25550483110),(1969,22279221418505),(1970,2364179410627099641865),(1971,16239823974445),(1972,41757838),(1973,27836912270),(1974,11704338509869),(1975,13904193068171),(1976,213845),(1977,27017948296),(1978,13353362459780),(1979,31871062700),(1980,27836909713),(1983,15420588350048),(1984,17624983233685),(1985,32138435755),(1988,30256763537),(1989,14252096437905),(1990,31858448015),(1991,16315023723140),(1992,7753917499247748),(1993,115408),(1995,4511953608862430379),(1996,27295045803),(1997,30914203279),(1998,26486067365),(2000,203589),(2003,9016003412645413),(2004,8989294401258658),(2005,67233943),(2006,7896234585002028),(2007,207629),(2008,52769425),(2009,201523),(2010,251),(2011,17005177570466),(2012,7258445346254863),(2013,196465),(2014,31856085641),(2015,199467),(2016,14041892052524),(2018,2364610771032135455257),(2022,2364142396675182580260),(2023,67227847),(2024,34426710232),(2025,64054435),(2026,66962140),(2027,16247379041997),(2028,53818516),(2030,26268053304887),(2032,59087561),(2033,6838846670840452),(2036,2273154701721233337481),(2037,595813475054891043260011652),(2038,109210),(2039,13449243309436014),(2040,1792258112351080090756),(2042,33618519730),(2044,128660),(2046,115329),(2050,32132126375),(2051,49888921),(2052,10351428197436934),(2054,34558820544),(2055,17626469597855),(2056,605636479688952568639001),(2057,12528190827145),(2058,12806291783231),(2060,16383207118025),(2062,4187236143350227080),(2064,28507736741),(2065,8530729726726818),(2066,109209),(2068,1182883853432964804127),(2069,2069391371005626440216),(2070,67224280),(2073,4602202692574348450),(2077,17625260331689),(2082,26268053304879),(2084,2272956331818542517910),(2085,34423818921),(2086,1607637500245367379241492),(2087,33612203679),(2089,3500820990655270020),(2091,29712807607),(2092,31726066345),(2093,105114),(2094,23380216818196),(2096,6414433838246543),(2098,15696548432533),(2102,23666968621),(2106,17556546639550),(2107,57767572),(2108,3284682699118762015),(2109,12805490428047),(2110,10915890115400217),(2111,49888915),(2112,15969947823752),(2113,25550470798),(2114,605636407174237379394619),(2116,14321480449681),(2117,14114516705928),(2118,3500750621911618697),(2120,28639315078),(2121,49903274),(2122,16317171196587),(2123,112827),(2124,32138447566),(2126,3735817413582200452),(2127,4600510672747176580),(2129,4617535427817791017),(2130,32126884011),(2131,16655125669525),(2132,7894102416891962),(2137,16243342474285),(2140,16800081865892),(2143,31863166629),(2144,31326309001),(2146,8319617181243044),(2147,49888910),(2148,2292129226040578622),(2150,12393711870980176),(2155,32140282060),(2156,7891764052770328),(2157,7472301448931359),(2160,166665),(2163,31856088719),(2166,43624174596),(2167,6881629444618),(2168,14252096430734),(2169,14934711012484),(2171,14178668060298),(2172,223),(2173,20072003291661),(2174,32122162831),(2176,153),(2177,3356599975378449448),(2179,10351427123695119),(2181,10351839440555526),(2182,9292596612697092),(2184,3500680253165605508),(2185,20218434833935),(2187,10351222039006729),(2190,2346201817042747686455),(2191,10351839440555529),(2192,21),(2193,8671254341561479),(2194,20140715676676),(2196,2003119425784651268),(2198,25953917585),(2200,31316856457),(2201,24471752329),(2202,30914203273),(2205,24471752335),(2206,32125833383),(2211,150281),(2213,15691170269833),(2214,31317904009),(2215,31320527015),(2217,7893139516053535),(2218,4041639275942919704),(2219,18224093612548),(2220,7894514733742144),(2222,3031988538779652126),(2223,4041146698897313823),(2226,33603536538),(2228,27690344069),(2229,2069391583973744081453),(2230,16314620021413),(2231,3357093515296004127),(2232,16455818647724),(2233,50684033),(2234,32123213450),(2235,32123213455),(2236,6633810855836278829),(2237,21244223109),(2238,9024755801114828),(2239,16792699099817),(2240,15691842407049),(2242,15968868061832),(2243,13288005784209),(2250,605636407174237379393055),(2254,4295322396969738382),(2255,7048441742037636),(2256,7049060217328260),(2257,16315023723157),(2260,14252096430607),(2262,16383072345223),(2265,31863169701),(2266,8949634914645544),(2267,5921439236297348),(2268,8177644760814215),(2269,31858448010),(2270,62246604),(2271,31869474987),(2272,34410420905),(2273,571672552747907417949413484),(2274,9327575639805446),(2275,115387),(2276,29173310630),(2277,16311525660298),(2278,48055961),(2279,595841864647958124672128132),(2280,7825802244214951),(2282,16655125669531),(2283,10877042234505),(2285,4583551044637720095),(2287,16451784221320),(2288,11911330875537),(2289,8811378329097355),(2295,15416273437233),(2298,15489718362759),(2303,8672152132096649),(2305,7519155002404807706),(2307,105147),(2309,11497396838026),(2311,16247378778769),(2312,62246572),(2313,7189177196372504),(2314,181551828593705916391803613623318),(2315,31733162189),(2316,13378874288141869),(2321,7190826472210463),(2322,4582421288110028319),(2323,31720821393),(2326,12428894231633968),(2328,7191381596742208),(2329,11976244269723733),(2332,31998188233),(2333,15764327850157),(2334,28368792755),(2339,13449243309431870),(2340,6849948453312692796),(2341,17625264271561),(2344,53835412),(2345,16037454368400),(2346,2253678104809418547208),(2348,130785),(2349,3104080842330758188),(2350,11832781199391),(2357,33737496747),(2361,78469),(2362,17273598334602),(2365,9293627406424585),(2366,19661703626254),(2367,25009673871),(2368,18224102017540),(2370,8178604278108836),(2371,31455794831),(2374,16386830994574),(2377,7894516610652185),(2378,4617889892538796553),(2379,6062590115480108),(2380,5378642594998538279),(2385,16180409634984),(2386,16317982808109),(2388,16040144767620),(2389,31316856463),(2390,34556714175),(2392,67230437),(2393,49901215),(2394,81561),(2398,2236278240056151723170),(2401,5443132182185135118),(2403,5992631518648840),(2407,8174058293451307),(2409,49901219),(2410,14320680915592),(2412,14114511200901),(2413,7226149641728657),(2415,34424344777),(2416,4256187252598905352),(2417,2153160793249573589142),(2418,34289586857),(2422,923636670851837070340),(2424,20217633197577),(2425,32946117292),(2426,10382554892604422),(2428,13217236532761),(2429,3284683118814965783),(2431,3825115066727946265),(2432,3717028675669481497),(2434,9024751760134311),(2441,15416288657452)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28683,get4 s28683 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28683 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bf86fa0ac824209d907e41e81e236c903640f90427b88fee3ad82fa05c817682d82da4ce8a4a07e9ed63139322278898277080de4699eea29882a625c89068d68cf21ea947630687fe33388821d847030de82ea10cc2760a7907e41e81e21c797c238893ba4bf92de1e293221bc92a604a9f890decad20a7c29e078812e3c48f050bac1e21c3a5a60ba429f0958a5e0c7829d0bac1e207d812e1c382c265ea0ae5f18eea0ba429f26080de0788d2a04b829e0de9dc24078eea48d925e48fa08a4108fb65508b7249292462448a7a82d8a024939d1a2909fd50dec1e20a781f61c38d9e0b0997a82b97c641482eb09b82ea4cf429f8e6904d095c1e21c78e221e141e3615825607892864bb425707892f20788bd5091e37a09541e31fa93420de87ea2568dfa0a781e23c987020978d1a4a189821b5824609d882e0378ef240889d64a9922e382903640e83627b88f2210c972627684351c0c276709878637c9049078d25237c81e1182dc6e8999941162c2ba441437b1fa928a1fa932e0a787ea25693461c08eea35c8d1a260824641e92de20b80de36c8ef229889d640d903a4a98f3a7b8986e3c8858a0d8a0b25c984fa3068c2a30985ae1128dae7db860a19b8cf20de92fe33ba57937ec7ea0a79345256cad21fac95a4a187ea4cc495b1fa895a4a347eb3ee8dfa2569082260a56a42181e22779dc24a18d1a29780de4be86ee7eea10a40d9ee21fa8ef24b647eb3d5890687c9c26382922e4a7836210c9726582a50a91e87e9078c7120789c263bc9065421d286492508326090822778d1a37e8a5e037908649c86ee7eea10a40d89062449ee249f928229e82da21d81fa8265087903927d420e20248a4fbb3ee92860a793353eec95a0a79291256c31e2568f078809259256c98203789ce29689520928a7e0a7895a3c1a40e880923e4979fba35d82b2346a05240d880a8ca87de244886e241868a493495b37e89593c1e202492495b880925d0a7c29e4bc829e38897ce4a28ad25f08e225f3a2024b7895a4c88e0a0ed8636032837e04a98b63eea27a89d9865256d2de41e907e3888d22280823e717a60a4a981aa4ce86360df81766b8429f0a78e225f38bd50a7ce225f3a2023d68e0e3c18e2288089825f380de420926a256927a382a38218d80ca0a7495b41690563888d2208f9c0a71792622ed895a4a050830c78f073838a5e388a2025f392361e48e0a8e085660df8f06491891631186064924f07413905248a8e222809c5e98281aa7dc9af1382d22e1e44cf771b98d20fb9b752f5cf0688092392b4e202495446f2b48489095e50a2f5846d03cc0f209548838c28e3638290a110ccbda2f38d563528d4636a85f217aa17291e8b1a33d84322089616382888141dc5f207a85e91faca021fa506b3498a02925504b41292551b9c6e61bb86f6598504b4bc8ef24b746ff3d094de3d0966e1bf96c9403c3be629500b6ff9e0e0fb99993c9c6e63c986ee59b470340287021c194b9402e3b6548500337d972d3fecdf65bf4ff7388a01d3f3c31e4e44f934968f124d041e729e89320794f5b3c492593d0cf4253386f25984f431ba99353cdddca1969d213c9c7021b947f323d88fa1fc8f4d041c10607181d6249a2d10eec3ba3c9a52a7b243bb3c998a60ee98d13c9d91a94a9bb13c5c9d625d41e31c481e20b64f130c7928d3c1c31e49b4ef383e87023c9900d3bad1aa42a4e7b970990511bc4fa142846e30b402300b8021380ce025c04e5f3838e025494e4316f870e7b097c64c39725382c07a01d85f1379cb062c48c665f64de3191897a17a4dab0d19fa534fcd467f4491755089162f0a459347cc7a7644ceb6189a821019acd1facd261fa4ccb2449431331c90671442af1cb82ad107d5f657ca47257b42af0ab841e1a447a337987a132ec41234741ef28d81ed14ac05214a4b3f02b8ce9258c40e2cf42a340082a107bc96207b4cb337d8cc931fc3de6974c536cda041015c3de0154c0733ba0463594c03836a3966724bef16485961564bab380973100dc03675c4b9f37c80352b6c3aa1854abb0c6950d257c3222574aa33cc8e61145c6ca14543b37b483b28634a1349683264c549a70c993ed261cd0a825495f0c9935d256c576255c912314908122ec636851466b0ac8669216cd0634c48270c99375202c9522988f911e8e14a39289c241b478f29e82b6515466b1bc86691cac72a3b147770f198d1096cd2a09686211cace0638493490fac85a0fa46d7298810d184dd42888816d179c6e272845cf2a190f5146d61a7ac45171be86f652b450f59e916d115c14a87b43eb0faa23a5b943eb42183e9107e2ee84143eb1b594c50f4c31a4a443b309a87390cadf768bc42cb48e831a49b41cf0c694d9058ce66886401700d8015047d66a18f40732fb838d00dc07200d816204781b610583b1047c2ca073807200d8162394811e4a599a5047c2ca5db8d22047a5628be860604782ca01c816200d8e52050a5e6163850d) (ReplayFast.packedGroup 6 0x25999264b0962a93991f1156c19a90393a9107c80a06642fb35e8d1a10742b33ad824a0ac82fa2308f95107c24a0aca4061a241af88093a5066c19a4ac819a1fa95de06b947e0ada0b657841af5758d7a0a889ce296895229f8eb21bea2de0ac841e2a9a32a3e9899a06b8a1a62282fa21ba352579441f044913244b82a2241891207295e23eb95e5066c7ea0a889ce2968eb2346819a4b38d724ad855a520870640b891257c841e1c795f5156c7ea06695ee2fb855a045a11657c419b34687ea0a889ce2968eb27ee86ee40d90428429ee23ad8906244885a41790624b092c64af9ed605ca4fa0669265216c2a2770885a588914e58a9f6207993ae2fba601216c2a22738a5a259885a614961e47c93aa0c7948e2fba111216cc3a1ffc2da9199ef11fac7ea1ff82a22968eb25508fa666092ae3ac90224ac47eb21682a22738a5a3ac95421fa8fa9216c2a22968eb25508fa61ff92ae6608eb282292b51ffc2a22968eb25508fa666092ce1ff812e216888236ca08a520488304b82a292e9479216c2a23aca40e3e0a30e15980fe7e089151ffd2ce0a88a5a3ac95423e999823dd87fe216888254f9479220d47e88086f9216ceb236c902251f47ff3ac87fe8229022575880b90395e11ffc2a256f825e285a4b6863473b45882a11bee0f20a846d70c782a30a886d661580e51b5c6d60a886fa404a2020c693a91bec6fa88092311bec31a1b5c2a229ba20265fa52e404948d173ddc264c826a07d9fe10a8e2020a880e68a9949a0ada0b64b393b61b5873a57e869e7bf8c3a8f79d690a8c2a252682b698942a34b29dc288093b61ce95fa4b38d76260810e27589523ac8a8a09082b20a8964e1be87fe57a85ce7ee9036410880a3ad886e0be8172232885a58f473b90396311b5e5260ad80e6456915e3ac878a77088a682d810e4b39fc626a89c209a961a0c086d657a82da2cb9ede07e8f6a220964e1ce99663bc847640d80fe3019ee233c8f15220c88203948a764c98c246b42a33ac8e220a893b64b29c6a1e4859657a8f6a03f86360df860a71b80ca7d6a6090a8d7c238882265518a0a43887928c082a1220e56a4ed82b61d3915a45785a24019dc282d95ea7f19efe30e86321cb9de21a795f91ffd3b697c898204393b60908a863ac87fe57e82b235e86fa3daa08a40d90423ad82fa05c81764b2963e4b3880a21b9dc2216e1e23cb96311ffc9824ed810e27592ce2988f6a36c90361fadee239047bb33c8da6234478b64ca1211d8c982043c0de1d89646404810d1d8c762037878a5259156454a5b6043478b880992d1d8d3b297f82b682d810d1c7c9b661445af15985ae19b471b66683c272747031c09d8a7658c8276647031c08ca63239d9d1c0cd1e763466f7a58c9e32d9ea516bcc923309e9d164c59266884de6b7459313584d266c455f21e88b111cc56e4f644331379da10a9c27e61f84b215742477a884de794423b1778395078c1e21648246896872272a82da1c492860a991422cb99321c69dc208e98c20619ede26a89be270847210ca44e7198c2d10cc1c672a9b7a6df8c567c58d6631b8c990dec9de86642a72be833a2c589f1091c43216b9856260979a09181e21648792388878210ca20216b86ba37c82da615979e50e9dc204386d608681fa543866e5c782426d391f60de96965de903640f8c4e1588f3a7b88fee5e28f160628cf207489061c095aa0d882a51c0c576334466f54382425c782b235c8a860de969640d90422028eb690a443310c824716b9856903979a078a2021648f8290385ae1e48e2237c985650e866e09196ee5a58ef256a42479138362091466f90398565e745af1c0a20216b866d1c0c70210cc1e216487820b69b4e1e48e2229e81e682d82ea7468a422928a4e770898210c82391c0c5ae903a20219bd43e0c7951116bc1e216482da6d387923888df219ba2027708982086870216b89de0c7951643c94da52ca08a4108fb6866890624481d2062950516bd4424d990ae04393ce2738db24108fb616ba1991c0c1e20b6821a2609dc219b85921e09b4e1e48e2229e81e682d82ea7468a422928a4e012843391d87d651d8c267db8c2687c9b4e1d284327cb885a3fc85d689187b919bc1e216487821ae9b4e1e48e2237ca12e9038f8229da20219b93665458d722778a5e52c94ca0438c4e3468ef2254a022864902e51a87de33194fd19bca5e07882da164831e770821a5108d724f990ae0438d1a273902e16bc90673b8cc910cd796142437b5a58db2543427b355a5c5079c27a07942eb1e79ef201142a717a85ae13e844a19b429f3d5932d095c79e01188ea22941e361581e204b829e4a3829e078812e4a28e0e0a781e204b928a0a78256078812e49f4257095829e29e81e204b8eea2978d2a415926a4a4a1f207d82ea49ca08a4108fb6550927a82d9d1a7708a021ad8a428e7429f0a7882e078829e37c9c690a7c29e0a993410bad7c20ba42a70a7932e0a792de0de84324d18702)) (q (ReplayFast.packedGroup 6 0x324d8f123981d357c48e4294d2f1238ead347c48e8e54d17123916926dc48e26d4d0f123a2e133dc48e42f4cd31238fe1331c48e70b4cb791380c92e5c48e2e54c9b12390f9320c48e93a4c57123a4d530fc48e93f4c131238c1130ee4760324c371238fa130cc48e8a64c2b1239809309c48e8524c07123a2e92fbc48e8bb4bd71238e392f4c48e3574bcb1239f392eac48e7cc4b4730980c913dc4f603244f313c80c913ac4ea03244ef13b80c90d8c36203243771238375166c48e166459f123859d11ec48e11e45a312385a1121c48e12144831238481142c50a0324b2730a80c90dcc37203244fb13e80c9163c58e032446b11a80c92c8ca6a3594b1b71c994678699ea7884b1305382e516fc5be17a4b078ce89fe1409aaa78784de79d4af779e9d1612c9e212b4c9a226f89ba5d844c33f784c1283cb9e79a46f73028915189cd2a27c8625173c5ce1bda08a2839329173d1ee90c402700985cd1e2c0261e24aa7009a1392a8c0263014613009861105bc02605b4a8b0098dcd111c0261114a870098d8d242c0262424a830098d0d29ac0267db4a67009a119062c0260624a4b0099619286c02684f4a170099719087c02608749f30098ff1279c02681142d300982d1278c0267f149df009a065263c02626342130098211276c02634b499b0099f51264c0267c847530098751259c0267ba495b0098fd1245c0262c9404b00980491b5c6d67439a4a1349b9d235c5d61a148d31379bc26dc83d662848cb13588ca64e83be63248cb0fb83c271848c323084d661783ee69f48c360d99c20f599d122ec3da67048a70fc83c667f488322083f271048836d983da6ee46c33a786c213584de678487b402887a0fc83f6650487b7e69bc51ffdd4a1ff9d95216dd9675984de695480b37591b51ffc3da71147a707887a51fad6d625596591e9d9ca032479f13584de67447978ba810d1dbc8022f74517145a44a53e45830c885811d8d73a5cf890e5d5451b00985191b6c6da3838ba91ceccf61ce83d6403473b65083c26f1471f1a88f591c1c0269088c322c58bf25a846fb81594491b7db9a1349a451b6d0025ca46d71b584a27d346d76f884ae67c46c71b19be267c84de70146c71b18b4679a46c713584d26b546c36fd84d26b0468b3079511182c81231f45c70338aa218f45773fe96f9156c41a1864507397831e51445034c989124cb44ff72d9a3e1319cfd12ac57a1b78ffe262449f0d0833a6d3a0da032449313f8492032441f2baa1310c4c0260d0a0a50bac026281811257642a31349b91088c02655282da0889ee9095e17244d8d9a0dd404729a891e36f404372f9da61509d81009c02601082ea01191f5009c04200982ea0c988d5009c0420ba8026470423f08f876a1dc9de108fdd6a1d99d49009c0420ba8b122bd81e230d802610785960dd82a1011c042011892a2998e1e2b04043010a202414404308f8a6e7ea823e29b80462a480420ada12e1e54043010899241c423f010a2022a09071010c1e2010841e6158b122c684aa08f8d92379859e3ba8bda8278a7a253423f078804210798561e98b122c68b222c18af63488e2230c859e08f85020c487223fd919a1278256345829e4759ea112ad85688084aa010841e61581e20118a921e78b122bd82b663b879629e8c3e0a8a30280e8de5010d7c20104503615a20212adb8e41640430788b120108eea1208712849441f0788b12010841e12081ad127c0462a482b61e583121c888ea466441f0788b122bd8c310a8cb12010848204341af1278502032419b1db8b9d043c50612a80c903fc0fe52a96721b8966503fc0fe1b6970d03fd4e21b794d5039c6c61b094bd032e2020a8819a03293be0c794a20ada0b658e40cb0a880ca03983260c8841d032c2a263b873a03f90d203240ff43382a1032ce221e4856671a98ee5f092ce0a889820438a5a2548eb216580fe032a29e06b831e51f88ba51e41af3889c6a1e48596260810e25482a229692ce5f098ee15980ca2ed9dc23ac939625593ae7178f2e4ea40cb03f82a23ac9f9e70280ca0c7939e97d939a4e593a655089161588fa631192ba4eb40cb03f8eb24d4947e51e948a18d837e0328609066c76288082a206680e60c981ae107d3520ada0b64ea41af06680e60c882a1066c7ea107819a0a8831e06b419b156987a066455b89092ce10782a21568cf282e8f7e0c7998236c9395156c19a34a8a0238d8daa35980fe2ed8bd22f29136171841e0a88eb21b590922c99232770939615d93aa255893282d887a4eb81927ba441f066812e499819a04b841e40d90427b88fb63ac82a22dc89ce296891252387fe524441f066841e04b8eb28229482903948d107c19a04b9479066ceb2066841e346855a3e999821a292ce54f9dce7f786fa31295c91bec9e651e468b4b3841e3ac855a3e9998277392ad156c19a90392c23ac82a2156831e2dc819a244948e2799629156c19a1fa855a3ac82a22dc89121a2a40e587468b) (ReplayFast.packedGroup 6 0x12b9a11002c6fe10284221c781e2002800e62e98aa12b9839003c05600286fe10883b61c7877e15098e660f8602638874e00385e217598fa63686523f58cd9003c60209f9872036863e018800e08045432e1805600286fe10883b61df81e215084ae0e2d94618085360e28ede3cc874e1904543015800a1bf84220ed877e2e1874e613860214d8f81015c00a1bf84221c781e21c29929002c6e61bf83b61c7877e078800a1508056192879673688d7204962687088711e5c1e22269cde2058c7e4068cca73a464b12b9dd214d99ea31f9dd6205889a7764057150800a1b986fe165871e1df864a0159a69192c00a1c79a29015da6e195853667a9a722269a7601592d223599b9150c00a1bf840a1c781e27159c0e12b99fd002c6e61bf840a0ed871e0a2800a01490ee192854271d9c12226813a71e91e644e45430a290ee078874e12b9c162269c1a1509139192c6fe0ed828a00280521d3809603385433988f32192400b0788cca0024467025874e036400b0a286e61bf840a0ed871e1df800a68c9a4667d854e0cb99ea3b78ee268d8f32399889a44e8aa5002c28a1bf840a0ed877e1d384660029a020479a85002c6e61bf840a0ed877e00244671d39a1a6ad811f02580db2ef8602047400b0788eb22f8828a1e59a0619585420029a0a2268c8e683400b20496260178f5e3db9f7e39a846600280d91e5c28a1d3853e0cb99ea3b78ee23cc8e6644e8aa622687966a94aa71d39aaa1e5c60218f46e78d986e51c2d8de12b98451b9c6fe102842210983b61c7877e07886e60a9870a1e584b21379a2a0a2983d1e5c796774828a65147971e59c56777992a734853667a90fe77547970a297aa638470b1e5870a3ee9de11e5ddf60a2996d1c2c1e21d387960a2870a63d8536632479773984ae69f470b0a2999663286022e18f811b9c2da1bf840a1df90621c7877e2358e221df871e07887961c2a16654e86e63c996c91c2c5d638a86fe16581e21c7877e10887091e5ca9e1bf85961c7833a1df81e24618b0683fa18e8038aa61e59d562519ac24009e492c1c1e20b6877e1c7a1261bf842216585d62a7870b5519d568e146ff1c7833a1df81e21678bca88098563fe918641289e22ba9476859a1260b685d61bf8b067559cc64f0935e1c28e2250246ff1bf828255b86152c1c31e1a29cc6536471f1df81e21c785963d18c291c7ceba85f962e1df81e2167842610882da418905e55182da175977e4148c123098c3e8548b0627f8f421c78ce1414ca6e4149549418c5d6185505f0ce8d2e0d98a493aed05a0784a4b7af8eba292505b29ea0b6414e12e0af8479413c906140883e0a740f793980f53cacbfe3ca504b461837522ecbfe36648a7392998d220c88222984d212b8fe20f69b59229c8c222988b9410c8860464f470b082e60b685d63d1502377883da7205017235a0ed2c3c4862bb8b0e09540f703d8a99403de56655900b1019de1400c4ae7494fff0b6a0b601d89653fecff60b64a9b29e8a993fdcb6e02083753fcd8f212b9859325cc9668f84de74b4c9712c84ae6b2479f1e79ecd0a8cc9696782a13f8db8268a84d27344f1b29b8a8e84b8f1a0434fd36b49e621349c013eec28a6554f1b0b98a421e94dff60897ee134980533bc8de0784c5730491821e948d31379841125c496695479f1e79a7e1349bc1232c4b269f48c368a84a267447a73048c563c684791bac6ea4f442a30a89a3d164c59242744330788c361e9403700d843269846eb23088ca23442b31ba8a7e3469fba8ca82b24104b1f052852d2b4cb1e33b49b326c8ad1189e5a61894b2336a8b2112acdfe12a46e719386e53c9c5f63c94df786284912efc3da2ef45cf37d85cd3ebc52247346f70d086f511fc47e0784caf32b81e1120c4820784fa383684f92a6c9660b941a306881e10e6c39a2a64cc736a8cc5142d9ca142469728a86953e5c3c662f4f8345183893dfd93a12c98dd0bbc09e0c4402320f80220bb4cef2638ced3ddc22e08680493dac21a08b83113d6c42e06d85a51bdcb921bd47af3098e4107cc1f214a45132d787ad010c512010499b2668ded3d5c3269094f3b89298993cbc1e26e84f2338397093c4c89e4054f0707189fd3bce4465d24eeb4db83265464eb753383264d642fb25794dd092cd1a09290360be90393accb6e3ca4eaf0ce89e1332cb6e0eb4703279814119bc59630a45af1c085ae32a866d267c5e21769e051f7c3d670d4797492819633242fb26787de0be40cb8f080c9123c48e1e5425712382550abc48e0ab43af12383ad1c1c48e1c14e9f1239c49300c48e3004e5f83d80c9078c1e203247a312387a1392c48e908445b12384592f9c48e2f9481f123881d391c48e41b4e43123968511fc48e11f4e3b123a29532bc48e32b41a312381a12eec48e2ee4e371239efd382c48e39142331238231242c90a0324dfb8bf80c9379c48e5e4452f123852d373c48e5c44daf1238e49367c48e75f4d9b1239eed364d1b2))) (q (q (ReplayFast.packedGroup 6 0x82d9305067ca4628a8b3606744872bb8485155de121379a81140c32614045431509c8e0f09969150c3f63e544d76f99b6a0f79895036c0da15084de13599d9150d08e6f2410b0429ed912ddbfe6dd83de62943db0f68406620411f150811e12d84de734411f68a84b204745437399a7e12b9de1134d9061f79d3d09fc27e12f84c613497f514dcdf6138cc0a2fc849110cd25a10c925e1389242140925648d898a40f8f7a29b924a36fa0b67f0891e0ad9246493861e48a44e349681e210c925e48d84e2173923d138e40e4924433421a4b23cb923615b8432138924261584e2490925a14d86a25f0923d14dc4e20649241138c74e168443348a8a9648d925a14d923e1bc844e1a8866a3cf8efe10c92420c89d5a72c98164958a6e3154433496923e1a892361138c1e138834a10c8fa114dc5365f0924114dd22a4968e1249686a675c8e1e86c45030c8a202421922913fca42221896512ed85636e882d128ca42552449719697050e2cb62331410b04284ae3f842830e29b8a134828109fc27e12f446713f84ae1269d650e2c88e12b82810dec37a12984ae6cf437b6d184d26ce429f68f84966a442832239a3212899d909fd7de12e97d1095dd3a087c6de12b84a267b41930028015018d5b21a89581015c7820028785003cfa2002c00a003810e1df800a0158e22003821e615859688081e22378e9e0848b2e0b689b682d82ba064828201896a624888fa7bc80860624193237a0b60af8a3629089b60b68b2e3928e0a3a782560a781920e2827e3f39471064c8de29e89b63928e0a3a7a14e0de99ce11980625aa8922064a0327bc8a82378446780a86525cc429f0b68b2e0708ffe01d80ee26091a5095e0b60af82560e282a20a7946288186a2223438b28d8a426638b5696c861a189425782d8a3629082da0de86a20e2a20609f8b5635282550e2cb2e06d81c23ff88fa68e80ee554437b0e9888e5178e164f4998e355a02634f421308481e10a7c27e89a8881087c1e20439286237400f1df81e20d0800e34b9dc2292400f078821e38880566158596880800a1df81e241681a237f80da0a7837a06f85920bd946a5f5800d0ded05a06880da0a781ca30f8d5e1ba9ec2517429f30481b607087f2164845a1b082f63f488c615594b5003c00e1ba8be6186427f0a8929609f83f21288fe109fc27e12b810a101983509fcfe21019885087cc36084e40e23741a31a29d560c78e3503dc9e610f405738a8055018dd1e6ad84a66fb4057068806201581e2167800a1df905a849a0b60af8a7a65f8a4e0878e9e39280f6084a1520e1888e3d08996483891a09f421f07880624168a7a65f877e84981a2015859e3a780f63e4a1520e196ce40a90263ed8fee0788e9e29ea0b60af82da416800a1598df22f68e2228082a20878906323827e74e421f29e8c1a68e96122dc8cce2268fda8dc821d068c0620158c1a078859e1df856637c81a20a78e9e84982da82d82be4a1838a38880f23e4a15229796ce40a90263ed8fee0de9542333942e31393c90e2c77e01581e23a780624a1a0b60af81a2002859e38882130b6a1260a0888e0e180f30848a0a03c43878b58f910a7c90601880560b68b2e29e88aa2da80862b1427f3928bf2483887636342032689ead068c1e24168061042c8c269a406333b8057078859e002877e0438c1201580623c6905a0b6894625389fe1f98c3e2f4a12e2bb8a76280a0ca0428bda218410b05283420428a4a8eb40db6fa9ab21349e25018c1e2002810e3098c0a015859e1df8f1a41682da5df894e3888c6634985de3654057078800a0438c121b080562fb845a389905a0a7960e140405700281e21b0810e3c6905a068904d003c79e67983f210198364a584de628400b078871e1bf842200280560038f7e64a400f078871e1bf84221df800a015800e63d98e2137983d003c00e078842210280622e183b60e281e212c84ae617406363298ba12c98a9015c77e1c786fe002840a0ed81e201580da12c84ae0809a16078a1661d38061080c4ae23240db015800a07880da047dde212d9a69036c00a078871e015877e1bf800e10283b60369c8212d9a01036c28a03681e1015c77e1c786fe002800e10283b61d380567349c1273c828a0474057078800a1c7805673984de68a4057078800a1c7877e1bf800e0ed828a01580db119a165015c1e2002871e1bf840a70884de67d400f102842210983b60788af600380563259cfd015c74e0159dde0189c7d015c1e21d384b27828062726400f665995212c98f1002c6fe10884261c781e2002800e3fc9951003c00e00286fe10983b61c7877e0788096015805203684ae7779e220a2860214da38a03340db01480961d39d16738828a18085c5015c00a1bf84261c7805668f406314d8061015c00a1bf84261df9aae1bf800e00286e610884261c7877e14d8055018c0960a2860218f966a0e140575518a7a4059a7a6a48656442400f00286fe10284261c781e271f9c1e) (ReplayFast.packedGroup 6 0x6888115080c2021318395080dad23249ac9045c012041840e002878214d800e078832a3098c3e045825e0808db64fa84de34442033708c75045c1e214d832a11e814e0b981067f6905a810800e4148c3e309a2020048c3208081160e181a20b3818e7924203078853611e90524168c3e3098eee002801220881d224f8202946432b14d800a1e08106004807a19c85ee08687120788c1230c800e150905a414832a3018a66012a3ae03e80aa240894216b432b004810601e8536002878288086760daa12e1f68a56078905241686727f6800e1c3871619e87121038c321ae854237c84760689fea2c889162728a026908c461168906110832a8668fa63ec99823fba48e8bc847215b831e52f432b119832a254979e5bb950e5a58d1a814856e32c8806761432b54697b20ca96ad119d5025a297820cacdb215b8329110d79a5e8998634696f1041c00a0038509004c00e002850a0028012119878207885360718c3e1c4814a1208aee11085ca0418bda0dd4443078844241245cb1728466615800a075893e1e081e214d81c630f870e1c4a2023518d560b68e9a8308315172c00a1e0853611981c60788c3e19da0b5119c00a078800e176954e0a2846617245db5518431119c28a1768466131985d176c4ca23445cb39e9849004c536078905a14d81e2414800a14d878217281c6078800e5538cae176904e0048623880843d176c00a14d878217281e23048cae3c145cb0788c3e1c38bd514dc00a00381ad119d9120a29d490e5dd6a7958c92798400f0028cee82d82c207882be3008782461849e2a68ffa0ad800e388874a34a83950a7c4660a744e38109fc2191400f339800d111cca63309d69003c00e0788446138a0b633b44e32938a362908a2e19f8d9d123cd863204447002850910fc28a10c4437062893d0f6c82654743172a488d90bec48a31ca0e90b3c90622b904d09acf1e14a419762783f20f6418f2898a7a27f41030258f6697840f70be94d5032ceea53b403f92c803e0ce83660d88a1a0328c2618a818e06181960128eae375899e4a1a5ca05088de24f8e3e2f399b674a914a0669d45032c3620ce8d221cb82ce32691721a483161768c0a26a8aa100fc03e16384e2032834203d872645c868217289e503de50e111403f10d803e3028c5a188403f10d80f600f848e040826a0658621040c01a040903210f8cf6043448f009803f00f8e9e123426b18980f710d83422f48c06309802a007872e45c971609a85ca03d4437138850a3828e4a3668e9e285920e10d80ea040819609a444718a8d2216385364a184e286b8cfe8dea5622028446942462b0d8833a0d98c26189426b40c873209a8959189c2b62b78a89188c58e10783ae043460334a8621173c5ce13384c679a45cf6b584ca6a8416b05a958d171cd8638b44fb3bc94e9125c86a95242ff29b8a8e84b82e62908a4e02e80be4618a6e84b953a0b98a4202e8b2e12789668fa82fe07180b602c80ae29b9f128808a8e92c89fa44387427fe89c634a8d461108fc21d5959e5689386562959255ca36a4de42ff02e849e29b82e62598a8e84b8a4229380be0bf8b2e8fa82da4049f1254e9d1a88090b2175a4b21d08c6e18987560fa850e7479e2a1259dc50bfca6e746a12e1228afe2bb8a8e0b98a4229380ba02f84f27c482fe32d8bdd0bfca6e84b82da2a382e62908a4e02e80be74685d65a684f22cb849e259a3ea54e9f1292c89fa1d082fe0fa89f234a8629135c6ba26586bd0bfdd7a0bf876a1439e8632a9e7d0bfde2632a9e2102fc4fa7cb850902ed01277080ba2be833a0d08b1630b810d02eca6e1639d1a84b82da02f84f613a85e20dc85d692c8dbe07081be29b82e62938b2e259a3ea31b8c1636f8a4254e901244387422a38aae29a9fea02e816e24583ea2df84d67749e266a19cf26519b1671c83d60bf44d70fa8c6e1d084d617185ce1d9850d173de863699e89171c7665d344d731b9dfe77e9df636996a902fca6e7c4858e746a12e02f8aea2bb8af2122810e6638b6685c910e36f8aae71340bf44380be0709f2502fca6e7c4a12e746953a0b982ba16380be3528bde92c8afe2c087421d4a17102fca6e2cb82e6259a3ea1638a4254e9d1a84b90122a385c692c89fa1d080ba18983ea135956256b40bb02f80ba594a3a1171cb2e29b82e6259a3ea290953a746a12e173810e5a685c5173cb2e29b82e6259a3ea290953a746a12e404a1ae171df122a3a4b227e8dbe1d081be17183ea27c8d2a8248625171dbee79f9ab665c85ba6cb42830a0888d167dd12639881274545430ce834212444d715084d50c2cb52025820d0acc2da089859e6e8424b092830a0ac92750c2d53a092c59e6e885c60c293122738a5a2549ba249d92ea09292f664993050c2c59e49d830a0acc2b24c145c781280dd0c2d01e6e842b33b18a6e27e8ab6241830a4c2931a4c58d727f093021f88f8e4b5424b4c68d7a3b186ee346902e2419fba29f82b20929309167c2b6)) (q (ReplayFast.packedGroup 6 0x96c0726c8982660880d21569c8202e9bda6a583c20969e628898ee2399828312c90e9096c0ba6f6982660880d21569c820f0810e6a580726c88e822b8a4b22008a0e93d8d4a3969e66081cec277a4103026855247640bb608982602e8b6232e810272040bb0a082066a580ba655805201c9b22024a2426d4808209680d279583920409c8210283761049e3a11780d6200848229c8896907445f04d8969104c05204d881225aa4f50e4c0726c880ba655825a6a58b7a78e881293d8e5a3d89ec50a0de6202e99566a580726c8828272081021548b7a2d89e3a1829e550a0de6202e99566a580d201c9b22102962e1049d0279595ba79a800a1668269081e2426d48082034841e31b8102720840a2e9837607885d655b8dd60bf8a0d040c0ba655825a6a580d201c9b2204084ea0a09d01040da9602e995601480726c880928909b52020825a0348376178842679985d67789e5676c88d62e18b3217f8cde78e83920408ed62008f9a33e864502ec45e08188be01c9b226a5813609680d20709e4a1329c821339e62108841e2448e3a55981e202e445f01c9b226a5813609680d20709e4a1329c821339e62108853a1529d0278984ea309845a1c58599081c0726c884ca720809a0969a9604d80d20608e8e3a288ee081838e2b58b867958b6230c912a1179d01133c09a15491e1132c0d2070842210484c745f8ce1096c2da03484ca07884ce74084c665581c20ed80726c89826138841214485d672095a6778853a59d863a18b93ce096965d138c0d213199560709e4a7958c8e798917e40844cb03484c665581c279283b66a580721329b21133c0d213199560709e4a0ed9a9601c9b2213a84cb30c8bca7959cd678e44c74029e560ed8412111c65e72044132d898226098619034c0d214244038949c810e0c28a8ab80cd079d21239640d375a81e672080d2057c3ca77840d301c9b2275a815e79885328898fde3c283960348c3208f8585079c1e66a580726c89d6a0579e62327839679284122d883822008852655904a37241e70579e6275a83b6327839679283822149de20fe9955057c50a0579c8206b8ba680296428ef415f1428072071815e01c8c22074415f7959d6a01c9b225278ee23a485220269a9604d8fae05e88be0bd9e2631b8dd632f9e69034c1c601cc0d275a81e606e995606b815e111877a23c964a2fb88ea8028b7e7959e2672084021d780961478071111c1e606e99566a58052034850a75a98226099e620e58cba72084b20f380961498ed1057c1e603481ae75a9e6a0579e6a23c8e75079c0d211181e631084e214241e7034848e0039e4a079823e1d8985213141e711180d27929d6a15081e61328cc279544cb86081d5111c0d2123800e7929d6a32784467989e5613294762f6a1fa778823e72083ca56344cb7c99e4a034848e003947608f84c79189749034c1be034848f2b08a0d034c48e0349bda6a581be79281b665584c60029e5616688160fd8d8a1ed8ec9131c48e0349bda06d99566a580529559c8202583c23529de2799a21a8a390c5123c0d26f6848e06d99566a5805206f83b61638bee30f9e623388e527209de20258b8a8868e563f78d6e88b9e2617f867276c40d31239a9606f9e4a06d995658b84ea6be9c822f480962bb80d278e8bca1098ce1034c4b2014880e0348e5a3d89ec67958426412448f6a59d0204e810e06f9e4a06d995660898261238802203881678e9e560228b7a32e842660383767209e6219785b1123da96740813a04381b6655805206f9822609848e131885e32e9c8212c809647980d1131c1be043808a2de8b2e1f688b238c44b30a29de1123c10e1239e3a4818fc5123da96740813a043a1de0b68b4a1789e65120c80220487d278e447f0f38402720a55679544630038791094c2525d7401f007847d00ecb9e1a68039007d76e00491ca120850a118913e1238c0e35f801e1c084af6068375118d76e4728012120850a3488dda3028bba5ad8c061eb8b9600a813219c94367fa84ae37399a62f28b6215a837e288885a62b99fa711846270e44af4728701120cd221668e461eb8dda30286727fa870111fc1ae0438106166447b50394e511dc6721b48eed11cca124d0446728b8a420b087a5110c08695443170c5832b74c84de692431712b84b26b54197065989e0c597ae62343170fd90450a0c9ae39b852909cd99e7a49eaa6b588d672942031019ea9069c1360198f39054c58e078955e02ea18e5598322516414f30d8281045c31606940371738035041c4260504013004976d00ece1a5f2401337c9f6a556400f003800a1428012078810638e8aee00e8536120a202671403b041801214d800a00385420789856880850a30c807a38e8aea2bb8b2a08087821208be611f802a00e8152052814e3408ffe09c81d20b988023a6a1e2213882a28781a22718dd2318811621687fe7119b027678b862f18ee6889420307889e21c48c29045c20213384ca32a9a91041c106) (ReplayFast.packedGroup 6 0x26889aa48880c22599549023c05a000808e13a4003740800201c85a602ec06601c800a2839e6a12ea4b24aa407f01985b204e9a95000c05a01f99560198072109840a77882aa720828a025853e0e38ee23998432033800208a805e200864678e407f01684226a5807206985aa01e833a60898260b680d26c88e96027a36e281882a0888296271a01a283406701680720ed80666c8807e02e81a616a9a9613a9d02034ce723bd9f5e00140bb01f805a02e80d213a9d01034c05a0199b2202e995609a9a9502ec3b64128b62403407f75a83b601f995677883fe0f29e568989c8101fdd6a0fe9de1019c3b6019995601f847e75a407f019995601f8e52111407f40380670ed805a01c982260980666a5805a01f83b601c81a616a84ea740813a01e809e0489c826c18ef67d7902279588460a49e3901fc0720ed807a8db809e0488a06608982675a81ae0c4824e5b0815e72040677cd839a89d405b6f6807e01683b6019995614281a604f40670fd83e60f08119016c50a01f810e019805a02e808f01c85a1019cb8a2e08065016da9601f9bda0169e563949c820238ed63b0a1f5023dde201f810e05280d26559bda01ca22e35b85f617f9e2676c8fbe07a828a0a68431016c1e201f810e05280d2655805a6f6807260898262ce8d8a3af8ece3f78f522f18c8a200881279a9e3a045894e225888a02382b629485c611b408f05280726089826465a4160239c82885a01215385f678991821cd41173229e6a03499566f68d8a3af8fde01f810e052805a01c98222aa8116170953a8bd919690584820239c822bba21615387b2789411754e81a9034cc46034807e0458f5a795411731180d201c95ba79a85a26f68b3a01f9de231180d201680720d48ebe3f7836e169841672084c235b9d0278988fe045a2426d44117052809e01c982201d831207681ea76c85fe0cd9e663538d42045413f01c85a5016c07e6f69de201683e20fc83be046dd6a019de563949c81016c2da778807e01699560279bda311807201d816279581523af806612480d210b812216a884604f4067016995601d807e0278c860c49c8207681ea76c85fe0469d6a5738ed60199f662b3411b02780760c4807210b821604641530589e56016995601d807e0278fde07c8c860c49c8201d9de201f807205485de76c821657fa36e10b9d6907cdf7e3f7807e311807274084920348e5210b9c8216aa531054c09e41d8151058cc8e79240676f6835a0199a95054c312043405b01f9bda031805a0549d6a07c8e7e3949c8277893d20d380966f6805a0588ec907cc15275a807e3118072043814a30f8c121fd9de201c843e01c98ea16841e714fa23e3b88e6602580cd054c56614240d300281a679a842e56e9e5501fdb226f69a9614280d201f815265581e6002985628341e701c85a2169a4a60ed9c8288981f23b54153142807e01c842e079407f1429bda01c9e5601f83b60fd81e6655407f01f9e3a7959bda2ce9a9601981526558092204820d054c50a01c815210581e716981a701c800a1988a0d054dbda7958b3a6a58066100407f6f69e562ce9a96019850a77883f201f995602481a66d481e60358802054897a79941e76f69de20fc9a9601981e5069c3f201982860a041537959de20fc90c62528ec901fdbda01c807e20ea34210040d331180d2338402300892a1034c0d26559b226a59e4a04d89ea1049c81034db2279288c66a581363118c8e79580d2792807278e88ae468883e4c940d379298226098b5e03483b60f0861a72040d36c8982260984ce1569c8102ec00a054407301c80d265582060699e566a580ba6f680666c89de20a2828307990e9096c09215282f697a832d054d05228340d308180ba04380726c89a9604d80d20709e4a0548416165858e7209de21339e62309845a0ab825a7898dd6123425b15282f61d694ad054c0d20709e4a08180ba04380726c89a9604d825a72084ce79882827c18f4e0548abe283428303480726c89a9604d82060709e4a0969c821339e620a08c6e1238153034820601c9b220028dd61669e2615281510a0cba22cb88f5096c0d207081a613142070699e5602e9bda03483f60f1995672081c213141a702e9bda0e4995606983ee77841a709680d20819c82106807202e810e2f98b2a6a59bda0699b21081c392655825a2d69e6602e9bda0f0820601c9b226a580ba6f6839265583c23968281117c80e940a4f50e4c0ba6f680726c89a9604d80d207089ea7929c820e49e62104d536133439301c9b2203489ea720809a0709e4a0968b5e5699e3a2ca9a9602e9bda019810e1078e8222f83921529e26202848d0e4c1360608e8e7d09eba92c9695096c0ba04383420349822609855a720825a0ed858e10b995677883927988c0a3a08b921bd8c262768ad10e4c0726c8897e6a5425b6099822034855a72080ba6f69536034825a65581c27929826608855a72080ba04380726c89a9604d84ce7988b922b89f062cba1e1)))) (q (q (q (ReplayFast.packedGroup 6 0x57c0060bf415b1788ff62c3811d054d0128808159034e20201880d25529dc225940d30019192426831a4364063001a2020189192426832654e919d018c0620b680762788b2e64ca2026df9f1654e928603481520e8801e0568b9e7159dee4f98326598857274f81b69569b0e1549de5056c01e18e93e5054c0064a196d1034c0064a196d20b6a202054832654e80d1054d97e64c93ee1a786a63dd93de11a86cd034d2865bb406300182da07e878a64ca202007953a65f8b2e29580628639ed207281c626a89be270890615980d200483a206593d21ce8bb638b8dd61cb8902054815e05696fa1a796c9057d6f61a796c5056c9ce2dc8faa3ec9ee23fb89761ee89a5054c0065b787ea5b641230018599034c00601881c6461862616684e9018c2da002d932002403b0c793e1007d29a007957a4049575007c00655c8326880937d004c00637c8012034803a3428b56007403b00180d2004976e47280622e78df21c1801e341815a00e81221a88151056ca7a2a582c23618d363a68a85054c0063c84123018928604f40d300180125db8d220188df20348d0a1c194760b6a5be25e40d337c8141004c00600481225db8df20349ff2280814244f85f20d8980d004c0060488df25db81420348a0227b844200491ca0188a7a82d928684b94762938b462c98d36245812f0018d321cd4123001976e0188df2181819a001976e01881222d191ca04b8c5e263412f00180620488b4631a96b6054975604b94f22e797663688df226082520b6800633c81fa089906a507973e3c58f86187415300180623838e1a054928653d41533868e0e0bc813f880800d04bd2860184123001976e0188df2048812e61482da178819e25e810e44f906a7c1412f00181225db8df20b6800634885e225e850a280a076169412351d8061034c0065db8d2237c8d61018c0063f240570019ba1003c0068ac400b0618f75001c0d2615800a1188596048800e001a40e33b80560188d82880944e1c39252078879e141863615d412300281221659856001a40e33b800e07882da1b1808217884ad048d856001a40e33b800e00d81e1046c902056400b0038009045e12e01f400b4438009041caee951400b0028212001400b11881e200280065f080d220b86c5034c0d2078800e461904a2dd84ad034c00e4448461018e4b21c58005016c69684b4007018805a2db846200181e277085960dd40070168062118800a7de80165518e9a87c8b6e33b8a7a00181e102eceb24358bf62fe91be3a68a51018c0623e8805a33b81e201fcbea34740630168cee29e81e20188b12347406300280621b581e1018c00a018859601681e22e7a1f233b8a7a88089863a680070018de5018c05a33b806201fa20229e997e141407f880800a0168cee078807e82d89b6293913d01fc00a5f38b9e0e181e1018cb9e078806201f86a21b68b9e00281e271a80ba034407f0788b9e018800a01f9c6a5be81e202ee2021be8636042407f880805a2e797b6015807e078828e26d8c4e087407f07886fa5ca80620e181e204b825e5be844e18d8fe1016e20204181e20168df22e780ba04585960b6807e04694521b68d8218d86a2380812e141407f078879e01f811d046c7ae04391ba0484117015805a04186ae0168b9e88081e21c8838502ee2e6016c1e204581e2002a1f202e86c61128e9a01f811a0da84221098366005805a1e9411b02e8c2630f8baa1b18bca0b3811a0919ac5046c18e0d7405b1f68059045c00e00d410711881160418119048c1423398389041c00a07882da30a85e2041411b04581e2309800a01586c641681920a38e421b68e361a88fd231397b5045c10e0788462002881e00595461be82a6040c5e2175838a05040d35be86a25b240bb0c59bad01fc66e078407b21fa3c501cc6ba1a186bd019c5b61aa405b078805a58b8329016c1e2155805a33a84de080999d016c1e201680661378271019dabe6b59ace6189a1e2d088120178096976405b0788272137828a61840070ad8385000c072000a4b26158006789805a09240070018002615a4b21d0a38e000400754e8003283800e0009e6228380060169e263758e2d016c75a778400701c82b1000c00279280d2001807201680ba16a405b0009e4a01684267ad40230a181e5001c0220168072608982601f995601e8006720840e258a33e7cd8a060e6a3a1001c05a6a5806604084ea74084c239b8005040c0020349e4901fc002792810272080d201684ea01f9d01040c0220409d6a39480027ad9e49040c0023279e49008da960009e4a019805a31180726c881362318102720802265580924479d0213a80d33279d69008c33a01e840e0084003000995601c8622778408f8808431000c0020168c46034808e07840d304580d27204117016800231180723288395034c00275a852601c823e4b5408f30c8395000c05a01c800213a808e655842206985a9023c05a000962e0ce982260980c6023800a4618a0e8168a6e) (ReplayFast.packedGroup 6 0x31402700782da0718026067c05a3da9932023401f05782da086822608b81c612780560628152115801e009990690387660e5401f001815205782da086822608b849e0718056062845603186720a28b3e08d8012007876609181f20a38296093840625541530b68e9a00181c67da849e06b8fa201685d60cb80e28de9f3602bc0c6009405b0b68fa21758059019c2da02c83a23da860e01640270b6822600181c60758e5e17585e2461815e127802664198ae64598fe1d985fe337806619698d60528f6a13c816e6449932054819d009c2da1dc82460f298b26338cde023802617d80ae076402762e98b200e8066009865a05b814a62a42470898312091808e0c7827202bc30202b40c70b6828a08980c60fe8772091416f076832e05b41d730f81ae3fd8fa1031c0c607181d60d78c3e82d88de06b41d70b680c608b8006071849e39785d609981da0cb81d605b814a06b42670b680c6089828a00181c64a183020078766097401f70d84d274d860217f801d075c0c60719f1a3068e5e0dc82da17582260a2815e004822e3a6821a08d80061ae81727da849e076832e015a39226c816e03881d606281327c7a1ae09989062188bb63358fe63c0827a1d99c361349d6e16c9cb109ec24607c82960f5a585099c2da08b821a071849e02d843625340e308ba1f229e8a9a4a1807a02c816e07640b7075808d02bd9326308f7500bc0060718fa27c6867290385ea2d98129006c266087400700681ae0018fa1006c2da08b81c6127814a3da851a00640070b6822e12780062a6928600640072db90d60b685d6178875600b822e3a6822608da1f2057801237aa1ae2fd826608781427d581067ac805628080e20018376075402f0b6822e071849e959801a3da8a9a06b8fa28de85d62b6401b880801a1d582da3a681c602c802e1759ec21429f1a3e8402f057801207180b200b82da87c85d63e885d202b821e0ee83b102bcfa207180ae02d80b2348826655689c65ba8d563e782d1006c08e5df81c602c86160d387560b68e9a02b815e2cb8012006a0b68458a360d78c3a08983b23f0827a65d90c2780401b071849e006802e06281d61d5802a057893e0ba83950ddc84a0998d460dbc36e7a341c7071808d057d54a0d7815e023435f0b082be0b68c024618ff60dd848606b42ab2ae82a90bcca9e0c983950b7c81275742530f6831a09494490b2ca3611942a762e9c762049c7d0a6c85e0b78061094c3220f6424b4d9823b0c8825d07dc2521a88229037dfb20d88589023c29a0a9824a037808e09d831a0b2863208e927207d869e0f484aa49a423b0a9808e09da38e01541f7023824a0a9832692c928904ac50a8df8fa103ec0fa01840df0a9901e015901e10c824a0a980de0ef9dc227e9f2629b901e34a823a04aa3fe67181f687c904227c8a4218485de0b8423b44389fa7c9901e87c8d2a08e8d4a10a885217c9616128888508ec9fa29b8d2a08e40df092a4b20d7910e27e9f2629b829a26080de298901e10c8d2a0a982f20f883e608edc4e0b982da0af823a3dd43e70f8890634a8bb635283e61a9857e3078cd63fa986e92483d10f9c1f67708dfa746821617e80490f8d48636a43bf0c690550bcc2a6092a4b28e382f20acc2161d5424b092a4b20ac42a70ef92860a943bf14082b654ea0b64cb429b023829a09d831a0ef819d0f1c7e601843bf54e928d01cc9f60184007001807103dc00603d416b00181690ecc0065fc40cb00180c90e6c006135439700184f9092c00609242b300182b10e4c00614540ff00180fd0e2c0060ec438700183e90dbc006143436b001873d0d9c0061d1435f00187290d6c0065c843530019d450d3c0061af4337001918d0cbc006462432b0018f490c5c00686d431300195990bfc00644642f300185a50b5c00616842d3001958d0b3c0065d042af00194e90aac0065d242a700193050a6c0064c5429700194150a4c006564428f00194190a0c0065d74273001946509ac006565425f0019411094c006508424f001941d091c0064e1423f001970508ac0064fc42230019709087c00638b42170018741084c00659d4207001955d080c00659f41f300193c507ac00653541e300194ad076c0061cd41ab3a6a1f21ac41a70cfa3a227c8bad067c00611c415701282d211a8155044c112018419b2738ea5064dfc2018418f21da032018416306b8dea3e8415b0018e2e0054063058818e05680628809425056e2024048432018c0620c68159063d53a058e20201881620c883264d892865094063001806253982b60b9800629e9735018c18e0bca202018418f001973600190124c04163001973e0638162540418f4a19779058e2020b5415b49e815a540901253f415b0c9a2024d8415392a9905034c2c28ea4063001847a5cf403b00180d2018a20205494c600e96dd054e20201880d23ada202034831a8aa40d340480d200196d1034c2da034802a29b8a8e552a12e3a68a4e0578152056810a367879d)) (q (ReplayFast.packedGroup 6 0x1f81063ac406f435806b009812201b8026008804201380020a6807600580a601a88126a4808e06f9b1e04d805e0a980960ed9dde02bc28a47980cd01ac042013802201b8026000806a0a6807600580a60a980966a29e3601483de02381be6c681360969e1a775828a0338e563f7a5e288985fe78f9daa19c8c25029c0a66a29c7678d808e01881be2498c7e31e9b1a1529e3e9569e19029c06202381be24980a66d78f6e39a80ae6c79ae60f7887102bc1360d540a766b9a9268099ea31e854a6a6a55a6a1409f018809b24e808d01dd05201a406f01d802501ac002010802204782da51d828a0899d55013c0261028121010c02601097e2963804e62e840a3fe404f023804263883325f8a58e2db8022652879a612802601a991e01b995e2d28cde01398763fd8cc60ed992a0a6995206f8b8661a8eaa3b59f662b98452336406f0109a22963406b0108ce6963404f008994a657813a01aa1da01b404301388ba01380220a697be5ee808e14b8c3601088de056889e098404f02380266128002136989202983b60138022027829a654962e62e81be61a813631e995a026854a651a55a375892a056409b02680228838ee23a4817a06082f622fa55a2c640a70488025027c026136989201dc426048404f658910e2e74023023802202182d9008c982008804e19187ce019d05a043404f008800200993a2056a2020138a0224c8a7a22c817e21f82e208680660ce8bca1099635019ca7a22c887e28e8a9608c810d013c0660d440232608b6a01d86461f587ca013808622688a22248f2a018802668ea58e2058d8e0eb82a204182565a3810a0ed8022028809e0a1837a66f40a370484a6680409f0799b4602391fa2d39d0a3528d522ac8015008db3e6e180226d94077027889a01d409f2da8076228809e28f8a322938de5027c07600981aa1f182be0ae8e9e1ada5aa04840778d182d9015c056016c2f2092402f73d880e73e4027009802e00094760d4a2020168026000802e51d806738d8326755405b009905206b402f009850a023802e02d893238c402f0098aca142402700b8fa202d809e8b6809e018802e01d829e009805a2048065027c0b601f808d01dc0b6023807601fc932237407702d802e3e88e9a46f808e12788de3668e4a2278936248886a0058d4635581ee071814639391860124067612849a638405b6a2849a73d402f22e802e0a68b6a3ca402f435808e00b804223784be5fe821e01f8d860b08f11010c936237402f22e8bfe023801624e8936018a54a85f8b6a4719cc232f802764182de759401f73f881273d400b6c788126c6400700282da0018076057849e87c821a089801e02782ee8db8f760498fa2016818a06185e23a6802e5348a020509fa232e8c6e0858042009402f00182da01d821a00782ee3e88236127809e3ffa042089a36e06e8126280802e26e8d46215402f00182da0898076007809e0498a02127821a0bb8fa2178a36e3dd81863ff815e3598bb600b80560c78239015c2aa50e402f05782da089800601d801e8db849e0278f760618ffe54382da089800601d801e8db849e0278f76061815e08d80ca086818a3ff800a00b839615e8326255936900bd356009c026080401f0b68226057802e01580060b6807600782c2074802e089800a7da815e2cb80a253480a617885d60509f020198c22248913e0da83860db40a70d782c22908a2e87c9f6a02f40a300182da01d849e0078966029802e87c815e0878d2213f8d560288f0e0b6822605783b202aa2ba51b40ab0c8a2bd028c49e87c82da0018076007815e0878d2213f8d4e355896603b806202a80a2029835e0b081d200b822608d9f6a2cb85d619183727fa860202b893e51d890a2ec8dd61d5834e0ec8bc27239df20f29d7502bc9de240401f82d81d20b6822600180767da815e2cb801e01981420878d2235989a28798a0200a80a624f89023168dd61d580ae3c382d102bcdea1a382fa06b40672148106049893e33f80aa24081fe142402f0b68226001807612782b62a2830682d99c634089aa27081d22148d66007cd0a1788129002c15e004400700181c612782da002808d001c006071815e12782da086822608b818a015400700781c605782da001822602b805a903806600b850a17880b274f9d527528da6003c25200340b30b6822602c876a715992a3d583ce56a40b30b682260e540af0b6849e08b81c600781d600180ae3e885d67da81ae0cb8e9a038a37a7cd816e04c8b6e86b815e02c9cae6409a4e70c9d4e6c18ea223940b308983661608395009c1f20c781e1007c1c6057849e0b68006086822608b80260078056054818a02bc49e0529f1a115816e1758509007c02600782da00181c6057849e0168f6a02c802e14285e20898772091800e0fe83ca63398ba36998c900bc1c62c784f200b40270b681c606780ae0ada0b607180c60b6401f0b681c600782b682d8026031c0b27cd8f6a2bf8161009c01e0b681c6009819e) (ReplayFast.packedGroup 6 0x39878e4d7402700b822a92c8025052c22a1b8953a4d7414704a822904cc13229b89fa2ad811600ba20207393f5050ca6e27e8ab692c802e01382b104ec02e0c781e904cc02e07aa20208a813229b89fa2ad811608f413729b89fa0418ab504cc31e049412b880802e009412700b82228808025047c1163108ab622c88aa01c8b2602180e1046c3c623d408f072808d02bc0ae0234093024808d044c112023411724d808d042c922023410724a808d040c1c202340ff163808d03ac0ea02340f706d808d00bc02e02340df92880dd036c14e03640ef08b8a99039ca5a06640e320087d5035c8021f340632198061033c83601840cb20e8061031c7be01840b31f1806102bc93201840a71f08061028c846018409b20c8061025c842018409303b8061020c7ee018407f280806101ec4b61c683f61dd40770189f12023406f24b8061012c04a01e8966125406b00491c5010c0ca0c594460c6828100fd34e02a83b100eddba648881276f40370e6802100bc2da64c8036061804200d82da64c8f6a64c928600d818600b82d900dc03640182b60b98a7655280120b68b2e4a19ed20b1830e26a89be270803e01d803a237812201b806a043a55a11d9c6617aa0ca352807e2158e3e1b0406f00f807600e81227b489c226a82da1788426359403b00f80760b6803a0ce808213a862500ec03e01d858e01b82b60b982da64c928600e86ce00b406f0ad954a7da80367b489c201b8dde00f807626f89aa52982da2cb99324a18d4a082807e07288566df407f070811900ec2da7b489c200f807664c84ee0d089aa3dd8132359803600f8076163900600e99320e885660ad94a60b98a7655280124a18bb6025825e024863609a820601f8311024c16a0244097025938a18b80920df93cd025c63202483266bf409367f9b624409c6101fc9560a4406f00f807600d82b60c39ed227089aa4a18dd6107950a01fa1ae04386f635a403f00d82b60c39ed226f89aa2cb92862408dd63178c5a00f807e01b8d5a0438342263407f00d82da0ce808218987a213a406f0ad80360c38b2e7b489be2408dd67d5403f00d8b2e7b489be240803e00140374a1806e00d81860b6993201f802f00b810d01fc2da64c8f6901bc03606182da64c804100dc2b6552821e00482da7da8b2e64c92860b1838a8b2806e0208156237810200d406f0ad9f6a0e2a2ca0b1954a08782da0048b2e64c928601b40770ad954a4a191de001406f01a822e055406b23786c5017c2fe445869e449405300386a21a9805207a831e088405300386a607d4023008839203f40430ce8f7500bcf762be8b1630b402703d895e500402317980e603f401f0d88005002cb2e22a400300b808e072800a017801e009804200b80526b69b8604d809200081220ed8022106810a6d9828a14e90ea3958fde3a18eaa88981822df9bde22f920d008c02604883b6002805e007804200b80526b6808e04d80920089bce00082a2204806293d893224e89268408e560429ee63438e860a2854605e93d60c881f1017c00201a80022ff80223668299014c08e0008052017806b237889e045405f00b81c9014c01e129804201483ee7344053007804200b800a34e84a60089cf62d490b6042828a8ab90e9013c1be023402f0008026873801e010802200290b604882d60ed81be0a6841a33d8256042828a01384a60289cf600b8309013db860799b65007c022009801e66b804e3948051013c02600799ae008804e014c29a06f82d5013c04200299d668083c20258002009801e66ba1ce68b80226a28b5242d8cf66a68b8a14f8b8e0e3401f01080920089a8a00299d642d801e0ed80922d4838269a401f0089a8a0008042007880220488a66a4401f0089a8a00299d62d4804242d820e0fb9a69000c042008800a42d8026000801e014829a1b090e62038f6e39a805e01a8592024804e035406b394812268083b647f405f00090e63db8e6a20384da017859239481226d983b621c405f2d0804e1174053008800a01090b6009805202381be164809204d81220ed80ae1e74053023804200299d6014802601d80161e783ee00890b606f8592024828a0338e5a3b090c63529a9d014c022002800200780426798812018809a008800a6798042000801e2048062840810e00982d606f89327b981a24858dad013c3b6048401f6a284da6f3400b01a8022009801e00280520a6401f0b58025002c90600985660d2806a306800a1398efa3fa80420139a0202580226a2805e06f99ae0079a9220483de01880d624e8e562e78fde8898ccd007c052009400b01a8026010804e007800a014c4263fe400b00880260a6805202381be00240532db806202381be24c9b1a6c79ae684a8cd218288e26bd401f0108022029806e024805201a8b6e013807e018801e0a9853a02c9dde0a283d60338e563f7a2260eb9e5902cc09220483de8838ee239980ce0a29dd501fc08e00880a60a6807e01a40a7023817201a81ca0098426))) (q (q (ReplayFast.packedGroup 5 0x1a821e2a58a7a0b2827e3458509005cc320008b62003800a04580ae29e802e00580ba0b0802600cc6a21a6813d005ca7a06b8c120b288b60598085003c00e0488426019400f0028102000811600480ae2278b563928e9e3ca876e1098e9a1b5832a37982c20ad82be0b680f2014400b29ea42e2cb800a0038a7a05488a9002ca7a2da8009003ca7a00380a6002400f29ea42e29e800a29ea12e22480c602c8016017802e29e9f6a82d82da00380362908a360ae8e9e048804a01f80fa020808e3148e4e0cb80d9005c05e29e809682d8b2e84b806e05f88aa2fc8b6a02c8d8e01f801602380460248dc63ff401702280fe00482be2909aea00b80f687e803225981b20f1806236a8d4a0108015025ca7a02588767eb88aa2da8151025c0961078151025ca7a00240877f680e1017c49e00180b604e8ffd010c73a017400f00a91ea2da802e03280aa29e9d1a82da40e2908a36053818e003808e06c807e00cc03229a8e4d003c0c67da8a7a47a9f2e009808607e8c1a00b8012028809602481123ff899201d801a0769c4e33c800e01080ce35d8f8a27390b9033c012003812a010407701d8025032ca7a0b68b2e04740ab29e8b46157409f2768999026daba7a399767259bf26bb9d2101ec26e594402b035809e01e80d602b82da082808a260a0ca8d18aea2bb8d9214280fe0ea83a600a85be122407b88080d6033808a00480ca026807a02b80e603f802e02a83b1026c0d603380ae0b6820a0268eda08740ab03980fe00b80aa51a40e710e8005008c2160088149035c08a0b68086039810e0359d1a84b848a2bb8151035c89629d80d5054c2da053c08626080e1039cb6a039414b6fc9aba6cc9e8216e9975051ca4e0b082b60cd413b03a80b5022ce320d8808a2de8006260a0b613d80e202b817d01dc33601d411b65188127864077199811a01d41330ce8e9e043412b2758d763e2412736a8d4a065411b3cd86561949ccd039c89a07740df2e4876d01dc686009c132009407329b8075009c12604a813a009406f01c806e2ad404721d8119009e2024fd822a04a80460098192051402708a8026049832200b935d009d3fa1f8890e03780265028c4a08a8e0629e814a501a48e40f8f7a233886e04588a9037d3fa1ea89824ff814606480265028c4a08a8e0624389d21f8940629880e6049814a27ea48e40d903a40f9ee23dc8fee25b8972206908a33c81fa2ed8bc271380de4e040e72438026502822a3818322) (ReplayFast.packedGroup 4 0x50e404300082cd00fc0020ab403b000943100dc0025414033000825d00ac0025104027000943d008c0024d9401f00093cd006c00208440170009511004c64e050400f1938359002e12e00940071938215000c00a0458a7a82da12e00382ca04c80020408ffe03a8005000c02600b8032000400f82d8a362909f6a29ea12e003801e02f400f82d82be002802a51d8a7a84ba3767da802e0038116004810a013810203f801a00d8016087802100dc0120d1833e371807604990ca44882fd005c00a00a94762c98b462768102013a0b60af8a7a84ba3760099f6a0b6802e00380ae03b9dc200d8b021fe803e2e980c227c80d20d381da005859e196803900fc7fa37b8bb20e781d900dc00a045810a003802e29ea12e0b69f6a82d8a4228d82be00a94762d1810203f801a2c989da8809dc22608036483890a04b809d00dcc1a07e801200d8cf200980ce00f403721e819635381a5005c11a788400f0038016007801b002802a13d9475005c02e002800e00a811600480ae005810203fa40e82d82da7da94762908a362d584ee15680de1db80362c28b9a010801a35581da01e80ed010c146026401729e800e82d8a4228d8a4e0b080bd003c00a045800e0058fa2)) (q (ReplayFast.packedGroup 2 0x4d869e004803a007800605d9b1500ce202000953a0114003880802e000401b006a20200c401b015800a015805200b803e0909f2604180421588019015c02e09d804d014c02e09d8072013400b29b8009003c6ca0038049000c002016404f0008055003c002003404b0009515011c002) (ReplayFast.packedGroup 1 0x9d800600b804d001c01a002869e000a4b27c9802e0038106001831a01280363128c6e78a4003006a202000804692c802a00c80221b8800a))))) (ReplayFast.packedGroup 0 0x6802e00080160c680028808025000c002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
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
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3460:=zb 14 0 (by decide)
  intro h8 h16 h38 h56 h70 h78 h87 h90 h92 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28683 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1008,(zp true [11,28,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1837,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1837,Z1837⟩,⟨bk113.2.2.2.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z179,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z179,Z179⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [14,35,47] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2048,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2048,Z2048⟩,⟨(R u124 Z2975 124),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [38,41] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,(zp true [21,31,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u56 Z3272 56),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z767,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z767,Z767⟩,⟨Z1590,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨bk113.1.1.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1040 u92 92),(R (zp true [11,37,62] [] 0 0 (by decide)) u38 38),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1878,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [21,31] [32] 0 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1163,(zp true [19,21,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2097,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z2097,Z2097⟩,⟨(R u124 Z3079 124),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1435 u26 26) u60 60),(zp true [21,38,62] [] 0 0 (by decide)),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3322,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1622 u87 87),(R (zp true [31,37,38] [] 0 0 (by decide)) u38 38),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1091 u87 87),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2843 56),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1219 56),(zp true [19,28,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2204,(zp false [3,39,51] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,30,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1510,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u126 126),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3380,(zp false [30,51,63] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨Z953,(zp true [11,19,28] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [35,47,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z139,Z139⟩,⟨Z1108,(zp true [14,26,28] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2003,(zp false [3,18,39] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R u56 Z2859 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z398,(R (zp true [31,37] [32] 0 1 (by decide)) u38 38),Z398,Z398⟩,⟨(R u90 Z1283 90),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3234,(zp false [24,30,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u38 38),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(zp true [26,28,31] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R Z2486 u80 80),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z992,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z992,Z992⟩,⟨Z1769,(zp false [3,39] [40] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u56 Z2647 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 48 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1019,(R (zp true [11,31,37] [] 0 0 (by decide)) u38 38),Z1019,Z1019⟩,⟨Z1853,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1853,Z1853⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z185,(zp true [19,21] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1150,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1150,Z1150⟩,⟨(R u56 Z2057 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2999,(zp false [20,30,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z486 78),(zp true [41,47] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,(zp true [21,31,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u56 Z3279 56),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,(zp true [28,35,38] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1051,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1051,Z1051⟩,⟨Z1882,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1882,Z1882⟩,⟨(R u56 Z2797 56),(zp false [18,24,54] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,41] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1167,(zp true [19,21,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z3092 124),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1467,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z905 u26 26),(zp true [11,14,21] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1626,(R (zp true [31,37,62] [] 0 0 (by decide)) u38 38),Z1626,Z1626⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1096,(zp true [14,21,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1975,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R u56 Z2847 56),(zp false [18,30,54] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z333,(zp true [26,31] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1241,(zp true [19,31,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,39,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3153 u126 126),(zp false [23,39,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z589,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z589,Z589⟩,⟨(R Z1516 u94 94),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u38 38) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3388,(zp false [33,53,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z960,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z960,Z960⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u38 38) u126 126),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [14,21] [32] 0 1 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,(zp true [14,26,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2018,(zp false [3,18,63] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2865 56),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1306,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3244,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3244,Z3244⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u87 87),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1578,(R (zp true [26,31,37] [] 0 0 (by decide)) u38 38),Z1578,Z1578⟩,⟨bk49.1.1.1.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z996,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z996,Z996⟩,⟨Z1780,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 7 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1027,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1027,Z1027⟩,⟨Z1866,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1866,Z1866⟩,⟨(R Z2759 u38 38),(zp false [18,20,53] [] 0 0 (by decide)),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z190,(zp true [19,47] [16] 1 0 (by decide)),Z190,Z190⟩,⟨Z1154,(zp true [14,47,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2079,(zp false [3,24,30] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [20,30,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1410 u92 92),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3297 124),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1608,(R (zp true [28,37,62] [] 0 0 (by decide)) u38 38),Z1608,Z1608⟩,⟨bk113.1.1.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [7,21] [32] 0 1 (by decide)) u8 8),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1067,(zp true [14,19,28] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1887,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨(R Z2834 u120 120),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1174,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1174,Z1174⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1475,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1475,Z1475⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3355,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z920 90),(zp true [11,14,35] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1636,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1636,Z1636⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1100,(zp true [14,21,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1986,(zp false [3,17,53] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2851 56),(zp false [18,53,54] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [26,47] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3174,(zp false [23,53,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1528,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1528,Z1528⟩,⟨(R u16 Z2455 16),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3418,(zp false [39,53,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,21,31] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u38 38) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [14,28] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1117,(zp true [14,28,62] [] 0 0 (by decide)),Z1117,Z1117⟩,⟨Z2026,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [21,26,37] [] 0 0 (by decide)) u38 38),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3260,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u87 87) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1582,Z1582⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1000,(zp true [11,26,31] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 6 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1036 u92 92),(R (zp true [11,37,38] [] 0 0 (by decide)) u38 38),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1874,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z194,(zp true [21,26] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1158,(zp true [19,21,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2088,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,53,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,11,21] [] 0 0 (by decide)) u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R (zp true [21,37,47] [] 0 0 (by decide)) u38 38),Z1419,Z1419⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3317,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u38 38) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1617,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨bk49.1.2.2.1.1,(zp false [6,30,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1078,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1078,Z1078⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z300,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z300,Z300⟩,⟨Z1206,(zp true [19,26,31] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2177,(zp false [3,30,54] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z559,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z559,Z559⟩,⟨Z1503,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1503,Z1503⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u70 70) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3373,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z927 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1642 16),(R (zp true [35,37,38] [] 0 0 (by decide)) u38 38),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1104,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u38 38) u87 87),Z1104,Z1104⟩,⟨(R Z1993 u70 70),(zp false [3,18,24] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2855 56),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [28,38] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1275 u26 26),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3181,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,21,26] [] 0 0 (by decide)) u8 8),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1542 u14 14) u26 26),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2482,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2482,Z2482⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z988 u87 87),(zp true [11,21,41] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1754 u38 38),(zp true [41,47,62] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,(zp false [17,23,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [14,37] [32] 0 1 (by decide)) u38 38),Z175,Z175⟩,⟨Z1128,(zp true [14,31,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2043,(zp false [3,20,51] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2946,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [37,41] [32] 0 1 (by decide)) u38 38),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [21,28,37] [] 0 0 (by decide)) u38 38),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3264,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z724,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z724,Z724⟩,⟨Z1586,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1586,Z1586⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,18,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1004,(zp true [11,28,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 57 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1009,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1009,Z1009⟩,⟨Z1840,(zp false [17,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z180,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z180,Z180⟩,⟨(R (R Z1146 u70 70) u94 94),(R (zp true [14,37,38] [] 0 0 (by decide)) u38 38),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2049,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [38,47] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1385,(R (zp true [21,31,37] [] 0 0 (by decide)) u38 38),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u38 38),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R (zp true [28,31,37] [] 0 0 (by decide)) u38 38),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1041 u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1879,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),Z1879,Z1879⟩,⟨Z2787,(zp false [18,23,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [21,37] [16] 1 0 (by decide)) u38 38),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1164,(zp true [19,21,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z2099 u120 120),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3083 124),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1437 u26 26) u60 60),(zp true [21,41,47] [] 0 0 (by decide)),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3324,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1623 u87 87),(R (zp true [31,37,41] [] 0 0 (by decide)) u38 38),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1093,(zp true [14,21,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2844 56),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z328,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z328,Z328⟩,⟨(R Z1222 u8 8),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2206,(zp false [3,39,53] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk109.2.2.2.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z579,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z579,Z579⟩,⟨(R Z1513 u94 94),(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3382,(zp false [30,53,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z957,(zp true [11,19,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [37,38,41] [] 0 0 (by decide)) u38 38),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,62] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1109,(zp true [14,26,31] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z2006,(zp false [3,18,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2860 56),(zp false [20,24,53] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u90 Z1284 90),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u38 38) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3235,(zp false [24,30,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,21,38] [] 0 0 (by decide)) u8 8),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1575,(zp true [26,28,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z993,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z993,Z993⟩,⟨Z1770,(zp false [3,39] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨(R Z2652 u60 60),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,(zp true [11,31,38] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1856,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨Z2731,(zp false [18,20,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z186,(zp true [19,28] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1151,(R (zp true [14,37,62] [] 0 0 (by decide)) u38 38),Z1151,Z1151⟩,⟨(R u56 Z2066 56),(zp false [3,23,57] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk43.2.2.2.1.1,(zp false [20,30,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1407 u92 92),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3280,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3280,Z3280⟩⟩,⟨⟨Z776,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u126 126),Z776,Z776⟩,⟨Z1602,(zp true [28,35,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1063,(zp true [14,19,21] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1884,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨Z2807,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z244 u70 70),(zp true [21,41] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1168,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z3095 124),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1468,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨Z2329,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3351,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z906,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z906,Z906⟩,⟨(R u16 Z1628 16),(zp true [31,38,47] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1097,(zp true [14,21,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1980,(zp false [3,17,30] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨(R u56 Z2848 56),(zp false [18,30,63] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z335,(R (zp true [26,37] [32] 0 1 (by decide)) u38 38),Z335,Z335⟩,⟨Z1244,(zp true [19,31,41] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3165,(zp false [23,51,53] [] 0 0 (by decide)),Z3165,Z3165⟩⟩,⟨⟨Z593,(R (zp true [7,19,21] [] 0 0 (by decide)) u8 8),Z593,Z593⟩,⟨(R Z1517 u94 94),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u38 38) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3412,(zp false [39,51,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z970,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨Z1678,(R (zp true [37,41,62] [] 0 0 (by decide)) u38 38),Z1678,Z1678⟩,⟨bk113.2.1.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1113,(zp true [14,28,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2020,(zp false [3,20,23] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2866 56),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u90 Z1341 90),(zp true [21,26,28] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3246,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3246,Z3246⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1579,(zp true [26,31,38] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z997,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z997,Z997⟩,⟨Z1781,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 61 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1028,(R (zp true [11,35,37] [] 0 0 (by decide)) u38 38),Z1028,Z1028⟩,⟨Z1869,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1869,Z1869⟩,⟨Z2770,(zp false [18,20,54] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z191,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z191,Z191⟩,⟨Z1155,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1155,Z1155⟩,⟨Z2082,(zp false [3,24,39] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [20,39,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1411 u92 92),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3300,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u38 38),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1610,(zp true [28,38,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u87 87),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1068,(zp true [14,19,31] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1888,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1888,Z1888⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1201,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨Z2155,(zp false [3,30,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,14,21] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1477,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3357,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z923 90),(R (zp true [11,14,37] [] 0 0 (by decide)) u38 38),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u16 Z1637 16),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1101,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1101,Z1101⟩,⟨Z1990,(zp false [3,17,63] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2852 56),(zp false [18,53,63] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [28,31] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (zp true [19,37,41] [] 0 0 (by decide)) u38 38),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3176,(zp false [23,54,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1534,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1534,Z1534⟩,⟨Z2456,(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),Z2456,Z2456⟩,⟨Z3434,(zp false [51,53,54] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,21,35] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [38,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [14,31] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1121,(zp true [14,31,35] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z2029,(zp false [3,20,30] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [21,26,38] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3261,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1583,(zp true [26,31,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1001,(R (zp true [11,26,37] [] 0 0 (by decide)) u38 38),Z1001,Z1001⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1037 u92 92),(R (zp true [11,37,41] [] 0 0 (by decide)) u38 38),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [21,28] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1159,(zp true [19,21,31] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2090,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2090,Z2090⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1421,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1421,Z1421⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3318,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u38 38),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1619 u87 87),(R (zp true [31,35,37] [] 0 0 (by decide)) u38 38),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 27 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u38 38),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1088,(zp true [14,19,62] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2839 u87 87),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z320,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z320,Z320⟩,⟨(R u56 Z1208 56),(R (zp true [19,26,37] [] 0 0 (by decide)) u38 38),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2178,(zp false [3,30,63] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk45.2.2.2.1.1,(zp false [23,30,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z565,Z565⟩,⟨Z1506,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u38 38) u87 87),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3375,(zp false [30,39,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z932,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z932,Z932⟩,⟨Z1643,(R (zp true [35,37,41] [] 0 0 (by decide)) u38 38),Z1643,Z1643⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1105,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2856 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,(zp true [28,47] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R Z1276 u26 26),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3182,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,21,28] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R Z2483 u80 80),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z989,(zp true [11,21,47] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1755,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨Z2628,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,38] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1134,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z2044,(zp false [3,20,53] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R (R Z2968 u26 26) u60 60),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z455,(R (zp true [37,47] [32] 0 1 (by decide)) u38 38),Z455,Z455⟩,⟨Z1360,(zp true [21,28,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u56 Z3266 56),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [11,28,37] [] 0 0 (by decide)) u38 38),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1016,(zp true [11,28,62] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1849,(zp false [17,53] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z183,(zp true [14,62] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R (R Z1147 u70 70) u94 94),(R (zp true [14,37,41] [] 0 0 (by decide)) u38 38),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2054,(zp false [3,23,39] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1386,(zp true [21,31,38] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3274,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3274,Z3274⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(zp true [28,31,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [47] [16,32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1042,Z1042⟩,⟨Z1880,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z1880,Z1880⟩,⟨(R u56 Z2795 56),(zp false [18,23,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [21,37] [32] 0 1 (by decide)) u38 38),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1165,(zp true [19,21,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z2100 u120 120),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3089 124),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u38 38),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1439 u26 26) u60 60),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3326,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),Z883,Z883⟩,⟨(R Z1624 u87 87),(R (zp true [31,37,47] [] 0 0 (by decide)) u38 38),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1094 u87 87),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1970,(zp false [3,17,23] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R u56 Z2845 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z330,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z330,Z330⟩,⟨Z1238,(zp true [19,31,35] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1514 u94 94),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3384,(zp false [30,54,57] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨Z958,(R (zp true [11,19,37] [] 0 0 (by decide)) u38 38),Z958,Z958⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [37,38,47] [] 0 0 (by decide)) u38 38),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [14,19] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1110,(R (zp true [14,26,37] [] 0 0 (by decide)) u38 38),Z1110,Z1110⟩,⟨Z2009,(zp false [3,18,53] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨(R u56 Z2861 56),(zp false [20,24,54] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [31,47] [16] 1 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1287 90),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3236,(zp false [24,30,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,21,47] [] 0 0 (by decide)) u8 8),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1576,(zp true [26,28,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z994,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z994,Z994⟩,⟨Z1778,(zp false [3,39] [46] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u124 Z2662 124),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 61 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1022,(zp true [11,31,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1858,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1858,Z1858⟩,⟨Z2734,(zp false [18,20,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z188,(zp true [19,31] [16] 1 0 (by decide)),Z188,Z188⟩,⟨Z1152,(zp true [14,41,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2076,(zp false [3,23,63] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1408 u92 92),(zp true [21,31,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3284 56),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1604,(R (zp true [28,37,41] [] 0 0 (by decide)) u38 38),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1064,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1064,Z1064⟩,⟨Z1885,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨Z2827,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(zp true [21,47] [16] 1 0 (by decide)),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1170,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1170,Z1170⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3099 124),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1471,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3352,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u26 26),(zp true [11,14,26] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1631 16),(zp true [31,38,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,26] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1098,(zp true [14,21,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1981,(zp false [3,17,33] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2849 56),(zp false [18,51,53] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z341,(zp true [26,38] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [19,31,47] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,51,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3169,(zp false [23,51,54] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1521,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u38 38) u87 87) u126 126),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3413,(zp false [39,51,54] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z971,(zp true [11,21,26] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u38 38) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [14,26] [16] 1 0 (by decide)),Z165,Z165⟩,⟨Z1114,(R (zp true [14,28,37] [] 0 0 (by decide)) u38 38),Z1114,Z1114⟩,⟨Z2021,(zp false [3,20,24] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2893,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z406,(R (zp true [35,37] [32] 0 1 (by decide)) u38 38),Z406,Z406⟩,⟨(R u90 Z1342 90),(zp true [21,26,31] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3252,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u38 38) u87 87),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1580,(zp true [26,31,41] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z998,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z998,Z998⟩,⟨Z1782,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1782,Z1782⟩,⟨(R u124 Z2674 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(zb 53 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 61 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1031,(zp true [11,35,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1870,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z1870,Z1870⟩,⟨Z2779,(zp false [18,20,63] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z192,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z192,Z192⟩,⟨Z1156,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1156,Z1156⟩,⟨Z2084,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2084,Z2084⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [20,39,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(R (zp true [21,37,38] [] 0 0 (by decide)) u38 38),Z1412,Z1412⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 Z3309 124),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u38 38),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1611,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1611,Z1611⟩,⟨Z2522,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1076,(R (zp true [14,19,37] [] 0 0 (by decide)) u38 38),Z1076,Z1076⟩,⟨Z1889,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(zp true [21,62] [16] 1 0 (by decide)),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1202,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1202,Z1202⟩,⟨Z2175,(zp false [3,30,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1490,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u38 38) u87 87),Z1490,Z1490⟩,⟨bk109.2.1.2.2.2.2,(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3359,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z924 90),(zp true [11,14,38] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u16 Z1639 16),(zp true [31,47,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1102,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1102,Z1102⟩,⟨(R Z1991 u70 70),(zp false [3,18,20] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2853 56),(zp false [18,54,63] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [28,35] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1253 u120 120),(R (zp true [19,37,47] [] 0 0 (by decide)) u38 38),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3177,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2475,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2475,Z2475⟩,⟨Z3460,(zp false [51,53,63] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [11,21,37] [] 0 0 (by decide)) u38 38),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1731,(zp true [38,47,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [14,31] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1122,(R (zp true [14,31,37] [] 0 0 (by decide)) u38 38),Z1122,Z1122⟩,⟨Z2032,(zp false [3,20,33] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [37,38] [32] 0 1 (by decide)) u38 38),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [21,26,47] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3262,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1584,(R (zp true [26,37,41] [] 0 0 (by decide)) u38 38),Z1584,Z1584⟩,⟨bk113.1.1.1.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1002,(zp true [11,26,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 55 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 62 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1038,(R (zp true [11,37,47] [] 0 0 (by decide)) u38 38),Z1038,Z1038⟩,⟨Z1876,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [18,23,33] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1160,(zp true [19,21,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2093,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,24,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1430,(R (zp true [21,37,62] [] 0 0 (by decide)) u38 38),Z1430,Z1430⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3319,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1620 u87 87),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk49.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1089 u87 87),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk109.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2841 56),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [22,37] [16] 1 0 (by decide)) u38 38) u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1210 56),(zp true [19,26,47] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2201,(zp false [3,33,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z571 16),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1507,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u92 92),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3376,(zp false [30,51,53] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨Z936,(zp true [11,19,21] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1647,(R (zp true [35,37,47] [] 0 0 (by decide)) u38 38),Z1647,Z1647⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1106,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1106,Z1106⟩,⟨(R Z1995 u70 70),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2857 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z386,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z386,Z386⟩,⟨(R Z1278 u26 26),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3211,(zp false [24,30,33] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,21,31] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨(R Z2484 u80 80),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z990,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z990,Z990⟩,⟨(R Z1756 u38 38),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u56 Z2634 56),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [14,41] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [14,31,62] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2046,(zp false [3,20,57] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z2970 u26 26) u60 60),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z459,(R (R (zp true [37,61] [32] 0 1 (by decide)) u38 38) u126 126),Z459,Z459⟩,⟨Z1361,(zp true [21,28,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3267,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩,⟨⟨Z750,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u38 38),Z750,Z750⟩,⟨Z1588,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 21 1 (by decide))⟩,⟨⟨Z1006,(zp true [11,28,38] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk107.1.2.1.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 8 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1018,(zp true [11,31,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1850,(zp false [20,23] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z184,(zp true [19,21] [16] 1 0 (by decide)),Z184,Z184⟩,⟨Z1149,(R (zp true [14,37,47] [] 0 0 (by decide)) u38 38),Z1149,Z1149⟩,⟨(R u56 Z2055 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [38,62] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1397,(zp true [21,31,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u56 Z3278 56),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(zp true [28,31,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z35,Z35⟩,⟨Z1044,(zp true [11,47,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1881,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1881,Z1881⟩,⟨(R u56 Z2796 56),(zp false [18,23,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,38] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1166,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1166,Z1166⟩,⟨(R Z2101 u120 120),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3090 124),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1466,(zp true [21,47,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3331,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R Z904 u26 26),(zp true [11,14,19] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1625,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [11,21] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z1095,(R (zp true [14,21,37] [] 0 0 (by decide)) u38 38),Z1095,Z1095⟩,⟨Z1972,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1972,Z1972⟩,⟨(R u56 Z2846 56),(zp false [18,30,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z331,(zp true [26,28] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1239,(R (zp true [19,31,37] [] 0 0 (by decide)) u38 38),Z1239,Z1239⟩,⟨bk43.2.1.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z584 16),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1515 u94 94),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u38 38) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3385,(zp false [30,54,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨Z959,(zp true [11,19,47] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1676 u80 80) u92 92),(R (zp true [37,41,47] [] 0 0 (by decide)) u38 38),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,21] [16] 1 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,(zp true [14,26,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2017,(zp false [3,18,57] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2864 56),(zp false [20,24,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z402 u70 70),(zp true [31,47] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1290 90),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3237,(zp false [24,39,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1577,(zp true [26,28,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z995,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u38 38) u87 87),Z995,Z995⟩,⟨Z1779,(zp false [3,39] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨(R u124 Z2663 124),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(zb 51 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 61 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1025,(zp true [11,31,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1862,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z1862,Z1862⟩,⟨(R u56 Z2749 56),(zp false [18,20,51] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z189,(R (zp true [19,37] [32] 0 1 (by decide)) u38 38),Z189,Z189⟩,⟨Z1153,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z2077,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [20,30,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1409 u92 92),(R (zp true [21,35,37] [] 0 0 (by decide)) u38 38),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 Z3296 124),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u38 38),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1605,(R (zp true [28,37,47] [] 0 0 (by decide)) u38 38),Z1605,Z1605⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,21] [16] 1 0 (by decide)) u8 8),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1065,(zp true [14,19,26] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1886,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨Z2830,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(zp true [21,47] [32] 0 1 (by decide)),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1173,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1173,Z1173⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1474,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u38 38) u87 87),Z1474,Z1474⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3353,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z908 u26 26),(zp true [11,14,28] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1633 16),(zp true [31,41,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1099,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1099,Z1099⟩,⟨Z1983,(zp false [3,17,51] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2850 56),(zp false [18,51,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z344,(zp true [26,47] [16] 1 0 (by decide)),Z344,Z344⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),(zp false [3,53,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3171,(zp false [23,53,54] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u38 38),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1523,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u38 38) u87 87),Z1523,Z1523⟩,⟨Z2435,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2435,Z2435⟩,⟨Z3415,(zp false [39,53,54] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z982,(zp true [11,21,28] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [37,47,62] [] 0 0 (by decide)) u38 38),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [14,26] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1115,(zp true [14,28,47] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2025,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1343 90),(zp true [21,26,35] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3258,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u87 87),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1581,(zp true [26,31,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 18 3 (by decide))⟩,⟨⟨Z999,(zp true [11,26,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1784,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1784,Z1784⟩,⟨(R Z2677 u120 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1034,(zp true [11,35,62] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1873,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [18,23,24] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z193,(zp true [21,26] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1157,(zp true [19,21,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2086,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2086,Z2086⟩,⟨bk107.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1418,(R (zp true [21,37,41] [] 0 0 (by decide)) u38 38),Z1418,Z1418⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u38 38),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1614,(zp true [28,47,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1077,(zp true [14,19,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1890,(zp false [3,6,39] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(zp true [21,62] [32] 0 1 (by decide)),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨(R u56 Z1205 56),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,(zp false [3,30,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1492,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1492,Z1492⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [5,27,30] [] 0 0 (by decide)) u70 70) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3372,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z926 90),(zp true [11,14,41] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u16 Z1641 16),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u38 38),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1103,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1103,Z1103⟩,⟨(R Z1992 u70 70),(zp false [3,18,23] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2854 56),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [28,37] [32] 0 1 (by decide)) u38 38),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,(R (zp true [19,37,62] [] 0 0 (by decide)) u38 38),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3179,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3179,Z3179⟩⟩,⟨⟨Z618,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u87 87),Z618,Z618⟩,⟨(R Z1541 u26 26),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2478,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),Z2478,Z2478⟩,(zb 14 1 (by decide))⟩,⟨⟨Z986,(zp true [11,21,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R Z1753 u38 38),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [14,35] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1125,(zp true [14,31,41] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2041,(zp false [3,20,39] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2942,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [37,41] [16] 1 0 (by decide)) u38 38),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [21,28,35] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3263,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u38 38),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1585,(R (zp true [26,37,47] [] 0 0 (by decide)) u38 38),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1003,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.2.2.1,(zp false [17,30,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 62 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u38 38) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1877,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1877,Z1877⟩,⟨(R Z2785 u126 126),(zp false [18,23,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [21,31] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1161,(R (zp true [19,21,37] [] 0 0 (by decide)) u38 38),Z1161,Z1161⟩,⟨(R Z2096 u120 120),(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z512,Z512⟩,⟨(R Z1434 u26 26),(zp true [21,38,47] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3320,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1621,(zp true [31,35,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 28 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1090 u87 87),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨bk109.1.1.2.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2842 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z322 u8 8),(R (R (zp true [22,37] [32] 0 1 (by decide)) u38 38) u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1216 56),(zp true [19,26,62] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2203,(zp false [3,33,54] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,30,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u38 38),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3378,(zp false [30,51,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z941,(zp true [11,19,26] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1660,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u38 38) u126 126),Z1660,Z1660⟩,⟨Z2575,(zp false [17,20,24] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1107,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1107,Z1107⟩,⟨Z1996,(zp false [3,18,30] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2858 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z389,(zp true [28,62] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u90 Z1281 90),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3232,(zp false [24,30,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,21,35] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1573,Z1573⟩,⟨(R Z2485 u80 80),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z991,(zp true [11,21,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1768,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1768,Z1768⟩,⟨(R u56 Z2640 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [14,47] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R Z1143 u94 94),(R (zp true [14,35,37] [] 0 0 (by decide)) u38 38),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,(zp false [3,23,24] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2972 u26 26) u60 60),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z463,(R (zp true [37,62] [32] 0 1 (by decide)) u38 38),Z463,Z463⟩,⟨Z1362,(zp true [21,28,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3268,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩,⟨⟨Z764,(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),Z764,Z764⟩,⟨Z1589,(zp true [26,47,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1007,(zp true [11,28,41] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1833,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1833,Z1833⟩,⟨bk113.2.2.1.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 57 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
