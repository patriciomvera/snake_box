import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21593 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954865385248292922) (lf 155653) (lf 155653)) (node (lf 11585104751532957909018) (lf 1008911877701107776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 140748494503956) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 13892706443) (lf 6863008534118911098904) (lf 13892706443) (lf 13892706443)) (node (lf 125907840344261) (lf 116012436029452) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 9003074047650059616292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408249)) (node (node (lf 1843393) (lf 7600923336363444011038) (lf 1843393) (lf 1843393)) (node (lf 100949364644900102929465414) (lf 792708304429285384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363561) (lf 1098979476094484530) (lf 141303419363561) (lf 141303419363561)) (lf 1008913529518686238)) (node (node (lf 11879669927) (lf 918834387863830582) (lf 11879669927) (lf 11879669927)) (node (lf 778329) (lf 140748628738060) (lf 778329) (lf 778329)) (lf 16846315707) (lf 123156242038880))) (node (node (node (lf 872488965) (lf 927851484065415240) (lf 872488965) (lf 872488965)) (node (lf 69823350956063) (lf 1144024264971616328) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909264) (lf 140749434142740) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440961)) (node (node (lf 46730922074131) (lf 8855301930079440338968) (lf 46730922074131) (lf 46730922074131)) (node (lf 57729259987013) (lf 140752454975524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 8781695105466144456742) (lf 16846250155) (lf 16846250155)) (lf 3408255)) (node (node (lf 125355399856260) (lf 9371864810638310735902) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 7674647250169005228040) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 1062977067757174888) (lf 7852679219) (lf 7852679219)) (lf 107214598537270)) (node (node (lf 7583703081) (lf 7822284280641524072506) (lf 7583703081) (lf 7583703081)) (node (lf 1728711) (lf 1098975073886666764) (lf 1728711) (lf 1728711)) (lf 141304358985967) (lf 819738704729260056))) (node (node (node (lf 10134560903) (lf 1080977169931173966) (lf 10134560903) (lf 10134560903)) (node (lf 12819292319) (lf 113258020143182) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 7231889378995314442276) (lf 1597603) (lf 1597603)) (lf 3244369)) (node (node (lf 1253401) (lf 954846691940007960) (lf 1253401) (lf 1253401)) (node (lf 8560226109437932765320) (lf 140752455073840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233612) (lf 1062950678538584106) (lf 130307833233612) (lf 130307833233612)) (lf 112163273441356)) (node (node (lf 57727649128457) (lf 7084369471799921393704) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353743) (lf 1153055654153191432) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443654356) (lf 1153055658985029712) (lf 16443654356) (lf 16443654356)) (lf 1008913531800387648)) (node (node (lf 102816619585683) (lf 1008908579166224442) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973286937) (lf 140750642249740) (lf 5973286937) (lf 5973286937)) (lf 3195139) (lf 900806796556959774))) (node (node (node (lf 1006739467) (lf 9664692344) (lf 1006739467) (lf 1006739467)) (node (lf 17248559281) (lf 131949717815408) (lf 17248559281) (lf 17248559281)) (node (lf 16443547813) (lf 1153019372147982372) (lf 16443547813) (lf 16443547813)) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 756691606870229022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928820162629) (lf 140753327775852) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 1153019372953288752) (lf 17114734831) (lf 17114734831)) (lf 1008913529116033048)) (node (node (lf 8560118009301034123400) (lf 1144006672785539112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 679955) (lf 101166075904012) (lf 679955) (lf 679955)) (lf 16577781943) (lf 113262784872526)) (node (node (lf 11437512784544503480342) (lf 7822338327135587500096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007691) (lf 8560027918612425900046) (lf 1007691) (lf 1007691)) (lf 3424537) (lf 92368641425448)))) (node (node (node (node (lf 1138821) (lf 102264246075450) (lf 1138821) (lf 1138821)) (node (lf 16845856947) (lf 1080969472007602240) (lf 16845856947) (lf 16845856947)) (node (lf 1827023) (lf 792726996127137812) (lf 1827023) (lf 1827023)) (lf 3391797)) (node (node (lf 7600770206283894702214) (lf 819738703387082776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 117111747289221) (lf 17181696012) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 6494019617145101828134) (lf 132506789404841) (lf 132506789404841)) (lf 3506553)) (node (node (lf 417827) (lf 864777997927317534) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 7674584199774221926408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347121) (lf 8707908135768241799218) (lf 141303419347121) (lf 141303419347121)) (lf 89620801880094)) (node (node (lf 11879637135) (lf 954863184882860086) (lf 11879637135) (lf 11879637135)) (node (lf 680007) (lf 882798990016725004) (lf 680007) (lf 680007)) (lf 1711436586065756268) (lf 123158389555296))) (node (node (node (lf 2483134469) (lf 109960827437128) (lf 2483134469) (lf 2483134469)) (node (lf 69823216672799) (lf 954875279510765644) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 1062957271447273492) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 7527172385566955733016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 44535120437257) (lf 950357389318963242) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501035) (lf 6567833617236861780010) (lf 8389501035) (lf 8389501035)) (lf 13087211555)) (node (node (lf 10847144904496058220550) (lf 8265096195010743402526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843418185) (lf 1098979473275912200) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 1071986466035187820) (lf 16577880243) (lf 16577880243)) (lf 954865386523361338)) (node (node (lf 11879653521) (lf 864793391358541882) (lf 11879653521) (lf 11879653521)) (node (lf 1630359) (lf 1044932977064558604) (lf 1630359) (lf 1630359)) (lf 9445881518900173848766) (lf 918817896531591192))) (node (node (node (lf 13356032135) (lf 1008922874427998292) (lf 13356032135) (lf 13356032135)) (node (lf 1581121) (lf 1008922873085821012) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8781415881189735350308) (lf 7852597349) (lf 7852597349)) (lf 3490133)) (node (node (lf 10330573011789929414664) (lf 1008889887468552216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663051) (lf 127557510299752) (lf 1663051) (lf 1663051)) (node (lf 62129856897103) (lf 8707908131370195288106) (lf 62129856897103) (lf 62129856897103)) (lf 131954482741360)) (node (node (lf 128104447402149) (lf 8265006128515753967656) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724066449) (lf 90162369560588) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1153055660595642472) (lf 2023543) (lf 2023543)) (lf 107215269625920)) (node (node (lf 1089971177395601554) (lf 1080966173472718906) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564368537) (lf 1071984262045827084) (lf 14564368537) (lf 14564368537)) (lf 3293443) (lf 1008893187614048286))) (node (node (node (lf 13624500363) (lf 7379409281792660979736) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 950352988990685192) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1071957877390688292) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 999903581552427150) (lf 7084369466302363254814) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 100344827939109294114947140) (lf 747672307484426248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 140749837828144) (lf 17114718415) (lf 17114718415)) (lf 1144003925751349272)) (node (node (lf 15772115115) (lf 837769594571014198) (lf 15772115115) (lf 15772115115)) (node (lf 1728659) (lf 1044925280483049484) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312) (lf 1008922871206674499)) (node (node (lf 9076653869361651925158) (lf 918839885421969472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 828755799454334990) (lf 1827019) (lf 1827019)) (lf 3359007) (lf 900819990696493110)))) (node (node (node (node (lf 1204359) (lf 927847086018904128) (lf 1204359) (lf 1204359)) (node (lf 1581243) (lf 1144019866925105216) (lf 1581243) (lf 1581243)) (node (lf 12986944728738600517712) (lf 801737494051029012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506487)) (node (node (lf 11879456905) (lf 8264979098121896673304) (lf 11879456905) (lf 11879456905)) (node (lf 1630279) (lf 17181696020) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8707655927592038826022) (lf 7449976939) (lf 7449976939)) (lf 3375485)) (node (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 6494019600652427411464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419117745) (lf 1062953978012991550) (lf 141303419117745) (lf 141303419117745)) (lf 107213658980392)) (node (node (lf 11476983951) (lf 1008906380411404342) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 1098971775351734284) (lf 581655) (lf 581655)) (lf 1711436585663037532) (lf 131954482577520))) (node (node (node (lf 4630814725) (lf 954875280852942924) (lf 4630814725) (lf 4630814725)) (node (lf 140200686117047) (lf 1080976068808933452) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 140753326931988) (lf 1925351) (lf 1925351)) (lf 3424585)) (node (node (lf 10268893331) (lf 8855355973274968883224) (lf 10268893331) (lf 10268893331)) (node (lf 99135164195684672269221896) (lf 1044951123436044330) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194637) (lf 8707655929791062081578) (lf 7584194637) (lf 7584194637)) (lf 107212585435160)) (node (node (lf 15503532199) (lf 8855446048566051340318) (lf 15503532199) (lf 15503532199)) (node (lf 12396716473473078771784) (lf 8560226073697495678984) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566579) (lf 1153035866567475262) (lf 8389566579) (lf 8389566579)) (lf 1080971125435793466)) (node (node (lf 132504104607913) (lf 8265060181606887161914) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 127555697704972) (lf 6510288981) (lf 6510288981)) (lf 141303419248833) (lf 1080947483117223960))) (node (node (node (lf 9740205152082650513412) (lf 1144030863249358932) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 175926223028272) (lf 1144030862041350228) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 828759099465662500) (lf 15906709733) (lf 15906709733)) (lf 3490135)) (node (node (lf 14564139161) (lf 1080947481775046680) (lf 14564139161) (lf 14564139161)) (node (lf 13893214411) (lf 134152767570015) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143666995278) (lf 1153051258388316202) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 10939924604)) (node (node (lf 101716168319113) (lf 7822320299542938452008) (lf 101716168319113) (lf 101716168319113)) (node (lf 8855446076609906966728) (lf 12348194828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121147447) (lf 1144024269602144328)) (node (node (lf 7852154901) (lf 7600959383852160712768) (lf 7852154901) (lf 7852154901)) (node (lf 778333) (lf 1099008059235991564) (lf 778333) (lf 778333)) (lf 3178761) (lf 1144001176435408926))) (node (node (node (lf 43432789794823) (lf 8855148807692109463576) (lf 43432789794823) (lf 43432789794823)) (node (lf 1613893) (lf 122606552645644) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1153029267752779812) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 1843359) (lf 819742001653530654) (lf 1843359) (lf 1843359)) (node (lf 130306155323595) (lf 101164196659208) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946257) (lf 1153035865627951152) (lf 62129856946257) (lf 62129856946257)) (lf 878304192522305566)) (node (node (lf 7315267627) (lf 7600923349557583544374) (lf 7315267627) (lf 7315267627)) (node (lf 102762089264516544363790356) (lf 140748494503948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523849851) (lf 116561319755860)) (node (node (lf 106115288719529) (lf 927847084408291392) (lf 106115288719529) (lf 106115288719529)) (node (lf 137453853360330) (lf 1044936278150021134) (lf 137453853360330) (lf 137453853360330)) (lf 3490079) (lf 1080963975791640630)))) (node (node (node (node (lf 1597579) (lf 105562780926016) (lf 1597579) (lf 1597579)) (node (lf 35738356244511) (lf 1080973869785677896) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 1062946276330831892) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244351)) (node (node (lf 3422724115) (lf 7379562404179991855128) (lf 3422724115) (lf 3422724115)) (node (lf 13490512007) (lf 1004399484933111844) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 1062950678270148646) (lf 15906726091) (lf 15906726091)) (lf 3506557)) (node (node (lf 92370051022980) (lf 8265060166213724373022) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712209) (lf 6567833598545164107784) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 140750643200068) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1008906383028650038)) (node (node (lf 1071961176731369638) (lf 100063880609846) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1827033) (lf 855780690384781324) (lf 1827033) (lf 1827033)) (lf 14093884496544902398014) (lf 139651063988344))) (node (node (node (lf 107763146489989) (lf 112159850725452) (lf 107763146489989) (lf 107763146489989)) (node (lf 140200551866551) (lf 954876379022393422) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 8781397866791225835556) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 10671546503) (lf 927825094444171288) (lf 10671546503) (lf 10671546503)) (node (lf 128107132035269) (lf 140752455024682) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152652) (lf 8707664936990316838954) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 107214867136570)) (node (node (lf 26940786663433) (lf 1080950780309930014) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858316945) (lf 8707908112678497615880) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 1153055658179723332) (lf 8389566565) (lf 8389566565)) (lf 107214866972730)) (node (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 17181376524) (lf 6510288969) (lf 6510288969)) (lf 1157564758318907584) (lf 756691608480841758))) (node (node (node (lf 6198790635083801870468) (lf 1144037460319125600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953526449) (lf 9372026976508780085344) (lf 12953526449) (lf 12953526449)) (node (lf 16443613413) (lf 9002803831672416895012) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 3959676955) (lf 1143997876692549656) (lf 3959676955) (lf 3959676955)) (node (lf 13893197963) (lf 140751649931332) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735783) (lf 7231925414389403238448) (lf 140203907735783) (lf 140203907735783)) (lf 878288798956634136)) (node (node (lf 128105521160329) (lf 1008898683830009896) (lf 128105521160329) (lf 128105521160329)) (node (lf 8855446076609772716176) (lf 17180033036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114783987) (lf 112163273277516)) (node (node (lf 1499191) (lf 900825486644019264) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 140753863868428) (lf 761883) (lf 761883)) (lf 3326223) (lf 927833891879370792))) (node (node (node (lf 113810124972175) (lf 8264898033328603856920) (lf 113810124972175) (lf 113810124972175)) (node (lf 97926681079912863791333380) (lf 122607358050316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 8707908128071660404772) (lf 66528037642313) (lf 66528037642313)) (lf 3342703)) (node (node (lf 1581209) (lf 837756400163045406) (lf 1581209) (lf 1581209)) (node (lf 129756332400842) (lf 1098953083653816328) (lf 129756332400842) (lf 129756332400842)) (node (lf 62129722499121) (lf 1153051258790969392) (lf 62129722499121) (lf 62129722499121)) (lf 918841536971112478)) (node (node (lf 3288637453) (lf 864791192066850870) (lf 3288637453) (lf 3288637453)) (node (lf 118761551708356) (lf 101166210138124) (lf 118761551708356) (lf 118761551708356)) (lf 8523833403) (lf 1080987063388209187)) (node (node (lf 105565532897432) (lf 954868682172563520) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241820749) (lf 792723697592205332) (lf 6241820749) (lf 6241820749)) (lf 3227943) (lf 864793392700719162))))) (node (node (node (node (node (lf 548869) (lf 1008908580776837178) (lf 548869) (lf 548869)) (node (lf 12819325107) (lf 1008911877969543232) (lf 12819325107) (lf 12819325107)) (node (lf 1040479) (lf 792724797103849492) (lf 1040479) (lf 1040479)) (lf 3162419)) (node (node (lf 10671480967) (lf 7084369463003828371480) (lf 10671480967) (lf 10671480967)) (node (lf 125908377215173) (lf 129756532932620) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 1153051257985663012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424633)) (node (node (lf 1008911880251703440) (lf 7822284265248361283614) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 100948774286038799349235726) (lf 936823494652624904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363505) (lf 140749837844530) (lf 141303419363505) (lf 141303419363505)) (lf 1080971123556745246)) (node (node (lf 12819243179) (lf 927841587118587958) (lf 12819243179) (lf 12819243179)) (node (lf 729159) (lf 792726996127137804) (lf 729159) (lf 729159)) (lf 16846250171) (lf 123153356161091))) (node (node (node (lf 1409359877) (lf 954873081829687368) (lf 1409359877) (lf 1409359877)) (node (lf 34638576148511) (lf 9371873843126332932172) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 129754720993300) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 1677893637) (lf 864774699392434200) (lf 1677893637) (lf 1677893637)) (node (lf 40136939708425) (lf 950352991003951142) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 9003074048749571244070) (lf 15772246187) (lf 15772246187)) (lf 3441023)) (node (node (lf 1368103) (lf 8265069173412979130398) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 8707664918298619166728) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 1071984267011932264) (lf 16577896691) (lf 16577896691)) (lf 864793393975787578)) (node (node (lf 7583834161) (lf 8265006138411358617658) (lf 7583834161) (lf 7583834161)) (node (lf 2023635) (lf 140749299908620) (lf 2023635) (lf 2023635)) (lf 9445881521099734106334) (lf 837753103238774808))) (node (node (node (lf 13355786375) (lf 113259362320462) (lf 13355786375) (lf 13355786375)) (node (lf 17114325175) (lf 1144027563506466894) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 7674611236765148987428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375445)) (node (node (lf 13745439023113) (lf 954846692208443416) (lf 13745439023113) (lf 13745439023113)) (node (lf 8560262138234951729288) (lf 116010826219570) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957302001868) (lf 1098979475557613610) (lf 131957302001868) (lf 131957302001868)) (lf 123156242235488)) (node (node (lf 97318121824421) (lf 7084387486198430908456) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595473) (lf 738668406630367244) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706416615636) (lf 8781713156148537688168) (lf 134706416615636) (lf 134706416615636)) (lf 105564055994432)) (node (node (lf 133603213631667) (lf 1008908579434659898) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901657) (lf 1044949469739221004) (lf 8120901657) (lf 8120901657)) (lf 3219847) (lf 918821195066474526))) (node (node (node (lf 2885804043) (lf 139647641436280) (lf 2885804043) (lf 2885804043)) (node (lf 2105537) (lf 1144046255204139120) (lf 2105537) (lf 2105537)) (node (lf 15369543845) (lf 855785095276511268) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 10551960982613777367054) (lf 756691607138664478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535388872717) (lf 140753864646772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 855785096081817648) (lf 16175194319) (lf 16175194319)) (lf 89620399194136)) (node (node (lf 8560118009301034107016) (lf 1144006672785571880) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1745107) (lf 855774093314916364) (lf 1745107) (lf 1745107)) (lf 13872496543863466164312) (lf 113262784905294)) (node (node (lf 101717107957927) (lf 8265060184905422045248) (lf 101717107957927) (lf 101717107957927)) (node (lf 614427) (lf 8707601871202370748430) (lf 614427) (lf 614427)) (lf 3473689) (lf 1144006673993547816)))) (node (node (node (node (lf 1204357) (lf 1144016569598197818) (lf 1204357) (lf 1204357)) (node (lf 16845856939) (lf 9372026958916594040896) (lf 16845856939) (lf 16845856939)) (node (lf 2089183) (lf 101166478606356) (lf 2089183) (lf 2089183)) (lf 3359031)) (node (node (lf 9731956873) (lf 9371765728147973521432) (lf 9731956873) (lf 9731956873)) (node (lf 8412634141899923931268) (lf 116009885581332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 828755801064947750) (lf 132506789388457) (lf 132506789388457)) (lf 3539321)) (node (node (lf 1351843) (lf 864777998195752990) (lf 1351843) (lf 1351843)) (node (lf 131405666967755) (lf 8781388844198808289288) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057660081) (lf 8781713126461723738162) (lf 132507057660081) (lf 132507057660081)) (lf 107212987924510)) (node (node (lf 16040468647) (lf 9371900852629469298742) (lf 16040468647) (lf 16040468647)) (node (lf 974931) (lf 1044928579017981964) (lf 974931) (lf 974931)) (lf 1711436586065756252) (lf 1144037461594194016))) (node (node (node (lf 4630618117) (lf 109960827469896) (lf 4630618117) (lf 4630618117)) (node (lf 11732696719620923932726) (lf 1008918474770874444) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1990885) (lf 140751447654420) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 2080579607) (lf 900803496411463704) (lf 2080579607) (lf 2080579607)) (node (lf 57729259970569) (lf 116010826154026) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 828759099868315690) (lf 7315742797) (lf 7315742797)) (lf 83572547674136)) (node (node (lf 88859811120682653817520134) (lf 954849990474891294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 140749837500424) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315699) (lf 1099008063799459948) (lf 16846315699) (lf 16846315699)) (lf 954870335869190202)) (node (node (lf 16174686377) (lf 9371810782835944980538) (lf 16174686377) (lf 16174686377)) (node (lf 2023575) (lf 1062947375842476044) (lf 2023575) (lf 2023575)) (lf 9408965512754617893054) (lf 927825095786348568))) (node (node (node (lf 1122313) (lf 1080980468466057300) (lf 1122313) (lf 1122313)) (node (lf 175926223028272) (lf 9371954912317672259668) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 9002776810074652622884) (lf 7047258181) (lf 7047258181)) (lf 3539285)) (node (node (lf 1261056275853262856) (lf 1008889887736987672) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5302231115) (lf 129756533555308) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574799) (lf 8781695107665167712298) (lf 69826572574799) (lf 69826572574799)) (lf 9664659491)) (node (node (lf 101716705222821) (lf 864783495485456424) (lf 101716705222821) (lf 101716705222821)) (node (lf 132505178579089) (lf 91262015406092) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147507) (lf 1153055660864077932) (lf 8121147507) (lf 8121147507)) (lf 1008916280780783688)) (node (node (lf 1089973376418857106) (lf 9372026955618059157562) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272265) (lf 1099005860212703244) (lf 15101272265) (lf 15101272265)) (lf 3326211) (lf 1080950781652107294))) (node (node (node (lf 1207006482449645572) (lf 7526983234382605828120) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1614019) (lf 116010825875464) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1098979475154960420) (lf 7449927719) (lf 7449927719)) (lf 3195235)) (node (node (lf 1302681) (lf 7379517371482252951582) (lf 1302681) (lf 1302681)) (node (lf 100344237589254090412032012) (lf 765686706262343688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372026984762366017742) (lf 8707718983484380266544) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 819744752982736926)) (node (node (lf 1053944578863022218) (lf 9371783759039157452854) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 1062939679260966924) (lf 1744981) (lf 1744981)) (lf 1693419988264484952) (lf 1008922877850550356)) (node (node (lf 9076626847213796245654) (lf 9371864829330008408128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 8560054940210190172174) (lf 2056415) (lf 2056415)) (lf 3408159) (lf 927841588460765238)))) (node (node (node (node (lf 1597575) (lf 954868683783176256) (lf 1597575) (lf 1597575)) (node (lf 1573050) (lf 7822338331533634011208) (lf 1573050) (lf 1573050)) (node (lf 12986944728738600517712) (lf 101166881308692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 14026940553) (lf 837753101628162072) (lf 14026940553) (lf 14026940553)) (node (lf 5302198343) (lf 950352990869733412) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 9002803832771928522790) (lf 7449960491) (lf 7449960491)) (lf 3391869)) (node (node (lf 1351717) (lf 8855337962174994251806) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297806) (lf 828755799051681800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014896) (lf 140750240546878) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 837769597188259894)) (node (node (lf 16040419495) (lf 9371954895824997842998) (lf 16040419495) (lf 16040419495)) (node (lf 974871) (lf 140748897206284) (lf 974871) (lf 974871)) (lf 2089087) (lf 10939760760))) (node (node (node (lf 11074084997) (lf 1008918476381487180) (lf 11074084997) (lf 11074084997)) (node (lf 17114341567) (lf 9372026965513663807564) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 140753863868436) (lf 1990887) (lf 1990887)) (lf 3457353)) (node (node (lf 12282175639) (lf 918817895189413912) (lf 12282175639) (lf 12282175639)) (node (lf 99135754527523827993837576) (lf 1062965521945559082) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8389501005) (lf 9002803834970951778346) (lf 8389501005) (lf 8389501005)) (lf 89620802043934)) (node (node (lf 1384489) (lf 1008893186003435550) (lf 1384489) (lf 1384489)) (node (lf 114912858317001) (lf 8707800026287440527368) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727597867093) (lf 1153035866970128452) (lf 68727597867093) (lf 68727597867093)) (lf 102265521111098)) (node (node (lf 132503030800529) (lf 918836586887086138) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385289) (lf 129754720993292) (lf 5973385289) (lf 5973385289)) (lf 141304291786976) (lf 83572548370456))) (node (node (node (lf 110511187435657) (lf 1080987065535823968) (lf 110511187435657) (lf 110511187435657)) (node (lf 21475369008) (lf 1144030862041382996) (lf 21475369008) (lf 21475369008)) (node (lf 16443580645) (lf 7010555471708161441828) (lf 16443580645) (lf 16443580645)) (lf 3359067)) (node (node (lf 972878684850667656) (lf 9372026936926361485336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15772262603) (lf 17181597880) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735787) (lf 1153052357899960362) (lf 140203907735787) (lf 140203907735787)) (lf 13087408252)) (node (node (lf 128105521160357) (lf 7822338313941447966760) (lf 128105521160357) (lf 128105521160357)) (node (lf 8855378520966094717072) (lf 107756703088652) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800691) (lf 1008918479804039244)) (node (node (lf 7852040213) (lf 7822320312737077985344) (lf 7852040213) (lf 7852040213)) (node (lf 761939) (lf 140753326931980) (lf 761939) (lf 761939)) (lf 3293449) (lf 819747500822282280))) (node (node (node (lf 1216014781350232070) (lf 711652312061558808) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 46734412161093) (lf 116009885581324) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500754985) (lf 8560226089090658467876) (lf 66527500754985) (lf 66527500754985)) (lf 3178857)) (node (node (lf 12953313433) (lf 819742001921966110) (lf 12953313433) (lf 12953313433)) (node (lf 130305886871749) (lf 936823494652559368) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 8707908134668730171440) (lf 62129856913489) (lf 62129856913489)) (lf 864780749256523806)) (node (node (lf 2885984269) (lf 7822284278442500816950) (lf 2885984269) (lf 2885984269)) (node (lf 102762974726248130400632852) (lf 765703198936973324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615731) (lf 116561319788628)) (node (node (lf 101717107875993) (lf 927847084676726848) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 1062950676659535886) (lf 6510321749) (lf 6510321749)) (lf 3522847) (lf 100065222787126)))) (node (node (node (node (lf 1597587) (lf 105562780958784) (lf 1597587) (lf 1597587)) (node (lf 69823350956091) (lf 9372026963314640552008) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272273) (lf 1098975073886666772) (lf 15101272273) (lf 15101272273)) (lf 3350935)) (node (node (lf 12013723795) (lf 7600923333064909127704) (lf 12013723795) (lf 12013723795)) (node (lf 15503843527) (lf 116010826104868) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1098979475289178150) (lf 15906726059) (lf 15906726059)) (lf 3539325)) (node (node (lf 125355601207458) (lf 8855355976573503766558) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535523156041) (lf 7674638242969750470664) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818463007429755056) (lf 1044949475108126800) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 100066497855542)) (node (node (lf 1071961176731336846) (lf 1144014369366933558) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1777863) (lf 882802288551657484) (lf 1777863) (lf 1777863)) (lf 14093884496544365527102) (lf 139648916504700))) (node (node (node (lf 1006706695) (lf 1144026465202847820) (lf 1006706695) (lf 1006706695)) (node (lf 12819325087) (lf 9371954909019137376334) (lf 12819325087) (lf 12819325087)) (node (lf 1925283) (lf 6494019616045590200356) (lf 1925283) (lf 1925283)) (lf 3408207)) (node (node (lf 12282224791) (lf 9371873814539030609944) (lf 12282224791) (lf 12282224791)) (node (lf 128106595131529) (lf 116010826203184) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957302051044) (lf 1153019372550635562) (lf 131957302051044) (lf 131957302051044)) (lf 105564056191040)) (node (node (lf 57727649128487) (lf 86869741076510) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 8781695088973470040072) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566549) (lf 8707908152260916215888) (lf 8389566549) (lf 8389566549)) (lf 1144016570873266234)) (node (node (lf 3959873587) (lf 954865383906115642) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 1062953972912341004) (lf 8120967257) (lf 8120967257)) (lf 1157564758318907584) (lf 819742003264143390))) (node (node (node (lf 7379382255801213173892) (lf 131951059992688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1581241) (lf 123153624793184) (lf 1581241) (lf 1581241)) (node (lf 15906676933) (lf 1153018272636338212) (lf 15906676933) (lf 15906676933)) (lf 3375457)) (node (node (lf 1302559) (lf 6715371534432717832222) (lf 1302559) (lf 1302559)) (node (lf 8634004080183119200394) (lf 1062965524495695952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058063) (lf 8560090987698906873904) (lf 132507192058063) (lf 132507192058063)) (lf 819744752580083736)) (node (node (lf 6789194545579406164104) (lf 9371954888128416448552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 696403) (lf 765702099425329164) (lf 696403) (lf 696403)) (lf 16577880247) (lf 1144026468625399884)) (node (node (lf 34638307680295) (lf 900825486912454720) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 6125057700878335901710) (lf 680011) (lf 680011)) (lf 3178773) (lf 954855489643642920))) (node (node (node (lf 13892722831) (lf 756688308335345688) (lf 13892722831) (lf 13892722831)) (node (lf 97926681115941660810297348) (lf 116010422517772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 8781695104366632828964) (lf 66528037642281) (lf 66528037642281)) (lf 3482023)) (node (node (lf 1843353) (lf 9371783745845017919518) (lf 1843353) (lf 1843353)) (node (lf 129756131049668) (lf 140746615259144) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129454063665) (lf 1153055656837546032) (lf 62129454063665) (lf 62129454063665)) (lf 927848736225869854)) (node (node (lf 7315267621) (lf 864791192335286326) (lf 7315267621) (lf 7315267621)) (node (lf 134154915848402) (lf 1044926379994693644) (lf 134154915848402) (lf 134154915848402)) (lf 17114816755) (lf 1080987063388209219)) (node (node (lf 105565532782744) (lf 954868682440998976) (lf 105565532782744) (lf 105565532782744)) (node (lf 8389369941) (lf 101166075904020) (lf 8389369941) (lf 8389369941)) (lf 3260711) (lf 900822189719748666))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966174814896186) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819325099) (lf 9371954901322555981888) (lf 12819325099) (lf 12819325099)) (node (lf 778271) (lf 101166210138132) (lf 778271) (lf 778271)) (lf 3195187)) (node (node (lf 113810124955783) (lf 8264961083723387158552) (lf 113810124955783) (lf 113810124955783)) (node (lf 117111478853765) (lf 134154579509260) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487591464) (lf 1153052357497307172) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3449251)) (node (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 1062924286098046984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 8707746006181656166450) (lf 141303419347177) (lf 141303419347177)) (lf 89620801847326)) (node (node (lf 11879669903) (lf 8265096208204882935862) (lf 11879669903) (lf 11879669903)) (node (lf 974937) (lf 801734195516096524) (lf 974937) (lf 974937)) (lf 1144052310303654074) (lf 123158389522528))) (node (node (node (lf 4630585349) (lf 1008916277358231624) (lf 4630585349) (lf 4630585349)) (node (lf 69823216705591) (lf 8265096220299510841420) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 134152767569940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 46730922074117) (lf 864774699660869656) (lf 46730922074117) (lf 46730922074117)) (node (lf 57729259986953) (lf 950356289807319082) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1153051258119880742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791)) (node (node (lf 10846928731713944436742) (lf 8855364983772758523934) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62128917192783) (lf 936849886690279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1099005864776204392) (lf 16846332147) (lf 16846332147)) (lf 900827140340645946)) (node (node (lf 62126769446953) (lf 8855301948771138011194) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 101167015542796) (lf 1728663) (lf 1728663)) (lf 9445881521099733975230) (lf 864774701003046936))) (node (node (node (lf 10134610055) (lf 113259362353230) (lf 10134610055) (lf 10134610055)) (node (lf 140200551833759) (lf 1144027563506499662) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 8560054952304818077732) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 1261021641035644936) (lf 9371900836136794882072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8560262142083443769480) (lf 140752455090226) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 140749837778986) (lf 1957999) (lf 1957999)) (lf 123158389719136)) (node (node (lf 101716168335525) (lf 837761897989619752) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085556937) (lf 101164599328780) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 9003074085033454960744) (lf 134706416615636) (lf 134706416615636)) (lf 107215269593152)) (node (node (lf 837769598262853778) (lf 9371954898024021098554) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272277) (lf 140751447654412) (lf 15101272277) (lf 15101272277)) (lf 3252619) (lf 927828394321231902))) (node (node (node (lf 11476787339) (lf 139647641436284) (lf 11476787339) (lf 11476787339)) (node (lf 17248559281) (lf 1144046255204171888) (lf 17248559281) (lf 17248559281)) (node (lf 7449944167) (lf 936849888569327652) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 9371702681051725103134) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 59928820162573) (lf 140753864745076) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 1062950678941237296) (lf 17114718443) (lf 17114718443)) (lf 107212585238552)) (node (node (lf 10994736881380117200906) (lf 7084387493895012302902) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728707) (lf 882795691481792524) (lf 1728707) (lf 1728707)) (lf 1693419988264583272) (lf 1144027568137027662)) (node (node (lf 101717107957911) (lf 8855355995265201438784) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007643) (lf 1153011674090078222) (lf 1007643) (lf 1007643)) (lf 3490073) (lf 837769595913191478)))) (node (node (node (node (lf 1597573) (lf 900825488254632000) (lf 1597573) (lf 1597573)) (node (lf 138001260109995) (lf 105561438748736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826975) (lf 1062942977795899412) (lf 1826975) (lf 1826975)) (lf 3408183)) (node (node (lf 11879456911) (lf 7084387477402337886232) (lf 11879456911) (lf 11879456911)) (node (lf 8412670170696942895236) (lf 14161477652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 8707628905994274553894) (lf 132506789159081) (lf 132506789159081)) (lf 3187075)) (node (node (lf 1368227) (lf 9371810767442782191646) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 7674593206973476683784) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 1153051258925187122) (lf 141303419314385) (lf 141303419314385)) (lf 1144003926154002462)) (node (node (lf 16040583345) (lf 8855446061760190873654) (lf 16040583345) (lf 16040583345)) (node (lf 778263) (lf 1062942977795899404) (lf 778263) (lf 778263)) (lf 1711436586065690716) (lf 1144037463741677664))) (node (node (node (lf 2483200005) (lf 1144024266179592264) (lf 2483200005) (lf 2483200005)) (node (lf 12953575611) (lf 1008918475039309900) (lf 12953575611) (lf 12953575611)) (node (lf 1876163) (lf 1062977062656868372) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 3691192343) (lf 900803496679899160) (lf 3691192343) (lf 3691192343)) (node (lf 57729796874249) (lf 950367284923760682) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 7231916403891613597738) (lf 68727060930637) (lf 68727060930637)) (lf 89620399390744)) (node (node (lf 10847144912192639614982) (lf 954849990743326750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192777) (lf 7674701293364533772296) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 140753327554668) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008908582051905594)) (node (node (lf 16174817457) (lf 900822188377571386) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002143725928598) (lf 140749434142732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358904033) (lf 954846693550620696))) (node (node (node (lf 40133852209159) (lf 116557897203796) (lf 40133852209159) (lf 40133852209159)) (node (lf 21475369022) (lf 1080980466855444564) (lf 21475369022) (lf 21475369022)) (node (lf 7852630117) (lf 1153014974101405732) (lf 7852630117) (lf 7852630117)) (lf 3359063)) (node (node (lf 1261056275853246472) (lf 9371954879332323426328) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7181279307) (lf 129757338861676) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324303) (lf 8781713122063677227050) (lf 69826438324303) (lf 69826438324303)) (lf 9664659523)) (node (node (lf 97318121808009) (lf 864783495753891880) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353737) (lf 93461307097100) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523817079) (lf 1153055660998295662) (lf 8523817079) (lf 8523817079)) (lf 109964249989192)) (node (node (lf 3422855189) (lf 102262903865402) (lf 3422855189) (lf 3422855189)) (node (lf 14564270233) (lf 140753058463756) (lf 14564270233) (lf 14564270233)) (lf 3350935) (lf 86871083253790))) (node (node (node (lf 1171471) (lf 7822131139562495524888) (lf 1171471) (lf 1171471)) (node (lf 1630403) (lf 14160134156) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 140749837729828) (lf 16577781927) (lf 16577781927)) (lf 3260771)) (node (node (lf 1302673) (lf 8264961087021922041886) (lf 1302673) (lf 1302673)) (node (lf 100344827939109294114947084) (lf 792708304429219848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 8707746005082144538672) (lf 1974385) (lf 1974385)) (lf 878301993499017246)) (node (node (lf 3288686629) (lf 7379562420672666271798) (lf 3288686629) (lf 3288686629)) (node (lf 64327135043605) (lf 1071946878649925644) (lf 64327135043605) (lf 64327135043605)) (lf 1693419988130267224) (lf 1080980471888609364)) (node (node (lf 9076653869361651826838) (lf 8265069192104676802624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 9002803819577788989454) (lf 1728715) (lf 1728715)) (lf 3440927) (lf 954863186225037366)))) (node (node (node (node (lf 1204363) (lf 1008911879311720512) (lf 1204363) (lf 1204363)) (node (lf 1564735) (lf 8855392028460266979400) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 882802288551657492) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 14027202705) (lf 837753101896597528) (lf 14027202705) (lf 14027202705)) (node (lf 13893181639) (lf 1004396186398179364) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 828760199111524390) (lf 16040960235) (lf 16040960235)) (lf 3416479)) (node (node (lf 335909) (lf 900806795214782494) (lf 335909) (lf 335909)) (node (lf 8781650092566125265038) (lf 7674611221371986198536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8892402629997261095088) (lf 1044942878038360132) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 900827140072210486)) (node (node (lf 16040583339) (lf 1080963974181027894) (lf 16040583339) (lf 16040583339)) (node (lf 103367511432038938879508502) (lf 801737494051029004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 69827243729007) (lf 13087244408))) (node (node (node (lf 13221568645) (lf 1080976070419546188) (lf 13221568645) (lf 13221568645)) (node (lf 12819325111) (lf 1144026463994839116) (lf 12819325111) (lf 12819325111)) (node (lf 1892515) (lf 828753601907441700) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 10671546515) (lf 7822347312344609701912) (lf 10671546515) (lf 10671546515)) (node (lf 114912455614661) (lf 1098994318964588586) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 1153018273038991402) (lf 132507057873101) (lf 132507057873101)) (lf 107212988088350)) (node (node (lf 22542605918217) (lf 1008893186271871006) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389599349) (lf 9003074065242245660740) (lf 8389599349) (lf 8389599349)) (lf 107214866939962)) (node (node (lf 132504104607889) (lf 9371864826031473524794) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 130854232637452) (lf 8120901717) (lf 8120901717)) (lf 141304291786944) (lf 83572548403224))) (node (node (node (lf 110512261177481) (lf 123154966970464) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953575609) (lf 1080987063925211232) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 7674638258362913259556) (lf 15638241477) (lf 15638241477)) (lf 3391835)) (node (node (lf 2080595987) (lf 83571206193176) (lf 2080595987) (lf 2080595987)) (node (lf 13758980235) (lf 950373883738456132) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090831) (lf 1153055656434892842) (lf 132507192090831) (lf 132507192090831)) (lf 139648916652158)) (node (node (lf 128104447385737) (lf 8855446054063609479208) (lf 128104447385737) (lf 128104447385737)) (node (lf 8855446076609906966672) (lf 127550328307724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523800679) (lf 1080976073842098252)) (node (node (lf 169332575715364) (lf 8265042170506912530496) (lf 169332575715364) (lf 169332575715364)) (node (lf 761931) (lf 1099009158747635724) (lf 761931) (lf 761931)) (lf 3244301) (lf 837761899331797032))) (node (node (node (lf 1216014782356905990) (lf 711652312329994264) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 55530505183301) (lf 122606955347980) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 8707800041680603316260) (lf 66528037642341) (lf 66528037642341)) (lf 3309929)) (node (node (lf 12953313425) (lf 7084387480700872769566) (lf 12953313425) (lf 12953313425)) (node (lf 1062963875027697860) (lf 1044909887320064008) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913457) (lf 9003056039848619868208) (lf 62129856913457) (lf 62129856913457)) (lf 918821190502735902)) (node (node (lf 7315218469) (lf 8265006136212335362102) (lf 7315218469) (lf 7315218469)) (node (lf 102762974708232082422267924) (lf 792724797103849484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8389615723) (lf 1144030864524427348)) (node (node (lf 864792845495894168) (lf 8265096213702441074752) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321741) (lf 8707908115977032499214) (lf 6510321741) (lf 6510321741)) (lf 3162407) (lf 100065222819894)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144019868133081152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35738356211743) (lf 109959485259848) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821465) (lf 140749299908628) (lf 17248821465) (lf 17248821465)) (lf 3375425)) (node (node (lf 115460667523219) (lf 7822284261949826400280) (lf 115460667523219) (lf 115460667523219)) (node (lf 8486430125394151096454) (lf 140748494888996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 140749837746214) (lf 16846282987) (lf 16846282987)) (lf 3359103)) (node (node (lf 1026913085091496068) (lf 918821193455861790) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412365) (lf 8707655911099364409352) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 1062963873617641552) (lf 1990771) (lf 1990771)) (lf 107214598504502)) (node (node (lf 1450033) (lf 1144014369366966326) (lf 1450033) (lf 1450033)) (node (lf 2023641) (lf 1044931877552914444) (lf 2023641) (lf 2023641)) (lf 14093884494345342271550) (lf 711652313672171544))) (node (node (node (lf 2617319431) (lf 954876380364570702) (lf 2617319431) (lf 2617319431)) (node (lf 17114325179) (lf 1080977168320561230) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 6567806592340562624548) (lf 1990851) (lf 1990851)) (lf 3457359)) (node (node (lf 12282159239) (lf 8265096191712208519192) (lf 12282159239) (lf 12282159239)) (node (lf 8560262142083443769540) (lf 122607895969840) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080994218402152652) (lf 882806693443436586) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 107215269789760)) (node (node (lf 57727112241161) (lf 1144001175227400222) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 9003074032256896827400) (lf 132505178595529) (lf 132505178595529)) (node (lf 134706416615636) (lf 9003074071839315427408) (lf 134706416615636) (lf 134706416615636)) (lf 927848738507571264)) (node (node (lf 7717969971) (lf 9371900854828492554298) (lf 7717969971) (lf 7717969971)) (node (lf 6510288921) (lf 1062957271447273484) (lf 6510288921) (lf 6510288921)) (lf 141303352131776) (lf 837756401773658142))) (node (node (node (lf 7379454317793767399558) (lf 131951060025456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 17248559289) (lf 1144037459111116896) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 828760198977306660) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 6862945487022662680606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1679437) (lf 140751447679056) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 8707664940288851722288) (lf 16175194343) (lf 16175194343)) (lf 837759151089598488)) (node (node (lf 8560118009301034123428) (lf 1080956277599633448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 680003) (lf 792723697592205324) (lf 680003) (lf 680003)) (lf 17114783975) (lf 954876383787122766)) (node (node (lf 11437512784544503578646) (lf 9371846814931498893376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007699) (lf 6272631653468280750094) (lf 1007699) (lf 1007699)) (lf 3375385) (lf 1008898685172187176))) (node (node (node (lf 10671480971) (lf 756688308603781144) (lf 10671480971) (lf 10671480971)) (node (lf 97926681115943859833552900) (lf 14161477644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 1153049058962374692) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 1581201) (lf 7379562407478526738462) (lf 1581201) (lf 1581201)) (node (lf 129756332400836) (lf 7674485120582419595272) (lf 129756332400836) (lf 129756332400836)) (node (lf 141303419363565) (lf 882806693980307506) (lf 141303419363565) (lf 141303419363565)) (lf 954870333990141982)) (node (node (lf 7315267597) (lf 9371810780636921724982) (lf 7315267597) (lf 7315267597)) (node (lf 134154714497220) (lf 1062940778772611084) (lf 134154714497220) (lf 134154714497220)) (lf 17114816747) (lf 1080987068958376032)) (node (node (lf 1531963) (lf 9371900858127027437632) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 882795691481792532) (lf 8389369933) (lf 8389369933)) (lf 3309863) (lf 918836588229263418))))) (node (node (node (node (node (lf 1106053) (lf 102264246042682) (lf 1106053) (lf 1106053)) (node (lf 12550824107) (lf 1080969471739166784) (lf 12550824107) (lf 12550824107)) (node (lf 1843423) (lf 1062940778772611092) (lf 1843423) (lf 1843423)) (lf 3277107)) (node (node (lf 13892837519) (lf 819738703118647320) (lf 13892837519) (lf 13892837519)) (node (lf 125908377247941) (lf 17181597708) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751488355205353373736) (lf 1153055656032239652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473785)) (node (node (lf 352291) (lf 8855301933377975222302) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 828752500516749320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 1153035865762168882) (lf 132507057856721) (lf 132507057856721)) (lf 107212987891742)) (node (node (lf 16040468651) (lf 954863184614424630) (lf 16040468651) (lf 16040468651)) (node (lf 729111) (lf 101166478606348) (lf 729111) (lf 729111)) (lf 14020088513050675347548) (lf 123156242071648))) (node (node (node (lf 1409392645) (lf 1080973871396290632) (lf 1409392645) (lf 1409392645)) (node (lf 69823216705567) (lf 954875279242330188) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 17181376532) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 5704458261) (lf 9371810764144247308312) (lf 5704458261) (lf 5704458261)) (node (lf 57729796874309) (lf 1004399485335765034) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1153055656166457382) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 10847144912192706764834) (lf 927828392979054622) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 53331750395977) (lf 1062950676256882696) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 140753059119208) (lf 16443662515) (lf 16443662515)) (lf 927848738104918074)) (node (node (lf 12953460905) (lf 864793391090106426) (lf 12953460905) (lf 12953460905)) (node (lf 2023623) (lf 882803388063301644) (lf 2023623) (lf 2023623)) (lf 9445881521099197104318) (lf 900803498022076440))) (node (node (node (lf 13355835527) (lf 1144027564714475598) (lf 13355835527) (lf 13355835527)) (node (lf 17114325151) (lf 1008922872817385556) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 8707628904894762926116) (lf 7315726437) (lf 7315726437)) (lf 3424597)) (node (node (lf 1261056275853262868) (lf 8855446045267516456984) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8560262142083443753096) (lf 116011631575108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856929871) (lf 8707746001783609655338) (lf 62129856929871) (lf 62129856929871)) (lf 131952335257712)) (node (node (lf 92919941079177) (lf 7527136365566029725736) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178579145) (lf 1098956382188716044) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443539668) (lf 1153051262549065832) (lf 16443539668) (lf 16443539668)) (lf 105564056027200)) (node (node (lf 1089973376620322978) (lf 1080966173204283450) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14564368585) (lf 1062977062656868364) (lf 14564368585) (lf 14564368585)) (lf 3285391) (lf 954849992085504030))) (node (node (node (lf 13624270987) (lf 7084261376612771282968) (lf 13624270987) (lf 13624270987)) (node (lf 1597507) (lf 139646433460344) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1062950678135930916) (lf 7986815079) (lf 7986815079)) (lf 3539297)) (node (node (lf 10671546511) (lf 6863008537417445982238) (lf 10671546511) (lf 10671546511)) (node (lf 59928551661581) (lf 74768132964360) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1098979475960266800) (lf 17114718439) (lf 17114718439)) (lf 89620399226904)) (node (node (lf 12550758539) (lf 8264979114614571089974) (lf 12550758539) (lf 12550758539)) (node (lf 1990867) (lf 936838887815544844) (lf 1990867) (lf 1990867)) (lf 1693419988264583256) (lf 1008922871206674467)) (node (node (lf 7010591510958326464662) (lf 918839885153534016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 8560036925811680657422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841) (lf 864791193677463606)))) (node (node (node (node (lf 1138823) (lf 918839886764146752) (lf 1138823) (lf 1138823)) (node (lf 1126004372998078634) (lf 1144019866925072448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 140748897206292) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 14026940559) (lf 7822257240352062128152) (lf 14026940559) (lf 14026940559)) (node (lf 8412670172895966150788) (lf 17181597716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1049465172316979368) (lf 6567833615037838524454) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3219847)) (node (node (lf 1400995) (lf 7600959365160463040542) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 8781397851398063046664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419314353) (lf 1153055656971763762) (lf 141303419314353) (lf 141303419314353)) (lf 1144021518340046878)) (node (node (lf 16040468623) (lf 1008906380142968886) (lf 16040468623) (lf 16040468623)) (node (lf 974919) (lf 1071950177184858124) (lf 974919) (lf 974919)) (lf 14020088513050675347548) (lf 131954482544752))) (node (node (node (lf 4630683653) (lf 927853683088670796) (lf 4630683653) (lf 4630683653)) (node (lf 140200686117051) (lf 9371954907919625748556) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876131) (lf 140753058463764) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 3691241495) (lf 9371846792941266337816) (lf 3691241495) (lf 3691241495)) (node (lf 99135754527527676485877828) (lf 950373881993625642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389533805) (lf 8560081977201117233194) (lf 8389533805) (lf 8389533805)) (lf 83572547936280)) (node (node (lf 12282306727) (lf 9371900839435329765406) (lf 12282306727) (lf 12282306727)) (node (lf 12396716465226540220488) (lf 7674728314962298044424) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007157) (lf 140753864425588) (lf 2007157) (lf 2007157)) (lf 1008913531397734458)) (node (node (lf 16174686353) (lf 9371846811632964010042) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 107764488110092) (lf 1777753) (lf 1777753)) (lf 141304358904001) (lf 1008889889079164952))) (node (node (node (lf 40134926082057) (lf 116557897236564) (lf 40134926082057) (lf 40134926082057)) (node (lf 175926223028272) (lf 1080980467123880020) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 6567833613938326896676) (lf 7315693637) (lf 7315693637)) (lf 3424599)) (node (node (lf 12416393353) (lf 1080947481506611224) (lf 12416393353) (lf 12416393353)) (node (lf 5167996939) (lf 134154580066420) (lf 5167996939) (lf 5167996939)) (node (lf 69826438291535) (lf 9003074050948594499626) (lf 69826438291535) (lf 69826438291535)) (lf 13087408248)) (node (node (lf 128104984289445) (lf 9371810772940340330536) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178546321) (lf 96760244633612) (lf 132505178546321) (lf 132505178546321)) (lf 8121147495) (lf 109964250021960)) (node (node (lf 7852154917) (lf 1144016568390221882) (lf 7852154917) (lf 7852154917)) (node (lf 1008925627771322520) (lf 1071986461069115404) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3547567) (lf 86871083286558))) (node (node (node (lf 43432789794827) (lf 8264852997332330070040) (lf 43432789794827) (lf 43432789794827)) (node (lf 1663171) (lf 116009482878988) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 8707718976887310499876) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 1581215) (lf 8855256897381701435422) (lf 1581215) (lf 1581215)) (node (lf 114912724082885) (lf 801715503818178568) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 9002893910262034235440) (lf 62129856946281) (lf 62129856946281)) (lf 837759151492251678)) (node (node (lf 3288686605) (lf 7527136373262611120182) (lf 3288686605) (lf 3288686605)) (node (lf 102762974726248130400632900) (lf 1098968476816801804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056315) (lf 116559172272212)) (node (node (lf 9076653868811560468630) (lf 8855365002464456196160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 8707664921597154050062) (lf 2056395) (lf 2056395)) (lf 3473695) (lf 1008906381753581622)))) (node (node (node (node (lf 1335435) (lf 1080969473349779520) (lf 1335435) (lf 1335435)) (node (lf 35738356244535) (lf 9371954905720602493000) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 1044931877552914452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440955)) (node (node (lf 936845489248256136) (lf 9371783742546483036184) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 15503794375) (lf 950356289404665892) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 8707664934791293583398) (lf 16846266603) (lf 16846266603)) (lf 3441021)) (node (node (lf 125905424130181) (lf 7822338308443889827870) (lf 125905424130181) (lf 125905424130181)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 1062957276547874884) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 954870335600754742)) (node (node (lf 16040419471) (lf 1080963974449463350) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 101166881308684) (lf 1777875) (lf 1777875)) (lf 14093884496544902529118) (lf 139648916504696))) (node (node (node (lf 13221798021) (lf 112159850692684) (lf 13221798021) (lf 13221798021)) (node (lf 105015911309471) (lf 1144026463994871884) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 7674593222366639472676) (lf 1990891) (lf 1990891)) (lf 3490125)) (node (node (lf 12282159251) (lf 927825094175735832) (lf 12282159251) (lf 12282159251)) (node (lf 110514274869385) (lf 140751649718314) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 828760199379959850) (lf 132507057823949) (lf 132507057823949)) (lf 100066498052150)) (node (node (lf 57727112241189) (lf 9371954882630858309662) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595533) (lf 9002947931467330224136) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131093) (lf 1153051260133146692) (lf 8121131093) (lf 8121131093)) (lf 102265521143866)) (node (node (lf 1080969475564830864) (lf 9371873833230728282170) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5973385241) (lf 134152767569932) (lf 5973385241) (lf 5973385241)) (lf 141304291655872) (lf 1143997877900525592))) (node (node (node (lf 110512261243017) (lf 123154967003232) (lf 110512261243017) (lf 110512261243017)) (node (lf 17248559295) (lf 1080987064193646688) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 8707655926492527198244) (lf 15638241445) (lf 15638241445)) (lf 3490139)) (node (node (lf 2080595979) (lf 1143997876692516888) (lf 2080595979) (lf 2080595979)) (node (lf 15772278987) (lf 1062965523690389572) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 828760199782613040) (lf 16175194347) (lf 16175194347)) (lf 139651064135806)) (node (node (lf 101716705222793) (lf 1008898683561574440) (lf 101716705222793) (lf 101716705222793)) (node (lf 8855446076609906933904) (lf 129749619998732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523800631) (lf 112163273244748)) (node (node (lf 169332575600660) (lf 8855337980866691924032) (lf 169332575600660) (lf 169332575600660)) (node (lf 1007709) (lf 140753461166092) (lf 1007709) (lf 1007709)) (lf 3162383) (lf 864783497096069160))) (node (node (node (lf 10671497359) (lf 9371657641756916432920) (lf 10671497359) (lf 10671497359)) (node (lf 42336097181701) (lf 116010288283660) (lf 42336097181701) (lf 42336097181701)) (node (lf 66527500738601) (lf 1153035864822644772) (lf 66527500738601) (lf 66527500738601)) (lf 3342697)) (node (node (lf 1253521) (lf 8264979101420431556638) (lf 1253521) (lf 1253521)) (node (lf 114362968260804) (lf 1062924286097981448) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129722695729) (lf 9003074054247129382960) (lf 62129722695729) (lf 62129722695729)) (lf 918821190502998046)) (node (node (lf 7315218445) (lf 8855301946572114755638) (lf 7315218445) (lf 7315218445)) (node (lf 1098997070630109380) (lf 801731996492808204) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8389615675) (lf 1144030866671910996)) (node (node (lf 105565532897448) (lf 8855392024062220468288) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389402717) (lf 765702099425329172) (lf 8389402717) (lf 8389402717)) (lf 3211559) (lf 1144014370574942262)))) (node (node (node (node (lf 1089541) (lf 918844284810657864) (lf 1089541) (lf 1089541)) (node (lf 69823350956087) (lf 1144024264971583560) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 101167015542804) (lf 17248821457) (lf 17248821457)) (lf 3408193)) (node (node (lf 1677893651) (lf 8265006119719660945432) (lf 1677893651) (lf 1677893651)) (node (lf 1646665) (lf 140751649669156) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819)) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 918821193724297246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843434573) (lf 9002803816279254106120) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986913395) (lf 140751448506448) (lf 7986913395) (lf 7986913395)) (lf 100066497888310)) (node (node (lf 4362477609) (lf 7379562422871689527354) (lf 4362477609) (lf 4362477609)) (node (lf 1777815) (lf 1062946276330831884) (lf 1777815) (lf 1777815)) (lf 141304358985975) (lf 756688309945958424))) (node (node (node (lf 2617368583) (lf 1008919575893114958) (lf 2617368583) (lf 2617368583)) (node (lf 140200551866527) (lf 9372026966613175435342) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 828755800930730020) (lf 1990819) (lf 1990819)) (lf 3178833)) (node (node (lf 6715326495144419672198) (lf 8855392002071987912728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7969930299079227113608) (lf 140751649767472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302051020) (lf 1044936280029069354) (lf 131957302051020) (lf 131957302051020)) (lf 109964250185800)) (node (node (lf 57727112224777) (lf 1144001175227432990) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858284177) (lf 1153051256106614792) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443654372) (lf 1153051260938453072) (lf 16443654372) (lf 16443654372)) (lf 1008911880586788928)) (node (node (lf 92487031319406406267060242) (lf 8855446063959214129210) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120901705) (lf 1098986069003108364) (lf 8120901705) (lf 8120901705)) (lf 3187075) (lf 864777999537930270))) (node (node (node (lf 7379454317793767399556) (lf 1144046256412147824) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1581233) (lf 1144037459111149664) (lf 1581233) (lf 1581233)) (node (lf 16443547845) (lf 8707664933691781955620) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 10551960982613777399830) (lf 7084306415907579953182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551710789) (lf 140752455336016) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735759) (lf 9002812845468741419056) (lf 140203907735759) (lf 140203907735759)) (lf 927848735823216664)) (node (node (lf 8560081976655523119240) (lf 9372026945722454507560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 942163) (lf 801730896981164044) (lf 942163) (lf 942163)) (lf 17114783927) (lf 1008919579315667022)) (node (node (lf 11437512780695877238806) (lf 7600977398250670227520) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 679963) (lf 828752500919402510) (lf 679963) (lf 679963)) (lf 3408153) (lf 92368641392680))) (node (node (node (lf 113810124955787) (lf 9371702677753190219800) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747322053) (lf 116011630624780) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 8781713118765142343716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375481)) (node (node (lf 1843345) (lf 7527136360068471586846) (lf 1843345) (lf 1843345)) (node (lf 61028331806735) (lf 8559928836122088685576) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107185) (lf 1062950679075455026) (lf 132507192107185) (lf 132507192107185)) (lf 1008895937332641822)) (node (node (lf 7315169293) (lf 900819989354315830) (lf 7315169293) (lf 7315169293)) (node (lf 729171) (lf 1098969576328445964) (lf 729171) (lf 729171)) (lf 17114816699) (lf 123153356161059)) (node (node (lf 34638576115755) (lf 8855446067257749012544) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 1062939679260966932) (lf 794719) (lf 794719)) (lf 3326247) (lf 927843787484020794))))))
set_option maxRecDepth 524288 in
private def p21593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe526ebc5590aba110a6cfc3e51b3d189e2978566869b101c1a683cb0841189631386248c7b19ec31e4dd58a6a159a6e9c5511ab137462cc8da50829373e23c856a88230ee419684109b670d9c1f84d9b8ae2367a331c61d0c461a7c33285e90cc636cc06f45f39b3602ac33380df0c4e17ca307c6850c1d373632f85e18d0a17826e5c62f01bd372634a86930b19368630e86230d3e19942f4866301be0f6420a4d97843e365c6d046058c0a1a726e3c4df061d36be6d785e89b8b15f42bd84429b4f0d9c2bd852c8be317c46d3824e9b87102c2bf823f0b55370603c831086f70d8c1bd4dbf84fe0dda6dec33905a20bda27cc3f707fe187432d8691049e105c27c858c9b77114425d4db985920bea6dbc36306ed017e332866280bb0174003805e9b6b15fc1094db3870e10526d8c4e509ce110a26cc5770b15134e26984d908852c6e2018b1a9b5f1a7c32d4b1b882a196c34f85e90d3a2c6a592c3b706b62c926d6cd531b5709346d4c6631b4f19943114da58cb6368e34f869c9b43100c2ab821f0b31367e2018557045216626cec3d90b15366e1de84149b3316646cbc69d0d3e365630e824c9b1b088420283f70c062cb434983850d2a197420a45eb81b215dc20280af0376088c10086150d2a17ac06f4d89852a0b126c2cb090b1535be34a8692965f0edc1ad83f3165d2cde202821901b2037a597c0a7165d2cd632486650d32162a599c58b1612354a323c6850c8d2cbe1b984871aa52cb620185710c06166434986950d412c961b980c71643191434a85de9637037c1c98598962b08f42d24b0d8b161054584cd6f0d252c0e10e824d080a187430f869f0d2a17a434983d107ca162a57ec52f0b152bce33285f08ce3159c335c6630cca1a22317c24d0c0f17a4302c69f0c39180e2b8858a8bf70f1c1bc45f584fe0de22e8c3c3019511be02885f50d1a1742236c46f08da0eb22fcc57f0abe16922f3c68904b319942f2400184b22c840008b09039a2c0a2e6c4590981096612c8b24883710dc25d439b87360e7420d427d84d20b9c13e425984b2173457945cf8cb218ba2e6c001161205cc6ca45c5822210ac0e445c188b214fa12cc5c104b2084a2e1c26906da09ea2e0cb1b00022c240bc8af28b7f0f1c1d6452189fa12ea261c5c1000912ae22e84ba851f0bcc1f842558d1a180a0ffc5cf0bcd04b622e811f8216047a023c0470759049e135828e824301241d6411b88c20466085811a800300040968b1b0216049a000cb25023200040fe810b09561184090800b1b022c842618b1503fe2cb412a82128987042c08c800103fa11840908af3001204b458d816b0936365a255cb37098612ac59044c383a22c0a255c119000207f42558119000207f40f882128957042c26141958d1a17d208cc105161a04640a28b24823304245908107162a042c6c28118800304b458d810b0002049e6cc811a8003000459241178b8a17e200fc4250b9a19c2000c12d163600043038b148003054c5988145161a11a46c68b210266042c6cd8001166a007c0908429088a1174231846102d62ccc5978b37092209a42908425040a19ac59685c303b6362200fcd9b02a62cc40a28b0d08d236345908133025a2c6c085811715e62c0c0be81d101322ccc59b849b02d6081459681db0a7e049c28e85fb0b8e06fa000c145161a363459081330216065c0ca8afd165a00fc0ed81250bea17dc2df85c30c5219cc2e086050cd60004090801f006e2bcc5978b0300c209a404c80048003054c5988145161a11a46c68b21026604b458d844508ba118c2308b33165e2cdc27b82690a4211fc21281bf0a6e12ac000827c9b3704b458d810b001204846cccaf308ba365e0be8b329b2b081c58a4d93892e12641f84d8d9b1a2c546c8c10b1b2210a42158207039600540b54d9182160484004800b040e072c21b816a9b0b2bcc004812d1636042c0be8b33040e36126c7c5270a7d36360968b1b0c0f05bc579412d825a2c922e3c5c70c0d362e08581209b1317dc0934d8784d600dc231828a851b09ac01b84630519361624d816a9b07042c22b811a8c031a34300467d878e0dea2eac5d50c5b19f43164d818a4e072a096c14b021604745978d8102362c0c579801f001609a4085842b088a115c22e846116622ccc59b82e706da09f431485bf0bea19a40968177162904b60c3818503022cd457e8b0d0922119401f8105084a04b429081d903922c826c0c14b1aff042c08c411d821600dc231811c9afb128c034816a898707140e3800b0856048225fc4bf0852130a6bdc69f0bd120be6bd882f06520c6c4204d7b905e209c18f88209af3213429d8860905f20bc41a8323103d04a601e8469025135de12886830d0a188220dc407083a106c2d183ef061d35d6343867b0c6535ce2038363078a0eb2163c5830b02110a160c2c707360b026b8c10b08c6048224ec49f093a0fc2243c65d090b1a543224423890e108c2424d6f8d2a19726b6c2d9062d35ae20583ad0b3e0fc21c6c393071a16626b4c409052a0b4419983109acf101c19d8295062935962bf85a69ac7101c1a284209ac30b4417a4d5f8b3217c433286a69abb02d40744d5b842e35660dd81dc9aaf015c1614d558786159a1e8c21d1aa10e061ad838107a20dca6a9c3ff07620fcc20a4d51815e037a6a7c3bd0821) (ReplayFast.packedGroup 6 0x3a0e11c85aa9b5f36bc209452d838614b2740c5571c79118e23181268cc318f43304e7f863a1a3a73ec06d033a025a73dc22301b238aa73ccda3019a15c42658597071e0c1a6e9c2231ba539de138852f1b6d39d61d383169ce738041b94e71844e3882737c4e90b7539b6271830e9cd718c41584e6987c2161a732c3fb014e39921c8c3c10a5e0df413883910561399e01a805a9ccb14ec1b94e63871e159a590c5710a9a2c82346c3bd0d1939860638e5f8726159a590c4cb0b2d031659080c49cbb0b4c2214e5b87c2165a6cfc3e50b312c3e6bd8da31b3e2c3a6f8c537014e37c272cc3c508410b5e16b84d5061d34c611a8d308bcf39342f38d5487230e440654e578af239562a685989ca714bc1bd430d893a0c3416d468d814e1a32728c2731c89393e16a82f69c9b02b40654e4b85260c0a724c459097519be16983f0817b02f43374e4789c60c4a722c3f30a66354c243c48706dd390e3058dd28d1b0fcc346437186e2121432e84129c8310cc29f40b5816a007271fc54d1c7b15c42cc428b88be0a2a6f1cde306dd151e168830e8a83151c21585409bbb0edc29983fb06e62c9424283931bb938ee03680dc8d1b104c32e84850d1938e605a809c9c6f17243294e35854a1932719c12f03d92c5658a85628d2b196434a869f04e23856297837c9c1316f45854da1825e05826b8c0371ae12cce33581be962b0e3c157469f88f215b234ac6310cb211e4157838f0ad51a3e16583008d1b14dc1b9468580ee37a2341c2f107e119e614a82bc8cef00d41bc466f816e0072336c401162919a61fb8b328ccb0ffc6d0466387fe198a324c0d91c11106606c8e1484fb0cf43244279889e09f2094c13d0251038620280e0824b041409241bf87fe10620b2c109037d041e083816484d309a413c427b84d209ea1bac35b06e90c0e200830286e70d6c1b9436f86b60dba20bc3ff082d1666201859881cb101407240dd880a0372071c40501c5166e201859a8b2f100c2cb430988020c22183c401060d0c062008300860b100418243e78cca0f9a2e5c6650b95130e34784c28c571a3c31543958d0a0e5232cc6850d05193e34a864e8c6b1a5431a46098d2a1822328c69f0ca1184e34f86128c37186c33c46578c3619da2e9c6590ba5195634686548baf1a342eb44258cda109232ac6690849194e337842487cf195c1f346518ca60f9a327c65507cd0e5632783948b9719441ca40058b960012718c54d1c0715e406c8e029c5f11a4095c105025510461ff84109c5b114c29f4e2b815e037e20280de88270ffc2094dff802a072a6dfc3c71b7d1676201859c9aab15446aa43d1880a0f422fdc3630bf536060888d809acb102c6b24d6d881235b2296c3670a5902761b4809c8843101c210437d86c60df21bcc36306f10b6e13782da851709ac145431188120c4214ec26d053905ae087816a86271024189430f88120c3a18ac40906290c5e20483168b57102c2d545a38816168a2d3c40b0b4d072e08881ca839304440e441c5822207120e3c111038d169620585a48b53102c2d44de9846e37fa6d3c5591b4d35f60878d7c9ac70f2c6b14d5d881a3572074c40d01d1373605580a7018d0a5e14b83ac9a9f0cac2568d3e962b03741f183028d0f0ef41ff80cb1b9a353a33dc2d105f119166ec85668c6f029c6f442b388fa0aca319c409052a0eb22f2c6650c6d178e31c869886ef102c2bf8b1485670d8c02783c30d0e0e4c1c780cb0bc6179433d86650c661a24159856d04e214bc1bb45df8c8a0e4c34a85df0191371e1e1804f08fa371a20ac3ff082938a62a885669c4f07a42c54e0981563822343c363078611f4712856b07221a1c33d8633056609c41bc4e258786013c23e80cb0bce15aa711c6810ac5388620280ab01bd387e2f080ca9c3b187412746318d0a18c270dc3851b31371e6e380ca9bcf100c2bc8de68d3b1a7c201869d0b3138662bc8403044a155c2cc4b1b96360e1c1c28d5e9c2f157c20584c5048616aa6dcc4a71b7138561dd8579044e2c6a6e0c40d052a0cfc6e04e138aa215aa1b8c35b06e1382e70982529bd314dc59245f1880a17c26e3c3930ad517a6110854d080a02ac1e18e0b0bd1172600286590b9117ce20285f29aa302ac0634b0f880a08a46a84b0b881637a2324c2951b8d18e63328648826f2cec5858137161d033634f8638818b03341c380c49c27031c708c5e10c4136fe1b18dbe8beb0d8c2fa4e0f8cce383631282529c171a7c30e867f0bba09442b58141019538262bb854d1c05372e2028dca8d27159c0f4c1e90d25181e10c80ab049a181c59b4e07849a37b4702cd6f0c3d380e1138d5f8806357a6f8c3c31be138066f185669b33100c6cc4dff881a02ec07445f98abe102c2fc4dfd85a20fc22fcc2390bf137ee2b88df69bf315dc6fbc535161917e62fc857f0b5637d627085bc9be70eec6a985370ce137461ff83f70ae237422f4c5e90d3a037c1f285989be3031c6f7c5e70acd07a634a868083cf079c1d581e89bdb15dc6f5c5350b15357e6af80de9bd308e42fc4de78a9a086c6cc45f18be2037a302c605049d379627785869bc712143404de18a6e159a586c3ff07760fdc586467d86c619f26efc1dd0c1b080430686158d2a1852305c69f0c15377634085669bb713946eb4dd99b4619fa326c69f0c9a)) (q (ReplayFast.packedGroup 6 0xae401c4f379e6e3dfc0bd816d199d3dfe67b817519653df65d0836d169d32b6656817d02de331a656cced02ee32b2058c0b101393dee5ab8b4902f62d3a7bcc23d06ee37d47464de1876a378230ac6a10c2a0802327c35b07f2193a7bbc5c7084915962b283850ad93dd62718e8a9d2f15341fe8535165938ce1fc83b508f209cc6f1cde30ad935b606c8e968ddb090c2af80b303e638ca040c0811ad91bae37586ed0039150e21485429ee715341108b2c9ee3157c2ac81c89edf0ff41398e009ddf0f0c0538eee862b01ec27483149aeb15b46ba82ae964b14ec59245e78786179a728c3b91ca13db61e18e888d3f0ee434f46698a7619a277bc2a31ded39161d88e449ed70f0c7094e4d878639320a6c033029939961db8e6484fb102c13e4279805609e21b8c3b107e60dc27b4c3c506f13d9e2b8822116353d962ae85591b8a134c2d345bf86c616fa7b1c32105260c02186c3f100ce0c32349c54d0d26180a7abc26b087a10b47ab4f618eaa1d6425887909ebf14dc29a87729ebb10e42168f5509763d6e135826f06960bda59ac53b16691d5625984af0ea932863508d6f0b0d30e61e28db6826f328409b813d027e30e27acc26b087a10b41e48f578a7e36da7aac26b04de0bea650cb3b194204d463d402d87ea00b2029c34f00a53d4e2cc8f518726037a7a7cf4d198205ec6554f4d82da05d4672477787920de2029c26b04da014c1e682be8eb72e5c5d98171170d1d4605d81ec8cf31d6c3a882730eed164619e86788b1304bc11a81ec89bb16241eb859089af0f5c1f285f283d7137426b8442825304bc0f54105820a04a27a5c10f02d610e400e4ab9957205cc5444f49957a05f45664f4795822a240b78ab882ab115c0aa8033023d3d1620584070a1216e27a1c19303dd3d0601e812a89eb13d423284808707105c0df83d507060c0a75bc3b11d6d36be1fa8dae8bab120432b85fe80d700ac13485d500d53cfe22e84c089b70a4c19083028537136c14d830e9e7b0b4419b84b7050e0bd279dc3b90642104a352c3b9037d19861df84791d0d165e19284cb0d4a165c1c2838f0826198418046a58d4a1a9c31e805f06020e0c2094dd99b56105225ec49b08ba12f2018c54d1bb100b61dd832b1dd900a6016803100522d4a602c1d118093ce60b78ba49e6f312c640817118b13cd65b78c8102fa3162680c1cf1865317662d8b7102fa320a0a6c14d1afd30f661e8c5d19ba05b462f4c5d82e205d46274c3d997232a40bd8c3c983f340460f81d318b93cce7998b5f02da2e52799c17302de313a798cb85195205e461e4f2f88ba0462796c3d5082502161fa841280ff021403f801c9e5700dc1bc4f2184fe190a774c0af0aa20eec1148ee9161f2c3c20a4dcf8cb23c82599c3bb065a2ccc6e74f29820a04240ef4f2787ee104a792c4e91ac93c8e1e180c69e43394c6aa4f1f8a7e117c1bc4f1d8a7e0df26ecc5671bb2165a78dc4e10b52169c1ce855d06f20dec22f8dc49e330d5c2fa835487530ea407445f5878e17d278bc49905b53c566eb85a89bb716946ed85a69e2735c40af4f11877a1052787c39f07520b0a2a1c4370a85190e02a86429e1b12cc785460d81b215dc3064f0b8ace07a42c84f0981fa1eba783c67108293c160bc817f18313c0e24080511e03174c33a46119ba6184473d4b25814e2c92478c3ef0b4d02e605688f0816b02e405a460d8376088c3068dd29c0314cc700836e9ba702bc6e945cb8526172a76bc0a71dad2bce16d83f08c232bcc3084eff87fa15a277ec57716193be61fb8568964b0fec5924b35966a0dca771cba102e632ca75ec4b30b19190e246834f058117762a8854d133915a629a8ee2870305b40bc8b9086eb11846c542a387763be2064c35b0546190c32584850c9a07fc34080c9054a15a2151c35b07020dd415180c90bba07fc326868b1d790a8e15182ab0c9a19fc2b44efb87ae10526d2cda508253be61da83c311793bde46083bd148d3bd623085429db7155c76d84129de711746c54ef1809611c40af4eef8a6e0fe473945e38bc6180a322c6450b313bb62b3866b08253bae3f68ea787863a9a478c0ab11e13b5e1fd8ed69dd30f641eb8d5e9dcf17840634ee58a6e14d44614ee38d2637b2770c21d015e3b7e332824c9dbb0d2404b4ea787ee14d47538414850b0a142fd4035806a0af276dc69d0cb53b6629985669daf02b429d8b249dab0d2c04b4ed39ade162a6d0c1a71b413b4604383169d9f14d47304ecd893612aa765c55f1d7d3b2627085a6961f2c3c32d4127866e0c4a01ac035024d3b1e13783f09d8b19c46a94ec38cbe19646ea4ec18b5e3afe27085a89d7b0a842b44ebb8b5e08be1178eb989c2359275bc3f308253ad629d84d89d670eac0744eb18446036432d8d7b1c553abe29a8e9e9d5b14cc74f4eab81b2089c2bc8b1a9d5315342b3415d825e0572753c66b1aa93a9611985a49d4713a40cd4ea184b2032a74fc5710a9a161c2b184ef0b2d3a761188dc50b4939c606c8e709d370a741d64e998d22161a74bc5770ca13a563448e9380be1052748c5250a7d3a3e32c85669d1b15fc2d54e8b852a0c3a744c47b0ad92c561bd83790a5e09c458a4e878cb218c458a4e69895a39a41744e8586960be2041c2930d1d01f6074807d01060072723c33705a2391a6b0c3371ac1) (q (ReplayFast.packedGroup 6 0x239e12480db02ba12b447382dd097e23ae131825b1a59239e12480db09da04040ae4891880a35b2436c611112921a618e80848c1b3e2c2b343ff81fa1eda0efcd6f1f59047e230811e82bb00140ae81df07fe24d4437860d10d23aec49b486987fa0f0c1ae460d926a23dc1e185511dfd0ffe0ef815d000a08441ff44c386860c4a20cc67d1f490ffe1ff84190c22270a20cc5510c1a3bbc29a89b91aaa19fc6d18d9b138a16bc119872d0e5e3c6a1ffc8910c1a232a0efc15d1e12057400281df07bf03f442b43db8a9a380a0efc1df01fa1dec1fe83c310b20d7629a869285d714d46f780ca859b3c7c1bd41df81fa1fba0dac47d07f209cc6f1415d87ea0eec0ae8551036a077c1668869064e104c32f86590ace14d443a42cd87760fd474a85671bc214bc16641df81fa3a9c3e741b582ba00140ef83bb07ea0bac20a81b50cb6182c6e9889485d70eec1fa8535082a197c32c85510776159a0efc41907763e7c32f85e11aa2393401186591aaa3dac2a880af0cb6182c794865d0c6a35ec1fa8b0f07fe3a9c4368327009a0a94155864d07be0f6c1ae836101ba0bac03081d10986077c2fb810490db288473d85af045e26b220ccf9f0cbe19646aa852f0cfa3e7c32d8d7b1cf63a9c1088e60859b19f443641b587760fd475d8b0f11b1057620c8005059a0eec1fa82dd11ce1f3c0da88f3122a0c9c24384130cb6197c066865911d624b449f854d0ace15ac297847108fa0df44718d8703e20572475c2310b5e157c2d484c509be020c49348e78832001416688e711d603f41dd83f50a6a1dec3e088fb064e153477648eb931603f41dd83f50f820c9c209865f0cb214d42b3854d0fa1239e1dd83f511d60c9c209865d1ade37b410888e68833001420c8e711d3a0fd410889549d3b03f400282cd083239c41dd83f50f4e0c9c209865d1ade37b43d183bb07ea00143d38327082619746b785350c06262c3db4e7181fa1e82243c3bb07ea121a20cc0fd000a10647cf865b1af63a743bd821110ca39c44044e9d87763e7c32f86590cba35bc1fa853509b2159c2a4854d1d3a3b06108880a9d3b08c4760441981fa3e7c32e8d6f07ea1fd429a8eca859b106416680fd0f390b3620c8f0701fa3eac33e85fb04d60a0c74e852f07760fd416687d09d3b3a7429f48fb9dfa23ea7d5c0fd0f9e1dec29a83bb07ea10547cc865f125e3dd632c8ea89e0f03f43dd441981fa1062752cfb70d2139867cc89ba911f14d42b24779844e398220cc3f50ef2223c33e85fb04d60a0c1088ea51e0e225429f84191d3a2362783c52f0a7e3a741dd84150cba197c6b786591d52136444b4ea58a5e0eec7cf865f0cb23a942b3854d0a7e3a744324ea59f3e19746b7852f07ea14fc74e8ea509b2202a752cec51f3d3a762ad843f086616bc74e488f8ef23a9444787b492ab225420c877b11b1223e78383bb07ea105432e8d6f1bda223c2a5877b12a93c1e4c5853507760fd420a865f0cb23aa43db4ea58ef23a940558637109d3a9629a8f9f0ef63b147cf865d090a3a92762c65f0cb23b12752ce6510a1262e2d78b0a8ef3262c2fd82830cfa0fd478382110a7e3a443bc85230b5e3a927b2cf651d7d3c1e29783f50776105432e8d6f1d97136410887e493171e844c587f49d8b0eec754498b87ea0eec20a85350cbe196432e848507763aa42a0825b1cca34bc2d7898a9cc3153472a8e3f0b3215e444a4e57844e395a4aac8971f5623623bdc2310b5e3b2a2a5c5330a951de64b488f308322672327c33d1ee9001600280ef01da205a243c537003d0f9e1dd84150cbe19642f08e60800b0f9c00284868a9715341dd8ec4890f03dc40b43e7800a2284504800513fe3e7c32f86590cba35bc1dd83f50b7a3a9c4bb85351bda159c4d2854d1616282a002c0f900090b7e03d819a859f35bc24283fd076a14cc1b782df0c9d007e1938273090e104a002cfa7000a007c49842cd8a9a3c1a00fc01f10e1028e230853e803f0f0c7d940059f6a3e9c4638fbb131a001410889be800b14d405583c30ef21dec20283fd01b215dc6f685690d221a6434b838b0a9e152c6bd82590cb20f9c06e80c70196159416682cf0076028c04f804b08e200146d0801f08ee25527ddc53507860ff4786c5511e193ee627485ab07de0c4c18b829506b13ed67da8fa69f6f368c71f4fb587763ece1fe84150cba35bc7d74fb18a6a3aa27d7c5351f5b12cc26e4fab87fa0eec20a835b1c8a14cc32e8d6f0cb610141fe80d90aee194416fc2df0b0d3ea62a88dd49f4f03f442e4ea3825e069c7514fa59b0e0df2413c327104d3e8e2978fa187920dea6d0c1f11b4105861e180cb0ad6012c23881608b33135c2cc4f9f87ea3c420f4c5351f2607a42b2425183460942701c0ab1c053e7610e821912d53e6e1268dcb0c3e0f946b78dea9f333bbc1c986369b130f2c19d8d889f2f38141294d95844236547c8cd7b1b463e427cac2211b960f946cc463787f218da34ec54d044209442f8861d07ca1a727c9c535095a13727c8c2211f1f39541f28e209a3b34b420f8d1c9f1b35ec6d180e107ca39527c5c1e90b0d1226244848b1b893e262708243033525f62a8854d12f93e1e29a853713f53e160b584291b152bce00a836915e53e0e40d87a51cca204a6f1c3b51bc53e063bb83c91eff0a2c1bd42b982a6) (ReplayFast.packedGroup 6 0xff426c41e5806a0d8407b885703ca21621bfc5350a6e29221b0c3df006a03dc40a435f81b208641af83871b950d7e10c80d9049a372c3d3862083bb14bc2b2403587be00d40ee4353825e057a1a6c625049900d600b803501fe1ed219dc55f04863bfa18fc47b0ac90bb66bb856685b3154444042b389460b6a040c2c707e100d61a980ff0102005c16c87ad076a14cc01a87ab05661ec41fe84ad0d8e1edc35786ab05da1e8c2bf831f09ba3c2c348838f0aa203343478e170f4100d600b835301fe0b643d6853307960ff4040833b08420d341cd87b1095a0cec14a83cb05ba3bf40f4854108e213ec69e803508b60af21a6c533076a16d43db854d105e1a8435184850cb20dbc2b1827108e2164216cc35301fe020400b82d90f5614d407f82cb05661ec4256831f07fa137434c85e505d209c47b442ed863e12b416583fd080a03642bb84d912aa1a4434c869706fe0e241c5835f06c2033473085e50cb2158c18184c9098e0ba4176847500de01c4329802b0b910ace07f834d05650b661a9828506c6005c07f86b10d5a0f2c040833b1cb234742da82d90f4208740578e989a3b03fc1cd82b291f715447b7482f844238fa3d3c6591cbd1b1e11088fa86a70d4c00b80ff1dde1e9a1a9c353002e139607f87b086a70ff4040801706a603fc2728f730f45139610c8e0686a7020400b80ff05671edc0f2c2211d2d020600b80ff0f49005e1098df501020794159834d01fe0b7400b81f9047a12c425f8d11043a3a543fa4017856603fc2bf82dd0abe08e42d584e509d2005c74a8f99109d005e1e5840706c63d5c1f882db002e3e5a159c34d01fe1b2436383cb05ba3e3c11c8f9910960d8c14282d91f2d07966fa82b303ca07e427682dd097e12c468e832901fe031c3f441e58566084c040857f0472157c2d58b0b09da101c16e84bf01fe139427484e706a620bc2588d1d15b610741f882db001e01a414e820f03ca0eb2159c213010237d41598f7301fe3e3e06387f09ee716b475cc23d1d7121061e2837a856702041098b0b0b5a0acc07f853510b90ace11c8b0b0b5a15fc2af85ab098a0f0c16e80ff10ba0ff47d684b309d21a44785882f108203341c7868e810337d47c78df5042602041594e419ade1372040cd9501fe217c07f86d50dae219405582dd1c823dcc739821501023e5e1b184070cfa3da44e28de30506110c748852707e2083c0b382da856737d41598f8f81563c2474a8f8381fe21924cec0c713390ace6fa80ab1e120acc07f8f73818e1fda78fc4a709b90ace0558df51e120acc07f8e419f322142159c0ab05ba0f1407f885f105a219415985351f5a1f8c09781ab1c823cac1454f1b83f234ba6fac0ff10360f0c1098f1f09623dcc78d83fd1f2614d434886991e16033431c8549071e15442bf83cb01fe1aec35e8f830fce0d8c142823905b216ac40884c51be93dce78f80ff1ee63e2e29a881a9ee7206c1e18f930d2e19642b6847910193ca6297867d1f0d3c6e07f8f1a9e3f084c78f83c301fe206c40b83fd096614d42d68f0b161615443f34f1f81fe0f0c78dc81b103a18361fe84b30ae2153429a860c9e1315347ca403586760a541e580351b1139de32c86310ada39dc1574f078abe090c2d54eff8b5a3afa77ecf971f253bc66f583e501b9020614283c51eae0a542718081017a35cc2ad8f690cfa0a0c29f4eef88f207a21a0c1ab0682138c28a439b8b5a137c1a0839b0841168609781ab1f110b662af84070c660a5419d80bd08420b641f885a1061d0d362d6834c966b029c59a4ecb8abe090c2d44993844208744c9446f820a00f42374e9d833e094a74cc3fd096609346e58dc98c3e0f946e44df5863e1a3a6f7c5a51bea16aa0eec1dd1bde221405783df113e087473988ca9bdf077474c8dee818f087405580c69d3302ac1e183df1d3a36547658f790a923a6410e80c7818e093274cce9913213b2e52f8993043a39ca74ec3c307be25d450185511d3314d42b3825983be1a020eecdef07be077444f88cb07fa14d47b985f9119907760ee8d9507be37bc12c85bd1616297c52c8e958a6a12b426e869b14771894184c1a304a509660ee8d9507be02ac6f785f9046a16dc52f825914be14d47cc8a4b05ba3eb434b869b0cb218942b2825308e206740cf851312b623cc09784c10936066212cc4c509c628ec165853507fa0f0c7d684b30d221a6434d8f0b019a0964312838f0ba2094c184868f0096067442c806d0632025a739c3fd1f3507760ee8dee9ce308d40cd46939af6368c7c741dd87be17e4501853507fa0f0c3498a04818f15441e1861d0c42182c32c85e103ba35540e880c69cc30b2c066865107121a3a261c4df09853936217843f0a7d39061e186990d2e096432c80cb1de21592701c41908c23a42619cc87186607346874def87be084a6f1c4271c813786216843d0a7d374e29a8537149d366e1da8e72859f101406c8577059d0f7e07c83de958b2a8454881cd1589118e6d1859c806f00dc23143df82020f7a6c3ce9107e10a2e1e2837b05163da214cc2990b7d35b66be83f091cf126c0b543df91ce0f7a650c5250b09271621484370a7d270e292858508523a4247dc57111f526e62af812f03ce07b405b81ca931713a41aa48e78202239a4aac57711223a6247dcca11c7d23ce22c845b06f9)))) (q (q (ReplayFast.packedGroup 6 0x196c6d183f70a6a136474f8ec0805b021407e802d02b5069e2fa8a2082b7103c30c402d81fa021405b8211015600b40ad81ed0c6e20b41e385f504623e7c32f86591ca63db2016c0ab0a9a38c431b87fb0bea08c4016852f0cf9056e0f880ab0c6e20b42fa823107ea0cac7cf86870cbe012c32c81a7025e36840ad847103ba106231bc3bb1f4a0cb434a865e816f03f405b46199d1e2192118c7fd1c6220ea115c8d90ef222520f6c7e31c621f52092c8091c62219208bc3bb0f4e197c32c8fa8810b084404240b79f6a213a042c0f901fa0eec04287a31d461ed2042c0fd022e217405b808510120eec3fa88391cf60cac6d74085822e03f442e80b701560eec207855f0462202441c80d90656021432d865f1af6033432c80dd00da3ee442281251eda1f840d3812f033613147318e7e824b20e405583bb0a5e18dc427867d045502de07e8125016e0eec0f68eb10fe902de07e83bb03da197c05b852f07763ed44278dbf0457390441541ed9aa63e9442785f5105502de118865f0cb23db43f081f1025e07b40f3839f016e3ed46c0837b109d049607e8808822f03e407e8249081e036c08b812502ba20d2092c11707761e9c32e8d6f07ee03f46f687fd0a6a12b41dd8e3f0f4d045e1fb83bb0f4e19746b78ded07761e9c32f85e10cb2197407e88050c7a01b408b87ff1ad21fec23c8dc71ed61f5474587e4822f01c429a8f6d022e35543f241178faa08cc1fb8593049207640f8812f03da079c05b89b90be608ac30c8117024a36040f8812f193526e66b783e5095e161a31ec3bb0f4e197c05580fd0c7a1ffc2f0865909d20ccc3fd84791b8e3dac3ea89b90fc918f61dd87a70cb635ec06e83e507c6197c32c865d1ade03341fb83250cda136c182838f0ff618f429785331b7e2002751cd610f4d3a2e1188ea2937307c41198f070af626e26f2c1bf1ac319746b785ee8c7b37942b1433385a20ccc74545ef87ee37b2181c5ef1af618f432d8f2d06050b5e204829b1b65020679e8080852b0cdc168829b08120a5416b8db3096e0a046b04db388860b1c6d94c9f8c22202204ec1c101391c8619087211e7527be19689ee96632cc46398135193d274619289d09c2714bc714447b88f6384a7dbc9a1044625ca7dac3f3014e14dc1f349ef864227ba002c00513c93ece08e837c9f571314738c12f1ce13a0e2af8e829f3f3e7c01a48979f1e225a7d2c32d037d3dfe7bf83789f3b3a4c3114e9587763a527cdc0af043a038a7ccc3091f2f36a46a94e958c3a188c6d1805f1d293e56088810d03dd3e4632d8d7b166d3e3e333862507bd0c5614a83149f1315dc1fd8ed29f03157c11c8e8d03de064c1074f6f847a3592786c45b08b236da77fcfa911053bf622d84ba89a7157c11c84d29ddf3de44be44d389a63a32218c43109753bb66f689649db3129c3ad817702fa32aa59ac3fb16690b6629a8ded05b2159a2f9c3f70be53af628785bc9d2f0ed476c4e338a6638ca734c3fd1cd13a5677d8e549d1f215c77487f49ce70bfc45c4e6b825e3e22440c34b05f918ce319824c8ac30eec3d3865d1ade0fdc2c5856f0cce1894124824d110215826f7c55f048637ba730c5b71cbf15fc3584e41865a1a5271fce410cb9384670882529c1b0a247064e17895e1372706c6771e5600e2703c56f0b19020e18d808283db04bc2af824303d938061dd82210a9a02ac7c884d711f7196c47d8d5e9beb0eec3d34ddd88fa15926bbc27f0eed34f634784a31f39347611a81f892cf0e841f84955850e07a2390ce6b0cbd12962bf8249043a260438f872113123de41ce85490ab215746db8b33050e265c2698443096a0b4c0b484a491f70f6420a483f8a820fbc7488287107d22062a4855f12ce0eec33887a6907f116417a43d587c20f546f547a787ee1052363c3f70d870eec77646b189c23c1a0d2c31f034a1a2e706868a8d5f029c6ee46ab81562c92347c535049a188432c86531f3619fe1ec8dca8ca70e1c72f46339b9618842f2c3870f4d172620785f88adb08542a48dee8ac308546f744a38a9a088423ac5711b310f7e10c824c85db13f474642cf87763b8213ec5f90b6d06d6110827c806b06d407d8034853314dc1af4297846a04bc0d5819a84fb153434e838705d909662b0829683d3375c7bc41e58abe08e474641b588ea215c1fe825910920ed429981b51e1a1fba0dac3df08ea07a43ee8259036a07942af8857109209f47bc880284fb14cc1da835b07fa0b3c26c86810d223a24448885305920b2c13e883e83d311d442b8259109214cc1da835b07fa00d40da83cd03ca101402b86ed0fde154405785671c0219fc138864d05220b0c238848d03d2214a12cc3df08ea205401a81b510ae079416e825909461fba12cc3cd06f61ddc22f853f0a4e1b1436189c51bae3a44297828506c6102c05982990c662bcc1af83f1003a200c0348239041d06d623a8825006a215c2e487dd08fa096442485330369096641283bf07920dec29782590ad9172623a8857104a0efc0f280350b92212437688fb0fdd172623a8825077e0f7c40a803505ba0f241bd8f810a5e19dc2c887ef0aa208742b3834d0d15164605981f301a513260cf824a898f15247bc44a3843a02bc739447581ee00d2210c2210a9a3e5412683871d1e18821cdc19f0fb90e261fe8ebc86c3) (q (ReplayFast.packedGroup 6 0x3e841e4852f059a156c34a8ddd129a16260f985888e931d244d2488d93fa395c4d0486d88be0bea26fc2a501ee00b426f881a8e933a244a145c989b2268226fc02d010a0a9407b84df1f0e1d242e482a501ee00b458685770ff11d26016865d1ade0a9407b84df1f0e1a561fb86031039137e3bb827f10190e4626f85bc854b0214016840f01b6040c1c882a50d2a164c32f85e10cb2196c0668d7b07761d2445287471f6a02ac6e389fb019618dc4a6804b141206cc1a584a5012e26a4036857f1d06037404084c507c63d8c4f94695872200b426342a5872200b4508839101b6103c01681030a9a131c32f85e10cb2196c1dd840f080a22942db80ab1666032c2b58a09054a0ab41a58add0c99131e4ed88a51f6a17d44fd43918cba35bc1fb8ded10da036c207802d020602141c884c7111a13b42de8b0b0c6e1a52446c0db081e00b4081808510da0e44263888d1c122692446c3f70cba35bc2078def0ade0fbc3ea8e84898f197c2f086590cba35bc1dd840f114e16dc29a8ddd0156131c06586370aca253c50582ad03660d2c5e281ed19e11f56253858c8723036c207802d0206197404283bb10da0e4427685bd111a1f5434a8b0b098d22364468b0b0bea267a446c5f513b90e4601680db081e040c436865d010a0eec1c887d50d2a17e426348838ade37ba263c65f0bc2196476780a713f90e4606d81030bea197c32c83911baa131c4ee486d8cbe1964402c3bb1f611ffe318865907922c523fec52f0a663e844d047fb8aee0fdc32e8d6f0cb60d6c2998e451122161c1388db88fab226444e83490c311de603d83390c7b0b4418946199ade14cc72282711e3e0bf2252c0d9114a02ac6e380dd00da28444a681af1cd50e4632f85e10cb635ec4eb899f11320d2c06c80ab01ba01b40d780970096032a042c4a5059e129401683bb010a0e4407b86190f4e354c4fd8085077600b4252839101ee18647d287a70bea276a30cc3bb0cbe196431e861905b11a564d08fb5111918662fa86188c7b1544599461991323a9c4ed4391810a00b41dd83911aa63e9440685f510250e4606d840f005a040c25283bb0cbe19641c842a18a6e38a2042c4a5010a00b440b80f711423a9c504429185220eec2998e450ac609c41508471133e0f346ab456d9f4a276a252c02d0ada03dc042863d03f2103c25286190b7a15042618d2e8c330eec2fa86190d0f28ec33344a583f20eec20785bd132e12945dc87a70a6a05f471f463d92ee220c7da89730bea18dc4b646198f4e3e944bf461181563c8a2eec2190d1d15b604283bb0fe21fd43d385351612385a261c5350a6e2622252c3bb132e0dbe70787a684630fcc1b741f18aee02de257858c810b00b405b808501ee07c444482cf114907c61dd840f0f4e196c32f8da30cb207c4167882f111608c42bf868f0ada37520f8c3bb0f4e197c32c8efe810b00b4042881b024b0b3c3fa408583e20b3c0f883bb0f4e19746b783f7081e021469e85351bda1582042c3bb0f4e196c6d181f1105e103c01680850a9204921ffcfa91dd907c61dd87a70cbe196406d840f005a040c0f8839185b2384c7d042d99f0e38a20f8c02d0fcd04967bc87f6816f00b420780db0182040c05b82d90aa204940f881b0824b0b642a8854d016e103c092860712d6057629a8560824b0eec3d3865d0aa204940ae42d9816e02140d880c703e3181c4b441b192f618444d4415d92e625942998f88824b17d41dd87a70cbe178431886590cba35bc32d8d7b07ee15441c5834b015625f44b689651b8e03642bb88911282037416481b300da3a1404b84c3094e012c4b8858706420e4205bcf5b0696103c05b8549024a3de42ee412586963d6c05b83bb081e0fdc3d3865b0cba197c3338d7b1ade1784312812501561744129804b033a025c0368ef0824b152477740b7877602dc04281611dc23ed44fd40b7816e0eec04285f5024a06fc0ad82cf0e3e25fc04083211305056e3a389db01020c844f94125815602142fa836b05ba0eec207865f0cce19642f086250ace3544297837d05120a1c6c58125059e267412684a512fd0496065856b0ace03040fc89db055a074c63240858776021205bce011dd237ec4bd402d81fa03e40ad802d1bf61ed2016c15b01f200b407e80b7081e092406d84ed02ba37ec41c40b782b603f405b812482c33ed44c441258a9a0eec20780851d1d02de0ad854d0776021407e802d02b60494055854d07761b4436980b7010221142fa882b1c4a0c843f081bf036207c4097865f0cb217840b0412785a2049a092c0ab0a9a164c1dd8085024902061b1840905a20cdc14d808083bb0eec3d3865f0cb214cc714415b83ba03e40ad83fe845f10246fe415b805a03e42d7815b045e08c61dd823107ee1e9c32e865f1ade196416c423190da22220f6c17d09b9077607e840f01f2092406d802d09da05740ee883b077621943d3865f0bc219640558ea71f6a14d43fb80cb10a2159402585f508e236844168dc70fc507760ad802d01fa16bc11783bb03ba1e9c32e8d6f0bde3a9c3f241dd993e1fd20adc77b0059021676187a6805b00b404280fd0776056c3d3865f0cb23ec442f415b9f4e00b6016808501f203f41dd87b70f6a0fdc3d385350cb6197432f8da31ade196474f402d810a03f401683bb0f4e197c32c865d1ade) (ReplayFast.packedGroup 6 0x262c6a741dd92de07744f042b194223ba44bd42958f4e10541fa89e8810b0c9441e401d881e00b4042801d0abe056e7bc821282530f24166412786ca3b1a047c3f70b190076094808f01ee0074042802d0776103c2db812702b60a9432e865f0cce35bc32c86250a820a545298a650a6e34bc18f81f312c50a5629a856504a6137427b885e82b70eec2a682211ba207b432d8da31f1a39542ce806d0ade131414a8dd30996056c20482d112ce0c5a14ac221077615346e8867103d9049e094808f01ee007409382b1052a0eec094801d011e03dc207802d0b6e049c152865f0cb219742428541077622744284295877604a400e808f01ee049c14a82a4856314d429b8a52854b1e9c6a98a52852b007404780f70252049c32e80f7105a0d1c432861910a1049e1dd854d044237440f681270a6e213a0f6cd53109d056e29b8a388253021404780f7003a04a47d0852f1aee0eec0f6829502b61e9c7d28a6482b735dc7d0852f0eee09c40f6845f06c6197c0ad82a5147e10241688d86854b0cb433042959aee3e84297882d03db0eec2a682211ba23b144158fa510b904a604780f7003a0eec09481ed0f4e21920f6c01d011e03dc6bb8fa1010a04a441683630cce189414a81ed054a1024168833705f212d465083f083db1ddc13881ec854b0f7c4db4295803a023c07b8d770eee09ac0428129105a09c41e482cd087e020442381ed8cbe056e31883c907760c8414987ff056211f402585910fc504a67d0852f077615341108ec5082a0f5c32241278a9a19c2047c01d005a103c06d8103024e16ec047815b03da196c32e865f1b46196409488d311b22314263853306921a7c4574129825207b61dd87a71aa60a92094c6670c4a19740948fb50549056e1dd8e010a9a08846e882a511a2354c14a84630cb5023e09380db081e00b408183bb0b92023c46988d90f4e197432f8d6f0cb2056c4578479111d056e1a4827f1b7e0bf42978f1e811f1724093801d0776023c3d38a650c6e056a047c01d0156172409380db081e00b408180850776196c32e865f0cce35ec0668d6f0cb217843128b370bea1a540f68339012a023c12986a71c82371c5328a3f12be0f547d58f628d4f068c50d4695939618dc4d741ed815617842e8804b0776094c0ce809700da03741ec83e503da39046f58a6483db37ac0f645c9824e036c207802d020600741dd8e010a9a08846e888d1052a1674353805f1f4a056a14ac4c509961de445c4127803a0eec09387a71aa60a54152c8c31c02294a14ac3bb024e1e9c00e8295054a236430389ce854b08ac30e8e0107be225214ac3bb024e06fc3d380db081e00b40818f5b0b9200720adc5f503d9049e15286670c4a196c32e80db081e00b4081834b003a02142db82950252056c34a8da31c0215341108f8d0b3a01b426281271172194e1908d30852b368c115882f0c32131c30389bc82b700b400e80db081e040c1a5815b0b6e0a9433386250cb619747ad865302520a5434aca531f6a236214acda31c0215341108f8d0dce167414a8e72825335bc2a0853502522f62329c40f005a16dc00e85411a8214d42b68c2b14a6029c46c44c7905e1864462415b82b607b2152c65b01b6103c01681031eb6007415284c7045617262fa81ed06421724700879b010229122e4c6e7010222e2263c2a50cb6368c32f80db081e00b40818f5b0696007441785f502b60c8426388970bc219642e444c78bc2196426385c981561744156888e898f1ba404088ba82b7196c6d1882f07ee103c2db865f0bc219746b78d7b02b622bc05585d11772012c0fd8deb03660f9471d8096854b103c01685b70cce189432f85e10cb603346bd80db02063d6c1a5801d178a0a940ad84c7045615b43cd88d9010202ac2e88a4504a6012c1498e7d0cd915b6110824c8457368c6bd822b0156380459b89ce898f036c207802d02060d2c5e28adf06c619746b783f7098e0fbc26f82fd1a7e0a1c1448d8b02fe31da26fc363094e0a3c70a84dc898f3a141f884a71c0d0a961a58f2103f6347a0adc15b03db288470088ac82b7199c312865d1ade14d4094c1ed04a5007601683bb003a1e9c0ad83bb003a354c3d3802d025227ec3d38a090bea15b2094c0db081e00b40818129077600740df8d530f4e27ec7ad840b06320d8c3a385f513b60c844f98dbd05a20a6c79e8e851b8a0a3a094c3bb003a1e9c016812902b703dc40d4129803a00b409483bb0f4e28247d284c68253036c207802d02060eec00e81bf1aa61e9c7ad88a513f6284405585f51c62056c4d440df91322032058c2fb05fa0b441ab4049989a320c0bb8b70803b1a5415280f70cbe196432e8d6f0cb635ec042802d025200747c3804913f60fdc2e440498ff21fec40d401d8abe102c05983631f420f243bb8f59050e0a2429782cd075a3a4421f85270abe102c05983f101620b5400e87f9009203640f782150ca6037a094c69509be0a9432f86590cba121432d8da3010a00b41dd840f0b6e04a42a08f87111a227611885651a5e0aac0678b4082533e841e4852f059a37742ad85270252250c72b894e825302cc0f981288d2b0214016840f0bf21a5244cc32d102d1a5601684df054a03dc32f86590cba35bc04286950a823e1c6ee8899129a22444a7489983e6103c2db8d2e91230fdc30146958166))) (q (ReplayFast.packedGroup 6 0x103c4fc85bd062a2c2c4c341e987ee3c4432e84851cca15fc4fc83150d62261a0d3c32701fa0fdc788865d1ade02dc2bf840b000a069c26f83f71e22199c312840f0b7a2c2c0fc8d2d079a0c5412981a31329069e19380fd016e00141a5857f07ee3c4432e8d6f0816137c17e828706c60fc433386250cbe178432d8d7b077a02ac20781a70196094c025819d012e01b406e83e50b1614bc1bd839d1ef1069e169857f0816049c207874303d102de20780b70492036c08181a7054a12221f1cd7b1b46166c2ce83e51ea10a9623d80b704420a9406d840f0492040c0d383f71ece15c41f18669094a22fc2cb84f9116a368c2cd84c50ef1129605b840f054a092406d8103034e00146c6852f04420dec46783af0346102412742a5816e036c20782490206069c1528489800a235a152c2a508f702dc06d840f0492040c0d38463800a2352204c2210c3a188c3328da300be3bec1c642a5816e036c20782490206069c00285710cd20a9446043dd8ae2365a152c0b71b1a14bc11080db081e09240818f5b0696069c0028dbf07ee103c1bd86e30b6e22ac1d78081161e22dc3298886834f00141de83ff04420f742048a650612188c02f8fa5034e0a92204c3ff04420ef43d386670c4a101612981a314c50f761ff8221000a0f7453343ff877a02ac76f43dd86960ef405583f70f4e2c9432d865d0cbe199c6bd80cd1ade178431280cb04a60934025819d0442025c03680dd07c60f942c684a71d0a0b4452885f5143e136c52140b7816e0f7400288a287bf14ec70b43dd816e03f419cc0050f6502de05b8339016e0f5600288608457001443140b784560c9c07e83bd0f4e19746b783f7000a02da1e6c4af140d02de5078571016e281a1a4c5710b1908ae193822b067303f4180c005141908ae19380fd000a06bc1808743045627c2180c3bd0f4e19742428e65035e0ef43d3865d1ade196c06683f7069603f4002840f141e27e42db85710bea1f544ec8e850a2e0a4c19082c9098a0c02193c0db081e0844081431f80be1e9a18ac3bd1dc10b6616c89ef13ad0b6619689d0856316bc764429b877a02ac1148557161e135c1ec8d5e8533354c3d389fa83db1e9c0f641bf8b0613540df42958156038a115c4e3045606fa148c3bd0f4d08ae1f783370a8e0a6c13682c7096e0bd422a8514837f1024168833712ce151a02bc057024905866d481be82bf135c05583bb0a9a1a4c47d415d867e0c52092c3cd1e1e034a00ec5f911b1001600e802d0776049407b800502ba05840af88b3112a0fd47c7841482bf0b3c055822b05220a547cf865f1f1e19642f085d100963ed44dd87390e6e103c6f7857b1c060b341e389ad0c6e371c4e48945035e04bc244815e852b181c4d94291815626044b48f911f3d08ae7008a370456196c7cf4161824a0014167815d01ee00741dd8161116622241fa84150cce1894184856d11a2397c46c4161800a0b3c0ae802d081e0a442bf8f791bde0e742ac82cd02c10a460028e010156057400e802d0776103c2db8a37133a3e7c7da82350cba197c3338a530c1219642f086250c221744184804b04a629940ce819f12c604bc148852f03a2074c33e8419144231745b88c6102be0c9c0b782070a0e310a148c5670aca1524238815f022610640ea837503723cac0d8c39f03dd0576002801d03620eec3d38df9052237e4167840f02b90a4632d8da3105e19746b78faf136906c61dd87a70cbe1964002801d005a103c0d881dd9ef215246ea41b187761e9c32d8da3105e199c312865f0cb219746b780cd081e16dc7d785351baa0f542b2838f04a61374238819d09ee129c51985130a36131427183190602288a002c3bb005a007414a865f0bc2196432d8d7b024a03dc207840503ba22940558fb5019635444fd82990b260a444d481b11bde15ec16683c713b6129431b80048523103c2fc8290853316dc508854d0ace15ac2978f2903a610644ed8a9d1c690a4620782b112f63de41ce8dce83bb00b400e83bb052a19746b7865b0cbe19640ee82991b460a442078def0ade37da148c2911bf626aa14cc40f0bf20ce20eec3f70776103c1ff81dd1ef20e742a48559059a3e1c2b341dd877625f46ea412581b6103c0168103003a0eec0ee82d9063e04942af8def1ef215ec094829907ea1054333862507be202214cc9b3053228a218fc2d903ba0eec3d3865f0cb237e4167840f0a6a37542a48f790ac10b660ee82d9063e0eec1fa84150cce18942b68864863f28dc1108e9504990b661dd87a70cb6368c417865d1ade3ebc41d41dd83ba206c1dd8d6105290a4672b85ef142107761dd82950cbe196420781dd0b7a001416c881b101e0a4418f86ed0ffa1d2216cc81b081e077400283bb052a197c32c865d1ade196c6d183f71d5e20720eec3bb052a197c32c840f069207744d48f790abe15644bd812905b107761a481dd0d6215fc3fc41dd87ee0eec14a865f0cb219746b7840f07fe3de42ac812903ba3e1c7d6434987760a5432f8659067228442a683491be627ea1a4c6271f410ce61dd82950cba35bc7d789e913d60fdc29a860285230eec14a865f0cb219746b786350cb635ec20780050b7a10141fb880f065612b418f87fd12ca161c73480af0aa211ec1f283dd04e2250c715864d0eee0a447db431f881e15fc11e84bf0b4e) (q (ReplayFast.packedGroup 6 0x3d6c38086f90e16358443448238eba040436f88010e021c0c19283bb1bca1c2a400c0ef0eb91ffe38080350ea51d9675b85331f1219720f8c65d1ade07c23b1cc8317a605cc668475f81da1c1a3aec1fd04251cf61e28f568e4f162c6b78e22803f0ec400f446d9002307c0e7846c8df7196c43446638cc6093217ac26b04de0bd236fc75f0dbe03c437d4569842e15a236fc8230dbe1ffc39e875d0eca1d7c30387270afe1d8620381268ebb1d8c41186df0ae21d8439c875c8ec309ac3af8de118711d7e41887650ec6208c36f875f077a1e9c32e8d6f0ae20fdc6f58760906320c441186df0ec21d7c1de876307ee1e9c32e8d6f099637b439344cb8afe132a418c7610ebe001437d4823904603ec3af48238ec2001407586fa902715c433447ff82021d7c3ff87609003307c61281cd18d51ffe01680ef0df51ff65b08b8702ea2eca3fdc17f18a101ce24880728b87364c6dd444988920aac2e146a3840e3e1230dc151023d13de1fb84f71d6917665cb8b6102da2e1a2abc7a7070a38f2278ce190d46183c1128557015a35621c7cf2b06e90486090838e8913009424444d182363eca235c46509021f54339407389e211ac17f807309a2186c2ec47f1879236da2eac13d08d20aac012844f09ae041425885d48b8700bc2e1412b807a11a409e812a8fdb00cc6bf47d5832a04123e3c9c509811eb621b84c08ef31de45178005124203b441d477981fe20ea3a4c11d1b6d1ce61db8b348b1302cc2c4472184420f8a358c2210c090a66478829883db3e5c0f6469d81561a7224fc7f1093e03fc4c6449f81da1ac447742db893e0b6a376c0d90be51ac600289948913112c24446a78d4e30dc09e8b308d4f044c09f8b3087df001401a43a9848e021c2d583ef07520c5a302c5710c0a395234fc5371b35185e088810f041d17961b381ca8ad315dc29a81bb0aa217941ec8deb0ad21a441c38e428bcb15441008ddf0bca185a34ac7bf0d2700d440746459ebe1912343c671127614ec49546718a6a14dc496466f855601aa332c177187510c621384308a87150c72446619af2194e29b80848c9b3e1c506853b13f119163b8853b0f2918f66e98a610a76293224ec49d06160b6a0a7c14f1b0518560a581188b77153427c4085909a021440980ef0f8e00142dd431f863e1a622ddc1011091165e2bc82250376185470c44119f3a093a199c3851d25021604285bb0f8d0216427808510a218f442483f701d61eb41de84150cbe19647d8884c83db086c12640858c8a212c31e8849109e0fdc0f68801010a19746b78ded1099021620b8411010a0cac41184e9066620c20f6c645109618f442485970f5a0ef434381ec8b2f15fc31e82490b2e37bc3f645978b2e18f442482cf10991916426863d1092213c3228df9100119162dd87c7109a213c31e884901d61eb472f8eea8b7718f42dd88488c7b18f407887c70c0e03ec3d6463d81e21f1c427863d10a20884347884c8c7b20047b9884b109e213431bc1a30a6a094c313c61f1ade385a30cc21d0d1d110e33784428b930cd431e45bb800a2132204c61d0812198c6d185a9870a367a296c2410a5916762a68d9882c30ef40b0824c8b2f03ac3e345919d6616aa2c6c22107c638722b5c4b70885158e1dc82930e410a2e33b828a8ac31eb43ed804f1045156e17082a904d10cbe27882ff065d14b605d808701d1031605380c51cc9146e61381cd1a05145e29a86c68a0f2bf442044f9877611e4208866b0ac513de34c805f1d6d137e010805089af112c08282690c5617da067c157019e016226ac4a102d5132e2068126860b03346d18304891f081c25281cb002a3e12014c029091e2d240178b64891f009c0158bfc88db2fec0e88c6a871f11b474d422d845a3472183c36306ce1512182c307060a0e3c72d445188a2123a263c4e30ef112960058009040e05ac21b81ca89130aac13443d587763be2070c2211b4635ec07043c187ee07c2158c233056108c61d88230864f156c29640c987820322181c3bf1d0d0c0677e82f6853339d42d44085882e354c04240b78532001405b80f701f20c0c430840f0b7a2c2c1fb87f306022062181c0b701ee00144308303053215fc05b80f7000a1ac41fb87f306030c9c180884c864f3e842978b028607001405b80f901ee206214cc0b701f203dc00282988603354c32d8d7b07a20f94334429990c621842b8881905323e842978d8c854b03dc1ea42998cd22132070c0e101c60f941c641a78cb60c0c066866c816f00140d388d506020a940d380b7064e03f414c8b0b081e16f214cc0ab05320c544c48f99132d0a661de89fb0532029c773865e860300140d3830111a911ee1dc8ee0860302dc15281a7081e0c9c07e8301062a38241de85f512fe265c1848da91f490c0619380fd034e0c021e6c23d1d190c9e0d383d4854b069c05b80051d762354506857f062a1ac44cc41e99b9609341f28ed30c3d069e15281e901fa069c05b8005081e228c2de8b0b110e3b841dc83b1115617d446042a583d203f40d380b7000a0a942bf88a31182354c334865b07ca35ec1e886b1110d0a9605b81e9069603f40d380050afe102c1b183f105a222dc37182d307ee049c20785f511563cec32e8d6f09be255417e41e98672069e1fb80b7000a3c4432e84851cca0c9c07e81a703d2) (ReplayFast.packedGroup 6 0x3142214cd2f184e074c636416b885210ac6ff816a8b2b338c688817b18c5071e6748cc502de2ee20a4c1491b0500560e381c5086e00540b5457d82ea30622b1cf4d195515866068c0902f62fda2adcbbb02f62d8a2abc19d18ba05ec0bc8bd289cf139c2ae83cc8aa715ec29185aa8a9715fc107454387a2315c6588173173d147e1fd85710a9a14cc7138e968a2f368c02f85568a271ff40bb817f187d13de6738c51039e335a277c0d90432198a26bc0bb048201f2267ce11019513362d585030b4911be09e8021804211ba151c3af059a3bdc15183b1076e2322265c57b0afa36c478a447f821a043c0cc4121824207ba22acb090b0d114e786851308aa114c6db4465878a0b32227c12f03dd113629a853b130d0c0618084be80ef02ec03b80e886d30da42f243c79ea238f2199c579043609346cc83330c450ea61d483c715b50ea617183a8825b1134549846502aa113454984650066113c55283ed06ce0d8c1b48ab108fe2ab453984cb156a2aac0a88a8b025a0db455982fb05ce254c09d81d115462aa40f181c889970d9c1b18ef488cb11345498aab08ca119e0a98d8288cb2ac42268a9307420e5c6b882c308ce0efc55a84651515119e539844f154a05f4559446594d211345498aab1ae22ab4155844f154a05041b1836d08922544314814508c9113e2268a93089e046c2268467152511fe2268d711525113e2278ab488cf052c555444f889a2a4c555844f1562115c30a444f951611345498aab02960474556836d089e0d8c07b8084889f0e841cb844f08e20b0c5348aad05560fb41b18561012a29cc55782f705c6284a227c44d029a2a4a226c44d03a62a2a18ec2ab06391136233844f089a2ad423383630a85119e559817f14e511963ea8aa2889f2a940bc8a72889b142455b44218076014215cc2e10571102676c875b02de3302200ced919c90f461e8817902fa05bc62343d187a22dac0b68b8c87a305c40bd8b5a878f0b9c56a43bf88b20c1a1d4c2e515ad0e561b183f086e327544ec800511f90cbe1978bc11a660b9469b432f865e34fc1718bd2865f0b841738bc480e71de451a403f807e01ca15cc2b9055218b4320832e80e7018403943659efa2e6a1adc5d906b631440b78c3e86b705e40b98caa84f70aac13d43278442102218ec02509ad0a2e1e2828a8573113c2ad40cf8122033a00fc3f5003d0ace25286a2855f148c71642a18066186a034c06905650a7e1df8e76853315fc7c0415982b20ae213bc3c31ba909d61fd8eb484cf16041934231981205cc5a7422382361d220f8c7db0f3e1f4c76b87e0824f07340e88c868187319c0be8b60814b126c2e640a19a023002029c1cd1a19013612384e9010e0a641d4859f0b2100b602980a1009a040407e802d0d89014e05280530e8203fc35e4053814a014c050804d01861e2403784a30f19030e07f80530ec215fc39e80a1009a049c21086d680a7014c052872f01fe1ae2052c04d000a028602680a501860284370826b087a10b478e87890d5e1daa050c0f10141049e04285330da502960508053014a03b435c40c381d60282052c0a50996013436f8f57078e03b436b854d0da61afc1908516814b030c0528127037b03b404241278a960132061c4cb01da1b5a052c0ed0da5028636f804d01420294061801b001a004c00c81270dd61c041dd826b0eee212437e8eb70cbe19641504127818602940508701009a1b7c093870f0a9a09ac3bb88490dfa0fcc29b86c28187028436f804d00a61bc406180a4824f014c3788e5f0149030e38086d90e160fdc1dd88490826197c32c80c30e1609bc1b28f5707320fc42bf8fb10e1d030e34686fc814b1b7c05087010e060c9402683bb00a61bc4037870f0e160fdc6d28b2081431c2c39e804d00a61bc437e853307f61d842bf870f0a9a3a5c3408d6f0c05020e036829680e30ee404180cd0df50136367875f009a1b3c029873501fe02dc3c2406f8afe102c093404d8d9e03dc3ab86df00a61cd436780ff0f0a1b941de804d0e9a21a432e84850dca09ac3ca85fb1cca1dc2026c04d0ee20a4c14f875701fe1e1418e83f50dca0ef4354826701fa03b443487450e0e196c0558d7b019a368c336808300da01c403784c5014209dc13a80a50e3a07943cc84cd099e08842cc85530b2a2c6c06a8e36814b1d5c1fa83bd001a08741e883e51efe3b6c1ce83cd0f31028637283bd10d2196c0668083098a197c318865d0c6a0a4c18e83f505961aa41358267087a006c2b182e9055e013c22384ef09221194388878f08fe0a5c0fc81c90ce61c7467e81bd0ca90136149875701fe1e1418e83f50dca0ef416586a90802099c1ad827301da0dc443485630e0e0294050865b0cba197c02680c31af6033431a84850c620e54336808305d208c4157851f08ce01bc248844d1c6d014e400875d107a07c440088230f0a1e543ae86df01b20fdc02986e51d5617cc3cc82230ef5014e135877700a613dc3b841f18dbe200441187850f1e07c43ca483d81de1c1a0f8c32507ee07c420b477b8ef61c72029c3210d9e014c3a6480190021d7441180fd0d892006002880090631db42998790904704043ae48018eba1b7c411880110620404380883d10930c7435a8f5b0df120f613587770dfa040438084f70e1520c640088230dbe1b641e186b501fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4d215cc0fb0622047411182fd00ea0ae459d82ff15fd0e961608331823a0c4607d81348573226c480801713bd04de40d881d0f7e1e9432487f8826b07ec5838b2702fe2bc203ac47d0a65013e6b785068077144428785090a0606742d685b1074a00ec0d78311023a0b0407d804f03f601d2027c0fb009e11f4078882b105a1ac43e0404f9052013c3d940759a36348c5f88d210572345201dc3a50a22143c2848503033a16b403a81af062200ec3378c72807703c407d819d09da103c09a84df066204dc01d85c9009e0ece3cf879c8663359c1d94137826a13d417f81371a8631ec0c0845280eb0e940ce85ad00ea06bc188c0f1027f1f843ef87e30d621ee203ac50f0a12140c09f8075066204dc0c08311189101d62d8813f0a2201d463243318b6206bc09f813d074a1424281819d0b5a13b420782ad0ad600ec5ef807581f607ea01dc03b05fe20ac414882d06621ac403a863e8ad706746b383b317c62f6c0c08bdd02ee2d0a1d9c2ff1086211442380f10d621f121d2c5110a1e16b42d883a50236047442082c1035e0eca299c9d313ba276428f89da874b06bc1d2413597c22fd409a817517ce06045f543a58b6214242878511074a140c299856b022a1f5a337cd3b02fe2f0a2b5cbe118e62da463c82ff05ca20442e4880e8a671f5c09f813d0ad619bc2998bdd03022f6a337cc4303021a9a2b5c56b0a662d0c0bb8be28ad72d9c0bb8c748a670bfc15688111b1220321d2c1af0749137e6a18c7b02fe2f22188c31102ea05cc5e743a58a22143c2d685b1074a046c08e884105820ece3eb881910362074042880d0a9a15c41d983fb0a650e962d885030a12143c1d2445382ea332a1d2c7d7026e06041d28ccd171e05fc62443a5862205d409f8173178d0c4663f817716d909ee195880e84db0e7422941c5804a09ea04dc09b0389047e136826f0621035e1d280d2811300f426f4065887a09bc2b580d680c30f1408f404780c219ba022c0650112011402344f58fb21eac0278820808b011404440d784da035a210c2ab004a112c2108f0109e901ae030806a85c72004195882680d70a9c171844b00d519be22382e70cdd200641a832d103d1ff60d1849f043a1f2a3f8c3b71b991f6e02a8643091a3c4a3e9c0230c0638142b647c793262814114897488d7112c2354329865220ca3d6c0ab006a3c2403946938d2620623d4ca2f006a29723a0c0d90e811e7e3d980350f5118c643180351075161639387a48afb23fc256890a883710ac20d44a1894216122b0c6310ac205b42be47999e1a178a3c6c5710e710f2621587ac83af04540eb438f879235c41c787f08ef714ec77288d48ef32dac0e78baa8ec31d8425784b113d11d8650484b313c91d7e2b888410a0e14bc7ba86968ea30f243a8837a8e4f1f5c027880c8a6714cc23e87268ebb068c70546df99c2073462d413182621b7a1b9c3b50a660dca345c5510acf1a2c2b3429f853e188224ec3ed09390ae601282b884f7112c13d41eb84da07aa387c57f0e1d01de120807688d704f423540178182005a3adc4590f8d1a9e02586a68d3f029c34f47518a4e04a23a4c2d51b65048605e8120816b0c8c1498d7480fb02d403e4721833e1c8218dc93b0c0e2352165c2cb063507ae216843d03d51d16136826f01ad132e2658dda8e8308642f8473d84fe0bf239ac0ab1b950c6e18d8e4a80fb08ec03e44439b4e15aa03ec61700f90b1e163844286230c4401645e39b2612ea2ebc21b044223e20f5c1eb04de3b4401640758bae01d2140c2fd05f20a0472e43738bc60dca397c53b14b51c860d1895c8e3b35740e447118abe09143a8470f847e083a335cd850f4d15ae274802d1b61155631083931c3d0b161e58345058a0b041d382811b620f3229cc4b30962293a298c21b0e1d124625a856a837b19ac71440d7862e00b206ac21f077a09346cb83d71f39032e06581bd122d032e0658a25000a289a065c0ff010900c62628030804702ac11085710ada14c429c861d0c3e18846cc8dcb1af61c846b785e1070a155406a80d7052a0d240658d51092200ec0118e368e1f0ef420ccdab0f4d01a603483f0823f3cac08f84188a4310ec21785208e1705dc5934707980a3252381cb29027a326a380cc1319ce074466b45138a2633043fe817318cd1bf60e98cde8df72d7c627817d18bd1bc67998f308dd72f440e88baa8dcb05bc0bb8cdd03a233da346c4090d191b8601e84691e05158e137856288df0aac23746df83d60662187c26d04de0c3c01646d984da09bc01683431cd9158e136856300591b0e29381ee83d7138c01681ea82771b0c09d813915e91b0e574814116f519065768b75027a2e72318c63117f1158e1a183108a8719042b18c5087a30f442a146a982de304a0a3c033028e35fa351cc0b1986074465b468d981a19ce604817d169919b66598b9102fa333a204c40902de05dc60c4409969e05c45ab440188121002332c38f1b6d198e0b68179172517ee2fd8c5a8a87150c331817f0cc9198e5ae8175170519067a786408cab2dbc0b78c4a8c8330fc0b88c668c6315840b88bfe8c5b3d243168a708a37146c636462d957a05ec566461b98a2304c0e68cd68bf732d40b98ba28be733e40bf8ba28ab7156c5cc45e596e2316c0b78c4c8bb305f455d459f84b6098c21445998186) (q (ReplayFast.packedGroup 6 0xaec29180410682016200bc8c5125e005c528406987a6031401a88d68087114c000841f078a19dc7bf840708a6107c1b18069078a03c4000884106f20b344e282b70b02149c2918af3075a083c020804288a7107c1d2c001078a21041bc82cd0bea0e94733441f879616b40228001010a012c06287b687a724f43578876879716b40228f82876b12bc259891a808b03fc022438d99ca1fec5cb431b84c616d211ac17f18a502d653b8173152d011607d80f1046a0114000831b0f6615c42eb804b01690c6e022831b139908d62c982630b6a0e3411a8045000210740908677059a210402d83a58a4601021c6c04510c108d607880450002101c1e5886102420d8c33b8379059a17d442082bb056e10dc2c085270a461d6c02083ad046a0162022c0fb01fe01141afc2630425011613185930b6a03c4000841d04460d7c1b1867710820de416689c50b02149c291804100b601642fa82bb008a1d6c11ac407068201a4579820f008708d405f40418082010c6b9435f8a3e021219ac56f041d0cc61c98ea0816b386c05a40458bea011205ac24d0aaa3662022c4071ed20a2c15b85be800303fc0788263008a000440b80fb04c60114207841f083a206c40c87a506020b541e1853506c621041bc85f5107e09c4406822f08f202d440843118f1a240a180c69510310b563df80850f4a1aac40d429f8ca62062128c3630f3102f625781a304a217c41ec8dc8808b03c407d80ff008901a61058068808b02f4022829f058b18dc3d9429f853e18dc3e6429f81562c9414ac085108214bc09ac627061102f607d80ff01e2000405e849f04920114109829f0c3e35bc09a85b503f2107c20e829509ba129c17e8d710a260814103846d0a820b342a981870c361ff42ca4135852a187c6b781351f5a22c214fc2530ffa093209ac61f0c4235bc32c8fad1aaa28c205ec249008a084c00080f1053e04d420f841d0b6a0a546da87b1017a129c20d84dd059a1a6431c8e65010902f611c8617005a0be416a87cb01562c9404282cd1c1a070c05e4135880e0cd4168867b05ee0c04135843b02690a7e000840f053320d442d80350f950a5629788410c7909fe11e854a808b03ec022404f900e181c3e64045809e011209ac2d10cf60bdc20d84310602116c16384950742151a027c04f01fe03c43e7840f006a20e2040c8b3006a21d2018c0310f9d013e0278001010203c409a857f078a03fc1b1822f0bea09fa05ec0bd053109fe42e882b108a0c2423c832305260a7a09ac06f01fe04d41e187cf010a217405580a70eb904d62a088d10dce230c77281a306120ed4345862111121964133856508e211e416288ac810303c404080ff108214bc08f889506be21d2040c0f1010203fc08fc8090c0e1f3a040c895118621d43bd835e809f09242da8001800216c402780ff1031013e00085ad0b62013c07f881c809f03ec07f80f1000216c4027840f0d29013e00085b10f7e00042d8881b0426153420186bd0d761e941e180ab1be209dc04286890ebe02042fa83d31022172c40640018002013c2d680ff10c5013e08f800101e203fc07d81350f9a1ecc11085710e6a15b41ec804f0c3d04d607f80fb024315c43d987390109047e000804581fe2182018c7b50c0e2022000c0fb01e2000407f841d0b5a00c401d811f080e103c3e886d50dae18c430380ab10161a3c5928215043a02143fb836306f221041668081050e3a4429181c3008a083a08fc5ad083a03fc01d83c30ae2147c6f3859d1b2e085411084070f7a1acc3dd80850d6a0d8c1bc8841059a1d7c4e28de308be3a4429181c307fa36cc10787c305a20112018c7b506221eda000c295083e047c07f841d0b5a0cc40008407081e1f4436a86310c0e02ac405868f164a085410e80851c8e1fdc1b183791082383413f8287059a27146f187490a46070c0904001878603fc20e80010ae204d428f8de70b3a365c11087bb010a1ef40cf88410f7214bc0188e70866303fc3db80ff0623128c3ce42958b5a0a5209ac69d02690a5607f82238f6a00ee3e78d9510c90006000808d0a2203ec01d80010a1e14242d8818503560a5420e822285cb0c44578422383f6144c08d811d04460b04326872716510a5607d803b0b621e9201dc0010b5a00ec07880fb00da06740d7886310c215c417282530c3a35ec14a82210f990c463858b12852b0a543e642e590e60884127861d1af6368c1c680e2807716c42d6819d0a2200040d580f10a1206140d7803a827f153413b403b81f6103c09f803b0fa218c417e811d03f6144a01dc54d00761e741e182b98a6a159a09fc8650f9e1f842f487b4800306ac00041358a9a0f0c2b3852f06f619c2030c3c30156133a01dc69d044218143da40018a22143c2848503033a16b42d8803b035e0184078813f035e03ec078819d074a04d400085c90f66218443187cd106e02ac1108e98826b03c40d7819d04a618842f0865901f604d43e08dc70f3904d612986210bc218746d18134800300043e6886304421634127861d1af6210c3d982ff052904d609a87b70156174209ac5e9105e1ed203ac7d10a3e1f3a030c5b10a12144401d840f00c2252c07888df006a251c19882fc80c314442d885ad0a061424287803b035e0e9420e8819000203c407d82b90b92018459c8af505ca203a030c07500c2) (ReplayFast.packedGroup 6 0x1e600985bd085a003421c84b900de10f429e8755060501be100801880cb006400d83bb061e0c64209865f0cb219746b783611c52019400f872b03ca1c5a032c72503ca1c52006c337087210b425d800c80370fcc1fb8772801b191400985bd087a10b429e8d4b005a09ac006842d1b7a0e0467d830b19aa05d46c58c8680331dac3c486c50f0a00b41378f5d078a1d4c03c8dc10ac61d2c719877c8027004c00c8f5d01ea0f1200cc6c500270804139801300323d743aa4019802610e421682730976110419580650b65004e1398201002616cc21c842d097610f429e8303095e1b22009c439085a09cc25d820100260bd40378319003212bc3c7876d0eca1cc200cc3f700321e3c3b6873110623adc2bb845480331b3c1fb83bb082619746b783c10d71004e1398019001a10e421684bb0036004c19e839104223d2a19ec273087210b425d82010eaa0984195c43d085a14f4181c6451a9509ce10086d9005a09bc32783370d7e1b3c0428e510d81080613987730f2a00b419b875904020cf4243874e84030804016427386061dcc2d986d30f2210e421684bb005a09ac7ae8f610eb234dc19582731a7e0cfc3a7430386061b4a1e2c7ff0f090ece17380ca874b158461e81d11e6d0e46006842d1b160f421c1cc4f18b207445fc43818d92068c35e429f853e105a19bc02d066e0806271830e83d308740f441bb842e06ec126861d0c46184c02f820108290dfe10881bd80d23de20cdc3bb037a37d2021c4e11ef208f4021819a86e702b42b6435f87620fcc20a865f0bc21fc21a0c65f0cb219746b7865b1b463ab219dc3f709dd08061ec83d704010cc61c885b68527187431180cd00be0e0a0d3c29306420ee405581a70d490ca647f800513cd0c9e55c8aa0863f35c4440431b82ee32d2188cd710cc90c2e0c381850e890c0e220806485c70b8c412832910a50c06077879c85d71c0c69242d586fe1cbc52342c595c62b641b68a8e85773a942f742b7868e1cf215ac7a9126d0a7e1fa83f301950a664e088f7006a26c203dcb0b11990196016807b00c90a5623c83030cbd0196216806480d30e74034428b86c608ba140c1b30fb501660d6805882830504210426d800216f20f5c44103d5093e7aa8280846b04f43704223877e364a0ffc13b0c8107861c086548173088405c41378002280c52f859d14b502b611080ac824705f411a41218aae17cc62e40c981920d2208fc5fb0cc61792064c6910a2e1a62062cb9302fe313205cc24f015b18741938d7b1b460f641eb8f52810f021c4224081983233b41b68cf680eb0444087870f0e4501861fb866a80970fdc030400f8096003c0164061863e136202cc4e1046611fc2d784e104663afc13684ca809f05bc6684031977233a40be8d2c80030404000401783f2144a007c4e91d95000600080ff009d000600080fb0062005c20383631cb20f1407882cd06f210dc2ac857b0b4616941f8830b093a2bcc00780091efe0ad46b98243017d013e00080fb0062005c02c8061009e19344fc8a07141a279c45183f91cca12b476b864712f21a5c585858f0aee269a027c0f100c2000407d85410062013c58581f910c2021429d8d2e809f013c3d9406181e2000407d803100ea2c2c030407581e203ec16a80fb002e103c03a83b30d5e021203ac11f0101016607d803101e2016419d88610f6602e4592808480b303c407d805900c307e42a08001081e01840008017019614dc69740618a8200d43438d2e80b708f47924059867600c2022cde90e39010e091854903c1010656c8ae105ce2a1a01dc5491b3100c607f8017006220dc431886101f61ecc36586cd07fa03c408087cd0fa62062018c10101e203ec00b840f01fe0ecc34a82230f5a0f0c3e1860d0fa1005e07d80ff0202005c018803b01e2010416a403b903203c409b4031802e206c40c80011ac620343d28043053e150404283fb014e0dcc40e8b0b0fce07e4056855115a2032200bc0170f661ed4078879d00621edc01d80448063128c3da401781e2005c01d803100820214357804e8077000458580430a82198478d401781e200ec02c80170076021402d80610c0e147c40540618242218a02dc0750f9901660218085014e39943c6864b10c61f440ff8610807700ec430404b8486132a00bc01713862102021c0170b021192020c0170af6119200bc001080e39641e2839505de0de2000c0ff0002005c13180fb0f49000607f801704c6103c02086930082018402c801704c60004025804301e2242447f857d1f2614d41e183fd0d320cc4785404381e2241a020c0610182098c00085b500860f1433b85f500b60104034c5590599010e02c801704c600040258819010a0f0c1fd804280c3005c131840f01e20c0400080c101e216b402c801704c6012c1d28061018a01a418840c58f1a27e2034c0ab07861534175406193fa1aac486405981fe098c40d801781fe005a022c5dd0f45005e07d80450f6a0b1400b404581e200040258017008a031414a404590c21f3c0d18060802f03c400b840f0532011407d80170002012c42e87b110b6031429a85e7083a021424f855f0cee17d4020805a808b0c6c00bc0fb06be03fc00b4043814e39942ef869e802f03c41e585ad008a098c000804b081e114c039804300d2005c1e2867710820a2c1bc82cd0eb6))) (q (ReplayFast.packedGroup 6 0x67439085ed1af60154307865b1dba356c518838510d1057609180c702ba11ec0f4c0c7059e02bc10e8a19017a2872091c0c7059e218406382cf015e08741fb8ee103d23a641dc8661106e17d441440c7818e1864000812307ba2972091c0c70c3202bc10e800102463a6451541238002031c30c82490426087405780bd00ee00647bc823d09ce1564199812310a9031e00088570002296c06380f71195048e44081af1ae2048a1b2cd7d05f50d867d18084849f0d1c12743498a5e3e8434342df81663d0a13bc4e305bd027e1dd83f70f4e14d432e865f00c20f9c6b786590aea15cc04f84dd04ee15940b284470a9e3dda17bc44708d204f424042d385fa0bdc22e82d3097509063368cf702ee2e8210bcca9042e05dc5ca40818482020219fc4570a2908d622582ab04690cf65d68b5903a22f6219bcc1d19c2074467d433598862d9c0b78c5486170cd400080f701fa0c2c19b8a5f1196280c49a8d9514b50cde07b833710ea24fc49383bd165e24b42fa891506421a9432f86591d5224ea19bc0fd016e084a185c001145a28dc185891e866b000426380ed145a28dc48f80fd06170dcc4f44233846621c407687b08467139403b8005119d07866a9853b1c7d01de03b8852838b08cc185407781fa01da0bfc0230b1501de03b893113fe07144638607137e05fc52a8d950bf229620e2c0f710a501de0bf807710a505fe0bf893101da214a0bfc49f13fe087452b868f14a9048e2ad812303c1049e0e287d50c5102b65a98b4b15ce0c745aa4075839a049c0bf8074814302b4050407d82223002006c00d00f901fe006807e80b3003402c42c7801a0b1a199c00d09210cae00684d6861f00347b2430b801a132a16bc00d05ad05d600684d2818b00346eb40498ec601240ba80c480df01bc79a4303889a130c4cc42d985b227544f6832313fd0bd62dc851a81bf037c40a42e98b7a359214fca9b159e073c561426b84c60a7a130c26b14e10196351806504c10b5600082d4853f106c2e0829f08510ae65508a8902f22b0214fc25f1d9a117425d8497093209fc7a383f084ff04b455f816f150d09ce643817317b1094678682510976126c193426f8b820df2135c16f153101960e8806484c31aa45a8425d8a1231b20fac25d03e9095e53a8a9502f22a9a122cbf702de2d2207ac3b501e90906120866d00760db4339424182e205dc1b2421f984633fc0e88d2a842f33745d5816f1971080625f88eb04b6097c1318bb902fa33a20f5c40918190786637855b02f233aa093c6fb19ba05e45d541119e0a3dea037c06f02fe33dc0bc806e821b312c640817716dd03d649c84b1123d02b60bc817f19ee073c66e40a180de1de40e7807582f62e52037cbd102f62e82032cf3919ad012e644817d16e500ee6568b88803f07847718c58803734bc68181d1184d006600f80190e86006400f801b1c9a1d1c29a840f000a37e437980750b6e042c0888c32803f00ec00d806500de028410a804b1bf6007c37180eb0e09007e2b883f7077a1054030865d0cce14bc6b786250692094c253819d003d012e38680eb0dd20ef402585350f2d012e08781110096018419a873a814301bc00d803b07ee01e420c838508ea0ec43ba806f087e04a43744079877a3762037c065003600ec21f806f014215dc6fc86690e0a01e405681290edd02b612684190c3a0e1c1c283bd0c16356c36d40a180ca028407a86ee8143006c01d806500de10fc08781110e1e36b412687290c4604a402f82910db901be2c98215021a0284377806f022e1cca050cdf9042e1c1403c871a80cb00ec00d833b014201940568215000a1ccc086c10f0222152a056c68f1b5a1dba032c10d015a0192086c10f0222085411087750e760cd433440a18036049c11080a1003600ec19d80050219049e00d803b06761a3c0568065021b043439940ad815a0932086c10d0222043c2a582390036006421d810b085e02dc2608016821b10fc09440ff9f420212050c0050f2d00ee01d801b0e6e028438480f506e61e6a07ac10f022209fa050c0ed0da100ee00d80f5014200ec07586e680770ef40dd871f00f202ec120879b1f2a15e410d803a814303d400d80a101fe03b435640ff81d603d2050c3f7077a37e419984190f2e01e405040f5803603d419d801b000a1e4a07ac01b0e1237e438240a1842e03b435b406f8e7601e4389401b80020444087801b00de028437f870f0e5a1e1c03c87190ad21e02050c10f0222028413f872c81431e1c10c868f0f0101e62af810d0222091405d81ee80df006435d801901fe1cfa032c68f0f2d006e000801b033a006421f873f0f16019410a8221043e1bfc38c80eb01763e542a487870f020a8c15c40658f16006c0ce80190e7e1e1c2b8824b0c3a368c72a8780805b049c050401f821e042c08883a48037000400c810f021616dc08f40198032095c130810f021a006c29081988037006412e8261021e042c2a1401984be043c085811e802718842f0861d1b4635ec71085a91aa10036006826b1bc20df2006c0010c8a0064006806f00f207ac032802d09c60c3c18c829f0cba35bc31a826f0c9e006c009858707c215c4174801f0cf101963ab80050df1004e03c8019002600b4271826f0c9e01bc21e842d0a7a03d42db801f80ca1dc400f874c81eb09ac69c82e717b1) (q (ReplayFast.packedGroup 6 0x3d418d815d1ae203d4656811b0216054c0a2813306ea00cc58e8c9119e60aac010404f836205f402741b1972605c45e941a7873a06c20d2c25b0217042c13181a4821700040d285b708c227141098001021603147bc41a582ba00c20d1ca7d0bb22b2a06bc39701ad05fe1bc854082bb05446b88137077e129c1ba80330012118429780a31b1e148c29283c90a820a141888399073e0ebc341817502fe239c0ae417f842205d475c82dd000205fc0818ed50616137434c869700be19643d381a3040a08b40e341a38002083c0c8819703de14640fc84711a2615943e3893282ff03b411d80e9041e06440f781f91a062cac68c8d1f1a26327415481db0fd105d6000826302cb056c2db415d8426096c0e34151871e150201dc171009600ec5c585d515d504de4e28e4881eb046c5cf8b9702a605145ce80f516e904260a887ec81eb0a846b88aed0baa2e6a071c9a71346001447a40e18416135206dc0c505da0c3a04dc0bb013503260028818815f02bc3dc40c19282253408b894a817b0e0c05e8c11039e306a05ec1cd0df902e663e8c2f03a63522059cc4d181e074c66a40af80061f5a054c369053d01ee36f8c1c805b00b4630807b1a1d026663b8c2b039a341a041cc771a82074c615407b83a6308203bc0c5079901ce40a8325102101c600082d9000601c403b891306422492038c00100e2010c191891080e30cb4192890e80870004491800313d900d600089190006278a011c0010f92000c40a4015840e005200ec761000603d2009ccbf1a4205dc5d840038006004c3038022802700741528012804700742318012803b004c19d80028027000c10c80130d1e0364000801d119600d4319401d8c0e000a009c0010006004c30388c88027000407b8854800701cc00e80710492000400180130bf22972009c0730002020c0018957033e296c0098035044215c4011824a806b14bc7d082d48007020c00e807300e2004c124800101ee0e6c00189590d6217e44ad4003803a0454041800100e6004c03880f70736094c31086590c3e35bc30480c10086092401a836b1f4204a4297851d03aa15940da81d70212026423b847302ca02bc12a85c709ba176c25480a90006109201ac01d022a020c0008073002601c407b839b04a6188432c861f1ade182401a80b3049200642a082d504ce07540d281b51bba06e403b80af0d1e137410a84a7017216dc03d8a2f142e2b9457180d104b2093a05cc1e50abe0b7c2a540af8bf2297a041c071003a004c0f9807b0492057203dc0730026092400085b700f60e3c3a8851a80f7150416a8d2e80e7004c00e807100e6067c03d855f016e03dc002883710c208ac25980c880f703dc00285890fbd01ce00e80710492000413e8013003a01c405c8b0b01ee08aa038c071008600043f78043000a1fca038c0f70025007600980f7003a001440340238c3a187c6bd8da31ade36741e3401d8002004c07b88028027010c0578023002600740388005130d01c60098373003a092400080050bf2294200ec0130086354c1af86670c4a3a74038801d03d2222a00ec0131aa6199c3128e9d00e219746b7835f0492007400283df0466397c46b401d80020072038cd530cb60d7c1f983b1008608841f1881301c21044262888910fa01b40ce8e70802701cc124800100f622f40388221002501ee039800100f6232c29d83fb01b608843018b2d0d221a6c6bd83e30c4a131426488790726000405e80770106038a06dc00100e60924038c5f900e101ee039800101561fc405383b70bc2382c31081a3049a01dc1108e5f00e101ce0218001110a26140558b251321004e0008735049a0f641f2861f002635bc05387690ece05fc52440718002233452580ab164a297a011c0af00460854110807b00e601c406d82490002397c08181af0b6e0ad409a84d11ae20c4418f812f06fa09bc1ce839f0d8504d61b18121023e0ae41058207051e146c1bc81fb073a0e7c2274023815e01ec03980710046000403888cb0d1e2322011c01900021cd412683d907ca187c6b781350d1e162c3c1877f0a5e008c1338a5d071205d4515828706f904d639a83e50492397c09b407b80e2010c000899100f61a3c4c7407b800209240de87c680e701c4021800100ee01cc4c881350a6a263a039c00100e201cc46580770346092446485bd0d6201ea039c00100e201dc12480ab0b7a2c2c03980bd026a088429a8a5c80e7000452d8d9514bd01c610e8373059e001414886670c4a0c542028315000a0dcc021899b062a087416780050522199c3128253033a0ffc10a83731d3a218c4b0812f04ee0a045218a1f034e01b414b84c500e202dc039431584920c2600081bc859f00141b9804314ce0924000857f1bde266210ec00503d20dcc46b41e984920014021888702bb00042fc40c987ee088406441239b26116c26040c781fe1e8a057c2490425010e0218123018e0b3c18a837301ee235a021c123015e0874124800102ba06bc109824d0c3a35ec3058f9b00da010a0aec15d015e087433f415d82ba031c10e847b03d20c241c0806d0c5e3e6a184c15d018e0b3c057821d0612298474c80b714610c2606382cf015e087405e83090c46017c20b832514810e0609180c7059e02bc1c081a3062a1d0407b88928703048c06382cf015e28f44e387411cf6) (ReplayFast.packedGroup 6 0x6b40d58045042608ec0d684e11b6a018c2c885090a1e0614009408f8002023c0d581af0fb9023e04d80eb0136023c0c48001035e06b40d580610fc60114388821306fe07c204dc1af035a06ac057408f835e01840d58003013603ac04783bd077621ea04dc1ad035623942708db51e0e238c46d811711c1023e04781ab035a067407483ab013613846da85aa81370dbc4b1408f835606bc001809b014e031c123808e818f000c0d588e5047a090c46e81bb11b5029e0d583bd0776238412380eb10fd026e0d78060811f01843f1408d990a334c0b98bd680c736d42d3404589c236d478381f6804303a4022809a8027144c0098401004205341724021804202342008513011e018c0bb8c8b0312011c5f4406396f22e1c0a1811b023235fc5db8b510856002c0e8844903122e94314818b168a072c3008bb503fa018a047c0210baa0236289808d02ee35c465e408d8a2635c45d740898bfe195c2fb862b0556122425882f6804310042898cc1176605346b882e51a2e0aac0448d2b023604cc0a18021193102266b88d17089614bc04481191afe308c10f842b001611240e581a50c5207f40ec81950c0204ac64c818903162fcc0318d2881130aac0998143193211a404484830a6e049a044c2ab0cea174c044408788560b3203cc7b3011a0eec20780cb0f6e01e43da8df5010e197c3d1865903b9023600087ae810f1ed46fc87b280f30c0408083390f5d018604680cb00f2029c10880c9014e01840428661165d018603080c700f2029c06a80bb013a37a40368237081a0064043832b050a20ac19082930d4a094c74e865b033a1f840668305025e136c26281990592082c1ca4061814e01e41de82110002164c2b882910f1a018432e8667010a16dc2978d6f0c4a0df404782531ae2129c2ab40d581aa035c3e740d5814e01e410880030191031e03c8211014e031c3fa8dfb0fe5031e05380c70193206c6fd8818818f029c04680d50195023604680c701d61f3a063c08d014e37ec064408d80f2084405380031036031c0468890818f14bc29d80fe811b1a5c32c80a700f20844001881b100a206203cc0a7080601e4063857901de089c06c85970fea0fdc37687a1011a1a4434c8d7b1b46017c71e859b07260e141c584c501ca3c9c328806d05fe0c6416483130fd503be03c80f301f21e843dd80c7014e1fd429880ef0fcd03e603c80f301d61eea079c0c709e238642cb86a107b235bc079879d0f9e023604684d881e703cc063822509e2029c3d982bb0f6903ce0798212819704d43da40c781961e8c06380eb0f79031e03c87e50452202406580790fca029c74086a11ade2244297853b018d032e03c87e5014e035414d87f901de1ef203cc079100e01e40538dfb101101e606580a700f203e409f854d07a904fe0538531103103e607c8078826b029c6fd87b281f3029c1fb8dfb1d5603e203cc079010a032c0538135103215346f9413580f202140f680a681f31ecc064c0eb0f9901e606580a7019203ac07c88190f66086c0b0807907ea20dc2fa8829064214b442140f99bce206a064c0cb01921efc6f387cc8193029c00180c88197029c07780cb10121f3c113886102be03e43da40cb81de03e405380cb01ae089c37682bb0f65035e0538dfb0f99032e0538dfb100d029e000859310ae029c4018211102a008c1ee80eb0fde1ebc11b878d010a21542db854d027e14d41e186810ace0d746b7819d07fa1374419817d026a013c5ec40a7800207f410980f901de1ebc3e483db10a9023613a836080830564020826515a5010600080d7014e0d8c1f68155051a0bec06581b3074205d41a88359011a0c5c737815506c60a3402041b386c60fb417d80cb02ea14440204175875229fc54182e11501035e0ac80d704da2b4a06bcf2f014e0d8c0d98084814f0d8c0aa828d014e0efc06b80a704be0efc1b18155051a09b416240d78a120b12053c159159605341f6836302aa0a3417d815901ae0d8c0aa828d029e2b1c53e8a6b151a2b2417382ab014e22a20acc14b1e5e046c1b18155051a0fb417d8363074605d456c82c5150e0ecc57041559ae2075c0aa80331de604240d14155872e0e841618457057e075c0aa8d8b1b06056424681a3040212f4136827e83d329b454281d114f5075e1d08397029a053c161415582aa0d141a383ed07420e5c17d8ef31e5e00cc161814f02b209ac0dfcecd0b7a09fa0aac3a1072e0afc0aa82bc814b096c0df8211093613040b5845d014a11b20dfc1bf04220f240eb845d009e362c005825b0396019603286a303d205bc67341e980ca2eda0ebc1bf04b60d6a0e3c25704c205cc0b68a7883832a7c55083f0837f06b425f41a59afe046400585c4821719ec0df810a803b080400e4131886a04c2012c0250469003e087800e82bb14ac0ae4163838207e2098c433084e06ac098405d8a82017432685851651057610684a082a30d4c0fc816282170b4425b82d6820f362c779833e80c7124c0318106820b34245918d0519ba342c0a08bee809f04140d280a30a4e1494109810b02a20004027820f03f208e42db4105834a084c08d810b028a05441ba80091ae20acc102815d02fd014608285fd0ba600f4155805083732c7467681b5992211bc67941a7982a300c2ea8c1682bb069c0fc40f58baa2e02027c15d009e)))) (q (q (ReplayFast.packedGroup 6 0x302431481d1032a32a4200810900722c44025802b1b06069465781d9025500ae0848b111ae232b4015813302a601446574053809e00a41208d7101022e7c5a78b9b0a7207445ca8401021200e45768b75063a119c5ce40299ae2013c00f8029081205c43758bbd005e10040848af700722df409c805108ce2f1a01cc1e3028a0692014c04f003e35c45c6866d169a07445c28401021200a46c181a503c600ea014c153028a00ea00fc16f02fa03ba00bc0110002007c00b8ecd095600a40df8d928053102c2dc8f46803f096c1354017897e0b740088213002e00e4029801f016a170c2f1844508b623cc02d82090d0600a402e826d18b501760e98230805300a40bc816d03a62d32014c02900220cd402e8b4916ca2da41b682a704d213ec2e78a4f13ee14d433a819f084501760b78bf7188a31041b684fb00d60a9c0428bdd142a022c160405b803e02f437881cf03a20912029c2130022005c1368041840e00b201cc2130002102c0e385b9040e2b1200bc4bf01aa116472485e30936071a008c25f002e00e402080110043088c724401184be005c01c80410426014c6da801107e20e8c07883768023097c136825f002e00e4020821307da170c25f82d105e20bcc010805308362c2c12f8429005a020c0e480710022002c06782c080a7106c25f8431042600042dc802d040e0824059827300a60fb4179849905e20b442e1826f09d6020c05c808d09e618f2029c3f10382074c547404187320fa41f58f4503822a4405d81d315c900e60108017097e097c109800109561174797814f1ae201040a5858305a6178c117809506ae015c06f4021802e103401084ab0082364a010c01704be03b404e80f1026e084c07584bf003210a4016815703f2081c0b1832b016600e4144866104e5005e01080f100a6097c10980171edd014e053805304be084c000805b040e082c0748ac5005a03541f8822f00ba03440bf854105de17d4038809880bb097c0008103035207ea010c021002e097c109800101d608ec174805b040e03940fc80e88043005c12f82130002053c0a68d71014e03b411d809d05d2052c2dc802101923c3c05882e306b2347a010c25f014e03b404e814b029e004a00bc18d030e063c00b805d014603c405380210182021a053cd71029a053c12f800100a60bf404a809d020602c40a5812480bb061c078804880b716e40244017830e10ac00b814f0c2a004a00bc25f042606340c38581041e070c02d80eb002d016e0c3825f042606342c0820f0a5210dc1b384330002014c1178f7909d5014e12f8053006a0ca4001891b123e18dc48e4053897e007412f8213000203c4029809506aa017402d80a681e3097c136405398620cbc6b88c830092081c02940e1999e038462340ef999e03866068d71198e07446608cb902122c5c0708d83034a33240ec81e3089232343148469027a06547a040e1805604cc0a981451992014464640df880e040a06ac3ed060e0efc43640c581c2065c34185188177116420d82510a8902d609680b502da05bc537409d807e06da03fc27319a901ce6b285a5092a0312002c0051031017640c80d501e20172002c0eb01f61efc002881480bb084c40a881b102e16f402e852f00fe02141fb83bb00e6354a03fc81500fe03ac00287be80ff017429785bd102e205440d83f707761aec06f87e7161620742dd8103101a105405d8de90bea0a1432d809d00da01fc13d8e791021037e1fb855109f21b1c40685f504f5017602e80851f42037a02ec5bd1f16205c40a881b07ee0eec039805d082501ce32f83410cb220745858e290fcd01765718817102a01cc13d822f0afe017206fcf8b00f20f0c40b881b102a19f41be80df101a09c414a8f2681d3000417a40e58176032206bc005121503563df83ef1031034e19489e280ef043c0b4807681970ab423540c9830606140744063840e084a01fc1ad035e018c01f805c81830cf40bb8d4b015f3434047c1d11861021e65d8c0f03a2335202ec061103900fe03181af035a06ac022803f015e0e741d583a700ba053c08e87ed0586034c2c28af080bb06b402e8115007e06ac0228b6080bb13840d68db51e0e018c00081ab010d00fe27081ad1b6a3c1c0d58063000200fc08a8086807f00fc0d681ab008a138403181af042608f41e68d65073a0eac1d385090a1e01741e68559073a023c0c28bde811f0b342a0864d021900fe27081ad1b6a3c1c0d5804500c600040d78213047a0f346b2839d07560e9c28885090a1e021c08a803f00bb04743f684d10586034c02e40878182252201fc51318d231946338181007d018e0d681ab011e04540318213010e1384022823d1aca2d8463485110a1231942898c67030a06045ef803f807e30d2043c087000606bc03087d0818f00042db40af89c206b41e68212810f023c0318115010e02bc633851316c2061c0c08c69186a06145ef803f18ca144463640af80c6023c08a825c810f03ac0d681ab03f5018e0d581ad00c601140d78087014f018400187d0810f06b40d5806301d607ea031c1ab023210ac797811b0fda053c0478001035a004c0c18181091e0bac0f3870700c613442db83031a26076c6814063811e06ac08d814f0fda3cbc009818105d635fc00480e1030604640018063099a1a1c1ce808681370004030885880c7) (q (ReplayFast.packedGroup 6 0x482009c03f001d001602780171b221002001c2630006005400280130002007c2de85b7141a2804451890907ee02ac788865b0cba35ec2428e6513f20c2407185eb01b225e406e806d0b41000e00a80050026000400180290b6e21cc49982910cba12147328023125500a60018015002624ea00ac005002600042db80150072000c49a88751f6a00bc496402380d2056a00ac213000a000400981030b7a005401180d3069616dc00c810b0052227c35781bd13e900a6000802301a614d405b8df5161a045c43389010cb60f844748b2f019a079448184c50bea3d8c1b840238a6a00041f780431209005629a80010b6e16f400280130206012c00a8003004600a443580350dee1bd46fa819b1bf2027c32e8667005635bc31284dd02f6094a014c535003200a425384b5096e137410980db0d3608541a64029869600c2011c003000216dc20585bd000a004c081801f0096005416e804500520154321834f012e008c01b8150804719f4141875b1d22008c28a404585ba14d400085b70b7a00140098103009600541a1833104263eb428a81e50d321a5c1e4805f0cb20a8c6fa8fa911d900a629a8029008737d40ef865c8053000c29a800110de244402186af125201a401481df0c7500a616e8001059601b40148f79053100a600180010ad21684476401f842600a4063804b009e3cbc00f8207008a005a014c0c700520116022800e8053031c109823d001e1384014804708d900a60258213040e0d6a00fcf2f0096001400a84010d1a00a400f81f4809700fc1364047800216dc2a080691d19004e109826d00023984009403d813601840f088648027004c00281f88027000400985b680770a3c0914013802600be109800106fd008e1b182b70619004e109823f0afe09b42a080150046164427e80128047084c13685410032005407380231b860e741d183a70ab215746b5806700260ccc0268f168027004c103803f002d008e27e819700250016075800501ee008a002c00501ee00f401d8001005e16da015cdf500561972017c027000200bc00187cc807b00ec07b80030f76000c08b87cc8077000c07b87ce8073035c50140278a5e3e84013400581ee0012018c4e10a2900be4418b0c805718240ea401f83b235c40848039003e00ac0188177195a012c6578b11027a00ba018cb7503fe2e745cd8aed005f00f40448e2e805705f401d401f9ae200ac00f813b178e2ef457b8b7d005e0142015c1b9173d00a60148241042e07440154015808e00c4233814f009e0054032870102fa087c2828ecc8063098c018850504d900c602983d104c600c2029c05304c6000410985b70b7a140403b848b0089014e1318047000211b41578164803b00742cc404784c600040638213040e080c75e85bd0a1a14042828e8d1ee2002c08383d08063000475e40278692000c326401d83a6044200bc21f002a05f43804015804e2d42008c19d0aae005c0d88bd3009e35c400a80111782362c22b8bcd177204240a280f515f5005e0ce817d02de33440278d4b002e1294057401782fa35c469b8d8b1afe115c6a38d2d0212051459f846f194900566bf8011894a0cf2007c0010022005c00680310022005c0068047001e098c12d80c300ea01f2007c01d001a005c00880010a4e015c100826307a2081c00a8d7d02d6003c07e82f90a8a05741458f18808f003400b8011008e015c12d805280af084c10383d080a7003400b80110719011e00680170022000430d825b006316f4090401d801a005c008801d0062084c1e88207017900c600e800d002e004412d803109ed0076006801700220074018c3d1001a081c2cf8212803b01bc05086fb03a23dec0be8bfe801b005c008800d0402096c6b8801d080100ae2048c08804f2edc0e88ba4803b08441b2400d9ae2004402780170002084c1be802b040a081c105801d03d200c420582e907e2082c1038d71009e00640b380270886064c27482db05ba0bf422b8d71001a02b402381d1175100366b880190002024c08487ed00660d5c00680570205011e05686eb03a22e9c5bb85d515dd00c600085b90679009e6b88ba117a22efc5db810915f2119c5e585d516fe064c0c88bd502822d1a00ec011002e013c6b8837d0056009c0be801d19de0b9c6738109163e00c4649831d08ce33d2018cd7102fa33bc0a4819119ea011c5f6401d8022084c00b804f1ae20df4015802702fa0814000801d028e064c02d82e9028a16e4674401d803a004400b8d8302a600042de8030803b084c0088017009e35c41be802b0416009c0be8167040e0064000805302121fb401981a3001a007417e822f0126040c02b8356801b38e4006405b8426081c1028d71009e00046c1805303260ba42dc833680a7014c0e881a71601014e66c8c8f1632175466d40278426004400b804f1ae20df40158207040a000410f810900a6009c6c180710102017402d81d1034234146848c97004a2c8a040c19303220ba408285b9011d01c659e8d451a6a352c23785b91946064c1744027843e04cc0a9814500ba009c02d8b3d1a8a328c0288d3480bb30b46148b0508de301a02dc02703a234146848c9700a22c8a029ccf71832074466e402b9ae2013c089802900a632b401581eb01c21b94672810900722c7423381b4805735c4656804f00520904040817704f2) (ReplayFast.packedGroup 4 0xc00e80050092047c193801f0046055c01084288047097c04e401f803a00140018091023d00760a6803300373bcc008401780062ee2008c0050006004467c831b17450036075800c802b021c19e816f066d00360028003023e35c4027837d0013000403c8061010a21647da8862800b004c004804f000a000c00680170036005424d8459042617341df820504160a3c341853f0866148c03d851b013205e400e854102fe17d43bb839f08a2113c0fc401d8012013c002821304160efc24d85cd051e000c63886831c9e39240628c7d00d62f9200ac009009e005200dc0170012013c00f4017800a018a006c0030012013c15c4009800a0034109400584b600140528019000609ac25b81c5002e001410888e700123bcc24d815d194211b200bc00504d6084447380091de6126c00182b100360efc15c80168037001410888e700123bcc00180a9057235b2002c005042215044e283630036005c02c800e8037013c12d862c800b096c002801d00dd00361038023003605a4001800d007e0cdc79f8010803700a40118d71040e000c006837d007e3ae419b817d003600f4042401b8046000c103803f066e004477980331e5e3b541a581970a32054c00d4029840e000c19e40238006010200fc003175a2dc40e68b58802f32846b640158006))) (q (ReplayFast.packedGroup 3 0x6400a82090406006c00580071e5e35c47a3827f003a007c1088001001e040c6c98643098208bc09882c7053a14a40e180bf079e0eb2008c01300210076002800306c600741bd837d073235c401682090045007600784ed003a000c0108d7109a2013c0a1814b029e2cac64e8d19004a349a010c00f007e008200fc0050006007c2a083630eee04a41c787510a4a2b14011c03b0091007e10880eb004e0074002800319aa2d0407b800f003e2f642768d7102de05dc69c8cfb1a96053c04e84ff0a1635240a18d4d1a82032c6534015800a000c00a4021800a000c08f401f800a000c03f401d80060074002811f007e) (q (ReplayFast.packedGroup 2 0x1c001800502de33a2003c00104b6005a002c00500063312000c213003a150400080ed000e00741088003013a00240a586611a5d00261088009003e000c0fc84288013000400e801f00062c2c3428008800f004400a820900060014000811f08ba03b400c820300e60032000c01100060014009811f08ba) (ReplayFast.packedGroup 0 0x825b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21593 : (runProg 6 (evenMask 217) (s21593,get4 s21593 0) p21593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21593 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4853 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1489 u30 30),(R Z5780 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7201 u64 64) u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3517⟩,⟨⟨(R u87 Z342 87),Z4991,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1769,(R Z6078 u70 70),Z1769,Z1769⟩,⟨Z2651,Z7484,Z2651,Z2651⟩,Z3859⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5270,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z2017,(R Z6752 u74 74),Z2017,Z2017⟩,⟨Z2871,(R Z7695 u28 28),Z2871,Z2871⟩,Z4236⟩,⟨⟨(R u87 Z1175 87),(R Z5685 u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2211 43),(R (R Z6958 u64 64) u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u109 Z3150 109),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4869 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1582,(R Z5816 u126 126),Z1582,Z1582⟩,⟨(R Z2482 u110 110),(R (R Z7247 u64 64) u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3616⟩,⟨⟨Z463,Z5017,Z463,Z463⟩,⟨Z1840,(R Z6348 u64 64),Z1840,Z1840⟩,⟨(R u113 Z2725 113),Z7558,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3882⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5291,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2054,Z6833,Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R Z7759 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4508 u126 126)⟩,⟨⟨(R u22 Z1214 22),Z5711,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2232 107),(R Z6980 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3239,(R Z4739 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4885 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1615 87),(R (R Z5850 u124 124) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2520 113),Z7416,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3691⟩,⟨⟨Z565,(R Z5044 u124 124),Z565,Z565⟩,⟨Z1886,(R Z6492 u64 64),Z1886,Z1886⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7593 u28 28),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(R Z4020 u8 8)⟩,⟨⟨Z1008,Z5353,Z1008,Z1008⟩,⟨Z2083,(R Z6883 u64 64),Z2083,Z2083⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7842 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,Z4572⟩,⟨⟨Z1292,(R Z5744 u124 124),Z1292,Z1292⟩,⟨(R u43 Z2251 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3319,(R Z4775 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4901 u8 8) u124 124) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1666 94),(R (R Z5869 u124 124) u126 126),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u113 Z2557 113),(R Z7443 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩,⟨⟨(R Z748 u16 16),(R Z5205 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1955,(R Z6698 u64 64),Z1955,Z1955⟩,⟨(R u87 Z2822 87),(R Z7642 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4104⟩,⟨⟨Z1040,(R Z5416 u124 124),Z1040,Z1040⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6936 u28 28) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3045 107),(R Z4664 u124 124)⟩,⟨⟨(R Z1385 u28 28),Z5762,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2309 45),Z7077,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434,(R (R Z4797 u8 8) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4857 u8 8) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1499 94),(R Z5784 u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7215 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3564⟩,⟨⟨Z348,(R Z5000 u126 126),Z348,Z348⟩,⟨Z1775,(R (R Z6100 u64 64) u70 70),Z1775,Z1775⟩,⟨Z2661,Z7489,Z2661,Z2661⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2022,Z6787,Z2022,Z2022⟩,⟨Z2881,Z7723,Z2881,Z2881⟩,(R Z4246 u126 126)⟩,⟨⟨(R u87 Z1180 87),(R Z5696 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2216 43),(R Z6964 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3180 u30 30) u64 64),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4873 u8 8) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1591,(R Z5826 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R Z7274 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨(R Z481 u14 14),Z5021,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1850,Z6406,Z1850,Z1850⟩,⟨(R u22 Z2743 22),Z7567,(R u22 Z2743 22),(R u22 Z2743 22)⟩,(R Z3962 u124 124)⟩,⟨⟨(R Z959 u23 23),Z5298,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2061,(R Z6846 u28 28),Z2061,Z2061⟩,⟨(R u113 Z2934 113),(R Z7763 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4530⟩,⟨⟨(R u87 Z1233 87),(R Z5715 u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2239 107),(R Z6987 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3262,(R Z4743 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4889 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1625,(R Z5855 u126 126),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z7420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3713⟩,⟨⟨(R Z589 u28 28),(R Z5048 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1890,(R Z6550 u28 28),Z1890,Z1890⟩,⟨Z2793,Z7623,Z2793,Z2793⟩,(R Z4036 u8 8)⟩,⟨⟨Z1019,Z5377,Z1019,Z1019⟩,⟨Z2088,(R (R Z6902 u70 70) u74 74),Z2088,Z2088⟩,⟨Z2999,(R Z7848 u64 64),Z2999,Z2999⟩,(R Z4584 u126 126)⟩,⟨⟨(R Z1304 u90 90),(R Z5748 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2272 107),(R Z7028 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3325,(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4928,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5978,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7450 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨(R Z776 u77 77),Z5248,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1964,(R Z6717 u70 70),Z1964,Z1964⟩,⟨(R u87 Z2833 87),(R (R Z7651 u28 28) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4118⟩,⟨⟨(R u87 Z1083 87),(R Z5661 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6941 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3076 u28 28),Z4675⟩,⟨⟨Z1408,(R Z5766 u126 126),Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R Z7097 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460,(R Z4840 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4861 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R Z5788 u126 126),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R Z2456 u64 64),(R Z7227 u74 74),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3578⟩,⟨⟨(R u80 Z396 80),Z5007,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1784,(R (R Z6232 u64 64) u74 74),Z1784,Z1784⟩,⟨(R u49 Z2682 49),Z7508,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2044,Z6806,Z2044,Z2044⟩,⟨Z2886,(R Z7744 u28 28),Z2886,Z2886⟩,(R Z4304 u124 124)⟩,⟨⟨(R u87 Z1186 87),(R Z5700 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),(R Z6969 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3184 u30 30) u64 64),(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4877 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1605,(R Z5832 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R (R Z7289 u64 64) u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩,⟨⟨(R u107 Z542 107),Z5032,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1859,Z6430,Z1859,Z1859⟩,⟨(R u22 Z2750 22),Z7574,(R u22 Z2750 22),(R u22 Z2750 22)⟩,(R Z3976 u8 8)⟩,⟨⟨(R u87 Z969 87),Z5303,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z2074 u8 8),Z6869,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u26 Z2953 26),(R Z7807 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩,Z4540⟩,⟨⟨Z1245,Z5727,Z1245,Z1245⟩,⟨(R u43 Z2243 43),(R (R Z6996 u28 28) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3310,(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4893 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5861 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7424 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩,⟨⟨(R u80 Z610 80),(R Z5052 u126 126),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u109 Z1918 109),(R Z6563 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2810 u23 23),(R Z7629 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R Z4042 u8 8) u126 126)⟩,⟨⟨Z1029,Z5384,Z1029,Z1029⟩,⟨Z2096,(R (R (R Z6907 u28 28) u70 70) u74 74),Z2096,Z2096⟩,(R u43 Z3009 43),Z4620⟩,⟨⟨(R u26 Z1317 26),Z5754,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2297 45),(R Z7032 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351,(R Z4783 u8 8)⟩⟩,⟨⟨⟨Z318,Z4933,Z318,Z318⟩,⟨Z1731,(R Z6044 u70 70),Z1731,Z1731⟩,⟨Z2628,(R Z7473 u64 64),Z2628,Z2628⟩,Z3774⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5255 u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1972,(R (R Z6721 u28 28) u70 70),Z1972,Z1972⟩,⟨Z2843,(R Z7677 u64 64),Z2843,Z2843⟩,Z4212⟩,⟨⟨(R u22 Z1099 22),Z5665,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2177,(R (R Z6945 u64 64) u70 70),Z2177,Z2177⟩,(R u45 Z3108 45),(R Z4684 u124 124)⟩,⟨⟨Z1444,(R Z5771 u124 124),Z1444,Z1444⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7132 u28 28),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3465,(R Z4845 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4865 u8 8) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1575,(R Z5811 u124 124),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7234 u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3609⟩,⟨⟨(R u1 Z414 1),Z5012,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1819 107),Z6304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R Z7527 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5287,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2049,Z6818,Z2049,Z2049⟩,⟨Z2891,(R (R Z7753 u28 28) u64 64),Z2891,Z2891⟩,Z4494⟩,⟨⟨(R u87 Z1196 87),(R (R Z5705 u124 124) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2227 107),(R Z6974 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3234 u64 64),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R (R Z4881 u8 8) u126 126),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1611,(R Z5841 u126 126),Z1611,Z1611⟩,⟨(R u113 Z2516 113),Z7408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3680⟩,⟨⟨(R u107 Z556 107),(R Z5040 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1875,(R Z6448 u64 64),Z1875,Z1875⟩,⟨(R Z2781 u126 126),Z7584,(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4008 u8 8)⟩,⟨⟨Z995,(R Z5308 u126 126),Z995,Z995⟩,⟨Z2079,Z6874,Z2079,Z2079⟩,⟨(R u26 Z2964 26),(R Z7832 u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩,(R Z4548 u126 126)⟩,⟨⟨Z1254,Z5738,Z1254,Z1254⟩,⟨(R u43 Z2247 43),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3314 u126 126),(R Z4768 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4897 u8 8),Z188,Z188⟩,⟨(R u94 Z1662 94),Z5865,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2553 113),Z7432,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩,⟨⟨(R u45 Z634 45),(R Z5056 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1931 109),(R Z6650 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2818,Z7636,Z2818,Z2818⟩,Z4056⟩,⟨⟨Z1035,(R Z5410 u126 126),Z1035,Z1035⟩,⟨Z2101,(R (R (R Z6916 u64 64) u70 70) u74 74),Z2101,Z2101⟩,(R u107 Z3037 107),(R Z4644 u126 126)⟩,⟨⟨Z1360,(R Z5758 u124 124),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R (R Z7036 u64 64) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3390,(R Z4792 u8 8)⟩⟩,⟨⟨⟨Z335,Z4947,Z335,Z335⟩,⟨Z1754,(R Z6056 u70 70),Z1754,Z1754⟩,⟨Z2645,Z7479,Z2645,Z2645⟩,Z3825⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5265 u124 124),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6729 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2856,(R Z7684 u64 64),Z2856,Z2856⟩,Z4224⟩,⟨⟨(R u22 Z1107 22),(R Z5669 u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z6949 u28 28) u70 70),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u45 Z3121 45),Z4693⟩,⟨⟨(R (R Z1462 u90 90) u124 124),(R Z5776 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),(R Z7190 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3501,(R Z4849 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4854 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1493 94),(R Z5781 u126 126),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7203 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3553⟩,⟨⟨(R u87 Z343 87),Z4992,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1771,(R Z6086 u70 70),Z1771,Z1771⟩,⟨Z2652,(R Z7485 u64 64),Z2652,Z2652⟩,Z3860⟩,⟨⟨(R u80 Z828 80),Z5271,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z2018,(R Z6758 u74 74),Z2018,Z2018⟩,⟨Z2875,(R (R Z7696 u28 28) u64 64),Z2875,Z2875⟩,Z4240⟩,⟨⟨(R u87 Z1176 87),(R Z5691 u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2212 43),(R Z6959 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3151 109),(R Z4699 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4870 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1584,Z5822,Z1584,Z1584⟩,⟨(R u49 Z2490 49),(R (R Z7253 u28 28) u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R u26 Z473 26),(R Z5018 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1841,Z6350,Z1841,Z1841⟩,⟨(R u113 Z2726 113),Z7562,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩,⟨⟨Z936,Z5293,Z936,Z936⟩,⟨Z2055,Z6835,Z2055,Z2055⟩,⟨(R u113 Z2921 113),(R Z7760 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4514⟩,⟨⟨(R u22 Z1216 22),Z5712,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2233 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3258,(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4886 u8 8) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1616 87),(R Z5851 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2521 113),Z7417,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3707⟩,⟨⟨Z567,(R Z5045 u126 126),Z567,Z567⟩,⟨Z1887,(R Z6494 u28 28),Z1887,Z1887⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7595 u28 28),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(R Z4030 u8 8)⟩,⟨⟨Z1016,Z5363,Z1016,Z1016⟩,⟨Z2085,(R Z6886 u70 70),Z2085,Z2085⟩,⟨(R (R Z2996 u90 90) u124 124),Z7843,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R Z4578 u124 124)⟩,⟨⟨Z1293,(R Z5745 u126 126),Z1293,Z1293⟩,⟨(R u43 Z2252 43),(R Z7022 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3320,(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4902 u8 8) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u80 Z1667 80) 94),(R Z5870 u124 124),(R u94 (R u80 Z1667 80) 94),(R u94 (R u80 Z1667 80) 94)⟩,⟨(R u113 Z2558 113),(R Z7445 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨(R Z749 u16 16),(R Z5206 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1956,(R Z6710 u64 64),Z1956,Z1956⟩,⟨(R u87 Z2823 87),(R Z7644 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R Z4110 u124 124)⟩,⟨⟨Z1041,(R Z5417 u126 126),Z1041,Z1041⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6938 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3073 u64 64),(R Z4668 u126 126)⟩,⟨⟨Z1388,Z5763,Z1388,Z1388⟩,⟨(R u45 Z2310 45),Z7078,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436,(R Z4798 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4858 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1501 94),Z5785,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7217 u28 28) u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3572⟩,⟨⟨(R u80 Z384 80),Z5001,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1780,(R Z6182 u74 74),Z1780,Z1780⟩,⟨Z2667,(R Z7491 u28 28),Z2667,Z2667⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5275 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2025,Z6790,Z2025,Z2025⟩,⟨Z2882,Z7727,Z2882,Z2882⟩,(R Z4248 u126 126)⟩,⟨⟨(R u87 Z1181 87),Z5697,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2217 43),(R Z6966 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3181 u30 30) u64 64),Z4706⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4874 u8 8) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1594 u23 23),(R Z5829 u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2508 113),(R (R Z7282 u64 64) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u43 Z519 43),(R Z5026 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1853,(R Z6410 u28 28),Z1853,Z1853⟩,⟨(R u22 Z2744 22),(R Z7568 u28 28),(R u22 Z2744 22),(R u22 Z2744 22)⟩,(R Z3973 u8 8)⟩,⟨⟨Z960,(R Z5300 u124 124),Z960,Z960⟩,⟨Z2063,(R (R Z6847 u28 28) u64 64),Z2063,Z2063⟩,⟨(R u113 Z2937 113),(R Z7764 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4532⟩,⟨⟨(R u87 Z1234 87),Z5716,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2240 107),(R Z6988 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3263,(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4890 u8 8),Z141,Z141⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5856,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),Z7421,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5049 u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u45 Z1892 45),(R Z6554 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2795,Z7624,Z2795,Z2795⟩,(R (R Z4037 u8 8) u124 124)⟩,⟨⟨Z1026,(R Z5379 u124 124),Z1026,Z1026⟩,⟨Z2091,(R (R Z6903 u70 70) u74 74),Z2091,Z2091⟩,⟨(R u43 Z3002 43),(R Z7851 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩,Z4604⟩,⟨⟨(R Z1305 u90 90),Z5749,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2273 107),(R Z7029 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3327,(R Z4780 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4929,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5990 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7451 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5249,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1965,(R Z6718 u70 70),Z1965,Z1965⟩,⟨Z2834,Z7663,Z2834,Z2834⟩,Z4206⟩,⟨⟨(R Z1093 u86 86),Z5662,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2155,(R Z6942 u70 70),Z2155,Z2155⟩,(R (R Z3077 u28 28) u64 64),Z4676⟩,⟨⟨Z1410,Z5767,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z7102,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3462,(R Z4842 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4862 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),Z5790,(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,⟨(R Z2457 u16 16),(R (R Z7228 u28 28) u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩,⟨⟨(R u80 Z397 80),(R Z5009 u124 124),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u43 Z1789 43),Z6298,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z7510,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3874⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨Z2046,(R Z6808 u28 28),Z2046,Z2046⟩,⟨Z2888,(R (R Z7747 u28 28) u64 64),Z2888,Z2888⟩,Z4470⟩,⟨⟨(R u87 Z1187 87),Z5701,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2224 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3211,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4878 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1607 87),Z5834,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2512 113),(R (R Z7292 u64 64) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩,⟨⟨(R u107 Z548 107),(R Z5034 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1861,Z6434,Z1861,Z1861⟩,⟨(R u22 Z2754 22),Z7576,(R u22 Z2754 22),(R u22 Z2754 22)⟩,(R Z3982 u8 8)⟩,⟨⟨Z989,(R Z5304 u124 124),Z989,Z989⟩,⟨Z2076,Z6870,Z2076,Z2076⟩,⟨Z2958,(R Z7822 u64 64),Z2958,Z2958⟩,(R Z4542 u124 124)⟩,⟨⟨Z1246,(R Z5730 u126 126),Z1246,Z1246⟩,⟨(R u43 Z2244 43),(R (R Z6997 u28 28) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3311 u124 124) u126 126),(R (R Z4748 u8 8) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z4894 u8 8),Z185,Z185⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5862 u126 126),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),Z7426,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩,⟨⟨(R Z615 u74 74),Z5053,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u109 Z1924 109),(R (R Z6566 u28 28) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2815,(R Z7631 u64 64),Z2815,Z2815⟩,(R (R Z4044 u8 8) u126 126)⟩,⟨⟨Z1030,Z5391,Z1030,Z1030⟩,⟨Z2098,(R (R Z6910 u70 70) u74 74),Z2098,Z2098⟩,(R u43 Z3011 43),Z4632⟩,⟨⟨(R u26 Z1327 26),Z5755,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2298 45),(R (R Z7033 u64 64) u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3357,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R Z4934 u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1742,(R Z6050 u70 70),Z1742,Z1742⟩,⟨Z2637,Z7474,Z2637,Z2637⟩,Z3793⟩,⟨⟨(R u80 Z809 80),(R Z5256 u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1975,(R Z6725 u70 70),Z1975,Z1975⟩,⟨Z2846,Z7678,Z2846,Z2846⟩,Z4214⟩,⟨⟨(R u22 Z1101 22),Z5666,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2178,(R Z6946 u70 70),Z2178,Z2178⟩,(R u45 Z3111 45),(R Z4688 u126 126)⟩,⟨⟨Z1447,(R Z5772 u126 126),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z7133 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467,(R (R Z4846 u8 8) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4866 u8 8) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1576,Z5813,Z1576,Z1576⟩,⟨(R u80 Z2479 80),(R Z7236 u74 74),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3613⟩,⟨⟨(R u65 Z446 65),Z5014,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1827 107),(R Z6310 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z7529 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5288,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2050,Z6823,Z2050,Z2050⟩,⟨Z2892,(R Z7754 u28 28),Z2892,Z2892⟩,(R Z4502 u124 124)⟩,⟨⟨(R u87 Z1199 87),(R Z5706 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2228 107),(R Z6975 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3235 u64 64),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4882 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1612 87),Z5846,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2517 113),Z7411,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3682⟩,⟨⟨(R u107 Z557 107),Z5041,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1879,(R Z6454 u28 28),Z1879,Z1879⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7587 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(R Z4010 u8 8)⟩,⟨⟨Z996,(R (R Z5310 u124 124) u126 126),Z996,Z996⟩,⟨Z2080,Z6875,Z2080,Z2080⟩,⟨(R u26 Z2965 26),Z7833,(R u26 Z2965 26),(R u26 Z2965 26)⟩,Z4550⟩,⟨⟨(R u26 Z1255 26),(R Z5741 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2248 43),(R Z7012 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3315 u124 124),(R Z4772 u8 8)⟩⟩,⟨⟨⟨Z189,(R (R Z4898 u8 8) u124 124),Z189,Z189⟩,⟨(R u94 (R u80 Z1663 80) 94),(R (R Z5866 u124 124) u126 126),(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,⟨(R u113 Z2554 113),(R Z7433 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩,⟨⟨Z724,Z5196,Z724,Z724⟩,⟨Z1939,Z6658,Z1939,Z1939⟩,⟨Z2819,Z7638,Z2819,Z2819⟩,Z4074⟩,⟨⟨Z1036,Z5411,Z1036,Z1036⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6933 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3041 107),Z4648⟩,⟨⟨Z1371,(R Z5759 u126 126),Z1371,Z1371⟩,⟨(R u45 Z2306 45),Z7068,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3412,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u87 Z336 87),(R Z4949 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1755,(R Z6058 u70 70),Z1755,Z1755⟩,⟨Z2646,Z7480,Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5267,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6730 u64 64) u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2859,(R Z7687 u64 64),Z2859,Z2859⟩,Z4228⟩,⟨⟨(R u22 Z1108 22),(R Z5670 u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z6954 u70 70),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u109 Z3143 109),Z4695⟩,⟨⟨(R (R Z1465 u90 90) u124 124),(R Z5777 u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7192 u28 28) u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3503,(R Z4850 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4855 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1494 94),Z5782,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7205 u28 28) u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3555⟩,⟨⟨Z344,Z4997,Z344,Z344⟩,⟨Z1772,(R Z6094 u70 70),Z1772,Z1772⟩,⟨Z2653,(R Z7487 u64 64),Z2653,Z2653⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5272,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2020,(R Z6760 u74 74),Z2020,Z2020⟩,⟨Z2877,Z7714,Z2877,Z2877⟩,(R Z4242 u124 124)⟩,⟨⟨(R u87 Z1177 87),Z5693,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2213 43),(R Z6960 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3153 u126 126),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4871 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1585,Z5823,Z1585,Z1585⟩,⟨(R u49 Z2505 49),(R (R Z7255 u28 28) u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩,⟨⟨Z474,(R Z5019 u126 126),Z474,Z474⟩,⟨Z1847,Z6402,Z1847,Z1847⟩,⟨Z2731,(R Z7563 u64 64),Z2731,Z2731⟩,Z3884⟩,⟨⟨(R Z957 u23 23),Z5294,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2057,(R Z6842 u28 28),Z2057,Z2057⟩,⟨(R u113 Z2924 113),(R Z7761 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4520⟩,⟨⟨Z1219,Z5713,Z1219,Z1219⟩,⟨(R u107 Z2234 107),(R (R Z6982 u28 28) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3260,(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4887 u8 8) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1617,(R Z5852 u126 126),Z1617,Z1617⟩,⟨Z2522,Z7418,Z2522,Z2522⟩,Z3708⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5046,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1888,(R Z6532 u64 64),Z1888,Z1888⟩,⟨Z2787,(R (R Z7596 u28 28) u64 64),Z2787,Z2787⟩,(R Z4032 u8 8)⟩,⟨⟨Z1017,(R Z5371 u126 126),Z1017,Z1017⟩,⟨Z2086,(R (R Z6891 u28 28) u70 70),Z2086,Z2086⟩,⟨(R (R Z2997 u90 90) u126 126),Z7844,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4580 u124 124)⟩,⟨⟨(R Z1301 u90 90),Z5746,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3322,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4903 u8 8) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z1671 80),(R Z5871 u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2576 49),(R Z7447 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩,⟨⟨Z750,Z5207,Z750,Z750⟩,⟨Z1959,(R Z6712 u64 64),Z1959,Z1959⟩,⟨(R u87 Z2828 87),(R Z7648 u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4112 u124 124)⟩,⟨⟨(R Z1068 u23 23),Z5653,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6939 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3074 u28 28) u64 64),Z4672⟩,⟨⟨Z1389,Z5764,Z1389,Z1389⟩,⟨(R u45 Z2311 45),(R Z7081 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437,(R Z4838 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4859 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1510,(R (R Z5786 u124 124) u126 126),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7223 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3574⟩,⟨⟨(R u80 Z387 80),Z5002,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1781,(R (R Z6194 u28 28) u74 74),Z1781,Z1781⟩,⟨Z2673,Z7497,Z2673,Z2673⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2038,Z6800,Z2038,Z2038⟩,⟨Z2883,(R Z7729 u64 64),Z2883,Z2883⟩,Z4250⟩,⟨⟨(R u87 Z1183 87),Z5698,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2221 43),(R Z6967 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3182 u30 30) u64 64),Z4708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4875 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1600 87),(R Z5830 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2509 113),(R Z7283 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨(R u43 Z522 43),(R Z5027 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1856,Z6422,Z1856,Z1856⟩,⟨Z2748,Z7571,Z2748,Z2748⟩,(R Z3974 u8 8)⟩,⟨⟨(R Z962 u23 23),(R Z5301 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2066,Z6857,Z2066,Z2066⟩,⟨Z2942,(R (R Z7765 u28 28) u64 64),Z2942,Z2942⟩,Z4534⟩,⟨⟨(R u87 Z1236 87),(R Z5723 u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2241 107),(R (R Z6991 u64 64) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3298,(R Z4745 u8 8)⟩⟩,⟨⟨⟨Z150,(R (R Z4891 u8 8) u124 124),Z150,Z150⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5857 u124 124),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7422 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5050,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u45 Z1898 45),(R Z6556 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2801,Z7627,Z2801,Z2801⟩,(R (R Z4039 u8 8) u124 124)⟩,⟨⟨Z1027,(R Z5380 u126 126),Z1027,Z1027⟩,⟨Z2092,(R (R Z6904 u70 70) u74 74),Z2092,Z2092⟩,⟨(R u43 Z3005 43),(R Z7852 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4612 u124 124)⟩,⟨⟨(R u26 Z1315 26),(R (R Z5750 u124 124) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2277 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3328,(R (R Z4781 u8 8) u124 124)⟩⟩,⟨⟨⟨Z300,Z4931,Z300,Z300⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6034 u70 70) u74 74),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3771⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5253,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1967,(R Z6719 u70 70),Z1967,Z1967⟩,⟨Z2840,Z7669,Z2840,Z2840⟩,Z4208⟩,⟨⟨(R u22 Z1096 22),Z5663,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2175,(R Z6943 u70 70),Z2175,Z2175⟩,(R (R Z3078 u28 28) u64 64),Z4680⟩,⟨⟨Z1411,Z5769,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z7116,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463,(R Z4843 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4863 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1572,Z5803,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7231 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R u80 Z399 80),(R Z5010 u126 126),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u107 Z1815 107),Z6300,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R Z7512 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R Z5283 u126 126),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z2047,Z6812,Z2047,Z2047⟩,⟨Z2889,(R Z7749 u28 28),Z2889,Z2889⟩,Z4480⟩,⟨⟨(R u87 Z1189 87),(R Z5702 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R Z6971 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3222,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4879 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1609 87),(R Z5836 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2514 113),(R Z7401 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨(R u107 Z551 107),Z5036,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1864,Z6442,Z1864,Z1864⟩,⟨Z2763,(R Z7577 u64 64),Z2763,Z2763⟩,(R Z3984 u8 8)⟩,⟨⟨Z992,(R Z5305 u126 126),Z992,Z992⟩,⟨Z2077,Z6871,Z2077,Z2077⟩,⟨(R u26 Z2959 26),Z7828,(R u26 Z2959 26),(R u26 Z2959 26)⟩,(R Z4544 u124 124)⟩,⟨⟨Z1247,Z5731,Z1247,Z1247⟩,⟨(R u43 Z2245 43),(R (R Z6998 u28 28) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3312 u124 124) u126 126),(R (R Z4749 u8 8) u126 126)⟩⟩,⟨⟨⟨Z186,(R (R Z4895 u8 8) u124 124),Z186,Z186⟩,⟨(R u94 Z1652 94),(R Z5863 u124 124),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2551 113),Z7428,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩,⟨⟨(R u45 Z631 45),(R (R Z5054 u124 124) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1925 109),Z6630,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2816,(R Z7632 u64 64),Z2816,Z2816⟩,(R Z4046 u8 8)⟩,⟨⟨Z1031,Z5408,Z1031,Z1031⟩,⟨Z2099,(R (R Z6912 u70 70) u74 74),Z2099,Z2099⟩,(R u43 Z3016 43),Z4636⟩,⟨⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5756,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u45 Z2299 45),(R Z7034 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375,(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u23 23),(R Z4935 u126 126),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1743,(R Z6052 u70 70),Z1743,Z1743⟩,⟨Z2639,Z7475,Z2639,Z2639⟩,Z3799⟩,⟨⟨(R u80 Z811 80),Z5258,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1990 u110 110),(R Z6726 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2847,Z7680,Z2847,Z2847⟩,Z4221⟩,⟨⟨(R u22 Z1102 22),Z5667,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2179,(R Z6947 u70 70),Z2179,Z2179⟩,(R u45 Z3113 45),Z4690⟩,⟨⟨(R Z1460 u90 90),Z5774,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2331 45),Z7163,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498,(R (R Z4847 u8 8) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4867 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1578,(R (R Z5814 u124 124) u126 126),Z1578,Z1578⟩,⟨(R u80 Z2480 80),(R (R Z7237 u64 64) u74 74),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3614⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5015,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1833,(R Z6345 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2718 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3880⟩,⟨⟨(R Z932 u86 86),(R Z5289 u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2051,Z6825,Z2051,Z2051⟩,⟨Z2893,(R Z7755 u28 28),Z2893,Z2893⟩,(R Z4504 u124 124)⟩,⟨⟨Z1201,(R Z5707 u126 126),Z1201,Z1201⟩,⟨(R u107 Z2229 107),(R Z6977 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3236 u64 64),(R Z4734 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4883 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1613 87),(R Z5847 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2518 113),Z7412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3684⟩,⟨⟨(R u107 Z558 107),Z5042,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1884,(R Z6456 u28 28),Z1884,Z1884⟩,⟨(R Z2783 u86 86),(R Z7590 u28 28),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(R Z4012 u8 8)⟩,⟨⟨Z999,(R Z5311 u124 124),Z999,Z999⟩,⟨Z2081,Z6879,Z2081,Z2081⟩,⟨(R (R Z2993 u124 124) u126 126),Z7838,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,Z4564⟩,⟨⟨(R u26 Z1258 26),Z5742,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2249 43),(R Z7018 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3316 u124 124) u126 126),(R Z4773 u8 8)⟩⟩,⟨⟨⟨Z192,(R (R Z4899 u8 8) u126 126),Z192,Z192⟩,⟨(R u94 Z1664 94),(R Z5867 u124 124),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2555 113),(R Z7434 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩,⟨⟨(R Z746 u16 16),Z5197,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1943,(R Z6669 u64 64),Z1943,Z1943⟩,⟨(R u87 Z2820 87),Z7639,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4078⟩,⟨⟨Z1037,(R Z5412 u124 124),Z1037,Z1037⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6934 u70 70),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u107 Z3042 107),Z4652⟩,⟨⟨(R Z1383 u28 28),Z5760,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2307 45),Z7069,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3432,(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z4950 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1756,(R (R Z6062 u28 28) u70 70),Z1756,Z1756⟩,⟨Z2648,(R Z7482 u64 64),Z2648,Z2648⟩,Z3854⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z5268,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R (R Z1995 u70 70) u110 110),Z6742,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2868,(R Z7690 u28 28),Z2868,Z2868⟩,Z4232⟩,⟨⟨(R u22 Z1111 22),Z5671,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z6955 u70 70),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u109 Z3145 109),Z4696⟩,⟨⟨Z1466,Z5778,Z1466,Z1466⟩,⟨(R u45 Z2337 45),(R Z7195 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505,(R Z4851 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4856 u8 8) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1497 94),(R Z5783 u124 124),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7211 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3559⟩,⟨⟨(R u87 Z346 87),(R Z4999 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1774,(R (R Z6098 u64 64) u70 70),Z1774,Z1774⟩,⟨Z2654,(R Z7488 u64 64),Z2654,Z2654⟩,Z3862⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5273,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2021,(R Z6783 u28 28),Z2021,Z2021⟩,⟨Z2878,(R Z7722 u64 64),Z2878,Z2878⟩,(R Z4244 u124 124)⟩,⟨⟨(R u87 Z1178 87),(R Z5695 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2214 43),(R (R Z6961 u28 28) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3179 u64 64),(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4872 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1588,(R Z5825 u124 124),Z1588,Z1588⟩,⟨(R u113 Z2506 113),(R (R (R Z7256 u28 28) u64 64) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩,⟨⟨(R u26 Z475 26),Z5020,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1849,Z6404,Z1849,Z1849⟩,⟨Z2734,(R Z7566 u64 64),Z2734,Z2734⟩,Z3885⟩,⟨⟨(R Z958 u23 23),(R Z5296 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2060,(R Z6844 u28 28),Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4528⟩,⟨⟨(R u87 Z1232 87),(R Z5714 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2238 107),(R Z6985 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3261,(R Z4742 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4888 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1618 87),(R Z5854 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2523 49),Z7419,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5047,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1889,(R Z6542 u28 28),Z1889,Z1889⟩,⟨Z2790,Z7614,Z2790,Z2790⟩,(R Z4034 u8 8)⟩,⟨⟨Z1018,Z5374,Z1018,Z1018⟩,⟨Z2087,(R Z6899 u70 70),Z2087,Z2087⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7845 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R Z4582 u126 126)⟩,⟨⟨(R Z1302 u90 90),(R Z5747 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2270 107),(R Z7027 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3324,(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1678,(R (R Z5872 u124 124) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2577 49),(R Z7449 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3764⟩,⟨⟨(R u80 Z755 80),Z5247,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1962,(R (R Z6714 u70 70) u74 74),Z1962,Z1962⟩,⟨(R u87 Z2831 87),(R Z7650 u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4114 u126 126)⟩,⟨⟨(R u87 Z1082 87),Z5658,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6940 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3075 u28 28) u64 64),Z4673⟩,⟨⟨Z1407,(R Z5765 u124 124),Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z7090,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439,(R Z4839 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4860 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1518 u77 77),(R Z5787 u124 124),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨Z2435,(R (R Z7226 u64 64) u74 74),Z2435,Z2435⟩,Z3575⟩,⟨⟨(R u80 Z388 80),Z5006,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1782,(R (R Z6230 u64 64) u74 74),Z1782,Z1782⟩,⟨(R Z2678 u124 124),Z7501,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5278,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2043,Z6803,Z2043,Z2043⟩,⟨Z2884,(R Z7732 u64 64),Z2884,Z2884⟩,Z4252⟩,⟨⟨(R u87 Z1184 87),(R Z5699 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2222 43),(R Z6968 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3183 u30 30),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4876 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1602,Z5831,Z1602,Z1602⟩,⟨(R u113 Z2510 113),(R (R Z7286 u64 64) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩,⟨⟨(R u43 Z531 43),Z5028,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1858,Z6426,Z1858,Z1858⟩,⟨(R u22 Z2749 22),Z7573,(R u22 Z2749 22),(R u22 Z2749 22)⟩,(R Z3975 u8 8)⟩,⟨⟨(R u87 Z967 87),Z5302,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z2072 u8 8),Z6863,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2946,(R (R Z7768 u28 28) u64 64),Z2946,Z2946⟩,Z4536⟩,⟨⟨(R u87 Z1237 87),Z5724,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2242,(R (R Z6994 u28 28) u70 70),Z2242,Z2242⟩,Z3299,(R Z4746 u8 8)⟩⟩,⟨⟨⟨Z161,(R (R Z4892 u8 8) u126 126),Z161,Z161⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5858 u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),Z7423,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩,⟨⟨(R u80 Z608 80),(R Z5051 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u45 Z1899 45),(R Z6562 u28 28),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2804,Z7628,Z2804,Z2804⟩,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z1028,Z5381,Z1028,Z1028⟩,⟨Z2094,(R (R Z6905 u70 70) u74 74),Z2094,Z2094⟩,(R u43 Z3007 43),(R Z4616 u126 126)⟩,⟨⟨(R u26 Z1316 26),(R Z5752 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2294 u124 124),(R Z7031 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3339,(R (R Z4782 u8 8) u126 126)⟩⟩,⟨⟨⟨Z315,Z4932,Z315,Z315⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6042 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z7464,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5254,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1970,(R Z6720 u70 70),Z1970,Z1970⟩,⟨Z2841,Z7671,Z2841,Z2841⟩,Z4210⟩,⟨⟨(R u22 Z1098 22),Z5664,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2176,(R Z6944 u70 70),Z2176,Z2176⟩,Z3105,(R Z4682 u124 124)⟩,⟨⟨Z1412,Z5770,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7124,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3464,(R Z4844 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4864 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1573,Z5810,Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7233 u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3593⟩,⟨⟨(R Z402 u70 70),Z5011,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u107 Z1818 107),Z6302,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),Z7518,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3876⟩,⟨⟨Z925,Z5286,Z925,Z925⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,⟨Z2890,(R Z7750 u28 28),Z2890,Z2890⟩,Z4492⟩,⟨⟨(R u87 Z1190 87),(R Z5703 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),(R (R Z6972 u28 28) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3232 u64 64),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4880 u8 8) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1610,(R Z5837 u126 126),Z1610,Z1610⟩,⟨(R u113 Z2515 113),Z7405,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩,⟨⟨(R u107 Z554 107),(R Z5039 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1867,(R Z6446 u64 64),Z1867,Z1867⟩,⟨Z2772,(R Z7578 u28 28),Z2772,Z2772⟩,(R Z4002 u8 8)⟩,⟨⟨Z993,Z5306,Z993,Z993⟩,⟨Z2078,Z6872,Z2078,Z2078⟩,⟨(R u26 Z2962 26),(R Z7829 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R Z4546 u126 126)⟩,⟨⟨(R Z1253 u86 86),Z5737,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2246 43),(R (R Z6999 u28 28) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3313 u124 124) u126 126),(R Z4750 u8 8)⟩⟩,⟨⟨⟨Z187,(R (R Z4896 u8 8) u126 126),Z187,Z187⟩,⟨(R u94 Z1655 94),(R Z5864 u126 126),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2552 113),Z7430,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3739⟩,⟨⟨(R u45 Z633 45),(R Z5055 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1930 109),Z6638,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2817 87),(R Z7633 u28 28),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z4048 u8 8)⟩,⟨⟨Z1032,(R Z5409 u124 124),Z1032,Z1032⟩,⟨Z2100,(R (R Z6913 u70 70) u74 74),Z2100,Z2100⟩,(R u43 Z3018 43),(R Z4640 u124 124)⟩,⟨⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5757,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7035 u64 64) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3382,(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u87 Z334 87),Z4936,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1744,(R Z6054 u70 70),Z1744,Z1744⟩,⟨Z2643,(R Z7478 u64 64),Z2643,Z2643⟩,Z3800⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z5263,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6727 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2853,Z7683,Z2853,Z2853⟩,Z4223⟩,⟨⟨(R u22 Z1105 22),Z5668,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z2202 u110 110),(R Z6948 u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u45 Z3115 45),Z4692⟩,⟨⟨(R (R Z1461 u90 90) u124 124),Z5775,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2332 45),(R Z7189 u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3500,(R Z4848 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4868 u8 8),Z35,Z35⟩,⟨Z1579,(R Z5815 u124 124),Z1579,Z1579⟩,⟨(R u80 Z2481 80),(R (R Z7238 u28 28) u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3615⟩,⟨⟨(R u26 Z462 26),Z5016,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1837,(R Z6346 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z7552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3881⟩,⟨⟨(R Z933 u90 90),(R Z5290 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2052,Z6827,Z2052,Z2052⟩,⟨(R u49 Z2895 49),(R (R Z7758 u28 28) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4506 u126 126)⟩,⟨⟨(R u22 Z1212 22),Z5708,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2230 107),(R Z6978 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3238,(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4884 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1614,Z5849,Z1614,Z1614⟩,⟨(R u113 Z2519 113),(R Z7413 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3689⟩,⟨⟨Z559,Z5043,Z559,Z559⟩,⟨Z1885,(R Z6490 u64 64),Z1885,Z1885⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7592 u28 28),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(R Z4016 u8 8)⟩,⟨⟨Z1005,(R Z5312 u126 126),Z1005,Z1005⟩,⟨Z2082,(R Z6880 u64 64),Z2082,Z2082⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7839 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,Z4570⟩,⟨⟨Z1280,Z5743,Z1280,Z1280⟩,⟨(R u43 Z2250 43),(R Z7020 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3318,(R Z4774 u8 8)⟩⟩,⟨⟨⟨Z193,(R Z4900 u8 8),Z193,Z193⟩,⟨(R u94 (R u80 Z1665 80) 94),(R Z5868 u126 126),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,⟨(R u113 Z2556 113),Z7440,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩,⟨⟨(R Z747 u16 16),Z5198,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1949,(R Z6672 u64 64),Z1949,Z1949⟩,⟨Z2821,Z7641,Z2821,Z2821⟩,Z4096⟩,⟨⟨Z1038,Z5414,Z1038,Z1038⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6935 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3044 107),Z4656⟩,⟨⟨(R Z1384 u28 28),Z5761,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2308 45),(R Z7072 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3433,(R (R Z4796 u8 8) u124 124)⟩⟩,⟨⟨⟨Z341,Z4951,Z341,Z341⟩,⟨Z1768,(R Z6074 u70 70),Z1768,Z1768⟩,⟨Z2650,Z7483,Z2650,Z2650⟩,Z3858⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z5269,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z2006,Z6743,Z2006,Z2006⟩,⟨Z2870,(R Z7693 u28 28),Z2870,Z2870⟩,Z4234⟩,⟨⟨(R u22 Z1114 22),(R Z5678 u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u43 Z2210 43),(R Z6957 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3147 109),(R Z4697 u124 124)⟩,⟨⟨Z1477,Z5779,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7198 u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3506,(R Z4852 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21593 ok21593)
