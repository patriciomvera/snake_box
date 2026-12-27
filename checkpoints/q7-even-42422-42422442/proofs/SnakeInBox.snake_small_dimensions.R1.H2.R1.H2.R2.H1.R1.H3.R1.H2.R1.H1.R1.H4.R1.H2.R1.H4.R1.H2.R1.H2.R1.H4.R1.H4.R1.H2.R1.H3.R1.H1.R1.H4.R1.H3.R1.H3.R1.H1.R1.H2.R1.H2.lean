import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s20269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150512885654113337368) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 1004403882979688484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1080987069898670284) (lf 8523849851)) (node (node (lf 109961364447366) (lf 109963377180726) (lf 109961364447366) (lf 109961364447366)) (node (lf 1098981675520901268) (lf 950367285460631602) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 942147) (lf 3309867)) (node (node (lf 14295408773) (lf 7822347334334842257472) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 6936615357632695353352) (lf 12953575583) (lf 12953575583)) (lf 1117024664621449416) (lf 3473789)) (node (node (lf 352291) (lf 950367282910494732) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 7674647265562168016932) (lf 5302231115) (lf 5302231115)) (lf 13577312605488510795824) (lf 1116999922857476160))) (node (node (node (lf 1597587) (lf 116558836432926) (lf 1597587) (lf 1597587)) (node (lf 16040583339) (lf 950356289538883622) (lf 16040583339) (lf 16040583339)) (lf 2023647) (lf 139104597409980)) (node (node (lf 11610988677) (lf 116561118134336) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 1071972722139840568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258181) (lf 3547567)) (node (node (lf 101715631349911) (lf 9298167931624653324364) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187618913452080) (lf 6567833598545164107784) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 13429788193594314408036) (lf 878301993499017246)) (node (node (lf 3288653861) (lf 1004399483456716814) (lf 3288653861) (lf 3288653861)) (node (lf 114912724033677) (lf 101166210285606) (lf 114912724033677) (lf 114912724033677)) (lf 1085497268139327664) (lf 1144037461594194016))) (node (node (node (lf 10000375941) (lf 12215222326) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 1098994318696153126) (lf 12953460909) (lf 12953460909)) (lf 761931) (lf 3285391)) (node (node (lf 3288457229) (lf 123158993305676) (lf 3288457229) (lf 3288457229)) (node (lf 12953526455) (lf 1044957721847988286) (lf 12953526455) (lf 12953526455)) (lf 16443547813) (lf 3490145)) (node (node (lf 10671579275) (lf 1004393985495842824) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 96766418878476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298240007368016167084) (lf 1597612)) (node (node (lf 3825606665) (lf 1004393986301149204) (lf 3825606665) (lf 3825606665)) (node (lf 8191291231262545068174) (lf 129754184122416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980549875) (lf 900814493675225112))) (node (node (node (lf 11208417415) (lf 17047060606) (lf 11208417415) (lf 11208417415)) (node (lf 12685041829) (lf 1004407182319927344) (lf 12685041829) (lf 12685041829)) (lf 6510321741) (lf 3326229)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (node (lf 1581245) (lf 1071984269629177960) (lf 1581245) (lf 1581245)) (lf 8121098345) (lf 3342703)) (node (node (lf 105014166282391) (lf 1071972718918615048) (lf 105014166282391) (lf 105014166282391)) (node (lf 1646665) (lf 855780696961564720) (lf 1646665) (lf 1646665)) (lf 17114734831) (lf 13826023502)) (node (node (lf 130304007577771) (lf 122606687879206) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965261) (lf 127556100358206) (lf 7583965261) (lf 7583965261)) (lf 17114783975) (lf 131951596797976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954879332323426328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879669903) (lf 1004407181514620964) (lf 11879669903) (lf 11879669903)) (lf 1728707) (lf 17114816755)) (node (node (lf 2885787659) (lf 123157516910646) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 1098994319501459506) (lf 34638441930803) (lf 34638441930803)) (lf 1990885) (lf 3277107)) (node (node (lf 12282175639) (lf 8855446067257749012544) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 8559955857719852957704) (lf 17114325175) (lf 17114325175)) (lf 7449960491) (lf 3473791)) (node (node (lf 1400995) (lf 1062965519932293132) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8560145024297365651492) (lf 13893197963) (lf 13893197963)) (lf 132507192107217) (lf 1080973874818842696))) (node (node (node (lf 2483101701) (lf 138549069316126) (lf 2483101701) (lf 2483101701)) (node (lf 16040386703) (lf 1004403883113906214) (lf 16040386703) (lf 16040386703)) (lf 2023575) (lf 1720444884832075838)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 14161477688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693605) (lf 3293509)) (node (node (lf 101715631349897) (lf 9372026969911710318676) (lf 101715631349897) (lf 101715631349897)) (node (lf 869299194305118384) (lf 8560090965708674318344) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873069) (lf 878307491057238046)) (node (node (lf 3825606695) (lf 950362884998135822) (lf 3825606695) (lf 3825606695)) (node (lf 1062963875027697804) (lf 8560172046994641551398) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16577880243) (lf 1144046259834699888))) (node (node (node (lf 13221798021) (lf 1080963977670688822) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 1004399485335765034) (lf 131954281685164) (lf 131954281685164)) (lf 1007643) (lf 3514795)) (node (node (lf 5436219407) (lf 139651667968076) (lf 5436219407) (lf 5436219407)) (node (lf 136901614297241) (lf 14966833214) (lf 136901614297241) (lf 136901614297241)) (lf 7047274535) (lf 3228003)) (node (node (lf 12684894349) (lf 950357387037261832) (lf 12684894349) (lf 12684894349)) (node (lf 117111478853765) (lf 801728704132038670) (lf 117111478853765) (lf 117111478853765)) (lf 1957999) (lf 13087719478)) (node (node (lf 1400875) (lf 1004403881905946644) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 104465953177656) (lf 1712209) (lf 1712209)) (lf 16712114405) (lf 1008900884732313624))) (node (node (node (lf 1677795335) (lf 954875282731991116) (lf 1677795335) (lf 1677795335)) (node (lf 16443138197) (lf 1044957720908464176) (lf 16443138197) (lf 16443138197)) (lf 1843423) (lf 3473695)) (node (node (lf 10182981044251920580612) (lf 136355548954736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980123837) (lf 1099008065611399276) (lf 16980123837) (lf 16980123837)) (lf 136905372803303) (lf 3506545)) (node (node (lf 8191210140627843072142) (lf 14966390792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 855787294031331388) (lf 110514274869385) (lf 110514274869385)) (lf 17114718415) (lf 16107462768)) (node (node (lf 130304812884139) (lf 116010826072120) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858317001) (lf 134153572876356) (lf 114912858317001) (lf 114912858317001)) (lf 2039929) (lf 8265006119719660945432)))) (node (node (node (node (lf 1597573) (lf 1144008873956327454) (lf 1597573) (lf 1597573)) (node (lf 16040468647) (lf 1062965521542905892) (lf 16040468647) (lf 16040468647)) (lf 134704470204565) (lf 68727329366077)) (node (node (lf 11476770955) (lf 139650191573046) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 1004406083345154104) (lf 105015777091735) (lf 105015777091735)) (lf 1892547) (lf 3277117)) (node (node (lf 12282224791) (lf 9372081002112122585152) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 90169080578056) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 13087473688)) (node (node (lf 11611185285) (lf 950340894765252622) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 7231889380094826070054) (lf 44535388872717) (lf 44535388872717)) (lf 132507191877809) (lf 1008918477656555596))) (node (node (node (lf 4630618117) (lf 7600923336363444011038) (lf 4630618117) (lf 4630618117)) (node (lf 1071953479747289230) (lf 950367284655325222) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 991317) (lf 1148555360443547838)) (node (node (lf 113810124955787) (lf 116561655005256) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023607) (lf 1044951124644003900) (lf 66524816023607) (lf 66524816023607)) (lf 15906709733) (lf 3490125)) (node (node (lf 828750302635262088) (lf 950336496316022792) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (lf 132507057823917) (lf 1080953531370700830)) (node (node (lf 7046897703) (lf 1044957718626762766) (lf 7046897703) (lf 7046897703)) (node (lf 61028331806735) (lf 8560090987698906873904) (lf 61028331806735) (lf 61028331806735)) (lf 68727597867093) (lf 7084261376612771282968))) (node (node (node (lf 2617368583) (lf 13423181896) (lf 2617368583) (lf 2617368583)) (node (lf 1378164161560985618) (lf 14161362986) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1728715) (lf 3326221)) (node (node (lf 5436219401) (lf 136353267253326) (lf 5436219401) (lf 5436219401)) (node (lf 136902151184537) (lf 1062965523690389572) (lf 136902151184537) (lf 136902151184537)) (lf 15638257863) (lf 3309929)) (node (node (lf 103364428988556) (lf 1004406080123928584) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412634141899923931268) (lf 114358739402766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503584177088541573222) (lf 1144021519950659638)) (node (node (lf 1342130965958639626) (lf 950367283447365652) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434569) (lf 104466221613116) (lf 62127843434569) (lf 62127843434569)) (lf 16443547861) (lf 8264961083723387158552))) (node (node (node (lf 598025) (lf 1080977171810222158) (lf 598025) (lf 598025)) (node (lf 12416491669) (lf 1071979318672736304) (lf 12416491669) (lf 12416491669)) (lf 1843297) (lf 3260709)) (node (node (lf 10268876947) (lf 139654620758136) (lf 10268876947) (lf 10268876947)) (node (lf 16980091053) (lf 15973736558) (lf 16980091053) (lf 16980091053)) (lf 132506789388489) (lf 3424633)) (node (node (lf 15100813471) (lf 950356287794053132) (lf 15100813471) (lf 15100813471)) (node (lf 114912455598217) (lf 6567788577942053109796) (lf 114912455598217) (lf 114912455598217)) (lf 62129856946257) (lf 16912769148)) (node (node (lf 130304007577765) (lf 122608298491966) (lf 130304007577765) (lf 130304007577765)) (lf 132505178595529) (lf 136905775456441) (lf 7822320290746845429784)))) (node (node (node (node (lf 1597575) (lf 105563719991326) (lf 1597575) (lf 1597575)) (node (lf 12819194023) (lf 1099000915631702052) (lf 12819194023) (lf 12819194023)) (lf 1728711) (lf 139105000128748)) (node (node (lf 1155085) (lf 9298276005921082507318) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 950373882933149752) (lf 105015642841255) (lf 105015642841255)) (lf 1597603) (lf 3440961)) (node (node (lf 31337759285257) (lf 8855365006862502707272) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222010417) (lf 8560036922513145774088) (lf 35738222010417) (lf 35738222010417)) (lf 9224444023324234301610) (lf 954870333587488792)) (node (node (lf 12282290311) (lf 1004392886386851854) (lf 12282290311) (lf 12282290311)) (node (lf 100344237589254090412032012) (lf 6789203551122010554406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132506789224625) (lf 1080987068958376032))) (node (node (node (lf 9463472261) (lf 8265042151815214858270) (lf 9463472261) (lf 9463472261)) (node (lf 532529) (lf 1044957720237375526) (lf 532529) (lf 532529)) (lf 794649) (lf 3162371)) (node (node (lf 13892706439) (lf 138551887888456) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 1098994320172548156) (lf 4362543129) (lf 4362543129)) (lf 16443613413) (lf 3318163)) (node (node (lf 1302683) (lf 116009215262728) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 134149546344456) (lf 1613893) (lf 1613893)) (lf 139104127590573) (lf 1134996726899245086)) (node (node (lf 7046832165) (lf 14966439950) (lf 7046832165) (lf 7046832165)) (node (lf 1504262754050629646) (lf 8560145030894435418160) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 13724936103172250566740) (lf 9150296712871999160344))) (node (node (node (lf 13355786375) (lf 15033794656) (lf 13355786375) (lf 13355786375)) (node (lf 12685090995) (lf 950360688256548912) (lf 12685090995) (lf 12685090995)) (lf 1663131) (lf 3522833)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (node (lf 173731159212093) (lf 1098994321514725456) (lf 173731159212093) (lf 173731159212093)) (lf 15503777959) (lf 3342701)) (node (node (lf 157234323775514) (lf 1044951121154342920) (lf 157234323775514) (lf 157234323775514)) (node (lf 15503794375) (lf 101165002326036) (lf 15503794375) (lf 15503794375)) (lf 16175194347) (lf 13423108168)) (node (node (lf 15771984011) (lf 1062965520469164052) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418185) (lf 129754989428796) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791) (lf 112160387203096))) (node (node (node (lf 83572078723204) (lf 1080987067414872160) (lf 83572078723204) (lf 83572078723204)) (node (lf 16443220133) (lf 14966718512) (lf 16443220133) (lf 16443220133)) (lf 15101313184) (lf 3162411)) (node (node (lf 14295441557) (lf 7822338327135587500096) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956063) (lf 76974940848136) (lf 69823350956063) (lf 69823350956063)) (lf 1117024664621465828) (lf 3219847)) (node (node (lf 15101075617) (lf 1004403881369075724) (lf 15101075617) (lf 15101075617)) (node (lf 936859236700815496) (lf 6567833613938326896676) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129722695729) (lf 1008911880586788928)) (node (node (lf 6936768500368374268044) (lf 950350791846445092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 132506252353741) (lf 1121531563521933496) (lf 9150503878454858579992))))) (node (node (node (node (node (lf 155653) (lf 8265096191712208519192) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 950362886474530852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1080987069898670280) (lf 17114833147)) (node (node (lf 109961364447364) (lf 112162400469046) (lf 109961364447364) (lf 109961364447364)) (node (lf 1098981675118133396) (lf 1044951123972915250) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 106994141370981130044981282) (lf 3326251)) (node (node (lf 10268893331) (lf 8265069192104676802624) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 8559928836122088685576) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3359103)) (node (node (lf 417827) (lf 950373879980359692) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 8560090981101837107236) (lf 13893214411) (lf 13893214411)) (lf 13577312605488242360368) (lf 1144021520621748288))) (node (node (node (lf 7158066364012550996100) (lf 123155906297886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419471) (lf 1004399485067329574) (lf 16040419471) (lf 16040419471)) (lf 1826967) (lf 2089087)) (node (node (lf 13758472325) (lf 123158187999296) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 1071979319209607224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258149) (lf 3178821)) (node (node (lf 101715094462601) (lf 8265096221399022469198) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 6789194527430081380360) (lf 106115691389105) (lf 106115691389105)) (lf 13429734148749317144652) (lf 10940039198)) (node (node (lf 3825524773) (lf 950357387439915022) (lf 3825524773) (lf 3825524773)) (node (lf 130306155323533) (lf 8560136018197622521894) (lf 130306155323533) (lf 130306155323533)) (lf 1990771) (lf 1144037463741677664))) (node (node (node (lf 11074117765) (lf 900819992575541302) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 1099000915765919782) (lf 16174686381) (lf 16174686381)) (lf 761883) (lf 3293443)) (node (node (lf 5435940877) (lf 131955086458956) (lf 5435940877) (lf 5435940877)) (node (lf 12416639129) (lf 1062965523287736382) (lf 12416639129) (lf 12416639129)) (lf 15369543845) (lf 3514795)) (node (node (lf 10805797005) (lf 1004396184519131144) (lf 10805797005) (lf 10805797005)) (node (lf 117111747322053) (lf 103363488743436) (lf 117111747322053) (lf 117111747322053)) (lf 8855504637150434525356) (lf 109962706837576)) (node (node (lf 7046897713) (lf 950356288330924052) (lf 7046897713) (lf 7046897713)) (node (lf 8781650092566125297806) (lf 103366038880306) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028069) (lf 918828892184739864))) (node (node (node (lf 13356032135) (lf 918844286689706056) (lf 13356032135) (lf 13356032135)) (node (lf 16443220147) (lf 950367285326413872) (lf 16443220147) (lf 16443220147)) (lf 8389402717) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 1099005866588143720) (lf 16980123837) (lf 16980123837)) (lf 7584161865) (lf 3375473)) (node (node (lf 8191075032088930599054) (lf 1098994316682887176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 846777895753318456) (lf 44535120437257) (lf 44535120437257)) (lf 16175194319) (lf 14228676692)) (node (node (lf 103915460059301) (lf 122606956314666) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 129755123646526) (lf 6510223433) (lf 6510223433)) (lf 17114783927) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 9372062965723380514840) (lf 1106053) (lf 1106053)) (node (lf 16040468651) (lf 950367284521107492) (lf 16040468651) (lf 16040468651)) (lf 1990867) (lf 17114816747)) (node (node (lf 2885804043) (lf 131953610063926) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 14161428530) (lf 31339772796967) (lf 31339772796967)) (lf 1876163) (lf 3359031)) (node (node (lf 10671546515) (lf 9150593972437638709312) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 6272631650169745866760) (lf 140200551833759) (lf 140200551833759)) (lf 16040960235) (lf 3506559)) (node (node (lf 1466531) (lf 1098994316951322636) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 104464611000356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192107185) (lf 1117002671837872200))) (node (node (node (lf 4630585349) (lf 139648580960286) (lf 4630585349) (lf 4630585349)) (node (lf 16040583311) (lf 950362886608748582) (lf 16040583311) (lf 16040583311)) (lf 1108007568218308758) (lf 210015244632126)) (node (node (lf 2080497671) (lf 139650862661696) (lf 2080497671) (lf 2080497671)) (node (lf 1515577) (lf 14966784056) (lf 1515577) (lf 1515577)) (lf 7852564549) (lf 3342661)) (node (node (lf 720660063086346376) (lf 9150666047623862812768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 869299194305052832) (lf 8560117987306438590472) (lf 869299194305052832) (lf 869299194305052832)) (lf 139104127639725) (lf 900827138461597726)) (node (node (lf 3288653833) (lf 1004407180038225934) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 8560081977201117233194) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9224480056519836713138) (lf 1135043458626453624))) (node (node (node (lf 7231862348606289805445) (lf 1116992774689718326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1378131176212152338) (lf 1004403883382341674) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1827019) (lf 3178765)) (node (node (lf 3288440841) (lf 116562057658446) (lf 3288440841) (lf 3288440841)) (node (lf 12953526425) (lf 950373883738456132) (lf 12953526425) (lf 12953526425)) (lf 7449927719) (lf 3309923)) (node (node (lf 12684796045) (lf 950360685572194312) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 90169483231246) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 878307492667850806)) (node (node (lf 163830118498314) (lf 950362885400789012) (lf 163830118498314) (lf 163830118498314)) (node (lf 44535523156041) (lf 107764488110136) (lf 44535523156041) (lf 44535523156041)) (lf 16712114389) (lf 1080958478770372632))) (node (node (node (lf 1677795333) (lf 1008918478260535372) (lf 1677795333) (lf 1677795333)) (node (lf 12685090981) (lf 1062965522348212272) (lf 12685090981) (lf 12685090981)) (lf 1827023) (lf 3490079)) (node (node (lf 1243039678052057092) (lf 138554572243056) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548461) (lf 15839420524) (lf 1548461) (lf 1548461)) (lf 132506789404873) (lf 3228021)) (node (node (lf 8191210140077751713934) (lf 1004392886252634124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 12617777212) (lf 114912455614601) (lf 114912455614601)) (lf 9372026984762366017742) (lf 16107724912)) (node (node (lf 130303739125901) (lf 122607895838776) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 134155988795496) (lf 123709085573325) (lf 123709085573325)) (lf 66528306077753) (lf 9150449835259330035736)))) (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (node (lf 12819243151) (lf 1062972118612672548) (lf 12819243151) (lf 12819243151)) (lf 134154714497220) (lf 14020088513050675347548)) (node (node (lf 13624254603) (lf 8265006136212335362102) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 1004407182856798264) (lf 135802505339063) (lf 135802505339063)) (lf 1892515) (lf 3350935)) (node (node (lf 12282159239) (lf 7600977402648716738632) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 6494001586253917896712) (lf 35738356260921) (lf 35738356260921)) (lf 16846282987) (lf 900809545872900120)) (node (node (lf 15369347237) (lf 116009215311886) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162573) (lf 8560054953404329705510) (lf 59928820162573) (lf 59928820162573)) (lf 132507057856721) (lf 1008918479804039244))) (node (node (node (lf 2483200005) (lf 7822284265248361283614) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731369614) (lf 1004410480183771174) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 696345) (lf 1148555359906676926)) (node (node (lf 13892706443) (lf 123158724870216) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 1044957721713770556) (lf 3825655833) (lf 3825655833)) (lf 16443580645) (lf 3359055)) (node (node (lf 1269787) (lf 1004379691844468744) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 114358336749576) (lf 1614019) (lf 1614019)) (lf 139104396091565) (lf 1080971123556745246)) (node (node (lf 7046750217) (lf 1071972719321268238) (lf 7046750217) (lf 7046750217)) (node (lf 1504262754050629706) (lf 8560118009296671146032) (lf 1504262754050629706) (lf 1504262754050629706)) (lf 68727329300565) (lf 7379409281792660979736))) (node (node (node (lf 9597689991) (lf 13691617356) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 14966669354) (lf 12282388627) (lf 12282388627)) (lf 2056403) (lf 3375377)) (node (node (lf 1225023082331226124) (lf 138552290541646) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1116998273120780440) (lf 1098994320709419076) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15638257831) (lf 3178861)) (node (node (lf 103364831641740) (lf 950363984107126792) (lf 103364831641740) (lf 103364831641740)) (node (lf 8412670170696942895236) (lf 127552879132686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503521126143666995278) (lf 12886237248)) (node (node (lf 1342130965958639626) (lf 950373880517230612) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465225) (lf 107764756545596) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513108) (lf 9150404799263056248856))) (node (node (node (lf 4899151881) (lf 1117005968829251662) (lf 4899151881) (lf 4899151881)) (node (lf 16443187365) (lf 1098994319367241776) (lf 16443187365) (lf 16443187365)) (lf 193520556802128) (lf 3309861)) (node (node (lf 1220755) (lf 139654889193596) (lf 1220755) (lf 1220755)) (node (lf 1564735) (lf 16376291444) (lf 1564735) (lf 1564735)) (lf 136904835899593) (lf 3449251)) (node (node (lf 106113677910169) (lf 1004399483322499084) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595131529) (lf 8560036937906308562980) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946225) (lf 16913031292)) (node (node (lf 130304007577741) (lf 116011631378500) (lf 130304007577741) (lf 130304007577741)) (lf 132506252353743) (lf 136905641238713) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335435) (lf 109961766567966) (lf 1335435) (lf 1335435)) (node (lf 11476983951) (lf 14161313828) (lf 11476983951) (lf 11476983951)) (lf 2023635) (lf 139105000128700)) (node (node (lf 1207006482449645572) (lf 109964048269376) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802505322675) (lf 1044951124375568440) (lf 135802505322675) (lf 135802505322675)) (lf 8929278100447367282850) (lf 3473729)) (node (node (lf 1261038683667202056) (lf 8265069198701746569292) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1441187619047702584) (lf 91268592222216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1941613) (lf 1116999920173121560)) (node (node (lf 15503646887) (lf 950350790370050062) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 7674647266661679644710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1085498367919587504) (lf 1117015863829921888))) (node (node (node (lf 10000343173) (lf 8265060166213724373022) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 1062965521677123622) (lf 7583834161) (lf 7583834161)) (lf 991305) (lf 3187075)) (node (node (lf 13892837519) (lf 139651399532616) (lf 13892837519) (lf 13892837519)) (node (lf 8120705081) (lf 14161510460) (lf 8120705081) (lf 8120705081)) (lf 15906676933) (lf 3375457)) (node (node (lf 1269907) (lf 950349690455752712) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 6936615359831718608908) (lf 46734412161093) (lf 46734412161093)) (lf 130307497500845) (lf 1135014319085289502)) (node (node (lf 3825508361) (lf 116009215361044) (lf 3825508361) (lf 3825508361)) (node (lf 131405666967755) (lf 104465416306736) (lf 131405666967755) (lf 131405666967755)) (lf 139104933028083) (lf 9371657641756916432920))) (node (node (node (lf 10134610055) (lf 16107536496) (lf 10134610055) (lf 10134610055)) (node (lf 12416606373) (lf 1004403883784994864) (lf 12416606373) (lf 12416606373)) (lf 2056347) (lf 3178773)) (node (node (lf 3422724115) (lf 136353669906516) (lf 3422724115) (lf 3422724115)) (node (lf 21207416893) (lf 14161674320) (lf 21207416893) (lf 21207416893)) (lf 9076870068535266164902) (lf 3162479)) (node (node (lf 1288063580369010702) (lf 1044957718224109576) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13490512007) (lf 103364025614356) (lf 13490512007) (lf 13490512007)) (lf 140203907735783) (lf 13423370312)) (node (node (lf 1053936882281627786) (lf 1071972719723921428) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448841) (lf 130854501072956) (lf 5436448841) (lf 5436448841)) (lf 16712130743) (lf 113259898847256))) (node (node (node (lf 900803497552822404) (lf 1117015864433901664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443023509) (lf 950360688390766642) (lf 16443023509) (lf 16443023509)) (lf 876645) (lf 3195179)) (node (node (lf 1220741) (lf 8265060184905422045248) (lf 1220741) (lf 1220741)) (node (lf 69823216672799) (lf 6051171642093026263048) (lf 69823216672799) (lf 69823216672799)) (lf 1080992019110461640) (lf 3375485)) (node (node (lf 1008911880453079192) (lf 950362884863918092) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1044945627757707400) (lf 7010555471708161441828) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129722499121) (lf 1008913531800387648)) (node (node (lf 8707709976289488486564) (lf 1004393987374891044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 132506252353737) (lf 136905708339384) (lf 9298077831044803428376))))) (node (node (node (node (node (lf 155655) (lf 9150539907251877609496) (lf 155655) (lf 155655)) (node (lf 11879669927) (lf 1004406082002976804) (lf 11879669927) (lf 11879669927)) (lf 1080987069898653896) (lf 16980599027)) (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (node (lf 1098981675520786580) (lf 1044957721042681906) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1892581) (lf 3162419)) (node (node (lf 10671562903) (lf 8855365002464456196160) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117023) (lf 78074452492296) (lf 140200686117023) (lf 140200686117023)) (lf 7449976939) (lf 3383707)) (node (node (lf 1351843) (lf 1044951121422778380) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 101166076067876) (lf 13758980235) (lf 13758980235)) (lf 13577312604388730732592) (lf 954873085252239432))) (node (node (node (lf 872488965) (lf 131951999451166) (lf 872488965) (lf 872488965)) (node (lf 12819161231) (lf 950357389050527782) (lf 12819161231) (lf 12819161231)) (lf 2023623) (lf 210015244730478)) (node (node (lf 13758734477) (lf 131954281152576) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 1098994319904112696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7852630117) (lf 3227973)) (node (node (lf 88520954912905) (lf 8855446074954330406990) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691389089) (lf 8560081958509419560968) (lf 106115691389089) (lf 106115691389089)) (lf 13429788191944845590604) (lf 13087522846)) (node (node (lf 2617548809) (lf 950360685974847502) (lf 2617548809) (lf 2617548809)) (node (lf 130305886822541) (lf 103365233573926) (lf 130305886822541) (lf 130305886822541)) (lf 7852679219) (lf 1117024662070427760))) (node (node (node (lf 13221601413) (lf 918834391085056054) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 14161330214) (lf 16174817457) (lf 16174817457)) (lf 1007691) (lf 3326211)) (node (node (lf 3288457225) (lf 136353133035596) (lf 3288457225) (lf 3288457225)) (node (lf 16711622839) (lf 1071979319612260414) (lf 16711622839) (lf 16711622839)) (lf 1892455) (lf 3539297)) (node (node (lf 10805747853) (lf 950356287525617672) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 7674701295563557027852) (lf 125907840344261) (lf 125907840344261)) (lf 9298240007368015970476) (lf 109964250415176)) (node (node (lf 7046832137) (lf 1004399483859370004) (lf 7046832137) (lf 7046832137)) (node (lf 8781650092566125265038) (lf 8560226096787239862322) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028053) (lf 927836091439497240))) (node (node (node (lf 7305658333200028598407) (lf 1117002670294368328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12013838485) (lf 1004410480854859824) (lf 12013838485) (lf 12013838485)) (lf 8389369941) (lf 3424537)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1099005867393450088) (lf 12953559213) (lf 12953559213)) (lf 8121032777) (lf 3457393)) (node (node (lf 8191210140627843104918) (lf 1099000913752653832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 855785095008075832) (lf 57729259970569) (lf 57729259970569)) (lf 17114718443) (lf 15033720928)) (node (node (lf 95119232770189) (lf 116010289201200) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965257) (lf 130854635290686) (lf 7583965257) (lf 7583965257)) (lf 16577781943) (lf 138548666662936)))) (node (node (node (node (lf 1138821) (lf 11544018974) (lf 1138821) (lf 1138821)) (node (lf 12819243175) (lf 1044951123033391140) (lf 12819243175) (lf 12819243175)) (lf 1728659) (lf 1144052860663513322)) (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 14966734898) (lf 34638307680295) (lf 34638307680295)) (lf 1925351) (lf 3178813)) (node (node (lf 12282159251) (lf 9298167925027583557696) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 6493992579054663139336) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3539327)) (node (node (lf 1351717) (lf 14161117196) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 127554355527716) (lf 1679437) (lf 1679437)) (lf 132507192074449) (lf 1135017070347386952))) (node (node (node (lf 1409392645) (lf 7379562407478526738462) (lf 1409392645) (lf 1409392645)) (node (lf 855780697633505422) (lf 1004406082137194534) (lf 855780697633505422) (lf 855780697633505422)) (lf 794709) (lf 140204578824383)) (node (node (lf 5301854223) (lf 112163608428616) (lf 5301854223) (lf 5301854223)) (node (lf 4362543159) (lf 950367286131720252) (lf 4362543159) (lf 4362543159)) (lf 7852564517) (lf 3375437)) (node (node (lf 828750302635278484) (lf 9298240000213807661152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 869299194036617376) (lf 101164197019656) (lf 869299194036617376) (lf 869299194036617376)) (lf 130307900154029) (lf 1008895937332641822)) (node (node (lf 7046832167) (lf 950367283044712462) (lf 7046832167) (lf 7046832167)) (node (lf 1062963875027648652) (lf 103365502009386) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007157) (lf 774706007527112728))) (node (node (node (lf 1105927) (lf 1144014372453990454) (lf 1105927) (lf 1105927)) (node (lf 1378164161762451490) (lf 1004407181917274154) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 2056415) (lf 3244301)) (node (node (lf 5435924489) (lf 123159127523406) (lf 5435924489) (lf 5435924489)) (node (lf 16711688377) (lf 1004417079266902084) (lf 16711688377) (lf 16711688377)) (lf 16040927463) (lf 3342691)) (node (node (lf 103364831690900) (lf 1004403881100640264) (lf 103364831690900) (lf 103364831690900)) (node (lf 8412670172896167502018) (lf 96766553096206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856897103) (lf 1008913531129298998)) (node (node (lf 163834346430498) (lf 950363984912433172) (lf 163834346430498) (lf 163834346430498)) (node (lf 62127843434573) (lf 134152767569976) (lf 62127843434573) (lf 62127843434573)) (lf 16980549861) (lf 100065759117336))) (node (node (node (lf 204809) (lf 1080976072298594380) (lf 204809) (lf 204809)) (node (lf 12685090965) (lf 1062972119417978928) (lf 12685090965) (lf 12685090965)) (lf 2089183) (lf 3178789)) (node (node (lf 1243039678253408260) (lf 139654083887216) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16980091053) (lf 15839518828) (lf 16980091053) (lf 16980091053)) (lf 136904835915977) (lf 3277173)) (node (node (lf 10805829785) (lf 950350790235832332) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147913) (lf 13959954512) (lf 128106595147913) (lf 128106595147913)) (lf 1974385) (lf 16644333688)) (node (node (lf 103915728511141) (lf 116011094507580) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595533) (lf 134156257230956) (lf 132505178595533) (lf 132505178595533)) (lf 1693419988130267192) (lf 7527172385566955733016)))) (node (node (node (node (lf 1204359) (lf 7084369466302363254814) (lf 1204359) (lf 1204359)) (node (lf 16040583345) (lf 1071972720797663268) (lf 16040583345) (lf 16040583345)) (lf 117112082825364) (lf 14020088513050675216444)) (node (node (lf 10403045515) (lf 9150449851752004452406) (lf 10403045515) (lf 10403045515)) (node (lf 101717107859607) (lf 950367285863284792) (lf 101717107859607) (lf 101717107859607)) (lf 1925315) (lf 3375425)) (node (node (lf 6715326495144419672198) (lf 8265060189303468556360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356260913) (lf 6567788562548890320904) (lf 35738356260913) (lf 35738356260913)) (lf 16040943819) (lf 927831143637172248)) (node (node (lf 1026915284114751620) (lf 122606285078542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 6789194543922755797030) (lf 59928551661581) (lf 59928551661581)) (lf 132507057856689) (lf 1008922877850550356))) (node (node (node (lf 4630683653) (lf 8265006123018195828766) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176328683662) (lf 950373881725190182) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 794697) (lf 1148553160883421374)) (node (node (lf 10671480967) (lf 131954818023496) (lf 10671480967) (lf 10671480967)) (node (lf 8120639543) (lf 1062965523153518652) (lf 8120639543) (lf 8120639543)) (lf 15638241477) (lf 3457359)) (node (node (lf 2080595987) (lf 950337595827666952) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (lf 132507057627309) (lf 1116982328389730334)) (node (node (lf 3825606693) (lf 1098994317085540366) (lf 3825606693) (lf 3825606693)) (node (lf 1504246261309063182) (lf 101166881374256) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 13724936103172250681444) (lf 8264852997332330070040))) (node (node (node (lf 10134560903) (lf 13825835086) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 950357389721616432) (lf 16308953267) (lf 16308953267)) (lf 1728667) (lf 3457297)) (node (node (lf 1225023082331226120) (lf 139651802185806) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1548349) (lf 1062965524495695952) (lf 1548349) (lf 1548349)) (lf 16040911015) (lf 3244397)) (node (node (lf 1302559) (lf 1004407179635572744) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 6493992585651732906004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735787) (lf 12885450816)) (node (node (lf 11611234443) (lf 1044951121959649300) (lf 11611234443) (lf 11611234443)) (node (lf 6510223439) (lf 114361826410556) (lf 6510223439) (lf 6510223439)) (lf 16712130803) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 1144027566593523790) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187349) (lf 1099000916437008432) (lf 16443187349) (lf 16443187349)) (lf 15101313232) (lf 3326245)) (node (node (lf 10268876933) (lf 8265042170506912530496) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211743) (lf 16376389748) (lf 35738356211743) (lf 35738356211743)) (lf 136905372803273) (lf 3539321)) (node (node (lf 12953329817) (lf 950357387305697292) (lf 12953329817) (lf 12953329817)) (node (lf 128107132035209) (lf 91270471270436) (lf 128107132035209) (lf 128107132035209)) (lf 62129856913457) (lf 17047249022)) (node (node (lf 130304812884133) (lf 134154579869812) (lf 130304812884133) (lf 130304812884133)) (lf 123709085556937) (lf 136905708437736) (lf 9150485864056349065240)))) (node (node (node (node (lf 1597579) (lf 112160789856286) (lf 1597579) (lf 1597579)) (node (lf 16040419495) (lf 14966620196) (lf 16040419495) (lf 16040419495)) (lf 1728663) (lf 139105000063164)) (node (node (lf 11610988683) (lf 112163071557696) (lf 11610988683) (lf 11610988683)) (node (lf 135801968418983) (lf 1044957721445335096) (lf 135801968418983) (lf 135801968418983)) (lf 7315726437) (lf 3506497)) (node (node (lf 84122774184073) (lf 8855365009061525962828) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 6494019600652427411464) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 68727060930667) (lf 1135014318682636312)) (node (node (lf 15503515783) (lf 1004393985898496014) (lf 15503515783) (lf 15503515783)) (node (lf 114912724082829) (lf 8560090982201348735014) (lf 114912724082829) (lf 114912724082829)) (lf 8892402629997261095088) (lf 1117015865977405536))) (node (node (node (lf 11074084997) (lf 9150593953745941037086) (lf 11074084997) (lf 11074084997)) (node (lf 925745) (lf 1062972118746890278) (lf 925745) (lf 925745)) (lf 598041) (lf 3227907)) (node (node (lf 927828394254614662) (lf 113263388508236) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023577) (lf 14966816828) (lf 66524816023577) (lf 66524816023577)) (lf 15906676901) (lf 3408225)) (node (node (lf 1269899) (lf 1004392885984198664) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 78074720927756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127393965) (lf 1144021518340046878)) (node (node (lf 7046897701) (lf 950349691261059092) (lf 7046897701) (lf 7046897701)) (node (lf 131405666967695) (lf 107763951239216) (lf 131405666967695) (lf 131405666967695)) (lf 136905641320661) (lf 819749700382408728))) (node (node (node (lf 11208351879) (lf 16644407416) (lf 11208351879) (lf 11208351879)) (node (lf 12416606357) (lf 950362887279837232) (lf 12416606357) (lf 12416606357)) (lf 1126021966727823514) (lf 3227925)) (node (node (lf 3422773267) (lf 138552693194836) (lf 3422773267) (lf 3422773267)) (node (lf 173731159212093) (lf 1062977069569114216) (lf 173731159212093) (lf 173731159212093)) (lf 1908841) (lf 3211631)) (node (node (lf 157234323775502) (lf 1062965519663857672) (lf 157234323775502) (lf 157234323775502)) (node (lf 15503843527) (lf 828759099197292592) (lf 15503843527) (lf 15503843527)) (lf 16175194343) (lf 13691805772)) (node (node (lf 97318390292645) (lf 1098994317488193556) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 134153036005436) (lf 62128917192781) (lf 62128917192781)) (lf 17114783987) (lf 116558433779736))) (node (node (node (lf 109960357789828) (lf 1117024660526923888) (lf 109960357789828) (lf 109960357789828)) (node (lf 846777896962130068) (lf 1004403883919212594) (lf 846777896962130068) (lf 846777896962130068)) (lf 942181) (lf 3244331)) (node (node (lf 14295408773) (lf 8855355995265201438784) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 6124958618387998687240) (lf 12953575607) (lf 12953575607)) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 303139) (lf 950363984375562252) (lf 303139) (lf 303139)) (node (lf 1044949476249747592) (lf 7231916400593078714404) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129454063665) (lf 1080971125838446656)) (node (node (lf 8707655931444491223180) (lf 1004399484933111844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1008921229322191048) (lf 136905574121656) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 155659) (lf 9150593950447406153752) (lf 155659) (lf 155659)) (node (lf 12819243179) (lf 950363985986175012) (lf 12819243179) (lf 12819243179)) (lf 1745107) (lf 16980599019)) (node (node (lf 1006739467) (lf 116560447045686) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1062965522482430002) (lf 1499191) (lf 1499191)) (lf 1925349) (lf 3227955)) (node (node (lf 10268893319) (lf 8855392024062220468288) (lf 10268893319) (lf 10268893319)) (node (lf 12819292319) (lf 6493920521460625080328) (lf 12819292319) (lf 12819292319)) (lf 7315742763) (lf 3408255)) (node (node (lf 1368227) (lf 1044957718492545036) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 103365099356196) (lf 15772278987) (lf 15772278987)) (lf 132507192107241) (lf 1008916280780783688))) (node (node (node (lf 1409359877) (lf 136350046027806) (lf 1409359877) (lf 1409359877)) (node (lf 16040583335) (lf 950360687585460262) (lf 16040583335) (lf 16040583335)) (lf 1630359) (lf 210015244730430)) (node (node (lf 918828891447050372) (lf 136352327729216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1099000916973879352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693637) (lf 3260741)) (node (node (lf 101715094446217) (lf 9150593983432754987092) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288670369) (lf 96766150443016) (lf 106115288670369) (lf 106115288670369)) (lf 132507057873101) (lf 864780749256523806)) (node (node (lf 7046750245) (lf 1004403881503293454) (lf 7046750245) (lf 7046750245)) (node (lf 936861435992506508) (lf 104464745218086) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443662515) (lf 1135039060579942512))) (node (node (node (lf 11074183301) (lf 927841590339813430) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 14966636582) (lf 132504104607917) (lf 132504104607917)) (lf 614427) (lf 3350935)) (node (node (lf 5435940873) (lf 138552156323916) (lf 5435940873) (lf 5435940873)) (node (lf 136902151184567) (lf 1099000917376532542) (lf 136902151184567) (lf 136902151184567)) (lf 7449944167) (lf 3162467)) (node (node (lf 12684894357) (lf 1004399483054063624) (lf 12684894357) (lf 12684894357)) (node (lf 125908377215173) (lf 747685508603494414) (lf 125908377215173) (lf 125908377215173)) (lf 9298240007367613317292) (lf 12215148598)) (node (node (lf 7046897673) (lf 950360686377500692) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092016033906830) (lf 103366441533496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980582645) (lf 954857689203769368))) (node (node (node (lf 1122313) (lf 1144024268058640456) (lf 1122313) (lf 1122313)) (node (lf 16443138213) (lf 950373882396278832) (lf 16443138213) (lf 16443138213)) (lf 8389369933) (lf 3359007)) (node (node (lf 1243006692703223812) (lf 139653010145376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 139101174472877) (lf 15571083368) (lf 139101174472877) (lf 139101174472877)) (lf 108807751488355205487820872) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 14161084424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 12349341752) (lf 128106595147973) (lf 128106595147973)) (lf 17114718439) (lf 15033983072)) (node (node (lf 130303739125925) (lf 122607358967856) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 114362363281476) (lf 7584096337) (lf 7584096337)) (lf 9372063017957968363702) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 1008900885134966814) (lf 1335429) (lf 1335429)) (node (lf 11879637135) (lf 1044957720103157796) (lf 11879637135) (lf 11879637135)) (lf 64327135043605) (lf 2072701)) (node (node (lf 10403029131) (lf 138550679928886) (lf 10403029131) (lf 10403029131)) (node (lf 11437260579666835947558) (lf 950362887816708152) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1990887) (lf 3244349)) (node (node (lf 10671546503) (lf 9371954901322555981888) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287656606) (lf 8781388844198808289288) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15906726091) (lf 10939990040)) (node (node (lf 1315106069256880132) (lf 14966423564) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162629) (lf 6936741474914936373286) (lf 59928820162629) (lf 59928820162629)) (lf 132507192074417) (lf 1144024269602144328))) (node (node (node (lf 2483134469) (lf 7527136360068471586846) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731369638) (lf 1004407181648838694) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 696393) (lf 1148555360443678942)) (node (node (lf 10671480971) (lf 113263120072776) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558553) (lf 950373883201585212) (lf 35737953558553) (lf 35737953558553)) (lf 6778560549) (lf 3391821)) (node (node (lf 828746454143238280) (lf 9298276029010826690656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 869298094524989600) (lf 103363220307976) (lf 869298094524989600) (lf 869298094524989600)) (lf 139104396091621) (lf 1008913529518686238)) (node (node (lf 3825524745) (lf 1044951121556996110) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 104465013653546) (lf 1695823) (lf 1695823)) (lf 68727329415253) (lf 86871619387416))) (node (node (node (lf 1006706695) (lf 12886310976) (lf 1006706695) (lf 1006706695)) (node (lf 11289920813158002606098) (lf 1044957720505810986) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1826971) (lf 3293453)) (node (node (lf 5436219405) (lf 131955220676686) (lf 5436219405) (lf 5436219405)) (node (lf 16711622809) (lf 1044951125180874820) (lf 16711622809) (lf 16711622809)) (lf 16577798375) (lf 3228009)) (node (node (lf 103364831690892) (lf 950362884595482632) (lf 103364831690892) (lf 103364831690892)) (node (lf 7822338331541218279556) (lf 103363622961166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826572574799) (lf 1116999922186387510)) (node (node (lf 1342130965958639626) (lf 1004407180440879124) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465229) (lf 8560145037491505184828) (lf 5436465229) (lf 5436465229)) (lf 16980549845) (lf 7084369463003828371480))) (node (node (node (lf 4899151881) (lf 1117004869317623884) (lf 4899151881) (lf 4899151881)) (node (lf 16443220153) (lf 1071972721602969648) (lf 16443220153) (lf 16443220153)) (lf 1826975) (lf 3227941)) (node (node (lf 10268876947) (lf 138555109113976) (lf 10268876947) (lf 10268876947)) (node (lf 2072765) (lf 1099009165123027054) (lf 2072765) (lf 2072765)) (lf 136905372803301) (lf 3252619)) (node (node (lf 12953329823) (lf 1004393985764278284) (lf 12953329823) (lf 12953329823)) (node (lf 128107132035269) (lf 6272640672762163413028) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946281) (lf 16644595832)) (node (node (lf 97318390243469) (lf 122608164274236) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573321) (lf 136905775554745) (lf 7600959361861928157208)))) (node (node (node (node (lf 1335431) (lf 8264961087021922041886) (lf 1335431) (lf 1335431)) (node (lf 16040468623) (lf 1098994318561935396) (lf 16040468623) (lf 16040468623)) (lf 134154714497172) (lf 14020088513050138345532)) (node (node (lf 7453250302387237781643) (lf 9371954895824997842998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 1004410481391730744) (lf 135802102669479) (lf 135802102669479)) (lf 1990851) (lf 3408193)) (node (node (lf 1253401) (lf 8855355999663247949896) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 6789149491433807593480) (lf 35738356228145) (lf 35738356228145)) (lf 16040943787) (lf 927848735823216664)) (node (node (lf 10847144912192639614982) (lf 950349690858405902) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947140) (lf 8560081975002093977638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057660081) (lf 1080980471888609364))) (node (node (node (lf 4630814725) (lf 9371810767442782191646) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1044951123167608870) (lf 1450033) (lf 1450033)) (lf 991329) (lf 9408965512754617893054)) (node (node (lf 113810124955783) (lf 136352864600136) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279136281) (lf 1071972722408276028) (lf 66524279136281) (lf 66524279136281)) (lf 15638241445) (lf 3490127)) (node (node (lf 2080595979) (lf 950340894362599432) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (lf 139104127590605) (lf 1116999920575774750)) (node (node (lf 3288637449) (lf 14161133582) (lf 3288637449) (lf 3288637449)) (node (lf 12322920481182758551566) (lf 103365904662576) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13724918087124272316500) (lf 8855148807692109463576))) (node (node (node (lf 11208302727) (lf 14228488276) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177395601554) (lf 1004400585250062384) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2056395) (lf 3490065)) (node (node (lf 1225023082331209736) (lf 123159530176596) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 21206925373) (lf 1071972723750453328) (lf 21206925373) (lf 21206925373)) (lf 16577781927) (lf 3309933)) (node (node (lf 157232243359758) (lf 950367282642059272) (lf 157232243359758) (lf 157232243359758)) (node (lf 13893181639) (lf 96766955749396) (lf 13893181639) (lf 13893181639)) (lf 132507192090831) (lf 13087801408)) (node (node (lf 15772000427) (lf 1044957719029415956) (lf 15772000427) (lf 15772000427)) (node (lf 7583965263) (lf 127555966140476) (lf 7583965263) (lf 7583965263)) (lf 17114800375) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 1008922876307046484) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684927125) (lf 14161412144) (lf 12684927125) (lf 12684927125)) (lf 123709957996704) (lf 3227943)) (node (node (lf 1253525) (lf 8855337980866691924032) (lf 1253525) (lf 1253525)) (node (lf 69823350956087) (lf 6936606350433440595976) (lf 69823350956087) (lf 69823350956087)) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 15100813465) (lf 950360685840629772) (lf 15100813465) (lf 15100813465)) (node (lf 1044949476249747652) (lf 6494019616045590200356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129722695761) (lf 954870336271843392)) (node (node (lf 130303739076749) (lf 1826976) (lf 130303739076749) (lf 130303739076749)) (lf 132505178579145) (lf 136905708437688) (lf 9298059816646293913624)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (node (lf 12819193999) (lf 1004396186532397094) (lf 12819193999) (lf 12819193999)) (lf 1827015) (lf 1139548161054703804)) (node (node (lf 13758472331) (lf 113262583201856) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 1062965522885083192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852597349) (lf 3522881)) (node (node (lf 88520954929289) (lf 8855446073854818779212) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 8560054936911655288840) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68727060930637) (lf 1144021517937393688)) (node (node (lf 1035927981061849222) (lf 950356287928270862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 8560118003799113007142) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919390896) (lf 1135030264486920288))) (node (node (node (lf 13221568645) (lf 9372062969021915398174) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 1071972720931880998) (lf 7583834161) (lf 7583834161)) (lf 991257) (lf 3252619)) (node (node (lf 1006739465) (lf 116561923440716) (lf 1006739465) (lf 1006739465)) (node (lf 8120639513) (lf 1004410481794383934) (lf 8120639513) (lf 8120639513)) (lf 16443547845) (lf 3473761)) (node (node (lf 10671579283) (lf 950350789967396872) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 6493920523659648335884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9298240007368016167116) (lf 1409187)) (node (node (lf 7046733833) (lf 950350790772703252) (lf 7046733833) (lf 7046733833)) (node (lf 8781650092566125297862) (lf 127555160834096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712114419) (lf 11543969816))) (node (node (node (lf 13355835527) (lf 16912842876) (lf 13355835527) (lf 13355835527)) (node (lf 16443187379) (lf 1004406082808283184) (lf 16443187379) (lf 16443187379)) (lf 6510321749) (lf 3277077)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 1062977070374420584) (lf 12953559213) (lf 12953559213)) (lf 66528037642313) (lf 3285391)) (node (node (lf 1288063580369010702) (lf 1062972116733624328) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8486430125394151096454) (lf 846773497706807344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735759) (lf 13825761358)) (node (node (lf 97318390292621) (lf 14966489108) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 8560172060188781084734) (lf 6510223437) (lf 6510223437)) (lf 16577880247) (lf 123155503644696))) (node (node (node (lf 900803497552822404) (lf 105565330604086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098981675520901284) (lf 950362887414054962) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 942187) (lf 3260715)) (node (node (lf 1745045) (lf 9298077853035035983936) (lf 1745045) (lf 1745045)) (node (lf 140200686117047) (lf 6493893499862860808200) (lf 140200686117047) (lf 140200686117047)) (lf 1117024664621465800) (lf 3416479)) (node (node (lf 319523) (lf 1004407179904008204) (lf 319523) (lf 319523)) (node (lf 1044949476249731208) (lf 8781442902787499622436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13577312605488510992464) (lf 1116998271643877440)) (node (node (lf 8707709976289488486540) (lf 950360687451242532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1080978823360118984) (lf 2056315) (lf 8855364980474223640600))))))
set_option maxRecDepth 524288 in
private def p20269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5bc18244d78592317200ac4d700291bb601a86ec988706046214c0788de301a35bc46b0d6d0d36199834c86a70ccc1a945ab881616aa071c40d01c5067e0c3819e88eb11a423a4415880e10521c5c33707150d3e199834e86a30ccc1a843c188d60f021afc33506bd076e0c481da878711ac1e143bf88d60efa1e2c46b07890f1e23583c68c6f11b431b462f88da18ba319c46d0c65095e0c5825682d311bc0b44bf188de2fc20b1c46f02c50596237816482cf11bc0b3463188da18c231ac46d0c6933b63018cba996f0bfc65b4c798bba31e214ec189053933ae04c80d682d711bc0b54417880e03fc20b4ce98a3e2cda673c157088e0ed220bc5cb082d32f61c183a88a5f171c1778cbd0c3614bc3024ce5807201e2247c48f09f131862f08c609967101c07f8cb28a5f14bc2e6862099c711ac1ab842a984f0db421546a5984e1a92358c6c30d61322e2348c8a99c312dc27d4cdf8bae0b3c66ec5f70bf616fc2774cdb8a3e2f6265ac2c3196933662e385f68e0b314c18f46058c0e181424d47038e0a1c0c3134c7d88da31f2343c6ef0d0d317e2ed85c718bd335e2ed82c90bf533562e382cf0bf9300623780bb1801334e0388b2699a3142c6554ccf85760c7a666c5fb09a210aa35cc5d70bed190e00486b90c85332e258849a8d430bec0ac46598d421962359c7050d65332601d8078998f01b403887c0998b31cc3714cc188da3302332c6650d3132e62038cb8989f101c6274cc38d3e0c82660c5610c651b9637386e4997f10a42fb4cbd8bb213a42fa4cbb88da175c3184cb98b8a105a5cbc695063d2c4e5cb81c7162525fe2a7858285430fc44bf429f853e10a41504bfb97f6056265bc5e3193d32d607c8c5c993f11b464f4cb38b9e105a647c1090586323a658c1590ccf199c18f4caf98a60c72345c7050d1532b62b28cab8bba178424d4ca9889231aa653c46907f611d234fc6a10d3d329607b8ca385de0532650c7090d6b1b9c35a4c9f8c0618c264ec5cf0c35326e165813099330b8c165832e992711a40b88c92992f134c27d4c83880e320a64ac06f1665324e088830717e13246302861a991f03dc0964c8d8c0231aa645c3f908e91996379866497db147c5f64c898bb2175424d4c5598aa056237ec6ff0dfa185a633c2f718ce31c2629cc530e051bae37786ea860b11b41828bf0990f182c304849a98f3102c30485aa8cd719ac63c831c96cb101c20b4b6196ca0c645b04413880e104a642c2ef0c351b0636186c0990703e420b4c5f858a17da041c46d061a158431a40818102002c04144ef89de317a61cc4cd096230e2640c5650ace126a63fc5bf0b92126a63ec5610c5d16ee2eb846d0b76170c301862f18f715542ad849a98f31b0c34e4c7789ea17ea63ac103020e008a23cc46908f131ce382870298e30bdc3134c6f81ee0532636c0f9029931ae17d862688f305e423c4c698c4e319e38187050d2a0c6a632c6ff0df9185630086150c4e1bf437f870698c704140964c61899a18ba62fc5d708da13a424d860b0aaa18ba62ec1090259316e05680d498b316ec2e1849a98af1b0c3354c558636199e3338c538e0a1a5230ac6010c2911de234847698a3175c2e585f6989f0d0c20a44d989b2135c2154063830e13640314c4d83ae126a625c6850cd9312625884f8988f12c42a145a98082008a14ec511012207ac0ed4015831616a414e8015033d3116214812e988714240e746918dbe1a420e7c08b039d0d061988395068131060be81cc987f19e433646a98d721aa20c7c17d031d14962838524987b0cc4207833e802b005412b466f8a122fba16bc2d70cdd30ee25984fa9873161c27d406380c6067a367c6ef0d9d30de0c083151851072e0c081ca8c7318e40044c3582fe0a2c1264c33866e1172613c6ef0da90d5619983a506a91bb619884ab081e0d02342c6f70d0918fe34386ef0cf90b5e31f868f05ad017e02f842a8db30ccc1aa46418d4e1b7c376463b984e0b62074c0db0b4a060c35186a70c761904342865f0dda093c2db82b701d10746283818103a1191e32386d883a302241ca8c0d03a119de31f867698631a0c366c4830c8e1b320e6c507039930be29f86f98a1a143c22e467b8df219ea616c0db049530ae34682d68d1319043444c2981120b5c0e58c278cf21a320cac1850329309633c864a98470ccc02484c306a13086199804909860d4a33cc6f70cf1307e6028150983b149460dc09b0dae193e35c864e9833193460bc6ef0d493056044809a9827061402484c303293046377866e981f12a4019818e8d9318fc3648482981b148c2a3c6790dee1b4a2a2c545090e151a48cc7050ccd244e6068913122e0f3c48c491387c20f5c48947cf856a0afc3e74c0d87ca0f6c1e9891c8a030bac0c880fb050913fe280848509fd302e2348478981311a41f583830781301e09c816292ff11ac600497d92fa25fc2154bf78a2615aa28acbf702d605060a080228a271454289845c980b04ec09e80228d6f0e241e346498c921ada601c46b06ae0e0c1f483c098030d5c1e24bff86ae11a41f783c097fb11a41fa847496272c4c59181b116492fee313866b0d861c2a5fcc5070a412fde085813f02d514de29b849a97eb14ac29c849a97e70bd40ac4bf182720592049c46107be11ca047c08f012611725f7c1810399) (ReplayFast.packedGroup 6 0x3e420a40018002173429b8cd10c06125424582e90c660b2c194858b0482150a000c5cd0c060ba430d853719a2327c01080010bc217742128ced196e095c23c8cc10c66125424580190a8636440cf874f0666004400c807906f610142b4891317362e040d38bc48b9b14f429b874119a114de1748c9f0bc2180c3198ced0a6e1d3c30e45378002173429b8185030e062c0dc81ad16e114de000818b030a14dc5bc82410e7d14de2e6800f030e062c00b81a70a6e06f403c82cb173117360c58185030e2e0c5ce873f034209045d845378a6e06fc0d38b148a6f2e740d28b2881c30a14070825680030ba4301863300021a3c2858c9d0bce162c64f85e10bba14dc2a185cd0c351d3e2c38c488a6f1cfc3a085368d1f0ba4338c6030c39179e188832b06520b2c3e445cf8f3a137c3c342d9807a000e25e819480030ba464f85e10bba180c6768cb70c3a186c2998d91189200040c481e117ea0cac00182d9051a173c0d381ad16f5173e5dc81a117110b663a781790e99000e65b8c9f0bba178417486030c3a365c67685331892186c6c885390a7a173c319850b0bce1b64307831100062ea45d18b73006e12bc6c982d88007180c174861b0c3a00040f0832904ea327c2f085dd03d632dc6cb8d910c1e0c445ba80030ce21a4416e8ba48007128c0c78033005e06e459f4001996e327c2ee85e105d2180c30e8d9719da14cc624861b1b2214e429e85cf0c66142c2f386d90c1e0c44000800317262e3c5b78d951721000e30e8d9b175d00061748cb7193e17742f086030c3a365c67685331892186c6c885390a7a173c319850b0bce1b6430783110006366c000868f171100063078bcf00022e2c6cc4bcf9b362f42001c003174a2dd4000c4a30001000e5d48ba300062dca347cbcf17be000e257800185b2000c347868d182219e40c7800103a5366e1468d998e8e1d245fa4d97830e067c00c8bf4800711fc23d82d90d1e3044343818f000609426cac2d9094600dc6c9c68f1822063a6c8c1f104e60ca23a7c4370e9d363e32c86c49b1b0fac23a4b8b97160a345ba45e7801e004465540b7899e179a058c0b70162008a6c5c009067d362602380490829361e655849b0ace18ba358c3810a9e0e6c358862481c7038c0114d858082011420a4141821605a40b3810f0281360e65586349ac702641f08d62995b321c614c631195a18ca09fc13f1851042e0858bf09b0304e40a645378a1614da6bfc53d0c3935f61de8400876f0e041db4d7b88ae18ca67ac10f19e91fc6218843b0fe1357e2b0859a82bf357c0af4d7981be0452401c437086210fc4014d7789a2133c2154d739ae60f026bac42d086610bc3f94927900a10e44934d7384560efa6b8c3e9074d35be576861115e935b604581ca9ad702b45a7434987ce11ca07ec34901fa10526b4c2c70bb631da3e0c7c317fa1f02004c6ab0011359e03680d49acb02ec1e34d638a3e0e6a241c4830d4535862f18d5a9abf34341dc4d5d885a215a672c05719c9356e2b086349ab301c406a47c9909e05e43e44d57860615a431a4d558bf618c431a85c91aa713346434d518332008a6a7c4cd0966126a6a6c43f10b933466a682e90c06187425c8c9f19a218ca6a6c60305d2186a6a5c50b0935027e006809f183d055e0568157076d21d605688749a93305c19e487785fa0ca23e4c7c90f8e10e443b47c9886610b43e44d47831e1aac33a4d4589760d42385c0ad07691ac6358870a9a8712fc1a64d41820e01f269fc26f02a534f61ab83be9a7710a40964d3986a612ec1d44d3782d634d605780b5004534ce602814c8b7716ec30c4d318bae17ea66ec5d719b934be3018d2d8bae18ba695c383078d34a626186d89a4f153c1dc4157888e055a692cc731a1531662b3856518b1348e28585429a4310941e34d1f808a0d4268ec0b7180d33ee1f88cfa82cb04e4088830702c9346e1cd84450c25346613a826f0299345e01f807a9a2b178c18586369a27171c2fe4d1180a601ea685c6011a15339e0568ce69a1f18c431782f30a9205741db8d0d8d6a19a2685c54f0c49342601f8039075932a62ef82550b551a8648c8c7319521a82683c6031a0b178c18486309a07126c1c38557077d340635a83b699ff1804312403b807601ea635c039074d312e2b483c2821b04346254c5785f6315c6354cfd8072029c009807a99f70d5c1e04cf985de187a1a7c03f069d1b8608986e098af1c2c62b815c99ef24640ae46498c921ba267ac10b0045189e300862699e7147c2c04cf189ba17e2625c25301c530b625f83509853042c0714c0f8c0618ca127cc4b049d1f3e301862e8dff0e041d946f7896a0d32379c35706ed1bc62d686128ddf00ec01f84148dcf016421546e1821a008a36fc181185114562378514839f05fc0e74341894e0d0236dc2bb0f9d1b0e0c18c2c839b06040e6417d82fa303a127c183049d09360c1824c84a3060c128424b8306092a0cbc17f032d074e0c081d2867b0cc419e433f86620cfa32bc6c30cad18f6377863c8cbb1bbc32e46558dce1952365c6f30de11abe37f86ae8d271a4c37046ab8d261aaa32fc6df0cbd120e37b84828c731bdc31c46c78dee1b6a241c6c709051916365848280131914004463d8c7a0022677c13902da04140b24c6188da3182660c603198131760bb8c8e860b)) (q (ReplayFast.packedGroup 6 0x287a15fc0dd056a0b041758a0f15662b042d181e703ee0afa2d1c44d15ca187c418444b81ba0ad4160844a85af037415a82c105d609cc16b8a5f19a228146ce8b6e85af0ad413980dd05820b5c251ca1d089706840dc8a471b3a2b9a16bc2b504ea097c13980dd059a0b2c160831114ae27146ca82d71b3a288c146888d087e1f3216bc9fd006629a425182d7031d0ad621082b5089617ea15fc2bf149d112e4a6818501ba108415a844d089627bc17e890109a60864113819f0032168c0fb851918fe17da2d1c5a3120203744f782fd09a6067c02b821905d620bc18885b5133a1b7c52545b592f2070449945a3920203744f782fd09a6067c02b8019044a089c10c82eb105e25340c98185056a251c5248a711342310c33e86eb0b4607dc05f89728b4717a4226844b14da146463f849b14ea168c30884a50b6924064808a7893df0374175832893cf079c5c0822e93af184441849c9885a1f724a6c0dd05d625324c3c1251991253659f8da109a624f402b8877033d24f64a6893d13fa06ec4a3493d838206d449e494d94b628040db894c856b0ad4555482d86ea01f215fcc37130d0ad641689c9057e0ad406e8b7b0f992726416888d056603745bd87e293832aac0e18ae6933b07044b44901955606a4523483188da11bc44788f305f620a2417ca5f1522070c0e081a9156625446ce8a2c905b0bac43b80dc8eef113422585590a3118fe308863b8c76073206ec9f713de11b423780dd0c7e1ddc530463f81ba27bc226842108da11bc31f81871ade0b0c1678129061e365c4aa84d3036e067c504801900ba064c12d827309f216ac24d81d70ab208ca31fc0dd13de11b4237863f0eef36a4187463f945e06ac4aa81291add03766b782eb171627bc31f8777084603745b9846f08d620c423488350e521c9c175844f024a04345d780390d1e0f544ce85cd105e01d420a83fd105a2b323bbc46d08de0c3c4808a6081bb27bc31f846d08de03743bb830f12032a4c0d481c11b3d1dde21084231382062c129890115260a9c0da81c1033228244aa819117be099c132899d12261ddc56389cf081e2afa4e0c42316e6108c21082a50332061c175844f024a09f408681910eae26761758023013a2eba480c2eb08460a644fd8bdf04ce0994521812f1382244c4e4840f120226745b88bae93932a5c0d48a32920311ac0568900933b26740d489a681bb0bac4f7863f08d611b4211846f14be298418780dd053236845ef826704ca29d409789c5122629942078901175e2dc405689a081bb11bc2368a61061e0a1c2108423054a2e6c52b8219044e26845248a71154e310c33e88ab0d0e180412580dd17f518fe236846f1392298452d8a69061e06c40e382871446251c1128219044e0a6409289a1149229c452b863f13892726236846f1b2204944f3830f050e28a41128219044e0a6455189c903862a1452789d70c7e26c24e4c9c9134e292c53e863f81b6310c31f824a945328e451481ad153928e60d481c31471279e54981c3158127864f089e6833b12440ce80229b57015c03c4d5189a6067a5d4c41f09a6164c1bc84fc97172ea455e4b6f83722aca4f7cbb905d62dbc5c582c305e635bc4f74b6f97720bcc175844f0842108c3ab8d51054e0a8c0c3819904a62dbc6d68151014236aa6d6c26501f6051401181d503f12dbe175844f16de053c07d8dab813a008a6a8c2eb089e10842118da916de053c12e80fb01e6027415481871aa136a61618d6e9067113430d482d90660cec4164bb988da11bc5dc8da9173222aa6d4cbb910fd369e2108423055209641534da58cfa132c028c0510cee065a6d1cc430cfa30440be4c3f988630fc0c74da193f6296c4fe81a3144527ee6d089fb036a28a26d0c1a9034228020e8c4a703a1367e51789551b3b134c02b819e95c3141c0e9424f8b4a036c127818e938327240d489c095472b840e18aa29b37071449e4d998a8e310a6caca61064a279a553c63b188527864f081a913d5290e55381a9148536466ca8d9112b5365e4aa81c5158136560e281c1153925064a081a1035624f24a0c941036e27ea6c9c5050a4536460e181c5129935be234846f02f533465028a5f034228b2660ca3d0c22290a572cadf0c222b9265bcd6f1579327e64f8cb713f606e451c4cb7835a06845074c9f93fa29a40d38a22993b0c944fb4c49889e03fc0a84bdf84ca099c5b24bcf818226625c5cb8b14be0c4c52d4bb988de2ee45e2c2f905ee204a5dcc46d112211b423782f510552ebe2278ba302a12ea6555831914f12e8e234846f01ee05ea4f7c9ef13ce0c544f84b9d8032126a5cdc42108da108c237830f044a0a925ccc2fb10312e4e187820d05492e46144824c971f022c0e94b7188d611bc5b84b8b862a0c5c5484b898a12074a4d5c9ab042608344ce49ab9356083c5174b8380ae008a5c0c4cd08d611b428585870ad52dee07b817516dd14b6296849a85bb183c16e4b7984e205425b9c0f7025d2dc6046805301792dbe22782eb02992cfe59f8a9d14b606e45004b3f967e29a40de89fc967f06d40e18a0e882309fc208827c8b8b05d40a9411d8a1614fa01dc055023a00ea209c5c508252c562a483c692270dcc25a803f06a51e1e25884b90be91a3e05281508bcf169461a45cd807e12d41b9835080030ba400086708a6f) (q (ReplayFast.packedGroup 6 0x126a500c4390fcd043609d810c93fb0c0c6ad42ff85fe35820b3c2450655037e09c8bf102ce023406f49fb85d6213a4fbc17501ee326a4f8c05700f927be07b897918da04ac60243c387860f1c1ab840493d731cc31349e784820ca24f1c18504f927860ba82e901ee329416585c508b604f409880390c3a32640f980a693bf10e447049d78dca1a6a4e7c2f5112127165e2882a8ccf199c0ae49c185f231542248c6893730bac301861d190a14ac29c85c11b0d21d617c831f19621a542248702902321d440849b181420bac07d8152935704f404e814e934f0cd4204842a93432efc2c98bc0933b14dc6168c82871304f41c480969333062c0c382a4932b2f345ac840f1795263e1be8379096a1b624bec053007201f24bcc0f70a6e320c25f83510dde361469f813092e704ec0c58257092e3012324c9a7134a10aa1dbc3b70c92160a4b7c54f0c5632841db473b850a09f42d382568d6f02cc35b47398e721cec011412b820e01d409545a985de328c07985a9029d25ae07f814c821f03fc5b240df821e037c011419d830e06724b4c2f71731249e4018926927b11b449e496585c618824afc60118e11d3e266874e8fe310fc3f8434180620d024adc1771815255609c816d029918ce2f085dd190e31ec3194951880e10aa4a6c16d18c5251e142827d0b4e174a4a1c333128303fc20a493d88120cd42eb842a862b2d84189831516b9000618180008c43171c31044d781ee135a480c70718ca184a358c3cd0d6120ce16f832e90630ccc29b482f81ee054a2e7c5cf0f311dde199833506f51bce12088768dd711b420483350cbb178c32e46df8c0611b419b84090272117233bc409066a176c32ec109085518ee0568b488abb171c16786b8823b047429f850d0c5d112e1f08cf288470fc4379442199d6307a1aac5d71aaa1ae20f5c013014d065e02284bb06a903762ae85590935001600280dd109d052e28c849a800b11bc236831102960c3c00282c3062211a4237817b13ed00164fb8005171611bc188814b08d2108c106817b174604bc06e81970c7e1baa0cbcaab148e06c4573414b8eee2b22001c0430005001600281970842052c0f54421800a05240cb89eb057203743df4299896e08b6021819483d7108c0a4812c832f037436f831101ba11b42378197061e0b141618d4d0f7d065e002814913e1001622581eb0eee00144ca89f1042608944f040058eee112c0f58311083e1084234842308de08b414c817b1746084c10482171356045c549897d139e293456284cb005a022428481d30cfa19dc32e80e7000a0ab40cb429983d626e2116c22d0eee112c0f5831101ba0a644d389a1105e18ec31f81b5133120be4d089a7038626c214ccac9062211b4237830f17360a641308da08eef037436fc46d08de218417c880c8947169412841eb83d6112e4fb84a304d6112a251c44f02a209c4225ca1d131e00bc1888baf04da096413789df151a112c57a42d785ae063a0f5c9f706222ebc0f583110dbe128c10686eb955628740d18a468947098425146df862211a423786df02f607ac08b86eb1b4224f46ce82270432051c14c823912e6295c4e28a71149200b406d8c4301ce197433e46eb81ba108c13b863f025d1b7e4e08a788c7f12dc2d5463b884635bc0a3812e8b5700f40ca44a3884211b4211846f172508b61888bae83d707ac5648a79062e2aaa0f5c311175e2e8c0548ac90622037421084231772369c15182050422098450e8aab037a2b9c0f5822c889712b40c780db0b4a0b5e336868504a10b062cc8248856b09ac15141eb8b2a092206ec0dd03d60854103821304820bac4fb8baf174607bc0f9822d95da294c4dc8af1143a368c4ef41eb9592108c21081eb01ba09041758bb9054e061c0cc82a304a627dc5d780a1013a008c3ab8aab06262af20f5c9f701ba0904234846f02f60b0c5dc8ac881bb0ad411680dd04e629e44b481b71439037653c822d01ba0ad416682c105d607ac225820312820b5c26984b109f2067c5d485350016312436c444b889e07ac1758b7905690afe0eb81d5033a1b7a0f5c2bf045a037415a82c105d60c4422581eb030a064c12d81e5094607142d581ab145a287c51e8cc10c7516ae210844d0b56037415a82cd05820bac31f8ab309a6067c27c80190eee126a31fc2eb196e18fa36fcb9d033d18fe15f80dd0dbe18fc57646df81ba0ad41608831149a0c944f1463f862218ea2d1c68d0cf20732251c95112ca250c31f895e83d725040fd821903d606dc4a8895512ca275c4af41eb940a07ac504444b845a037415a82cd0582113421081f71282061c16b84d30962067c27c800b00322ea4294853509361b642d5825d16c90b5e16b895b036e283a16bc1b91b350afe1758832845b08b453c423383aa008a116c2d701ba0ad416082eb045a36741198cb7094632744f3423381ba0ad416082d7089a0bac30d883113ee0c94564422d845a0ad464e80dc845b112c16b80dd056a0b2c15f81ad0b4608b45048233145d168e06e82b505960bac5028a2d046706446d5422d88960b5c06e82b505820bac2d18b7103d608b411980570b6b13540cf41eb889a07940f58a190c3e275c50945a385ae112c15f81ad0b4616d464f896b04362f3a2dac2b5089e0bac5bc45a381ba0ad416582eb03f206446d5896f186e) (ReplayFast.packedGroup 6 0x11cc21a846311722b9446e4ba999a21c5c2eb83b90d75235627984ed190d1c5e0af8717085a232c5728435115d12fe46788af097e138c5e785848fff227c17c88d48fdf22ac2a788a48e2f10b40af817519a2056c20b88df05f2228238ac6b317890dfe11c8d5882bf334421c847102aa05ec1bf815f07aa0f8c1f387ef17521ffa0afc43919a2057c1bf847102aa05ec38b87150bae11c418189fd0c6218d422b860919020d143e2415f86fe175c67586031a5a15240af4ceb86fe175c1dc86bb08721f94673c46308e50ee605686b318da0bcc31a8549077133466588437085a236c5728435116d327e17c815a939f10dc3f149c5939e271215fc187057d31de1e98ce69753175c1668c7693fb175c4fe4a019a4218d21bfc37f196233445008ceb17520d0c2098d0d08721f843ed87e508c6349464f4d0d87ce0f544674c4f989e2722679c0710fad0dfe2168cb119a20dfc21c87dc99d710e44e44c4f882e32c21bfc3f709ea0d0c627837f06ee01644c34877858e21da668c435199310e43eb4cc3885a236a658c4370e1710e43f1415b815a0f5465884430882056c686870a997303e465c4bcf8a362f3a0abc3d5196211cc17986bb0c6e2464359854902ad057e31882f3015a0f54687844702bd33063508c9e996f14d41d544bf922600fc1a984bf0bf132c61ea847318da1aea381c7030d29328e639862a9943138c59a4c9f8d7611ca64ec4ed0bf5326e19b8333075532663008616991f0ab418f4c7b815a315a636c91918d302b40ae4c6381f60542624c4f1189131560218090989313ac24d4c37870a025a1a2c0a50a760ea41d58345080530ce29e820097e31024619434b8212178c161899901ee1d841a54bdf885a237a555c2bb155523de1f183e711ed2f3e1d583ad0706100a4f1c18b13c51a9e29e861e8cbf197c3534bcd85aa05425d4c38307d22ea2051c0ad1a4d012e051804a817302cc05c4bcb88b2050c1d5415787aa055a5e2c0ad07712efe37082a6821b03cc0864bb9814a14ec10184c307552ebe1c183e91a792ea61a18c4f028a0e9a5d1c35d08552e761cb88aa973703f43e14b5f85ea05724e7c2f9139d25e617c88ba8fdb03f43f6431386260c5c5af4113822625e25b4c31516d12e6617889aa9727084c31b4b8b80ba067a2e2c0f705c217125c0c459029d2dee029802296f334e41d34b7385ea32c25b8c2f5111d2d8622d8d048cd719ac07b8437181603f45b088c096df08e406b4b6196b221625aec4370fbd19ae218843f0cd61f7407f87bf16b3029417581528cd719ac5a6c43701f92d2617587ca967f08fc18e48498a3e2122578c25108fa063a576c0fd0fb128a6257818e86970c24514404b86961bbc025466b887e1f62025cd8900950566335815894d3320453445ed89ca17b2572c3430a6d290e052814e947314d405283a88deb330c37a49798bc6290a380c56914d10ede3728700872f0bec43f40fd81fa256c1cb42a18c06321207ec0fd087622ca07ecaed076e2b9407e8397054216b4641843111ad0a8611c8979063e1a64365869512322bc42f684e111c2057405480ad054223321dbc0fd15ca178c1db8a3895eb090c42c43b78472152457a85610ad2238446684e1015a0eda578c239063e1a643658a930bda13845784af5879e0f84578c5610ad22492576c2bb01f9269654c8a5901922692573cb41164e02fc5a64ae591ce03f415d823910e92a4e0568381152502460f28090959b12ec1a64ac981f22b1e08482c3025d0e5e509839715812b164dc884e8b83321430e84b90b810e5e659843f072e1f92549c15d1a1a2a4a1cbc397158310fc3564aab89c217b2356c4310fb90e5e555843f1546250419c84670fb61f841c080ad079e147c1cb86ad0d662a4a55fc2eb0f7d2ace11f83209547329c5514aab94c22a8a553c2bb04720c7a551c43f153b10ec3eb49018b62240254bc0e502a12a4e1e783b495230f6c1c0870a951b0d5c1f78378950b1abc6328d1a94fb194c06a4a4f9b0a293a53cc5e30612356a53ac65501a929c604e86e094db0fcc23a4a698bc618ba532c339072d29861f7847494bf178c51cc3090c69287630088aa912f0be417a88968ba303fc2e84a098636315437ec69708921bf24fbc2eb10b117062e08c808ba317445b240fd81fa228a4f7c43311ad278645182f911cd25e617a888892e7116c0a8494788a20f1a26cc4d9033d0cbe22a842a8257121451c40fd943a0e344f08a1d02ea17a407e82e105960cbc07b85c513ee05d41658c8f025520c60f78298825700e4418812b03de08b40ca8a09050120c6081812c8257251c504827c81fb28740ba80f9106214dc1c680fd071a25e450e40fd81fa04ac1708c6d059632d44f78973030a10424bcc17512f1296e0248d2894af01c459a4a538b1218ba306c37509fd0386070827e890f121c244860c949f2d946168414949b0dc43778350949714440ed4a49830a06240fc4a4791ce0bec4444a4383320aa251ec5110a7d28e6246853e9467091c1974a2f80a601e2480c601120108b626081ef045928b60f88544945304342f186e1004606641534a2383be024250fc5e30c6924064808626943b11e450c40918122029a192c32516d5286621b8a13887e1f7a507c46b06ae254205cc0b90045282624482568c6718cc6ad4a058a52)))) (q (q (ReplayFast.packedGroup 6 0x137403c8105047a25fc3ba46eb885a1d8a051c0a30edd18ee44587a918e21df2051c0a3051b10e438840a38ec21c743b583d50f4e1aec24b84910042007400c80a30eea041437580bd0e4a095c3a4819f015a31b409e863b051a2d1a051c6b3014618ac49e87248f4f0ccc21687630826339c3b9471d90fa1d02310c3330c4210b43b984130ec5035603680d489cb16c43ca44e189ca13843c447198e3216c438e47978f2e16c43d3478d8b621e320b3c16f02cd279e39780fd0f25269e088896e927b0bcc677487d86660cdc0528cb6865b0c0c4f3417382e60cb2318c2150c6121ce6128ae090df153c5f24105820a24f2433c4170f2d21962eb808290b70ae4559484d814a326a425c469134d1136229844d0855210e2988a0490231a4c341449f893e0d9461e47cb83ba16aa3e0c0c1169d1b360bf84cb0d991d0e5b18c0b02f22034605886f10be213c0bb87c110820bd43a187cb19161f0c23a83f30e8b2a4c3e24743887e10f43a1887d194e21923a1c85b194e1d143a1852e8f83213c408847101fa10ec21f87c0902308fc408884b0f7a11d4150884d1b46211c1f7843d1085204617a87bf055e10f418f869512321a845af80ad10ba11d44088d2f0ad22152408c86707de2042437c85f10de341c430486f90be31743df8c0b08ea34040bc884f1b8a317c23883f907e621bc07e885290df21bc6b088729b8b317c0bc884f1a02216c42e8dc3847e363a680cd011b8305c44064d1985ea323a4a6c0f9190605b409c8d1912992e5e17b86a1055e2e5a6d1c3d71b4518ae639854f0c5536fe07e885c9b470be46344d6f879a147c64c854f0dfe1bea685c1051add31a66d18c689a03059440646b19a160e042a786b11a421c240608d008777005c00d80bd077536f61ba8404865b09141964dbb8966354a1c2c02b070936e600c8021022a269a6dbc5d711aa17ea6dac0f705c2278a6a9c5d708f6354c318437f98da194c1bf4715815a1c5453e4db38a16162c2a14d1f896a347a6d8c42b052e13626d7c6c70aa536b601c808d12fa085c6a28baf014d30f601a8c3c8247015409180789a8b084c5724c4785861362251c0db09451b660228b650db1197e2ca8c468c0f00fc6a240ed8cbe03b2047c5450a86181c0474c8f8472323a652c139194936a669a851499470be46514da782ee11da6d1c6690d6a028a6d0c2f919462e5a6cfc0f9025d288652c8a55051628826cdca5d0c2229ca6bdc16d020a02ec60346658cca046a500cd7b1401365e2e58b6481ab08e406a42ed97ea0bb26cac2cf025d36460988d3b06ea17ea465c8cb08e5316662c8d2e994b05b46524ceb82da33aa150c5c70541363e15e88749b0f12d42fa44278316061c14f438589420e1220fc41f084e10646bb836d09f535be0b68c069ac30be45494d59896214fa633c30d017618dc22b845b078e109c0b5412d820603c409642b18562319a6aac2f5111935360178d478a0e022404d8d41984a074a69fc23d11f934f611c884e9833306404d465d88da197269cc1070dcd025604a813901790eee0c3818904610e2e28983bb071534a627c85db0855349e5e38b8703462e92692cd470679155e2ab8d3c9a1f16346874d218a9e0f5c22586e30dff1acc37f4d1b82120a8a18ac2411065059e180816685c70b3417189650b8e0c542fe40df81f6037a2ddc53305d915963018d2d08ea16ec2eb8c590aca12fc30c82f10f0e150a0fec1ff04ee07f22ddc6030bae294c2dd4d0f89de18246964c7586120d5251cc1750b8a28e44d8809d18e934361868cee99d7041451cc0f7025b0b3c0964605860e28e22fec61b0bfa17dc267860496d30abc6334b6382e2302a321c6430d010c562e484b10bf90c4e5b4831506262d8a23dc5d70c690b5e23d847f05ad052e204840b08a2114c0a545b9895616e2578c507171d0d8e1c78363067919061b7834c8b73103c61e86410b7116de2078c3d0c8216da030c29500c1018e33e8c110d0e2bc2030c063033e018421544fd86e613f2668c3c707fd32e6009800d00f932be009800d00f12f3e2b98d92978b15c46c94ba9852e3672572ca2f00a633bc05e4a69801a07540ca44fd896a13f251cc111017625be09c816a921303ec050815091ef04b46a0813081cf036c07348f5879a25ba465cd8f01a50cb6180832c87db0e0c1f68a3881bf051406f4717825201e2310c3d519cd12fe301861a8883090c06e859a884325cc30e42ed85da18821d9c6e30dd21acc360847308820eca201c025093a0e541c2c36506790d2e47b88f507ca24221a2c2f7195e257a0ecc2f919ed057e08485db03b104f609e83d502be3434668875f0ec2337c38b41d98592266209ecba902be334409e842d119632e4572413d83b22ea43af876102be05d444f8cd10e2e11c466f86c50d3e215405286bb12321d7c3b088cf047e0c7418f82d5055603dc34789730266116409e8bf3068a22141a58a690b7e14020eccba902be05d444f8cd10e2e175c23882f305ea33b444288d302120b2420b82a3054e118c0cc819b08e608e436286bf0cb21b9407b81d91ab6100a0ecc239059204243af87610bae04bc033807701aa035c60284210152026412a834b04c60e1404b85f903b213cc24d4403915e100c03880d71666026425f4ba982b6334438b815f05e633b45d48ae5885a) (q (ReplayFast.packedGroup 6 0x11545e6806885af03044d942778a122e242ba84c70d061a4c2a842518182265a0e5c1ad141901a6044806904a2072c16b89c7151e09e413b8aa485af09ac13989cb04ee2ae20e5c9ff140626f413781cb142e19f434384a284a301a4044818d005e018c06d8251138d018e16b806303a5094604489cb137a09bc01789dd095a063c144866c83a3252c135894e80d302240c08069036a0b7401680db03a2128c12886c3090211fc143828b03a619f431e804d0b6a0b7a16ec08900d206d44e589bd04f207444ee85a50bce2e444df822713990a2633c81ca80d301a44ed8ab7051206d450a4289811209e4577827789460746344867f039501a615580890392101c5c4867d05ba09dc4e581b5137a09e44ee806913a2244c0e842778d0e30440448181005a036c25186c304a20a1c145828908fa12040c7863d009a09da16fca2b148209e44fc4277818209dc4cb89f9044a281a16ec0891712070c33e868705ba2ac45718279036a283216ec4a30386275213bcd51145609e452041f589a62a4a095c099067211441d58407081e1f1c4348119072a2a7a074c099067211441d5840712ba245c49b406982560ce404c84b708a2101c11b80690756032c4ae839501d206544348047081e24da074c95d072a02640188a51011207fc0fe8261126e252420780e883db18444a74069825601a4065894a80d304ac528818510de01a40658a510112258449b8b8904ca19f44a480c10d0e169449a8b91186a254c112893e83a309dc4e381c1126d01a601883310112101c20e80e5081e04bc3c2826103ea1f1c03481c105721f2449c40698302252c53d8aa100d2036c3218b88825707443c2818503da21bc31f81f103a212ac1988a510112060416f838d072204ac53789c314ce1424132837514aa24f42d284c51862074a095c5ad14a202240c085330a122e2433e812b13962abc132837514fe24f42d284c50d9104ae5288089171219fc348803d030a156413289c713a60c641ba8593127a0b74095455994a2022404c845508a21024206841b083a156402b8d9d00460a8c366c225012d15665c4867d0d0614240c085590b4a29ec0d48a248ab31b2436684c5146a0dd449e4533830a21bc20d8ad70b2617dc30642df830a07b4437863f03e200f4255833914a20264228853305be0e9c1ba808100fa049402989e50182264a299c0310112276c4e1850903a619f460b833d06c2030403e805313210b7e0c281ed10de18fc52884ab0b5a00c40448451083214cc46182df06c20dd419e83bf0d4622f433c81d30a120f5c56b4533880e22fc2d6841b0a6617dc46385b111890b7e20d85f709fd07b60e8833901322944228841b083a0eac3c281ed072a0b7c54789cb04ca29fc2ac82a514560a2c44142df8a0e0e5425580310112184460e41ed81320ce422883ab080e106c20e89d9153e09942ac8a87054a28ec145888711060cec1c8888106ea2b520e8c63f03da09dc13081f505be15640e88a7b144a06a452a41d18ab2074420789c7138606a44df4559896e061420d841d09a636740a582270545074604c833908a20eac0188a510112101c2ac88f901d2270c4ec823b03a115661c8839514d62b5454f83750ab22c5e0d48a3a8ab312dc0c2840b0812134c24d84fb0ab2052a074c4ab0dda1a8c074867915c22a7a589c03d0e2d2ace04c887c952708440a54a0584d605424bfc361010124f6258859309f521be266886e922f103c1ca886890fb11540a8486f881610242588d4a8f5300e402b882c8f4f0a2443f478d88aa09a40a847858132115454b477d80721024206808d16f51d864e1811912891d6e1ca8aca87c70e4c568429387c60f9c48b429185220a4c22646c187c20f9c48a4629863e314c314469d8026006c00e808d183d0d361a68d431b0d18862c88d7c8b7300d42dc4061885201821b1c4a706c5027e00e809e8beb175c2fa4557859636d21c3c3870aad16de2558c3c82270c24089400383ee000a04fc01b013d0e5e17c8396869308fc5b9831f08861a74360834889cb066c153448f895616da244c489091e2c4c0e181c11631123e2448b17172a07145cf44898912123c0d581ad1655123e2448b2303662eca244c1a9036206bc592446f965a06945c2446986c20d7a209c489091d0dde2b48c6682e70c342b480bb1401056e272879e8147028c0b9815b12b61d9a0b9c43f0e21056e21b80a2820b1e343c240a3820a028c392410582b604143b7876102e60ddc3ba841314f21daa209c4690cee1c442ed80ad07ae08fc1dc86531acd0dde1bb81050ec21dac6458d610eb90dde6d1876082e705cc3a4428d87ae31a20b9c311020a028c3b7876105ea05cc187828d19162a4c3ae428d8eea1d8424a84910ed615ac437417388d2175c4ad8db88147028c5b1876682b7041423c8756820b1d9c051c0a30ede1d84082817306ee1dcc146872502b6104c3ab82f50e9229e43ba441393fa1dd2146c28d07aa1804392815b19ce315c17c86bb0d661d74548875b0e9235a43ab43778666104c37541738ec205cc146c0ad0e4905ce23884010032007405e876107aa2d42082c76f01460414432828d0eea041423787610cee1d240b987570c420bdc362869f191d05ce1688172820b1d841ea84710666004419a801908021dac21a87a70eb61afc1bc83770dca) (ReplayFast.packedGroup 6 0xc3c10a8213041a26f41438bdb169e2e9433e854b00a126f61038213175a2e3c5a749b385f222724cdc6ff132f05e45b546ff92121bfc2a28b6b04822edc470848707162d0a243c0cf0182032c5ea8b4f165e10146be837517b615d45eb438b8a8a2aec55e809d028630bc24384b108ba2f5c2ba857d17b60e2c5ea46ff92122f6437f8241176e08f447049178422349a37fc6ff10bd24260bd8b6a90f330945c446ff90f2147c43543cd914a227c21283cd0dfd1fbe45088a70b6222a2272c5e509c90c965e3832517a11bd617d8bfa8cd3134c2bf44258fde227a1f8c60111e1094e1f88425141d04fe0788253027d08ee11d82bb0dea2aaa1c0c3810cd11a762338d6e8abf132c2a9448f806a123a1c5c4510715156e175890885bb127416e400d801a1a72030c41d00c10d8e19a891685b30e5416c409f80560d8a009c013013d0e1e1f883868aab156c2aa855f0146126a047c09d011d109621285df1a050e0635a838084db0304582410184da265a025c1010095265e1378b64876b11ac2f28ba287030e041da49178916125c48b4993866a0cdc349425184a230a21b4c36900f90f2e157834985ea0d221dac3cb07691d6e15c875a8c730c3c4e28bd085ef0bdc31c495987ca32524a9cc790d6124ee1e080a292730b14151493585f2209a493c2f71111245e06e83371aca028a47cc3310c8521a627a8422900f176c68d42a3860e0a8c1538253033236a2401c08d04611f4e67885848fa308041d583a907ea30823e4c20917591f1e25a84fa8aff17dc61d85fa8a7729d434d452d8a7614b218bcbd1062e2f1a1bbc3eb197905a618681690216028c2bf4169861a0ddc05d842902d114ae3e7852b19551e160948b6a8eb70ab43e84619842a2eda2e1c7870b861862358c56901463202119cc871a59057e2368cd702be19dc1848dbb046514c61628c7485fb177c15142e987c2147c30084670d6104762eb87870239091e12385311abd0b1e12082c705fa0ba41944705896e13042fc4693878e028a322c17516d519060568c6d14f918e663882af0e0918de5978b87037e2f5a316c0a308d62fc22f3c4d317150efe19a8337077e028a2d4c2cd1a2503762b180a301b915fe69a81408ae7176c153456b883a106c151451185960202256c4570c5a0f1a251ccff198a15fa242cd55104d120615d82b9055a1f4a1f1c111060e34da1a0c13919ea34742d442df859e336216ec56f1b250b66253803106790b5e0f88c12856b12dc27c426b814632b42b54261924e200c2168433100d0946304860b1902360a127c5d70d7212cc2fd42338bb60b242fb41e987c61d6c56a41e3825202020e8c4b50c81072e1b8834e831b087c31b40e981d22b72095c9d915d2103c56840e995d217ac54f406980d2294404c845501d206a40d5812b0396079c5e6818c839703a40d08a1a825703a40d581a10352128c04c8455080e07444de81cb13fe285449d8a111226282c253839502561b5460b86ed0466285a0e8c45501322f3407481ad035606a40bf84a300d2294404c81d103c6272c5478ab5156e2ac412d82730a0a132c2998a7f15722ab42d284a5081e0cc432286a90681078e0f1826b0c7e2a6a0c6c2d903a103a60f480e901321144203824f031a296c6108533075228dc1b881c5127d0636074824f147607a40c689bf094628fc04c84551462129c1ca812b0daa305c3768bcd05bd093e0f4806914a2076e28881e7097a065400681da83d303a44df802d094628fc0348a5108a6101c4fc81b5037206dc5138a37127e244c51884af031e19d4323812b14761444258824f071a0e4451a85930c1a35642a185f303d2186a127c9f9137e00b4257818f0ce61aa404c84550dda2904119c26f02a104ae2b98505072a148a074c4a300d229442038481005a03a4559812b0436134c1288233036a06dc1308d9d12260a1c12782b505ad093e54f8ad104b209bc2578a87049e2ba215ac407122612a40be85730a0a19d43238523072a0f8c54a8acb058609e61ba808084c3030449a42518312102c20484ac825703a40348a51025608ce10d8250825706e4060821b135d03a6240806914a2062404c8451080e08cc24282dd01d2015c2f38219033e07545348c1309820eac0958ab51572245c556412b8836107413082b481d30b740348a510466121413c812b129e258c0f18c1301d2255a095c2dd04f201a45288233090a120420e81c1038a18e40f1826b18262a94097812b152918e60168099156a2ae45478ab104b6086c2998a7f13522ab40c180db010e013c198840f0c721a8c1a0427984f209cc4a781c1151d179e204840d007a2e0a2acc61115c514ce228840714b630841b783a8890b062420584090a2212f424d4233813211542698233038207145028a9a8467134c04c8455046625640e18bcd03a108ce242806914a20624204840d007a015c1198194890301a4528821b090112b62888cca894701a452882230945072e0d081ca8947128c25681a104a112b60348a51043a03044cd44a3894609ac55944a380d229440c48517095a128c54d821d098b06b451344ad8816102426684b70935128e0348a51043a06a452244818182264223ec40b0812353a034c0691566098412c8a1b036a2aa21f1c39107c501a60348a8a8673022414442dd813211545e640698132))) (q (ReplayFast.packedGroup 6 0x3345ea85990b222f6c5eb8b2f00a20c145e98c230c6d0c16263849d06ca100c35486d1060710dc27342478112021c12342fb819a2cba15ecb2f168601442388405056f03345ea42a187260e445ec860717a5091e3e48b4e848b0e4c1ca8bd504770dc45e9417d841e2e920b5c1a51749059e1118b4e82c305f45ad4159965e029c062808d169d034618187b2810703445ea4073912e243c17d889280a301440b0805100e6020c1838cef02ce1814088813902d602d40ac8af50541056647d8903079e2f541fe8159176e1fa40368b2f06ea01e45eb803d05790566121884e8107020c028807304760564150423b82ce228a0acc245048605641098bd1064a213a0acc243048a342c4278325048e1d6c5e88bc7041a2e9411d8159010201b4597423b8bd20d8427a8bd7034e2e1c609827304e2096c5e98bdd16b62f0c2d2848e842b00e4517408380e629e40288073010621946868429060a091c43287e91126242c15b823a82b302040ac8b2e82e70904195407380a201cc0b0c17116d501ce10a805111c205845ea81730c0a01ca0b9c3450c2d01ce0b9807302c22f5418d832517a2121c600434587b21b0218dc3e111f505860b980731576101405d8d0b0c0a228c18d8b6b0fbe0c945e8816119c6239c444823f055e0d145b48bc711ca17fc2f7861a864b249c473431b8176342c3ef843f11c508562008bd5042a247c1e78924842b10045ea83e10dfd01ce0b78b6a80a30144039821512b6329c0408b2f00da02046798b2e86071fb43fa42ff95da1f8a123c48104770b4c5e342158aba085411d89e117a2228c28e82a0847708ec2eb86230ada15846ad8bdb048e0a8611c8bb6848f084c103820d169e2eb45d2808b0a12132c2a886dd0cf6074a11dc9090ef21dec66f4215921220d441d823b042a335c27a883904720f6c5db859917a908ee396872f19bd085631c823b106901ce0398051048e0a841228b6b02ea21dc5db8479148e0c9410a84f503862f5a15ec1b9170d0a8623c8822848f265c2ae407380a227f4039421581020704597415980e21fca039c99700a214ac32287b5107a0bfc40b8159056e20e45e380730a222cba0acc72d0e5e0c0c12884f1048e203a028c05107160c6c4848159042a0a8415e4215842a0a8462f823b861e2e745e84215842a08ec15ecc5f0c7108ee10a86030bae33b469786710b861524691823b0e621ccc2b2423b85e6160210ac23b18be085211dc7270e5215920acc38b0636056411d84b9057a23a411f8bb711e20be447942bd81fa23243ec82bd138112e645380fd113908ee40c88250dfa20fc49a823f17a214745db4215906e0c3c40a896917a10566028838b0636242411d85dd0bc205644748b4d11850566301861d097e12e455d8abd047e2edc683843f1aaa2f440ac821502661f3c37c862d0eda32aa2c0cb3f13ae16022f0c05107160c6c484823b0bc21e043bf8ac48bc32d3444e45dd921208ec3f18b4d0fb108ee11d88251a0e1864301861d097e12e4307823f176e1da43e785e10bba10fc39a873717ea1d0a3b4cd2303e20b4c48b45818a3608fc5db8581042607cc5a780c31685186630787290e4e26e43a1423b897e16b43d887b704761ee218dc99706360e2c028855d18be208c52383250fbe0acc44445c184222e921c5c95b07161914028855d104627845e88c5f061d1576411852b91c62d34460438b92b601442ae864500a20e2c407887b169a21aa1c5c6030c3a186c25c838b0b822d343c88793123e1bfc2b4852a8b83180c30e861b0972242c495879b0f3a14ac1288487847e18621c5c6030c3a186c25c872f0e5a14ac396872f0c06170218dc00100a30c6c322805086370c6c028895b10450c6e18d805112b6230407e88e10ed2147c472431b80a2256c5b589e117a214745db88e1090e08fc5a188fb121a0e2c66d405196d6014418d81791045014618d805116d605e43b8892d124203f41f0892f17aa175c6ab84008ee3238446080fd0a3e1da6471811d17b11bfe200891b07ae2f5230bc405122a0f945ea431b80a2242430b831b104a2074414851f17b2047441386fd887e1eba18dc6ff01fa1bf418d82f50ed61da4474853111150c6e3f082b906361a5463688cf087a298445a46fd8dfe1bf441582f316e223bc3b887730bc6287c63a823f07c215a415588d306420ee434a482b8fca2cfc34a8c6d11a629843ffc43d11711bf628f8bd9023a1bf41798d550bc6287c11f83e10a9215a422588d107721b8a37ec4670a3e08fc59f86fd02b11bfe46186ff05e60bd4441823f143e2edc2b482171ad622f237fcbd10fb208fc5db8213169e02b445e8a61087a22b230bc819113a03f445288a90a3e2f6408e88a680a3266c02886fe8a97119c64c43cd81962cba028c051176e08f45db823911490146028851d079a23b45e843cd846e14745e883cd01022cbc2a580711035152e29d897905f201cc3f3453b80da1f521e6ca6108ea0f241e68829103a20ac34e881e879b26cc3ff853b079a152a29dc2f90fce216c056806d0a750f362338a1d0c2e0f3437d454b8a9624424d9c9b31191014602888f311db209447682f9114923ce28e8bd080a3014428e8bd1105223cc2a5c2f9115114761878207042a084c1068287175a2f6c5a78ba51b4a310a028c51f0a3a207446489b317a2) (q (ReplayFast.packedGroup 6 0x31040608bcf02cd020e5db8b87008a0f645c38bb70f5201860d08ba4808b01145978bb700c2020a048cc03044e09aa030c00907460242022cb2f176e02445978bb7010601145978bb7001201840e28bd680c32edc5ec806117b6061425b858d099a0332076cbb7062e0ca442740cd873a0e8455d8abd018a2dac5a783bd01462f2c22e8c8717ed01861d08bd3094e0e345e786d30daa19e460b838517ae0a640f280608123032c5a1408f814a002203fc60f19c20ad40ca8c1306c217a42e3804717a62f742dc8b5a80a3020403e8057174a06c4047402b8b1a0c92004c0cd001200ac0018b8680572af455d802b03e6014401c80a700fe2f5c0de8caf011f1e145e3407f8b2a12c4047402b800601445c38bb707b200e455d8abd00560db40da81a1178e2e945d48123085500ae01c81a100550146001863700a207cc55d8abd0cbe1be40a18b6a80a3011402181f702b22eda022cb2f176e06dc5c34009819a0144004803900fe01140f7822d014e304c5ee8cb9195e2f4c1b0811701ee2d6c20785b7006a03b2022c03917b22aec55e8b87008a2f5c0de81a7178e2e940918ce500ae311a022c471170e02445ea84a90b9a2f4c01b838f008a0d8469240458b9a2f4c1c7803914462eb4283804512fa15b42c78b4f0a4636645ed409180722aec55e809117ae06f40d381cc812316646de407f819a00245ec805108e22edc03f809117aa07ac5eb81ad03862e945e3805716262daa0f5c57b0072173431f8bd303ca129c1c78bad0a0e148c36986d50cf2305c5788b4f12fa28bc1b080f7038f0cf401a8b5a812300e455d8abd01222eb40e38bd7035a070c0e6cba5178e015c091807d06d636c20e3c50706ea03ac20283fd12fa015c2b6858d075e2d3c5d28bdb15e220442af407f976e00240668abb157a2e1c0da81b903422f1c5eb8ba500ae36745d48295184e00e4161807e81d700e441640b781922d3a022c3df052500ae4f88ba4801303345978045016e07bc4188bd70366071c1168c13174a2f1c5ee8bd3040a096c13883310056083c5d68bc316b62d3c0c0808b01b6127c0278008816f03340228b2f176e07140e08bd7178e12dc138825b04e62d6c5e18bdd0db2009c06d8bd3081e03ac03886610d5616da04fc10d0045011659780cd00a22e1c02281b7176d01860e68bac808b2f64238804517aa2e1c5978abb157a18dc0d281bb0b322e945e38401080a083c269806106ae10ac2f88297082602dc108820d140101165c38b2f15762af41e4809f17a6011431b81a50376347c25a8367174a2f1c4c784d300c225442f8829709f2136412181ea813f2e1c2548b2f071e027c35481a50dae2e945e2821117b503365a180cd056e2f4c12284bb05f60dc45ea8303090e0c12181cb87056e2f4c17d85cd17ae00fc19981bd034e2f1c5d2818700ae301438b814e848b0adc5e980cd16862f6417d83710b9a09145ea8bd70aee12741818a5b060a130c3e58bad01fe0d16044850716b6148c0168c1a86072f5c5ec8bd50aee2d0c5c381a7174a0c0c10185a110d90c0e06182bc85f70adc5e98b43019a0c0c0248a5b030a2cbc19982fb17aa0dbc5eb8345169e06cc5d2805d01fe307a1a2c0bf16850bee17d8b4286070bec5ea836f0c6d0ade06682b706c20d3c1c88b43176e0b645ec834506ea2f5c250805108e2139c5d6808901822d3c1c58bdb0aea131c5c4867d0d9e0c0a273c4bd007a12e60f38194868b2edc5a180cf17a90b661b08245094e0b6435480cf0542030436b8bd501122d3c1a28bac87230d3c15b839117b2123e25e848783e216aa1c8c2b7019a0d845a1824507222f541ba8bd705b21aa436b84a700a211c415082dd010e2f6c3108b4e87230b6435486d7094e0a845e28089010e059e5ed816717590d3e15b8b43019a2e1c1a78bb7019e2f541ba83d8871716246be434f9686033415b834f17b2091c5c384af06c2014423882a107222f542cb836b06ea10045eb838b175a0f34243817d834e05f2243cbdb095e2d0c0188403987e2d3a1e6c2110787069c5d2438b83c2082c35b8a4a854300c4150434f80620d8412282d90d521aac36b8651013602240438bad169e0d145ea80cf04122eda1a2c37504462f5c16e8bda856f2d0c15b83cd176d0ade5978b4300a211c41a2834f03e212f46d982b70b2e28b42a1850d0a1e186c20082730786083c5e381af17490ade15b8b2e869f2cbc5a18031019a0d845ec839505b21aac32880bf01362d3c04487c8868b2cbc5a18b87034a2e9418dc0bf057b083c5a740cd968603345db82bd06362f4c1a7803f133a03046888b4e86370af40668bb716860e2c18d432b81820d145a7431b86360cac5a180cd176e2e1c0678bd50b260f660dc8bd687272e1c2578031031d0cae5a182bd019a0cac5db838b8f8200f41a2c05300f90cae5a180cd00a2080c5ec8395086a218a18dc31b17aa01442388404864b1334670431b96860334182c0cf176d0af60668bb7079a2d0a150cc190679033615080cd1686014423882bd17aa16642c883fd17ae0c6c1828b86863700f4040807d00b2014c1e38459029e04940a84305837a2f1c0408129024e054a15ec08101862d3c5b58053041e04a403e803d1a4d0a860668b4300a211c42028bd505420a4a066cb43057a03345ec8b2f0b2e0ada066c56d165e) (ReplayFast.packedGroup 6 0xb401d8045165e00bc01e800917b200945eb802b16860e3410b820b169e2eb40438ae10d02193c60a803104760142022c02517ae002401d802d17b200ac5a18045017e2d3a022c03b042e00b2017c02517ae00b401d83cd170d00ae24e838d04162eb40c08507079a2e1c0f7822d18262f745e9833104222e942648044804b2f64016803b0012163c266802f174a020c5a1808f19c200ac01d802d04162eb40448009071a0094048408f801200ec016802f174a020c5a18bd9071a2e1c0428d4d1759021601d820b005900ae597802b06e60eb2041c4cd0b1e2f644188b8704162eb428381a5165e085c5a781cf0cfa020c01b80b681072f4c1b987c6805f00b4108803a805b00ec016802f091e2cbc0418bd7019a00ec016802f091e2cbc001831b1685020e01d802d005e123c59784bd03e22f6c004838d032a304c0238bd316b60cc40478bad030214240428ba5099606bc5e3827304b62f745e184ab01050216017802d007607c44188b43041e0212047c02f005a00ec0f8883116860824042cb4f0b2a2aec55e80bf01862cbc5ea8b6b06ea24f416080810c1a047c2678327199900be5c3808f17ae00bc5d683c3005a06fc5978bdb0a1200ec004838d037a2f1c0428057030e0e8c01c8ce5077e1c5c0938d32811f2e1c047802d17b600ec004838d0b2a00bc5d6850901362e9469381a5165e033c042cb43048e0212067c2491b5a0c8c11a409b805a12c401d859517b600241c6820f192e2d3c1b08c430cfa1a0460b864f00c22d0c1d28bd3006e12bc19e402f807600b45c38009071a08245a7829d1686091c017809b0c9a02dc5e9839f01862f5205bcc111451023e0168bdb007600241c681f303c22d0c5d682470a1202166a08060808b06c45e3827104b6023c5ad402d97b62f64282803b00120e340168bd7098e15bc16e86d30daa19e43638c17008a02dc597803d019e2e940758bad18862e242a98b4f010a0ebc6a240eb8f9613042618bdd17a606c43768bc704e22d6a067c205175a310c15e40b7808a2f6c004838d05ba1b5c32786d5182e0e145e980b7019b06cc5d240b7807600241c6820518262eb40f78b430112009404d404597b600241c682dd0da619e401d8b87008a2eb4621817d169d01860178c14808b2e1c02283c2805b2f645ed803b00120e340308831096e2d0c05b8b2f0f962eb40448b890d02193c04d802d00622d6c5e9827b12260dcc6418080816f00ec4188b4317b600241c68025016e12dc282820503ba2e940ca8c1302fe132c02381af17a62d6c5e38331094e09cc12d8bdd011f2f0c041c6ed0b4a120a030cbd917b600ec004838d170e01845978083168600bc04780b79a8e2eb2048c8730135023e5c3800900762f6c5ec8061165e020c5a1802f071a08141048b4f010e030c04d8bd50c9a0dd460880811a4e049c0b04083970e12a4282838d15762af40418bad011e02445a78c430d06349c3238bc50a462f542b6837501d6183404085f11a710246254805312fa03ac1b0837317aa2f4c5e280370d4a0cf2047c20f0f522d3c5ea8c430a8e2f12041cb87095214141c681df041208145a78ba51a4e132c0418bd50ae22f141d88daf0da5020e2cc83750c1a0b04168808080c32e1c5ed803b00c22eb40b580290952083c201406182d60116102803b976e020c5ea8045011e00ea022cb87176e0f645c38009007601145db80610b0e1334258850b030e30e41148090808b020c5ea8bb700760114047c003019d01165db8b8707b22e1c0418bd5176e02dc5db806101060efc5ed803b008a00241c68abb157a086c5d680cd168600bc04740cd9b3a134c0c384b1007202344be86e106da34a421585270bbe3122041c03b00120e8c5a1839f17a600c41c68083175a022404d83390c95020e0418bdb007600241d18b4301da2eda041c03b010612f4022803d00120e8c5a1839f17a600c41c6808f09722eb2047c08910f2026a041c03b00120e8c5c38b43073e2f4c0188bb7071a0e4c339864f0182026c5a78089175a086c030403b976e023c5ea80cf17b200ec5eb849d176e15e4004838d010605640b38bd88107023c1df803b176e2f5c0228083007a061400480cd011a014c011815900a600f455d8abd00fa28bc5d78103017a04fc26c40ed84461f02047cbd900120114041803b011e2d0c0768bb717ae056401e89f081db01145db82d90475023e5ec8bd7071a0e84076808e831f130406e40ed976e15e40ac803d030a2aec55e80570b6a08a403e807902120fdc1f4836b0cba089c051842b17a2145414b88ed0de603b2047cbd317ae2edc5ed808f02b306b45d2408f807a2f645db805700fa01e41b0849d05ba070c36a8bc7182e049c0e3403b810606140228009096e18fc04781ff007613340158517075a0ccc48984fd093616f46cb8c8904e217da01dc08f0106011425b800915762af40ac859f075a244c1b984fb09fe35dc01d8d9682b32edc0478b43008a020c01e83750655023e0228083011e18fa015c3750055020e5db808317aa0564067c0cf168505665db8b8700c22f645db808317aa15ec5c384a900120e340ac8167845208745a78bad0a0e30345784159808a2edc04180091a120334046897d044a2ebc57240cd816e2f52041cbd901062d0c5c3802f176e12a4004838d031e19b433a86790c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x216411d817910b908ee14c82410476213c42c884105ea0abc11c84750792175c21e831f10a21a541f783b910a90a663a0873f052e14c442e4297887e090214ac43d10a1090642c895b0f7d08ee23c885883ef16b430887d282f305e4605419b88f2213a0bcc177087e1efa0b9c0a51865049e0cd82a481c3049c1738173052e05e40008241058e0ca418085c712ca0a640ba84170a02321407085ff03ee08ec00c807902ce02a414f82950ec50a7e38f84390f4508ee09381790b8e0b9c4b281730a7208ec2fe429992ca14e40b985c7047616a42dd82e30922028c53084fa852b10b43978c570e99038664880e082f30a6414a8297053e05e4471429f852e05e45094299852a32c20b7c42702dd00c621380a1013a0a1401882a6850b028453841a5813a06920b7c031177d049e09382e502e61bca093c12702f20a5a093c1271112049c14c84390f9a1d1c3a48a38824f0a7c4728127053e0a64096c41713dd049e0b7829f05ca05cc093812d1465049e14f82990542049c396872f14721ed2093c299050a0a7c1518127025b05d43ef41278c0232343838c650fbe105c093817301ee155c0968a39092e1e643c982570a3e1bc412342a390121e8c3d08a38854302942e287de853f10e414c8417052a27220b3cae702ce03140658b3c83772e8458d81bb16e90a6614c88e308720a543f18299852a286214bc17306290a161728284852b09040ba817310650a4e2ec8c9c850b05cc19641a383462c42141c46108be22fa140c437104d05ce166828102df0c040b782e502e50a0623c82cb05021c2c4714281850610fc16587af02f20a0423882cb01fa03fc5ac87d8850710fc1658b5c85030b2c14087e30866236a140c2cb158109fe1ac835d07fd06660cc880a84fb080c0ff8193189909be62f85c705be175407085d9197e08ec1238d9504ae18fc01082ec805f122c017426d8a3e128a135c3d5120908ee0c581850475095612a82fc81c304fc0704263827e1cea0e5ca4d0395063e15c818e84b304fc20842538592201a128c13f0505091e09f8280848b04fc142423b827e09fa11ac13f04f9087624c83628437040425f420b827e278a104c9990545071e0e387d0840b176466641f38176028c69a41eb886e23c20f0c43710b9069e20b87e2827f04fc0d341cd99d61f7a09fc13f082e0bac6ae413f839a04fa0e7c1cf0246028a0efc5bf1951073621b81a7820227da0b0c30b134d052607e87e2824715a452f40ed815a01b4076410182c2069c60581c705d60b840f082ef0a8a052409181c708ea21740e6810103a234f41248b4103be2f020f0c47116c603f440641a782c2302c0918a6d014605c40f581cd08ea069c0f041eb85d611c46df82eb1b81078666e84ef04de096463c412388f2048a0dec6f7159a1682091c2ef024500960138024834f16642c683ba8247048c4ad8abe82d708e46694123824605820b3c26d15f1048e0918c0b0292051c5b18475082e0bac430816b109e071c09182d5034e1d0c233860102ce0b542ed82c50bee16b413181bd05e618520d3c54507de069c0f0830f17c6217c3008b691091078608b85db058a17ec69e824904f22c9c5da811916ad05ae653884f0246071c16a81e102d6217a0f0c5db058a0d342fd823909ba16644d08b4103bf0e545de416185d6071c429412385c2256c4fd82eb10ba10fc0e384710246232407e8b630f75048e0e382d502460bac0b0419585fe1eba0b0c471032a1804158816083ab176c08482c90549071e4ad82e113f607840e381d503d611d41f583c9047e0b540ef85d701461f6c38783b90d2a0c8418e82ab05e60d520f5cb6303cf11d41f587af0fb6368c3f341e1838e1f8c5fe81c71539077e5b187ae83ab071c23a83f91691073e1848250839b175c2fa826f0bf5071e21e8bfd05d621420bec9c502f906f62ed85fb0cd20a7a080c10118a106d668b8c6a83670164604412788ca049a03fc999170601fa0d3c62305f223b440e881f0d3a20a20d2c1d5071106861eb8c5a83331eec07e87fc832b2e6c3d6418f822e1b6c159889482fb22ac1cb8969102905ae300816796d221020b0cc930f79056628f831d0d2e31942a54143868e094a09fc2eb10b9049e23388be82470bac3a140ed96062bf40d38afa81d7079c60940e3813a30140a280e281cf318c5bc40918ad2028c0c48090819f0cd419b893a819b180c6bf40c386c2101202ac0550dcd02de2eb86311a59027e108820d08f500be24b83370d6200ba04dc089054102461108250811f06140c7408799ea301a042cc0b028a293a041c03d1b5501fe37082a480bf029414c403b817a00ec02f40618836114c317405180a22bdc0608b0080a303140658b3a808b01f469c80808077016c05e403795722ab420789ca8063066404f402f866a1a4a016c36106a100ae0a1845c804b04640734009807600b4012800903e2123c597858b097a142c2a0802b17ae0844066402b899a01fa004c02d007600942c58009071a2aec55e8b87122e00ac5978211174a069c5eb84b1083e30e43a7836106e617c45e9842b010a00dc257833d175a1aac328802f00c22d0a017c039024500ae5c381a50b810096016803b00120e345ec802517ae12740158b43005e01145978211174a06c45e3803117aa0eb42bb84c30f9609c41a28bac8063) (ReplayFast.packedGroup 6 0x46a04ec09d02350a9e294811a8487090c08d42a38a6a046a101c2030235064e0c9811a83f307e408d42a18d4e046a14fc53d02350a660c5818501ee0b3c11a427d84fa046a0f9c0f303e6021a0b9c17302350a5e09f814c81df03d407781f2852b145c0ad42858c022392000c001050905be000816e80630004018427d800209f205cc001017102c600080b0851f000449c407f800201fa0a1c0010285038e00080e2810f00040434233800208ca141c0010a590826000820884db00041a0426180020f8a12bc0010c6509260008842848300046db422f8002354a115c00119e908a60008d0e843b00042204201800231220fdc00111a9037e00080de83b3000437041cf80020d520a0c001028106ee0008c588347000466f419f800214ba0c6c00118fd05de0008c1e82eb0004602416980022fd20adc0010935008e0008022828f1194480410583de304a067c1bb08de06bc0d140a38bc6061c0c5830b02220aa203cc147028a292408d402183f6046a00ec9ab023500660b8802f02d2004608081711b0100064a180a30042256c008801914c201ec245849102b6007427b800102ea01e40c6810500de05dc59a80cf0f550416051802114c2000400e81050f1505de0ba818d02b601e41f2806f02ed0636010895b0002007438c871a82ef05d4051802112b6004400c8a6100f6056c0808001092a122c5998b2f07d6184429f8b3682eb028c010895b00220064530807b091612440ad801d09ee125c00085d306662fac59c8be906ca13843c5415b82ea0082052c16d029d00863758021014a213408d40a5803a00040bb879d02b6125c24585d3004212542a080a509fe173c5f541778e3a0086010821d0f2600743ce800102b61e7c24b848b0ba612543cc853f17d9033e00084df020901e6000801d0f2e1e92000c0a300f200041f98200800300043ba80730eae05dc03c8471003a028c3b7876b01fa08fc3ae8d8f07d6369c388407980f2033c375802082ef033c392407980f2046a067cb63003a0904130402f827205c406740018dbe000408d86eb00f2008600e89e70f390006000801d0146004424c8491091600645368a6109ee256c03d8569005e073c6078213044a0b4c244401d804200743b34021804205d653680a281c316ec08d401d8872007438840798a7a2132010c01d0e2200740518021003203840ba80e116c601cc3ab817701c201e419980a3151a1244245818d0e5601bc27d8ca0831b08fc0c6899301520ae421e878f05f2199a0c6c549057208fc6d0877482ef0ccc05180e100f22a343c4842f10cd05d62eb8c0b109605c4091811480f30074008801900f10386219841701c102960518333066e02946b840e188721e52039c0e102350076039801d029f04fc41740cf8202053a039c16d02ea01ca03ec2f1023501ce051846b0cee125c010825701460cdc19a811b00e6033c1df8d730452085c124407382ee046c0cf801d027e03dc4b983330a6e028c2358677079201f403985d703b207fc24b849909161ac40c6802e83b3125c24c848b0d622e4c017407380e60a3c35d8c7303b20a5439441d9851e1b1434f86bb0506028c19b833504561d2c3a881d9194602a458a40738e5e1d343bd87a300e61a84136422b998234643c1407d859e028c1998011092a122c00c853f10d2164c03e822a833f03dc1678333003a028c235867700220cdc0108491091600641f68c9b074e098c1f481f1033e01f427d8488845731142fd41ff83fe046a00ec01d014f029408d401d8482028c008822b077e00740bb83ef059e03dc47b401d803a004405380e1045e1d5a0ecc28f0d762464639829503b22d7c3a842958022008400e80190e421ce44af873c845f0904115899301520efc1e4801d0022029c1998537014611ac33b80210922006416780f704c607bc0f2819f045e0bcc3928cf704db1a5435d828f191e1d3212bc257059e03dc2e3824684830044010849903e6342a115c01d0022029c1208217045208ac124c0a3059e15a4070846b0cee05f45dd8ba703522f22120c0cf01ee0b3c0518011066e09045ff817711ed090612483c901ee0b3c0518563080a364400e8011014e038405185630ad20cd423584090856152419985370cee0cdc08f802b0eee17fc26e82df04820a3c3d187930f3209b43cf42418d761afc63986e50c4a18ec120858284930f2407b82cf014615a42b18549003a004405380e1066614dc04c846b0cee0cdc20484291a7636540bb802b00ce17fc124828f0e5e1d343d1877b047201cc1568628851f0a0c23942498d761b1463986590c4a18ec06b8241847e1e0a100c563077d07861d184748307080408d417f8b921c141224169808205a20bcc17f03060a3a08dc17910ae046c20b81e0847704fc4b5419b83ee184a0bcc42d023721640cd829710ba090411d885902f2046c3a18601062211d414a83ef053234f412482b9058a2ed214cc29910e231ec44542999b4608fc17b884682370be44ad8c0b191611d41f98ca70792046c040829900da0ae41628b2c85331f1411c8cc70c81046e17c811b0e8a1f0a08dc11b108a3584423411b8e86180408082af0dea1a8417b8c570266198c11b80a902360a640a88a4f0866215a14cc14502cd046e080806719fa2a5c08d423b90b23704605885882f3218442c8b63101a)) (q (ReplayFast.packedGroup 6 0xa940268a9f150e262451d828b110607a40d7837512b901360268aad013625ea026c41b083a0a94026805d0c22023c04d897500d225b2047ca81146201a6145888e80bb2b4c04d898a809b25dc04d8a94806f03dc0c74035804a09ec229813f03e2187c13281dd14a207bc1388361009a00dc01a404d88320dec012845503ba07bc023818508a2103402b8023041e025a01bc41b0bf200dc026809b131625dc4c282fb0bd623ba026c41b083a0a942fc8ad3152a2a045188acf0c220a2c2f58898806f2a3c55881b1145500d6012827103962b72012c073006e09cc20e8035025e017413382fd05ca08b45288a59138629544a287610faa0ab40478024806b04fc22a82d1027e115401a806914a100d601b805d007a099c0c2840d03020bf4116877d1386298c52a8a6b133e036c01a833101162b8433e863d009a0c2a047c0070cb5017601b827304ce04fc1b0818500ba0324528812b0efa000c0d68375011e272c55689a9156a2abc01a84a715e20e3c6a4867c811f08dc0398273011e0c644d2408f830a114c228840b047a2294100808f0a3106b60d689d50386271a0d6c1850efa082414a8a83035a289214ac4190836107414a89af0386192214acd6d0cfa1a1c36182950386131214aca9b051628da104c185007a1034188412b88aa00dc13380c900ba00f41398451081a106c20e82ff00fe15ac36682a4819304fc22a806985ca054202ec45308aa00dc139806908a201744bb81c105dd01760c8803704e61034064805d025607040d58a268257252c0d4893e8193259c06289b6806f032401b82fd05ca29cc0018ae915a60cc44ee8035008604ac4b1820904b60704552420994a2103454480db041226d402e81ab148108260c0808b15e2013c321412b819200dc56982fd05ca2944539813f00062ba425389dd006a0d840c2877d136a2bc433e8c17067e0cf41c78ad906ea2b8c169808303862a940948208819307bc17e403794ee0bf41728a51008604fc0c28037155a000c56884a50c2208f45fc86d30cf22bc44d6840d0efa01744ab81ab146100de17e813f06c204ac4e580370b6e1a8c33c813f030a106414a8379155e1df406489a8852b0b94528813f030a101c20c80730006064c55a830115e20b9c4d4877d06f504ae25582fd05ca2944021818500060a54095840f0c22141c181877d13222bc4341864705c214841c7857913a60dd44ea4303881a24dc062899100ba06ac4df42e58282315214ac2fd008604fc0a0818508a2101c2068073000607940c983030efa0c0467d82e506ea0a54188c057061702740114295852a2942182c4db02950a562b68aeb052a26da172c40708ea0b9456d430380e6101c20c837b06f20b9c180c239047a241a17fc06912ee070c0d489851b3a25b217ec13f10f90bee4bd86111315026e253839501350b9e2c684eb02950b4e5698ae9094e2ba42bc89b5052b141c22a8af10d06191c29082ed035a092a0a0c18508aa114420584190836107403980a7075604fc14182b101ee09c413d8265052a0dec2fc808302810a5620d841d09a613b40a0c2a5031e2aa2085c10b01620502104c9f31376103c4fa41cb953e06c451d4065883a1064206806481bf037c00841bd8072010409841a585f21a84169419f8bae11d411485fa8337180c0dd861a82e70aac0cd4143870e101c50783b50bbe050c100842282d7199418f410f8c160b9a03ec07d02e501760c3805c81cf062414a40b381660692071c13f01cd034605080e2812b0444104408587020572038c8b701fa22b2005c08512b6329c040800b00e202543fb4071810a329c5b1895b191611c408780710e26067c068410f8472256c653808104862c9a04ac24302d5002e653800b0bd20bf4121895b010205aa042c95b194e020412182fa801706f423a83f3194e322c0428101021e250407f85d1185a072c0a8800b012a090c0b341bd86020be465382ff05fa189c38486b5194e256c6458243087a1fe44028a9107b60cec40083f3037a2f9a180cb63104e0bfe4ad8aa284fb0924121827c85fb256c45b87d7082e10cc45842fb847201b459342f1827205c411d418f8db612040c787ea80cb019401142ed947629043088a2a8497114c22882ed0ab22ac20e9cb2f1672184459b40f381f603cc01140078cf21a14125824d000e11fc0e9405d811a017401142ef926224cc22e42ed95be2b7422e4295899a0a520dac8a7086e228a0d9c5db0bf101ee1b0811707060fac4ac81b3036a01ea0d9c05303650bae0d0865312321acc63b42e788da144c69642e5917e0f7c1e7892284d70b8c135834a85c70f7c1f088e084d70b941358baf07ce23f2135c2e304d50b9647088fb175e0b8e1f383d712050b862538524845708ac0b142df827e054216ec13905b304fc16342d5814e0a7c1bb42d38d2a323a168c00302a10b36470843711d109be07b8cd5059e09ba08dcb99023506960d2811a8003000408d40318062046a071c0e302350336066811a838f071c08d42838506046a165c55b02350b1e521811a8493092408d41fd83fa046a10ec21d02350b061f6811a857f2ee408d42bd96b2046a15bc9b102350ad615f811a85631a3c08d42a98a02046a0b4c169023507c60f8811a8323064408d41e583ca046a0f7c1ef02350286050811a83bb077408d41d783ae) (q (ReplayFast.packedGroup 6 0x29b44ad8b6308ea302c6538027002e124c00f835f005216442cc8d2d0c6a34c42268291022900a60c48185003e005c2eb802100f2294c105844d058a0452013cca708ea2d8c4ad8a6d0bae0404236819f045231f42fa845304ea25cc01380290486020404e803b00662bfc0dc8b02806706fc5a94029804e2d8c2eb8c7d0202067c23a82290bea09d44b9827308a629b4236809d00762d2a013c4750452175c63e86090bea17242aa82570202067c13a8973009a182c0c6827308b6329c6458417069a256c31180a9005200cc2cb82cb013a08c40ce80d901022e340138b0b161a2c3c0458276804f013c0e28b7f16ee2d545be81810116310c01388f8806711d411485d718fa18242fa85c9043900a623a82290bae31f430485f50b92155412b8101033e09d44b9804d0c16063412f845b194e256c10e80a90102165c165809d0462067406c8029037e06e45838b2100662c72014c053005206dc5d880511755014e5948b09163e00ce01980518116018a026c207053a166a024c0df005d011e053802e806f04fc0cd4035858602340de8131004b014c011400988aa01540ba40078212050c4ce4003800604fc01a4003800601242038a5b030a102c20d841d00e604fc0238007032e0e7c07582a3050600241b9802504f609942fc804d00d20a9401b404d88aa103402b84d5004630dc517812508ee2aec56d8a7715520c6413540098006001c2038a5b030a102c141839f032e011c09f845508320df426982b10836107413282a50099001e001840714b6029c001813f000e183c261841b0a66009413d85f900ba01440044025800604fc2038024808f000c024840714b6130c0c28455081a0b5c082804703ba14cc1b880650422083c0a58c370339019622a807f042e30dc032407f8832106c182405d8816101c2e98af280a318445754007827e001c001840704f60092003c035000d011e2038a5b08a20b5c0f783a8806b000c2038a5b08aa09c415840078006001c2038265004b296c22a82b0800f101c0018a5b08a6001c11b82a1004a0e7c1518035008e014454d8a990afa23aa028c025000e08dc01a804700e6106c2fc818f01ee091a023c4070006296c0c2840b0506065c48984d3009a091a01ac4070006296c012818508160a0c20d841d024d0096203800314b6001c228802507520dc44b380cb131900962038003014e296a003c003004a101c52d845300e60a8401a8a5914ba295453581db000d00d62038a5b08a60a8420d82d703de14cc2fc80e911dd0096554845514ee07bc0a880730a36000c024840714b61154228841b14ee07bc0ee8533038e17e416380f7006e02540bd4003828204fc012827104f6099403980350006011c02e805114c6297452a8d9b00fe0e544b881e5000f294445482db055a001c346407f91fe0ae407b87fa80a3050409f802504e209ec13280350006011c02e851b0326061422a840b00a2070c0e081a904960bb4269815b010601fc0eb814a810707b44b1407f9b3a089c2b54051828204fc012827104f600d4001804700ba01cc03f81e514a201cc03f81c1010623fc0288aad0182253c1c78375155d020e18c814513d901fe11c851b11fe070c0e0807f13022b3c4ab837503d101fe1c78395130626141ba893080bb01cc5478a59152a2a94308805114a207944bb8395047223fa028c5a305b5000e012827b04e204fc229860f0c3e076c0018a5100a22a3c4bb808905b60a24346405188a60094132813f04f6187c0c2840b02d209c4028841b083a0a94039805d09da00da02ec073083617e401b405188a6009409f827b0c3e061420581690832134c0414047804a0994138841b083a01442b582a5008e0864528404788361074012827104ca01441528287006a09ec0c28a77008e2a9454f8a7b0b4a023c126886f0d122a8433f866e808f0094132813f04e20144023805d156a000c0e4841b083a0a942b5845508a21034112809700fe026a060c1c315610176143804700ba2a1c00181c908361074152856b08aa11442068225012e01fc062405d8632001c6154051806a064c039802504ca09ec138813f030a101c02e8a5100a2000c55a8ae914d62a7c54383190f4e070c3f788a910fe2b0c56e84ed0516052c11382ec80bb00d40c9802504e2011c0ed8a6b153e2c5c205840d0569014601a802504ca09ec1388047030a106420d841d00ba01444bb8a59011e179c0608648811f10641bd8057130e27a2028c185004a011c138827b04ca00d402e813f039207f40c98419011e020c0c2840b10de134c2f38d9d0492056c28180510382258a062c949018a268a04dc94f018a26a2028c45108320f1c0c08bef0cfa19fc348805100e6101c18c82db113e228445287550b6616bc0e086c90a9a2582047c185004a011c138827b04ca00d402e8971011e179c6ce899f017e2512047c035004a099413d8185008e09c402e841901070dec07b808280bb01cc20d805d0bf200dc034ca59098a2a6a02ec1c903fa21bc02681c9046203dc517404d827e01740268a5d145606ac4a7405d94b2289c0d5894a809b01cc026805d12e90136034831914420132034c87f14420a2c0e0893e80bb29540658948809b21fc15c80f70f9900d60c9802504ca09ec138813f02820d840c28453083610740f781dd03e2294430f803503ea) (ReplayFast.packedGroup 6 0xe039800281d301cc0da40e780e605f2071c0730849037e03989e081b701cc0bd40cf80e6227a065c0731141032603988a6818301cc44e40bb80e61f5205cc073114502de0398752813f01cc40c409b80e60c3a034c0731155013e03988a4800b01cc002403b813600ec027806910ca027c45b409b809e206a01dc03b1169013e01d804f116901c614c81a2809f01c445980690eb2026c0d1804e81371f5c04d807180d20004645847100e100ee01d881b00d202dc4598001002222dc07f80ba816f332401d881b1a1a01a201dc0b7017200ec06080c5855a0d2201dc03b110102de060803b016e22cc1e58880816f01a4000843f116d00ee01d806980d222ea01dc03b0097152452f403b809622bc05b80cb086e22cc1eb856d01b6256c01d871481730324459404b816e032c21b88b301fa22b43ac80c507d60e0c086804b0172312a062c0b7019610dc45980fd115a0fac1c180a7018a038a065c0211035031622d8700816f037c00088b6813710e44594069818a01a460588b280d3033c6598069016e026c45a80c91036030411f80ca813722e403480c50182026c30080db05ee0594440409b816e00bc03480c508ee256c38980a7013502de05b80df916e22cc20b80ce817b0b1415c8b6680d302f41218068817b030400580bc80d301cc06286230182037c67584d7059e0c3c03440df8182002c20b8d751161033608889990199036e060823f1169031606082390189036615c8874818b03140b888b302da3322066c3070062139412a808e818b031420b80cd12b622cc067c42d1161033640d80c10fae032e15c88750181031606281710179031606080c5017a002c45a405180160142062c0c5017a03264ad87d6818b206c0608dc3116d0306039889a8137026c1ff40bd809e22ca01ac10d02da342c05280f70069028e050830a813f027c05b4021814604e401040b7886e22ca04fc09f016d02ee21888b0816f256c3f8409f85e2206a032cd0b01de0192010c2cb0041026e0598171005e02ec0508086812f040c078812e812b01cc4f082f903d500a609f8028812304fc637408f827e09f2046c13f0561007609f801c811704fc5c04089827e0332006c13f0019020e09f878c810304fc210407f827e080a03cc13f12e501a609f831280cb04fc4aa4063827e07e2030c13f02ed017e09f8aba80bb10dc446405b84a608340ea4057827e054c5e582b080a70974089405192b61f82027c437116d01360838055025d004e09f8012804b00e40468024808b1a5437186fb02e60c7a021cba717c206c45e44033859206ca015c0f7041500a60a9814d1b0a05d2013c2c50ae50086086801f8272098200dc10901ee365200bc0f7158d003e21b88ee80071214453400188ea000400b800f003e175c08080030042063401385f304ea02dc4b9809f0ace029c00d402788ea256c00b801f0bae04042fd829318c2134c13c83ff08b60ac413d80ce8043182c05b400388ea000400b800f003e175c6c685690c6a34b4109860b095a09fc0c64001802e003c00085bf0b921ac2000c02702020004010820308ea005c007801f0bae18d4696860b0432087c05380030be6063400dc27f09b5000e6968457001e007c2eb824f0bf6090411984d119a1000600b85d7000209cc2fd4001802e1304007822f0be6000c23a8c0b004e007c08085cb0b7e006c0ad8c61099a134414984571842000410f83c707fe017c1d54001802e17cc00784c10b7e040423c80271816000c13d801b02b60a4c63084cd08b611b46bb84d30052007c2eb81ff008601140158001056200cc026853b1a7e013c5968ce911160acc3f0404f847a23aa026c10100762cb418c8b2e807701b46794033976a2d5c593811919e500ae08381031006008a00dc46d091a182c087823308b2039c01581fe8007005c007801f02020184019847d0036000c1924033802e175c2fd827300c2009c080802108a6088465d4029820219c2013c017001e007c01381e10065009e080802903f2009c2eb8787002e04040488d2d04ea25ca019c1bb0239009e080802903f2003c0e7821f004e256c01d4027801e073c2eb85fb03f6009a014c017020200a413d89728053003c01485d70bf6005c6968c610a160632014c273002d009e1108d2c8037145c2858020802f256c00d80170bea00cc00d80170bea003c00f810108ae11d4014847508b6114c00d80170bea086c00f810108da0c341848027023a24f40f082b11aee35e402d803b8102059a013c081004d00ce00f8101197634b461c832504420082014c47b045e15a415f83fe80371ae400d85d70f0e005c10d81011816078c4ad8027804e01b40e987fe804f1f9467981d280371ae42fa8237002e003c00f85d7045e13ec179832304263184268830d089a12b4605847502420f2400d80270fc21f5c3d787db19e60baa013c029004e10f440d4029887a22ba013cc6d015a194c06a401b8faa10f444d40178bea003c0fd80b7003e17d427984ed001e08bc11982210d72086c5fe811d0202008412d8952801f007c080818b030a06240138bfd005204740c1800f18160514128400f8202007c014802717fa06240c2811d0306302c0a2820b0be6005c007871716c6006c53080bd12b6061c391870f01da1d7a014c5c70435009e4ad8759087a1c3a00fc5d70202)))) (q (q (ReplayFast.packedGroup 6 0x4e003800f0012118c07b8003023e004c0128027110a026464f80791122175c0ab4025800e03dc00282990bb6043401282fd085600b40938cd6805b10d40034025801a028a009c0070012001414c8013013200e404e80270bb60434012802300ea016402a845102260f042b180c2804f019c001800711060f7c04986c50cb22dba009c007082e03dc00182fd002610b444340138bb6001c002842b086a03b2004c0f70532029c009808d057a01e408485db158e077c22a813d00120ed401f828300ad003e01380068007000c0168007001e105c6758037001e001c01a80e1018a013a01ac007001e009e20b8026801f001c01a8cb3001d009e21688dc800700b4003828701ee000c053808d012204cc0098035004e0aac140823916e500d60038033886e330a009c0f7011a04ec0538005082e0a64167801304c610a42ea85d90322064c6ca828300c203bc0a180748007001c0198003082e00d401680070126147c35d804f18e601c44af8bde8007001c21b802d050e231404986bb0d8a31cc34f895f000500ce0038033007a10dc462403d8066001c20b8035885a22fa019c00708c600b404986bb0d7a24646328033082e33ac01a861308922fcc01bc42d104100d60168033059e33ac20b800701261b1434f80f70b5a091452d80351a32208201ac5ad055a2652019c00701261aec639895f0d8a1a7c0168287006600d42d8800391e2323c6868002806b001c04986bd18ca1aec48c83df08c600b421b8613028a112404c8bf3014a209a019c00701261af463286af07be00b407b8463006616b421b861311b611145328414806700b40038c83006310dc46d402d800e026c4e7809b000e105c4e4402981f2320c133802d0052047c068402d9b0a14dc03a80a70059009e003802b01f20a1c16f813b04c6362403081071b3e003621a8074800f001c04d87de800f001c0068d0d1045003600686990d9602e40aa802711c6157415d80330062235a019cc830a6e16b42f6813e806310c44714027800e01c402785d70172003434d86e50d2e319411c8765006e23940138889055a0bd45b981330886112407b82cf011a2304171851f0c2607dc504402782be001a006c0b9001a208c01382f305ea222400385e301ee0b0c0188072804f02e40038c8f154e22240af88e2801b3434003c0b911ce08e40408065050a001c44481a505ee073441140078172001c3ef82b90472239c0328285001a02fc411811105e625bc05780b5027202042ed8765058a046415485c9004e00c407980cd011a06441078052801b1c0c18f4007807a090c01e8007119a042404080b904721d9407b810d006a365441180df015a017c03b803300ea008c006899e806703dc0848d950bb60b240bf80050856013402d80330b7e03740908131031a0a9c2ce405f815a0f4c1bf405b825613a4234403d800e23344738065050a239404080b90472013c0638da31182208c0b682dc800f020408482c90bb611ac00382c119ae17dc25980a7007a016c134812f083e020c215403d8172001c160805f0101001e05c88e7010204241648065050a239411c87651182031c00380f5025e00e401e8235048a169c04183b5011d001e05c82390102019447288e7050a23040638765000e235c04080b90472019447288e7050a23040638cd7085e04aa063c4670592176c02782e30a3e335c2fb84dd0b5a16141db861280cb020405c88e700ca208c0d28c5f111102fe11c80d880cb02043b28065025a1f7a040c8e31426020447280bf05e6037c6778822810302046528822817f02e411c88e70c4e1c3434f8cce810305542f4855d053e029c07b8080815729e4027409b887210fc47184390259022e11f82af022e055417a8b73172e10f418f8443088e1a5434b843f123231b4357815d015201ac3b280db11ce238c46680370ad203b44728d2b078e23046b1808a80d70bd411f82af063e1a5448c815d015602a434581790d36195434b86af18da10fc5b98137026a111c2218133087a2e5c0aa828701ae05ac219806b018e02fc072811d014e04145a28115013503961cd8399094e0cc46c540d781ca0b7c04c808d023a0f8403680d6823b232400088c4822b0004468856901da0f12027c115009e05b40a54115809e04e416c811d11c204540a68d7b009d053608e88e108022db41ef83d51239052e3f089df023b2d8c0274091827205b4048404f809e04720a2c4671509002622780088233176c08c414386c20d4a01dc379007505061f4803a827f0d0c01d413186d600ea095c4f50075049e1b6803a80eb01d401d407780ee00ea092c35b007504861ac803a82330444147404f92b61f840278001023101ce03c8d04809f04744ad87e10866013c08e895b0fc22094090892900e60362090c11d12b61f8420b8118823b0b3420b88d9085a238202fc0f7158e335c08482c50bb6001402f842b040a0db42bf405f955229dc18c805e823310fc474411588721f82089c419128d043e1fd803a80ff0a7c03f410587ea00ea081c4710332040621f88f081ff368c3d740f187de00ea077c0a700ad01fe3018cf880c704e4165801d04d9014e03f8a3d00c5004e07b808d0026098c22a8191009a008a020c04100a603ca020c2b702dd00460b8802f0022010400e81f281db0d5c01d40eb821a028a039c0730601) (q (ReplayFast.packedGroup 5 0x5e0098021000a045c06d4013801e004c00688c48027004c00d801708e203f43b685e308da007408682b7003e07640118297024a0cba00fc3090bc60102009c01708e203f4009401b887a001200bc021002d003e010800f002f0034413400f801e2d8416c401588662082009c009047e001408b802101b6003c4628013118a0f84004823f000a1ba432b806d087a03540d080a911a203c408a40138096112a007c0050042045c06d8005001208fc023806f087e0bac03d88d0801b10fc0024009800a10fc0644005803e00144ad8006800b11c400f8027001200140068ceb001e004a006c01f0012003400f8009000a0a6407580f7000a0a6400a400f84de003a00ac061086a01da002c033002e32d44a6800502521bbc29b8407002e0424013801b04b200a400a8024805301541b4842a804b11c42f185e5053613f414080950085006e07c85d10dde005c00d8029001a018200dc2c30055005e238802700060172004c471003e009c001800900ba10b456480308013007c004801708c211c401280268013007c004801788e233ac00b80128013007c00d8471004e000c0048882804f11c40748417085a032a00fc027003e013c05d847116c6014464587af0fce1f640008148803f1c3c013801f00221eba00fc027006a1f9405d8471003e1f6407e87e300021f9c01b851f08ce08fc1f0803d0c020be42ed89eb0089009e6278006803f007c0168038803f007c01383eb08ee02ec0b881e68073009c0a0847502820e0c07683c1000e00e401d8215074d00e609f89c8804f009c01f8047007225043ee403f803e1f9c3ed854f01760f4401f8007047e0ecc2718582807f1f6c00f87e70176029c01f4027804e1f7401c842f008f041423a4039885a001a013c13f0876069a00fc027003e00043f184310fba10ec09f4027803e00043f189410d59007e05d80030f9a178c00f8007086e1f8c3878309004e036c15b401f803e011c003401f817608fc09c870f08e20f9c00187cd02c202a401c87e508c60434465809905be03ec00f403982c204e4301807f011a3454111827b00f900d605d80390fce00d43ec82d5014e1f6c01fc02f01fd00d605d80390fce00d43f18b630f5e317c01ec1a50f9900d601c87e7006a11c438780fd0f5e00bc0b880a1013a021c05488f500c61f6a01cc47100022d8c0448194806f02ec11f87e702b200d638780bb05e60be402487ae804f0b1408c816f01b60072009c09f0006204a007c007001e002423180250026135c0a78099004d009616780f70532000c5638d95012e10a408382630146064403c8023004a02cc44240258006001c64f81571121) (ReplayFast.packedGroup 4 0xa1c00280e7013600340018c8b14da005c06080cf015a0212006c003003e0012001c009001a001420b801500222d8c0014011801a02dc04f80130022001a006c005001a026a007c41701950036027800502aa0a1c004800101ce01ac034828d019e006c078847480172d8c04d4009801a003c004800b0eda2234001801d0032209a00ec009001e223400e8009000a003c446801f800610f400b401d809e000c238808b0009003e00e800b14f2341c027800f11dd007600580ab0016341c0078005003e00744638829087203f200fc00b0026001c6458089009e008c007c00f00150076010800b8016002200bc10f08e9002e00b8013000e007c005804f047e008c006876d003a04e40b8802f00920b7408d809901420bcc462822b07c202a406986530c56018c4684023800a10fc477401f8202001200bc0170026001a00bc009002e013c002811716c6322c0058102802f0024006801711e2007c00ec01d104d007e00281710135007605f8004802f005c00e80c9013e01a416e80c105d2147c0678139016e0adc11d810b01960bcc0a3401d801a001411f80170eda0fc441388f105ee04e416e82b7111a231408681111a42058c05888d0802f0014004866b017e23c2009c4390009003e2b6800f0026001c21b88c507ba005c5b681230801))) (q (ReplayFast.packedGroup 2 0x742007c00d01e2002400580c100220cec0074011800a01b4006811701e225fc598400d87920024000800500da033c00d810f009e038c11e871516c6027a005c00500da004c0038c8b009e08f4053802f013e002c08283eb05d6033a005c01308ea001a001c0050016002400280030002026a001c00d013e) (q (ReplayFast.packedGroup 1 0x4c0038001001e221c00681710179003e2198004801b237c43a88208017001404d8475000a045c0068a6d01e2013c4bf84e314ae0024005800f082e) (ReplayFast.packedGroup 0 0x58239000a0ae40018009082e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20269 : (runProg 6 (evenMask 217) (s20269,get4 s20269 0) p20269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h44 h64 h78 h84 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u47 := (R u44 (R u43 Z2211 43) 44)
  have u35 := (R u44 (R u43 Z2212 43) 44)
  have u59 := (R u44 (R u43 Z2213 43) 44)
  have u11 := (R u44 (R u43 Z2214 43) 44)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5039,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1146,Z6312,Z1146,Z1146⟩,(R Z2099 u72 72),(R u45 Z3108 45)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5654 u29 29) u93 93),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1356 90),Z6506,(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u49 Z2502 49),Z3524⟩,⟨⟨(R u90 Z505 90),Z5768,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1606 87),Z6739,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2680 u84 84),Z3877⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6074,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),Z7438,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2864 u64 64),Z4580⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5262 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1189 87),Z6354,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2236 107),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u78 Z290 78),(R (R Z5711 u29 29) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1408,Z6558,Z1408,Z1408⟩,(R u49 Z2525 49),Z3620⟩,⟨⟨Z597,Z5830,Z597,Z597⟩,⟨(R (R Z1651 u16 16) u64 64),Z6818,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R Z2756 u22 22),Z4208⟩,⟨⟨(R u20 Z990 20),Z6124,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1982,(R (R Z7530 u64 64) u128 128),Z1982,Z1982⟩,(R Z2892 u128 128),Z4706⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5443 u22 22) u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1229 87),Z6394,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u45 Z2299 45),Z3324⟩,⟨⟨(R u8 Z356 8),(R (R Z5727 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1440 90),Z6612,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2557 113),Z3762⟩,⟨⟨(R u109 Z659 109),Z5976,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R (R Z6981 u64 64) u128 128),Z1756,Z1756⟩,Z2782,(R (R (R Z4328 u22 22) u29 29) u93 93)⟩,⟨⟨(R u20 Z1006 20),Z6180,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2044,(R (R Z7684 u64 64) u128 128),Z2044,Z2044⟩,(R u90 Z2979 90),(R Z4957 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1338 90),Z6464,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u45 Z2331 45),Z3420⟩,⟨⟨(R u65 Z440 65),(R (R Z5743 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6680,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u20 Z2646 20),Z3825⟩,⟨⟨Z756,Z6018,Z756,Z756⟩,⟨Z1837,(R Z7335 u16 16),Z1837,Z1837⟩,(R u87 Z2822 87),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨Z1125,(R Z6240 u16 16),Z1125,Z1125⟩,⟨(R u8 Z2065 8),(R (R Z7811 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u107 Z3042 107),(R (R Z5008 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5050,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1177 87),Z6320,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3143 109)⟩,⟨⟨(R u1 Z200 1),(R (R Z5658 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,Z6526,Z1361,Z1361⟩,(R u113 Z2508 113),Z3559⟩,⟨⟨(R u107 Z548 107),Z5779,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1616 87),Z6759,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2694 49),Z3884⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6086,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z7463,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2869,Z4608⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5266 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1193 87),Z6364,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2240 107),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z300,(R (R Z5715 u29 29) u93 93),Z300,Z300⟩,⟨Z1412,(R (R Z6566 u64 64) u128 128),Z1412,Z1412⟩,(R u49 Z2529 49),Z3639⟩,⟨⟨Z608,Z5859,Z608,Z608⟩,⟨(R Z1673 u128 128),Z6834,(R Z1673 u128 128),(R Z1673 u128 128)⟩,Z2764,Z4216⟩,⟨⟨(R u20 Z994 20),Z6134,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1993 u110 110),Z7547,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u113 Z2934 113),Z4720⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5450 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6404,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u45 Z2311 45),Z3337⟩,⟨⟨(R u8 Z363 8),(R (R Z5731 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1449,(R (R Z6628 u64 64) u128 128),Z1449,Z1449⟩,(R u49 Z2579 49),Z3769⟩,⟨⟨(R u78 Z711 78),Z5986,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1772,(R Z7057 u16 16),Z1772,Z1772⟩,Z2787,(R (R Z4472 u29 29) u93 93)⟩,⟨⟨Z1042,Z6196,Z1042,Z1042⟩,⟨Z2049,(R (R Z7747 u64 64) u128 128),Z2049,Z2049⟩,(R u90 Z2987 90),(R Z4961 u22 22)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z5482 u22 22),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u90 Z1343 90),Z6476,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3464⟩,⟨⟨(R Z483 u26 26),(R (R Z5747 u29 29) u93 93),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u78 Z1561 78),Z6694,(R u78 Z1561 78),(R u78 Z1561 78)⟩,Z2659,Z3831⟩,⟨⟨Z775,(R (R Z6028 u64 64) u128 128),Z775,Z775⟩,⟨Z1867,(R Z7362 u16 16),Z1867,Z1867⟩,(R u87 Z2833 87),(R (R Z4538 u29 29) u93 93)⟩,⟨⟨Z1130,(R Z6254 u16 16),Z1130,Z1130⟩,⟨Z2076,(R (R Z7832 u64 64) u128 128),Z2076,Z2076⟩,Z3052,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5221 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1181 87),Z6334,(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2201,Z3176⟩,⟨⟨(R u65 Z226 65),(R (R Z5662 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,Z6536,Z1392,Z1392⟩,(R u113 Z2513 113),Z3602⟩,⟨⟨(R u107 Z557 107),Z5788,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,(R (R Z6792 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2714 113),(R (R Z4080 u29 29) u93 93)⟩,⟨⟨(R u90 Z926 90),Z6102,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1956,Z7494,Z1956,Z1956⟩,Z2876,Z4630⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5270,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1197 87),Z6374,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u44 (R u43 Z2245 43) 44),(R Z3260 u128 128)⟩,⟨⟨Z341,(R (R Z5719 u29 29) u93 93),Z341,Z341⟩,⟨Z1420,Z6582,Z1420,Z1420⟩,(R u113 Z2549 113),Z3677⟩,⟨⟨(R Z617 u108 108),Z5954,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6868 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2773,Z4238⟩,⟨⟨(R u20 Z998 20),Z6152,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2006,Z7638,Z2006,Z2006⟩,Z2958,Z4927⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z6446 u64 64) u128 128),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u109 Z2322 109),Z3380⟩,⟨⟨(R u8 Z372 8),(R (R Z5735 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1458,Z6638,Z1458,Z1458⟩,(R u113 Z2604 113),Z3799⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z5996,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1780,(R (R Z7162 u64 64) u128 128),Z1780,Z1780⟩,(R Z2809 u23 23),Z4512⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z6206,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2055,(R (R Z7775 u64 64) u128 128),Z2055,Z2055⟩,(R u90 Z2992 90),Z4997⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z5490 u22 22),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u90 Z1347 90),Z6484,(R u90 Z1347 90),(R u90 Z1347 90)⟩,Z2435,Z3493⟩,⟨⟨(R u90 Z488 90),(R (R Z5751 u29 29) u93 93),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u78 Z1565 78),(R (R Z6708 u64 64) u128 128),(R u78 Z1565 78),(R u78 Z1565 78)⟩,Z2666,Z3860⟩,⟨⟨(R u78 Z807 78),Z6054,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1876,Z7400,Z1876,Z1876⟩,Z2843,(R (R Z4546 u29 29) u93 93)⟩,⟨⟨Z1134,(R Z6264 u16 16),Z1134,Z1134⟩,Z2081,Z3087,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5258 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1185 87),Z6344,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2232 107),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z247,Z5705,Z247,Z247⟩,⟨Z1397,Z6546,Z1397,Z1397⟩,(R u113 Z2520 113),Z3616⟩,⟨⟨Z579,Z5798,Z579,Z579⟩,⟨Z1636,Z6801,Z1636,Z1636⟩,Z2731,Z4100⟩,⟨⟨(R u87 Z979 87),Z6112,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1965,Z7512,Z1965,Z1965⟩,Z2885,Z4696⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5280,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z6384,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,(R u44 (R u43 Z2249 43) 44),Z3317⟩,⟨⟨(R u87 Z345 87),(R (R Z5723 u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u20 Z1430 20),Z6594,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5966 u16 16),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,(R (R Z6883 u64 64) u128 128),Z1731,Z1731⟩,Z2778,Z4246⟩,⟨⟨(R u20 Z1002 20),(R (R Z6168 u64 64) u128 128),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z2021 u35 35) u47 47),Z7662,(R (R Z2021 u35 35) u47 47),(R (R Z2021 u35 35) u47 47)⟩,(R Z2972 u26 26),Z4934⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1334 90),Z6454,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u109 Z2326 109),Z3399⟩,⟨⟨Z406,(R (R Z5739 u29 29) u93 93),Z406,Z406⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z6666,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u113 Z2617 113),Z3817⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z6010,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,⟨(R u107 Z1818 107),(R (R Z7256 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2817 87),(R (R Z4518 u29 29) u93 93)⟩,⟨⟨(R u87 Z1084 87),Z6218,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2061,(R (R Z7793 u64 64) u128 128),Z2061,Z2061⟩,(R u107 Z3033 107),(R (R Z5004 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5499 u22 22),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1351 90),(R (R Z6492 u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3517⟩,⟨⟨(R u78 Z498 78),Z5762,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1582,(R (R Z6730 u64 64) u128 128),Z1582,Z1582⟩,(R Z2676 u84 84),Z3868⟩,⟨⟨(R u78 Z819 78),Z6064,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1885 u108 108),Z7423,(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2853,Z4570⟩,⟨⟨Z1142,Z6294,Z1142,Z1142⟩,Z2089,(R Z3102 u108 108),Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1147,Z6314,Z1147,Z1147⟩,(R Z2100 u72 72),(R u109 Z3134 109)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5655 u29 29) u93 93),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1358 90),Z6514,(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u49 Z2505 49),Z3525⟩,⟨⟨(R u107 Z542 107),Z5769,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1607 87),Z6743,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2681,Z3880⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6078,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),Z7439,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2865 u64 64),Z4588⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5263 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),Z6356,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2237 107),Z3211⟩,⟨⟨(R u78 Z291 78),(R (R Z5712 u29 29) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1409,Z6560,Z1409,Z1409⟩,(R u49 Z2526 49),Z3632⟩,⟨⟨Z599,Z5838,Z599,Z599⟩,⟨Z1656,Z6819,Z1656,Z1656⟩,(R Z2757 u22 22),(R (R Z4210 u29 29) u93 93)⟩,⟨⟨(R u20 Z991 20),Z6126,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1985,Z7534,Z1985,Z1985⟩,Z2893,Z4708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5445 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1231 87),Z6396,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2301 45),Z3325⟩,⟨⟨(R u8 Z357 8),(R (R Z5728 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1442 90),Z6614,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u78 Z699 78),Z5980,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1768,(R (R Z7008 u64 64) u128 128),Z1768,Z1768⟩,Z2783,(R Z4334 u22 22)⟩,⟨⟨(R u20 Z1007 20),Z6186,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2046,(R (R Z7704 u64 64) u128 128),Z2046,Z2046⟩,Z2983,(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5473 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1340 90),Z6466,(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u45 Z2332 45),Z3432⟩,⟨⟨Z455,(R (R Z5744 u29 29) u93 93),Z455,Z455⟩,⟨(R u90 Z1558 90),Z6682,(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u20 Z2647 20),Z3826⟩,⟨⟨Z772,Z6022,Z772,Z772⟩,⟨Z1850,(R Z7353 u16 16),Z1850,Z1850⟩,(R u87 Z2823 87),(R (R Z4532 u29 29) u93 93)⟩,⟨⟨Z1126,(R Z6244 u16 16),Z1126,Z1126⟩,⟨(R u8 Z2067 8),(R (R Z7814 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u107 Z3044 107),(R (R Z5009 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5055,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1178 87),Z6322,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3145 109)⟩,⟨⟨(R u1 Z206 1),(R (R Z5659 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R (R Z6530 u64 64) u128 128),Z1362,Z1362⟩,(R u113 Z2509 113),Z3572⟩,⟨⟨(R u107 Z551 107),Z5780,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,Z6780,Z1617,Z1617⟩,(R u113 Z2708 113),Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6094,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R (R Z7467 u64 64) u128 128),Z1939,Z1939⟩,Z2870,Z4612⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5267 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1194 87),Z6366,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R u107 Z2241 107) u108 108),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u8 Z305 8),(R (R Z5716 u29 29) u93 93),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1413,(R (R Z6568 u64 64) u128 128),Z1413,Z1413⟩,(R u49 Z2530 49),Z3641⟩,⟨⟨(R Z613 u108 108),Z5863,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1675 u128 128),Z6843,(R Z1675 u128 128),(R Z1675 u128 128)⟩,Z2769,Z4220⟩,⟨⟨(R u20 Z995 20),Z6140,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1994 u110 110),Z7573,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2942,Z4724⟩⟩,⟨⟨⟨Z87,(R Z5451 u22 22),Z87,Z87⟩,⟨(R (R Z1275 u26 26) u29 29),Z6412,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u109 Z2319 109),Z3372⟩,⟨⟨(R u8 Z365 8),(R (R Z5732 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1451 90),Z6630,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R u78 Z714 78),Z5990,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1775,(R (R Z7081 u64 64) u128 128),Z1775,Z1775⟩,Z2792,Z4476⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z6198,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2050,(R (R Z7753 u64 64) u128 128),Z2050,Z2050⟩,(R u90 Z2988 90),(R Z4962 u22 22)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5483 u22 22),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1344 90),Z6478,(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3465⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5748 u29 29) u93 93),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z6698 u64 64) u128 128),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2660,Z3845⟩,⟨⟨Z776,Z6044,Z776,Z776⟩,⟨Z1870,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1870,Z1870⟩,Z2834,(R (R Z4540 u29 29) u93 93)⟩,⟨⟨Z1131,(R Z6256 u16 16),Z1131,Z1131⟩,⟨Z2077,(R (R Z7848 u64 64) u128 128),Z2077,Z2077⟩,Z3067,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5247 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1182 87),Z6336,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R (R Z2202 u108 108) u110 110),(R Z3179 u64 64)⟩,⟨⟨(R u65 Z227 65),Z5667,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,Z6540,Z1393,Z1393⟩,(R u113 Z2514 113),Z3613⟩,⟨⟨(R u107 Z558 107),Z5789,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,Z6794,Z1626,Z1626⟩,(R u113 Z2718 113),Z4086⟩,⟨⟨(R u90 Z927 90),(R Z6106 u16 16),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1959,Z7496,Z1959,Z1959⟩,Z2878,Z4632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1198 87),Z6376,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u44 (R u43 Z2246 43) 44),(R Z3261 u128 128)⟩,⟨⟨(R u87 Z342 87),(R (R Z5720 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u20 Z1421 20),Z6584,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2550 113),Z3680⟩,⟨⟨Z618,Z5956,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6873 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2775,Z4240⟩,⟨⟨(R u20 Z999 20),Z6158,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z2017 u35 35) u47 47),Z7647,(R (R Z2017 u35 35) u47 47),(R (R Z2017 u35 35) u47 47)⟩,Z2963,Z4928⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5456 u22 22) u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1283 90),(R (R Z6448 u64 64) u128 128),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u109 Z2323 109),Z3392⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5736 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1464 u84 84),Z6646,(R Z1464 u84 84),(R Z1464 u84 84)⟩,(R u113 Z2605 113),Z3810⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z5998,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1781,(R (R Z7166 u64 64) u128 128),Z1781,Z1781⟩,(R Z2810 u23 23),(R (R Z4514 u29 29) u93 93)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z6210,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u8 Z2056 8),(R (R Z7781 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2993,Z4999⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5491 u22 22),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u90 Z1348 90),Z6486,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3495⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5752 u29 29) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1572,(R (R Z6710 u64 64) u128 128),Z1572,Z1572⟩,Z2668,Z3861⟩,⟨⟨Z809,Z6056,Z809,Z809⟩,⟨Z1879,Z7406,Z1879,Z1879⟩,Z2844,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨Z1137,(R Z6266 u16 16),Z1137,Z1137⟩,Z2083,Z3093,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5259 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1186 87),(R (R Z6346 u64 64) u128 128),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2233 107),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5708 u29 29) u93 93),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1399,Z6550,Z1399,Z1399⟩,(R u113 Z2521 113),Z3617⟩,⟨⟨(R (R Z586 u11 11) u16 16),Z5818,(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6805 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2734,Z4112⟩,⟨⟨(R u87 Z980 87),Z6114,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1967,Z7516,Z1967,Z1967⟩,(R Z2888 u128 128),Z4698⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5287,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1219 20),Z6386,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u44 (R u43 Z2250 43) 44),Z3318⟩,⟨⟨(R u87 Z346 87),(R (R Z5724 u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u20 Z1431 20),(R (R Z6598 u64 64) u128 128),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5970,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,Z6892,Z1742,Z1742⟩,Z2779,Z4248⟩,⟨⟨(R u20 Z1003 20),(R Z6170 u16 16),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2025,(R (R Z7666 u64 64) u128 128),Z2025,Z2025⟩,Z2973,Z4936⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1335 90),Z6456,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u109 Z2327 109),Z3412⟩,⟨⟨(R u1 Z414 1),(R (R Z5740 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z6670 u64 64) u128 128),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,Z2626,Z3818⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6012,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1819 107),(R (R Z7264 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2818,(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R Z1093 u93 93),Z6222,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u8 Z2062 8),(R (R Z7795 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u107 Z3035 107),(R (R Z5005 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5500 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1353 90),Z6494,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2491 49),Z3519⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5763,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1591,Z6733,Z1591,Z1591⟩,(R Z2677 u84 84),Z3873⟩,⟨⟨(R Z828 u72 72),Z6066,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1887 u108 108),Z7426,(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2856,Z4572⟩,⟨⟨Z1143,Z6296,Z1143,Z1143⟩,Z2092,(R (R Z3103 u108 108) u128 128),Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5044,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1175 87),Z6316,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R Z2101 u72 72),(R u109 Z3137 109)⟩,⟨⟨Z194,(R (R Z5656 u29 29) u93 93),Z194,Z194⟩,⟨(R u90 Z1359 90),Z6516,(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u113 Z2506 113),Z3553⟩,⟨⟨(R u107 Z545 107),Z5770,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1608,(R (R Z6747 u64 64) u128 128),Z1608,Z1608⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6082,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z7452 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2866 u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5264 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1191 87),Z6358,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2238 107),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u78 Z293 78),(R (R Z5713 u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,Z6562,Z1410,Z1410⟩,(R u49 Z2527 49),Z3635⟩,⟨⟨Z602,Z5843,Z602,Z602⟩,⟨Z1657,Z6824,Z1657,Z1657⟩,(R Z2759 u22 22),(R (R Z4212 u29 29) u93 93)⟩,⟨⟨(R u20 Z992 20),Z6130,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1988,(R (R Z7538 u64 64) u128 128),Z1988,Z1988⟩,(R u49 Z2902 49),Z4712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5446 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1236 87),(R (R Z6398 u64 64) u128 128),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u45 Z2309 45),Z3327⟩,⟨⟨(R u8 Z359 8),(R (R Z5729 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1443 90),Z6620,(R u90 Z1443 90),(R u90 Z1443 90)⟩,Z2575,Z3764⟩,⟨⟨(R u78 Z708 78),Z5982,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1769,Z7010,Z1769,Z1769⟩,Z2784,(R Z4336 u22 22)⟩,⟨⟨(R u20 Z1008 20),Z6188,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2047,Z7718,Z2047,Z2047⟩,Z2984,(R Z4959 u22 22)⟩⟩,⟨⟨⟨Z139,(R Z5478 u22 22),Z139,Z139⟩,⟨(R u90 Z1341 90),Z6468,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 Z2335 45),Z3434⟩,⟨⟨Z459,(R (R Z5745 u29 29) u93 93),Z459,Z459⟩,⟨(R u78 Z1559 78),Z6684,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u20 Z2648 20),Z3829⟩,⟨⟨Z773,Z6024,Z773,Z773⟩,⟨Z1853,(R Z7354 u16 16),Z1853,Z1853⟩,(R u87 Z2828 87),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨Z1127,(R Z6246 u16 16),Z1127,Z1127⟩,⟨(R u8 Z2068 8),(R (R Z7816 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u107 Z3045 107),(R (R Z5010 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1179 87),Z6330,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3153 u93 93)⟩,⟨⟨(R u65 Z221 65),(R (R Z5660 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R (R Z6532 u64 64) u128 128),Z1371,Z1371⟩,(R u113 Z2511 113),Z3598⟩,⟨⟨(R u107 Z554 107),Z5781,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1618 87),Z6781,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2712 113),Z3886⟩,⟨⟨Z883,(R (R Z6098 u64 64) u128 128),Z883,Z883⟩,⟨Z1943,(R (R Z7482 u64 64) u128 128),Z1943,Z1943⟩,Z2872,Z4616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1195 87),Z6368,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u44 (R u43 Z2243 43) 44),Z3252⟩,⟨⟨(R u8 Z309 8),(R (R Z5717 u29 29) u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u20 Z1418 20),Z6574,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2531 49),Z3671⟩,⟨⟨(R Z614 u108 108),Z5864,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1676 u128 128),(R (R Z6847 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,Z2770,Z4234⟩,⟨⟨(R u20 Z996 20),Z6142,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1995 u110 110),(R (R Z7604 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2946,(R Z4922 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z5453 u22 22),Z88,Z88⟩,⟨(R (R Z1276 u26 26) u29 29),Z6420,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u109 Z2320 109),Z3375⟩,⟨⟨(R u8 Z366 8),(R (R Z5733 u29 29) u93 93),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1452 90),Z6632,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u113 Z2602 113),Z3774⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z5992,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1778,(R (R Z7117 u64 64) u128 128),Z1778,Z1778⟩,Z2793,Z4496⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z6202,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2052,(R (R Z7768 u64 64) u128 128),Z2052,Z2052⟩,(R u90 Z2990 90),(R (R Z4991 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R Z5484 u22 22),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u90 Z1345 90),Z6480,(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u109 (R u107 Z2420 107) 109),Z3488⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5749 u29 29) u93 93),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1563 90),(R (R Z6700 u64 64) u128 128),(R u90 Z1563 90),(R u90 Z1563 90)⟩,Z2662,Z3847⟩,⟨⟨(R u78 Z804 78),Z6046,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1873,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1873,Z1873⟩,Z2840,(R (R Z4542 u29 29) u93 93)⟩,⟨⟨Z1132,(R Z6258 u16 16),Z1132,Z1132⟩,⟨Z2078,(R (R Z7851 u64 64) u128 128),Z2078,Z2078⟩,(R (R Z3074 u59 59) u64 64),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1183 87),Z6338,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R (R Z2203 u108 108) u110 110),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z231 65),Z5669,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1394,Z6542,Z1394,Z1394⟩,(R u113 Z2516 113),Z3614⟩,⟨⟨Z559,Z5791,Z559,Z559⟩,⟨Z1627,Z6795,Z1627,Z1627⟩,(R u113 Z2719 113),Z4094⟩,⟨⟨(R Z932 u84 84),(R Z6108 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1962,Z7502,Z1962,Z1962⟩,Z2879,Z4676⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1200 87),Z6378,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u44 (R u43 Z2247 43) 44),(R Z3262 u128 128)⟩,⟨⟨(R u87 Z343 87),(R (R Z5721 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u20 Z1422 20),Z6586,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u113 Z2551 113),Z3684⟩,⟨⟨(R u45 Z631 45),Z5958,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6877 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2776,Z4242⟩,⟨⟨(R u20 Z1000 20),Z6162,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z2018 u35 35) u47 47),(R (R Z7651 u64 64) u128 128),(R (R Z2018 u35 35) u47 47),(R (R Z2018 u35 35) u47 47)⟩,(R Z2968 u26 26),Z4932⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1284 90),Z6450,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u109 Z2324 109),Z3395⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5737 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1519,Z6658,Z1519,Z1519⟩,(R u113 Z2614 113),Z3813⟩,⟨⟨Z724,Z6000,Z724,Z724⟩,⟨Z1782,Z7190,Z1782,Z1782⟩,Z2815,(R (R Z4515 u29 29) u93 93)⟩,⟨⟨(R u87 Z1071 87),Z6214,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u8 Z2058 8),(R (R Z7786 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u107 Z3028 107),(R (R Z5002 u29 29) u93 93)⟩⟩,⟨⟨⟨Z176,(R Z5493 u22 22),Z176,Z176⟩,⟨(R u90 Z1349 90),Z6488,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3496⟩,⟨⟨(R u78 Z496 78),Z5756,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,(R (R Z6712 u64 64) u128 128),Z1578,Z1578⟩,Z2671,Z3864⟩,⟨⟨(R u78 Z815 78),Z6058,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1882,(R (R Z7410 u64 64) u128 128),Z1882,Z1882⟩,Z2847,(R (R Z4552 u29 29) u93 93)⟩,⟨⟨Z1139,(R Z6286 u16 16),Z1139,Z1139⟩,Z2086,(R (R Z3099 u108 108) u128 128),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5260 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1187 87),(R (R Z6348 u64 64) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2234 107),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u78 Z281 78),(R (R Z5709 u29 29) u93 93),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1401,Z6552,Z1401,Z1401⟩,(R u49 Z2523 49),Z3618⟩,⟨⟨Z593,Z5819,Z593,Z593⟩,⟨(R (R Z1649 u16 16) u64 64),Z6806,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2736,Z4116⟩,⟨⟨(R u87 Z981 87),Z6116,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1973,Z7517,Z1973,Z1973⟩,Z2889,Z4700⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5304,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z6388,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,(R u44 (R u43 Z2251 43) 44),Z3321⟩,⟨⟨(R Z348 u72 72),(R (R Z5725 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1432,(R (R Z6600 u64 64) u128 128),Z1432,Z1432⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5972,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1754,(R (R Z6900 u64 64) u128 128),Z1754,Z1754⟩,Z2780,Z4252⟩,⟨⟨(R u20 Z1004 20),Z6174,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2032,(R (R Z7672 u64 64) u128 128),Z2032,Z2032⟩,Z2975,(R Z4954 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5461 u22 22) u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1336 90),Z6458,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R (R u109 Z2328 109) u110 110),Z3415⟩,⟨⟨(R u1 Z423 1),(R (R Z5741 u29 29) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6674,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,Z2628,Z3820⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z6014,(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,⟨(R u107 Z1827 107),(R Z7333 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2820 87),(R (R Z4524 u29 29) u93 93)⟩,⟨⟨Z1122,Z6226,Z1122,Z1122⟩,⟨Z2063,(R (R Z7796 u64 64) u128 128),Z2063,Z2063⟩,(R u107 Z3037 107),(R (R Z5006 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5503 u22 22),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1354 90),Z6496,(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u49 Z2492 49),Z3521⟩,⟨⟨(R u78 Z503 78),Z5764,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u87 Z1603 87),Z6734,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2678 u84 84),Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6070,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1888 u108 108),Z7427,(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2859,Z4576⟩,⟨⟨Z1144,Z6304,Z1144,Z1144⟩,(R Z2097 u72 72),(R (R Z3104 u108 108) u128 128),Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1176 87),Z6318,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3139 109)⟩,⟨⟨(R u1 Z195 1),(R (R Z5657 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z6518,Z1360,Z1360⟩,(R u113 Z2507 113),Z3557⟩,⟨⟨(R u107 Z547 107),Z5775,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1615 87),Z6752,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6084,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),(R (R Z7460 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2867,Z4604⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5265 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1192 87),Z6362,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2239 107),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z296 u72 72),(R (R Z5714 u29 29) u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,Z6564,Z1411,Z1411⟩,(R u49 Z2528 49),Z3637⟩,⟨⟨Z605,Z5854,Z605,Z605⟩,⟨Z1668,(R (R Z6828 u64 64) u128 128),Z1668,Z1668⟩,Z2763,Z4214⟩,⟨⟨(R u20 Z993 20),Z6132,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1991 u110 110),(R (R Z7545 u64 64) u128 128),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u113 Z2928 113),Z4716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5447 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,(R (R Z6400 u64 64) u128 128),Z1242,Z1242⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨(R u8 Z360 8),(R (R Z5730 u29 29) u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1446,Z6624,Z1446,Z1446⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R u78 Z709 78),Z5984,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1771,(R Z7054 u16 16),Z1771,Z1771⟩,Z2786,(R (R Z4470 u29 29) u93 93)⟩,⟨⟨(R u20 Z1009 20),Z6194,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2048,(R (R Z7740 u64 64) u128 128),Z2048,Z2048⟩,(R u90 Z2985 90),(R Z4960 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z5480 u22 22),Z141,Z141⟩,⟨(R u90 Z1342 90),Z6470,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u45 Z2337 45),Z3460⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5746 u29 29) u93 93),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1560,(R (R Z6688 u64 64) u128 128),Z1560,Z1560⟩,Z2649,Z3830⟩,⟨⟨Z774,(R (R Z6026 u64 64) u128 128),Z774,Z774⟩,⟨Z1866,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1866,Z1866⟩,(R u87 Z2831 87),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨Z1128,(R Z6248 u16 16),Z1128,Z1128⟩,⟨(R u8 Z2069 8),(R (R Z7822 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3047,(R (R Z5011 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5217 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1180 87),Z6332,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2175,Z3158⟩,⟨⟨(R u65 Z225 65),(R (R Z5661 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1382 u59 59),Z6534,(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u113 Z2512 113),Z3601⟩,⟨⟨(R u107 Z556 107),Z5782,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u93 93),Z6790,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2713 113),(R (R Z4078 u29 29) u93 93)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z6100 u64 64) u128 128),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1955,Z7492,Z1955,Z1955⟩,Z2873,Z4620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5269,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1196 87),Z6372,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u44 (R u43 Z2244 43) 44),(R Z3258 u128 128)⟩,⟨⟨(R u87 Z340 87),(R (R Z5718 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1419,Z6578,Z1419,Z1419⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨(R Z615 u108 108),Z5866,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1677 u128 128),(R (R Z6855 u64 64) u128 128),(R Z1677 u128 128),(R Z1677 u128 128)⟩,Z2771,Z4236⟩,⟨⟨(R u20 Z997 20),Z6150,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1996,(R (R Z7611 u64 64) u128 128),Z1996,Z1996⟩,Z2952,(R (R Z4926 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5454 u22 22) u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1278 u26 26),Z6432,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2321 109),Z3378⟩,⟨⟨(R u8 Z369 8),(R (R Z5734 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1455 90),Z6634,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u113 Z2603 113),Z3795⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z5994,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1779,(R (R Z7144 u64 64) u128 128),Z1779,Z1779⟩,Z2795,Z4504⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6204,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u8 Z2053 8),Z7771,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u90 Z2991 90),Z4992⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5485 u22 22),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1346 90),Z6482,(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u109 (R u107 Z2421 107) 109),Z3491⟩,⟨⟨(R u78 Z486 78),(R (R Z5750 u29 29) u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6702,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,Z2665,Z3854⟩,⟨⟨(R u78 Z806 78),Z6048,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1875,Z7398,Z1875,Z1875⟩,Z2841,(R (R Z4544 u29 29) u93 93)⟩,⟨⟨Z1133,(R Z6260 u16 16),Z1133,Z1133⟩,Z2080,Z3082,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5253,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1184 87),Z6342,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R (R Z2204 u108 108) u110 110),(R Z3182 u64 64)⟩,⟨⟨Z244,Z5701,Z244,Z244⟩,⟨Z1395,Z6544,Z1395,Z1395⟩,(R u113 Z2518 113),Z3615⟩,⟨⟨Z565,Z5792,Z565,Z565⟩,⟨Z1630,Z6796,Z1630,Z1630⟩,(R u113 Z2720 113),Z4096⟩,⟨⟨(R Z962 u23 23),Z6110,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1964,Z7507,Z1964,Z1964⟩,Z2882,Z4680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,Z6382,Z1201,Z1201⟩,(R u44 (R u43 Z2248 43) 44),Z3263⟩,⟨⟨Z344,(R (R Z5722 u29 29) u93 93),Z344,Z344⟩,⟨Z1423,Z6590,Z1423,Z1423⟩,(R u113 Z2552 113),Z3686⟩,⟨⟨(R u45 Z633 45),Z5962,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6880 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2777,Z4244⟩,⟨⟨(R u20 Z1001 20),(R (R Z6166 u64 64) u128 128),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z2020 u47 47),(R (R Z7659 u64 64) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R Z2970 u26 26),Z4933⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1306 u93 93),Z6452,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u109 Z2325 109),Z3397⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5738 u29 29) u93 93),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z6662,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2616 113),Z3816⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z6002,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,⟨(R u107 Z1815 107),(R (R Z7237 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2816,(R (R Z4516 u29 29) u93 93)⟩,⟨⟨(R u87 Z1072 87),Z6216,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u8 Z2059 8),(R (R Z7790 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u107 Z3031 107),(R (R Z5003 u29 29) u93 93)⟩⟩,⟨⟨⟨Z182,(R Z5494 u22 22),Z182,Z182⟩,⟨(R u90 Z1350 90),(R (R Z6490 u64 64) u128 128),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R (R Z2483 u108 108) u110 110),Z3501⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5757,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1579,Z6722,Z1579,Z1579⟩,Z2675,Z3866⟩,⟨⟨(R u78 Z816 78),Z6062,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1884 u108 108),Z7411,(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2852,Z4568⟩,⟨⟨Z1140,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1140,Z1140⟩,Z2087,(R (R Z3101 u108 108) u128 128),Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5261 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1188 87),Z6352,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2235 107),(R Z3209 u110 110)⟩,⟨⟨(R u78 Z282 78),(R (R Z5710 u29 29) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1407,Z6554,Z1407,Z1407⟩,(R u49 Z2524 49),Z3619⟩,⟨⟨Z596,Z5828,Z596,Z596⟩,⟨(R (R Z1650 u16 16) u64 64),Z6813,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2748,Z4120⟩,⟨⟨(R Z986 u84 84),Z6122,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1981,Z7526,Z1981,Z1981⟩,(R Z2890 u128 128),Z4704⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5311,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1221 8),Z6390,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u44 (R u43 Z2252 43) 44),Z3322⟩,⟨⟨(R u8 Z354 8),(R (R Z5726 u29 29) u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 Z1433 20),Z6604,(R u20 Z1433 20),(R u20 Z1433 20)⟩,(R u113 Z2556 113),Z3761⟩,⟨⟨(R u109 Z657 109),Z5974,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,Z2781,(R (R (R Z4326 u22 22) u29 29) u93 93)⟩,⟨⟨(R u20 Z1005 20),Z6178,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2043,(R (R Z7681 u64 64) u128 128),Z2043,Z2043⟩,(R u90 Z2976 90),(R (R (R Z4955 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1337 90),Z6460,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u45 Z2330 45),Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5742 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1556 90),Z6676,(R u90 Z1556 90),(R u90 Z1556 90)⟩,Z2645,Z3823⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z6016,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,⟨Z1833,(R Z7334 u16 16),Z1833,Z1833⟩,Z2821,(R (R Z4526 u29 29) u93 93)⟩,⟨⟨Z1124,(R (R Z6232 u64 64) u128 128),Z1124,Z1124⟩,⟨(R u8 Z2064 8),Z7798,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u107 Z3041 107),(R (R Z5007 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5653 u29 29) u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1355 90),Z6498,(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u49 Z2499 49),Z3522⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5766,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1605,Z6736,Z1605,Z1605⟩,(R Z2679 u84 84),Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1889 u108 108),Z7431,(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R Z2861 u64 64),Z4578⟩,⟨⟨Z1145,Z6310,Z1145,Z1145⟩,(R Z2098 u72 72),Z3105,Z5038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20269 ok20269)
