import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27633 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 23128242220) (lf 3589) (lf 3589)) (node (lf 31856089765) (lf 14041878652972) (lf 31856089765) (lf 31856089765)) (node (lf 107089) (lf 29973566500) (lf 107089) (lf 107089)) (node (lf 34557252305) (lf 8316178505166886) (lf 34557252305) (lf 34557252305))) (node (node (lf 26879528068) (lf 58803836) (lf 26879528068) (lf 26879528068)) (node (lf 12806297306258) (lf 32257929262) (lf 12806297306258) (lf 12806297306258)) (node (lf 59093705) (lf 6203875186985992) (lf 59093705) (lf 59093705)) (node (lf 17346910781) (lf 15966568216624) (lf 17346910781) (lf 17346910781))) (node (node (lf 48049799) (lf 32260045878) (lf 48049799) (lf 48049799)) (node (lf 95803) (lf 14180672379958) (lf 95803) (lf 95803)) (node (lf 28627557) (lf 9023985094289416) (lf 28627557) (lf 28627557)) (node (lf 208171) (lf 16386402865212) (lf 208171) (lf 208171))) (node (node (lf 6587436581) (lf 7048854174194728) (lf 6587436581) (lf 6587436581)) (node (lf 10890807817) (lf 16520107300936) (lf 10890807817) (lf 10890807817)) (node (lf 121453) (lf 12116652217380) (lf 121453) (lf 121453)) (lf 199021))) (node (node (node (lf 83591) (lf 27423184948) (lf 83591) (lf 83591)) (node (lf 6319525391) (lf 16517684032556) (lf 6319525391) (lf 6319525391)) (node (lf 16520780028104) (lf 55343146) (lf 16520780028104) (lf 16520780028104)) (node (lf 65922739) (lf 23638597674) (lf 65922739) (lf 65922739))) (node (node (lf 105093) (lf 14041363290152) (lf 105093) (lf 105093)) (node (lf 8202250773) (lf 63012916) (lf 8202250773) (lf 8202250773)) (node (lf 104091) (lf 16785836364808) (lf 104091) (lf 104091)) (node (lf 17626476174558) (lf 9023440707180592) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 49100427) (lf 28504570964) (lf 49100427) (lf 49100427)) (node (lf 21732013667372) (lf 17479207811126) (lf 21732013667372) (lf 21732013667372)) (node (lf 62245541) (lf 7331012858114062) (lf 62245541) (lf 62245541)) (node (lf 220471) (lf 9023993147353156) (lf 220471) (lf 220471))) (node (node (lf 7663276553) (lf 16517682983976) (lf 7663276553) (lf 7663276553)) (node (lf 31325522569) (lf 15421670467660) (lf 31325522569) (lf 31325522569)) (node (lf 16524545464492) (lf 6486178557617188) (lf 16524545464492) (lf 16524545464492)) (lf 213369))) (node (node (node (lf 43324037) (lf 30113613370) (lf 43324037) (lf 43324037)) (node (lf 31990046350) (lf 14179329154092) (lf 31990046350) (lf 31990046350)) (node (lf 8600134121530564) (lf 28374507580) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31780467) (lf 26324531242) (lf 31780467) (lf 31780467))) (node (node (lf 14179607584390) (lf 14591655979052) (lf 14179607584390) (lf 14179607584390)) (node (lf 8470160935) (lf 28485658676) (lf 8470160935) (lf 8470160935)) (node (lf 114383) (lf 8316174478635016) (lf 114383) (lf 114383)) (node (lf 203659) (lf 13493731358776) (lf 203659) (lf 203659))) (node (node (lf 7125357093) (lf 32266337358) (lf 7125357093) (lf 7125357093)) (node (lf 101059) (lf 30113591354) (lf 101059) (lf 101059)) (node (lf 60657319) (lf 6274108103346196) (lf 60657319) (lf 60657319)) (lf 211273)) (node (node (lf 23800924809) (lf 16519562039336) (lf 23800924809) (lf 23800924809)) (node (lf 105037) (lf 30120409172) (lf 105037) (lf 105037)) (node (lf 32409243343) (lf 15964957603876) (lf 32409243343) (lf 32409243343)) (lf 221567))) (node (node (node (lf 52236935) (lf 51216508) (lf 52236935) (lf 52236935)) (node (lf 32397157033) (lf 30110410798) (lf 32397157033) (lf 32397157033)) (node (lf 108183) (lf 8172550771186696) (lf 108183) (lf 108183)) (node (lf 6777925770117435448) (lf 17620136927274) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 47001235) (lf 25005945908) (lf 47001235) (lf 47001235)) (node (lf 16255315509) (lf 16517686654006) (lf 16255315509) (lf 16255315509)) (node (lf 120549) (lf 16785836375048) (lf 120549) (lf 120549)) (node (lf 199973) (lf 31165807676) (lf 199973) (lf 199973))) (node (node (lf 5298136284355380230) (lf 41482360) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036082504795268) (lf 27430809676) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 32407655081) (lf 8316176089247764) (lf 32407655081) (lf 32407655081)) (lf 210263)) (node (node (lf 5372024291182269986) (lf 17487003450408) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 62241485) (lf 15346490689544) (lf 62241485) (lf 62241485)) (node (lf 32409246441) (lf 8601226628356132) (lf 32409246441) (lf 32409246441)) (lf 22591369256)))) (node (node (node (node (lf 5639) (lf 13770113454126) (lf 5639) (lf 5639)) (node (lf 89647) (lf 23117981740) (lf 89647) (lf 89647)) (node (lf 21273161) (lf 29973575716) (lf 21273161) (lf 21273161)) (node (lf 9023792654438608) (lf 14315952306214) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 26887656068) (lf 63014524) (lf 26887656068) (lf 26887656068)) (node (lf 8527424342803602) (lf 30112508980) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6237280849675981850) (lf 8174200038640648) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6849983639568037948) (lf 17615841949744) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 29205) (lf 25818643514) (lf 29205) (lf 29205)) (node (lf 8471209515) (lf 14592988194870) (lf 8471209515) (lf 8471209515)) (node (lf 30726757) (lf 11289068849166) (lf 30726757) (lf 30726757)) (node (lf 208177) (lf 16799258171452) (lf 208177) (lf 208177))) (node (node (lf 7663276583) (lf 25813870632) (lf 7663276583) (lf 7663276583)) (node (lf 5911824443228325896) (lf 14595404113992) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12815647313020972) (lf 14315683861540) (lf 12815647313020972) (lf 12815647313020972)) (lf 209261))) (node (node (node (lf 99979) (lf 63014452) (lf 99979) (lf 99979)) (node (lf 14910510607) (lf 14044588185644) (lf 14910510607) (lf 14910510607)) (node (lf 43603) (lf 28374507562) (lf 43603) (lf 43603)) (node (lf 16808995381) (lf 16241447165994) (lf 16808995381) (lf 16808995381))) (node (node (lf 20733455) (lf 32256375848) (lf 20733455) (lf 20733455)) (node (lf 15718443541) (lf 26875039796) (lf 15718443541) (lf 15718443541)) (node (lf 24422989) (lf 6908249828777992) (lf 24422989) (lf 24422989)) (node (lf 34560926433) (lf 8597655094587442) (lf 34560926433) (lf 34560926433))) (node (node (lf 29838095510) (lf 50412668) (lf 29838095510) (lf 29838095510)) (node (lf 17062196791) (lf 16519566757946) (lf 17062196791) (lf 17062196791)) (node (lf 8601235784829092) (lf 14312731080718) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 199997) (lf 9023585662327912) (lf 199997) (lf 199997))) (node (node (lf 5335924988247821320) (lf 13769709228072) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 31329718921) (lf 30118312012) (lf 31329718921) (lf 31329718921)) (node (lf 17074804271) (lf 12666411184164) (lf 17074804271) (lf 17074804271)) (lf 219513))) (node (node (node (lf 100997) (lf 25007290426) (lf 100997) (lf 100997)) (node (lf 12869165) (lf 14591646017580) (lf 12869165) (lf 12869165)) (node (lf 48729) (lf 31733897276) (lf 48729) (lf 48729)) (node (lf 66973427) (lf 31972685866) (lf 66973427) (lf 66973427))) (node (node (lf 25103) (lf 23126931500) (lf 25103) (lf 25103)) (node (lf 33200369331) (lf 58781748) (lf 33200369331) (lf 33200369331)) (node (lf 9022690991124688) (lf 18269894664) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 218023) (lf 16379960391736) (lf 218023) (lf 218023))) (node (node (lf 5263725831013024772) (lf 30120426580) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11428729413) (lf 32261077050) (lf 11428729413) (lf 11428729413)) (node (lf 12674634408839240) (lf 9018489146722324) (lf 12674634408839240) (lf 12674634408839240)) (lf 211277)) (node (node (lf 31317117577) (lf 15420587284520) (lf 31317117577) (lf 31317117577)) (node (lf 11688645606021706) (lf 17487014984788) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409231023) (lf 17614231336996) (lf 32409231023) (lf 32409231023)) (lf 26894744648))) (node (node (node (lf 43855495) (lf 14595960645708) (lf 43855495) (lf 43855495)) (node (lf 16518490709160) (lf 15418172929070) (lf 16518490709160) (lf 16518490709160)) (node (lf 102039) (lf 8313700577454088) (lf 102039) (lf 102039)) (node (lf 6777925769845846072) (lf 16799258171434) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 11422411283) (lf 27690310708) (lf 11422411283) (lf 11422411283)) (node (lf 14969385) (lf 32262679606) (lf 14969385) (lf 14969385)) (node (lf 120551) (lf 9020686559381512) (lf 120551) (lf 120551)) (node (lf 208165) (lf 34393324604) (lf 208165) (lf 208165))) (node (node (lf 5299825684776764422) (lf 11842312230952) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 20746823) (lf 28504551508) (lf 20746823) (lf 20746823)) (node (lf 16042568028328) (lf 14313536387092) (lf 16042568028328) (lf 16042568028328)) (lf 218455)) (node (node (lf 88621) (lf 13217538530348) (lf 88621) (lf 88621)) (node (lf 6020685853485732934) (lf 28355622920) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34557255401) (lf 12666678563878) (lf 34557255401) (lf 34557255401)) (lf 13767023562796)))) (node (node (node (node (lf 4650039322884967428) (lf 30115978286) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14911036971) (lf 7471616935095340) (lf 14911036971) (lf 14911036971)) (node (lf 30253883081) (lf 15348109172774) (lf 30253883081) (lf 30253883081)) (node (lf 9023792653377712) (lf 16789862905894) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 19682827) (lf 34142485624) (lf 19682827) (lf 19682827)) (node (lf 15718443571) (lf 17479207775284) (lf 15718443571) (lf 15718443571)) (node (lf 113307) (lf 12112894120968) (lf 113307) (lf 113307)) (node (lf 6886012574028577854) (lf 17615841950768) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 81563) (lf 14593535027258) (lf 81563) (lf 81563)) (node (lf 65631898) (lf 30112542774) (lf 65631898) (lf 65631898)) (node (lf 30722597) (lf 12663457338382) (lf 30722597) (lf 30722597)) (node (lf 211253) (lf 14319978842174) (lf 211253) (lf 211253))) (node (node (lf 14107824679) (lf 22581110824) (lf 14107824679) (lf 14107824679)) (node (lf 31325523653) (lf 30117263432) (lf 31325523653) (lf 31325523653)) (node (lf 32408721101) (lf 16789594461220) (lf 32408721101) (lf 32408721101)) (lf 204143))) (node (node (node (lf 68101) (lf 30112564790) (lf 68101) (lf 68101)) (node (lf 14914706959) (lf 32262674476) (lf 14914706959) (lf 14914706959)) (node (lf 108179) (lf 32804497450) (lf 108179) (lf 108179)) (node (lf 6705586425683814452) (lf 16241715602474) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 23529856647) (lf 11980315843628) (lf 23529856647) (lf 23529856647)) (node (lf 15717386773) (lf 30118287412) (lf 15717386773) (lf 15717386773)) (node (lf 59095757) (lf 8597099701624840) (lf 59095757) (lf 59095757)) (node (lf 34560663776) (lf 16241715607602) (lf 34560663776) (lf 34560663776))) (node (node (lf 18979) (lf 26885027912) (lf 18979) (lf 18979)) (node (lf 34544644785) (lf 7473130642643002) (lf 34544644785) (lf 34544644785)) (node (lf 29150759) (lf 16786641680398) (lf 29150759) (lf 29150759)) (lf 205119)) (node (node (lf 31317118629) (lf 32262672424) (lf 31317118629) (lf 31317118629)) (node (lf 8177644761352328) (lf 27412983884) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12886153764588590) (lf 8175440747327524) (lf 12886153764588590) (lf 12886153764588590)) (lf 212349))) (node (node (node (lf 69127) (lf 27431632972) (lf 69127) (lf 69127)) (node (lf 25950510765) (lf 30109923372) (lf 25950510765) (lf 25950510765)) (node (lf 60951) (lf 34393341500) (lf 60951) (lf 60951)) (node (lf 64868023) (lf 31165807658) (lf 64868023) (lf 64868023))) (node (node (lf 41481) (lf 25815497774) (lf 41481) (lf 41481)) (node (lf 12668992310422) (lf 62978100) (lf 12668992310422) (lf 12668992310422)) (node (lf 17622443339984) (lf 16236078462984) (lf 17622443339984) (lf 17622443339984)) (node (lf 205077) (lf 16792278826040) (lf 205077) (lf 205077))) (node (node (lf 30781297317) (lf 17483242732628) (lf 30781297317) (lf 30781297317)) (node (lf 5840189336935760900) (lf 17479744682042) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408824872) (lf 12114507882516) (lf 12674634408824872) (lf 12674634408824872)) (lf 215375)) (node (node (lf 31321313929) (lf 8951009304419368) (lf 31321313929) (lf 31321313929)) (node (lf 53843653) (lf 63029368) (lf 53843653) (lf 53843653)) (node (lf 34288291503) (lf 8177090014781476) (lf 34288291503) (lf 34288291503)) (lf 63014558))) (node (node (node (lf 19141127) (lf 17482170301516) (lf 19141127) (lf 19141127)) (node (lf 15450533427) (lf 25815480366) (lf 15450533427) (lf 15450533427)) (node (lf 23374409) (lf 6485212726839304) (lf 23374409) (lf 23374409)) (node (lf 66975475) (lf 8597242509288496) (lf 66975475) (lf 66975475))) (node (node (lf 55913093) (lf 41480244) (lf 55913093) (lf 55913093)) (node (lf 10985778093516840) (lf 13768354467894) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 124651) (lf 8599298724896776) (lf 124651) (lf 124651)) (node (lf 204071) (lf 16381571008572) (lf 204071) (lf 204071))) (node (node (lf 31050256007) (lf 15416292300840) (lf 31050256007) (lf 31050256007)) (node (lf 60661447) (lf 58818684) (lf 60661447) (lf 60661447)) (node (lf 29153899) (lf 16787446987796) (lf 29153899) (lf 29153899)) (lf 200035)) (node (node (lf 8199099941) (lf 7471067179277356) (lf 8199099941) (lf 8199099941)) (node (lf 32132931215) (lf 15972884860936) (lf 32132931215) (lf 32132931215)) (node (lf 34557255345) (lf 12116923801638) (lf 34557255345) (lf 34557255345)) (lf 14591657289772)))) (node (node (node (node (lf 83589) (lf 23396677678) (lf 83589) (lf 83589)) (node (lf 8468585999) (lf 7049679344792620) (lf 8468585999) (lf 8468585999)) (node (lf 32401365705) (lf 28366102570) (lf 32401365705) (lf 32401365705)) (node (lf 64875251) (lf 8389845784776742) (lf 64875251) (lf 64875251))) (node (node (lf 53288587) (lf 22590023720) (lf 53288587) (lf 53288587)) (node (lf 7126927893) (lf 24995984436) (lf 7126927893) (lf 7126927893)) (node (lf 108235) (lf 13487288898568) (lf 108235) (lf 108235)) (node (lf 34560929519) (lf 8177091625394224) (lf 34560929519) (lf 34560929519))) (node (node (lf 41760403) (lf 25005979706) (lf 41760403) (lf 41760403)) (node (lf 16793237037) (lf 32260028470) (lf 16793237037) (lf 16793237037)) (node (lf 61196997) (lf 12113702576142) (lf 61196997) (lf 61196997)) (node (lf 210231) (lf 8317831799152708) (lf 210231) (lf 210231))) (node (node (lf 14105727525) (lf 12529524829224) (lf 14105727525) (lf 14105727525)) (node (lf 29180138181) (lf 26876112968) (lf 29180138181) (lf 29180138181)) (node (lf 32408705709) (lf 7330466055086116) (lf 32408705709) (lf 32408705709)) (lf 205173))) (node (node (node (lf 18098693) (lf 24470417462) (lf 18098693) (lf 18098693)) (node (lf 32123997839) (lf 13767012290604) (lf 32123997839) (lf 32123997839)) (node (lf 6128138514200037396) (lf 15972895346736) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64349396) (lf 15967641956394) (lf 64349396) (lf 64349396))) (node (node (lf 11978432910470) (lf 25814973484) (lf 11978432910470) (lf 11978432910470)) (node (lf 7664854567) (lf 32266296372) (lf 7664854567) (lf 7664854567)) (node (lf 113357) (lf 12662653087752) (lf 113357) (lf 113357)) (node (lf 34556985536) (lf 16791473519666) (lf 34556985536) (lf 34556985536))) (node (node (lf 84643) (lf 32265813068) (lf 84643) (lf 84643)) (node (lf 67207856) (lf 14593525065786) (lf 67207856) (lf 67207856)) (node (lf 61198023) (lf 15962004814862) (lf 61198023) (lf 61198023)) (lf 200005)) (node (node (lf 24874667657) (lf 7191378370007080) (lf 24874667657) (lf 24874667657)) (node (lf 54368971) (lf 32266319950) (lf 54368971) (lf 54368971)) (node (lf 34288819947) (lf 9019865683750948) (lf 34288819947) (lf 34288819947)) (lf 211867))) (node (node (node (lf 18632199) (lf 63013027) (lf 18632199) (lf 18632199)) (node (lf 32397157039) (lf 17487004498988) (lf 32397157039) (lf 32397157039)) (node (lf 126681) (lf 9776430324744) (lf 126681) (lf 126681)) (node (lf 17345866297) (lf 16244131530794) (lf 17345866297) (lf 17345866297))) (node (node (lf 75283) (lf 32257948718) (lf 75283) (lf 75283)) (node (lf 16929599868054) (lf 34124396596) (lf 16929599868054) (lf 16929599868054)) (node (lf 54887) (lf 13487288908808) (lf 54887) (lf 54887)) (node (lf 214297) (lf 8601229312710712) (lf 214297) (lf 214297))) (node (node (lf 15690632610948) (lf 34150104190) (lf 15690632610948) (lf 15690632610948)) (node (lf 28641168005) (lf 26893940808) (lf 28641168005) (lf 28641168005)) (node (lf 31333388969) (lf 8597238751192084) (lf 31333388969) (lf 31333388969)) (lf 214357)) (node (node (lf 8175442375036040) (lf 30108874792) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 62235341) (lf 34150087804) (lf 62235341) (lf 62235341)) (node (lf 8460704723606702) (lf 8389845516341284) (lf 8460704723606702) (lf 8460704723606702)) (lf 12804414010408))) (node (node (node (lf 19157513) (lf 63029411) (lf 19157513) (lf 19157513)) (node (lf 25146779283) (lf 32271064110) (lf 25146779283) (lf 25146779283)) (node (lf 45641) (lf 8174062599686152) (lf 45641) (lf 45641)) (node (lf 65918651) (lf 8316179847344176) (lf 65918651) (lf 65918651))) (node (node (lf 41758355) (lf 25817594934) (lf 41758355) (lf 41758355)) (node (lf 50426550) (lf 14043232376886) (lf 50426550) (lf 50426550)) (node (lf 124579) (lf 8600947992350728) (lf 124579) (lf 124579)) (node (lf 199979) (lf 16245742149692) (lf 199979) (lf 199979))) (node (node (lf 8104385361822854) (lf 8948672842192936) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 14112034373) (lf 34154315902) (lf 14112034373) (lf 14112034373)) (node (lf 65919723) (lf 11429460593700) (lf 65919723) (lf 65919723)) (lf 201065)) (node (node (lf 14642600485) (lf 11980306930732) (lf 14642600485) (lf 14642600485)) (node (lf 7825252091006094) (lf 28358759444) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408720049) (lf 12254362756134) (lf 32408720049) (lf 32408720049)) (lf 32257426988))))) (node (node (node (node (node (lf 5637) (lf 26217609260) (lf 5637) (lf 5637)) (node (lf 62218925) (lf 30109886508) (lf 62218925) (lf 62218925)) (node (lf 10892384841) (lf 14523474927652) (lf 10892384841) (lf 10892384841)) (node (lf 34557252273) (lf 8597653483974694) (lf 34557252273) (lf 34557252273))) (node (node (lf 13766479907972) (lf 58820220) (lf 13766479907972) (lf 13766479907972)) (node (lf 16655125669538) (lf 17487005023278) (lf 16655125669538) (lf 16655125669538)) (node (lf 48733) (lf 6485350165793800) (lf 48733) (lf 48733)) (node (lf 16807942717) (lf 16241447172144) (lf 16807942717) (lf 16807942717))) (node (node (lf 11797) (lf 24469106742) (lf 11797) (lf 11797)) (node (lf 8471737907) (lf 8951011183467574) (lf 8471737907) (lf 8471737907)) (node (lf 30724709) (lf 10189557213198) (lf 30724709) (lf 30724709)) (node (lf 198961) (lf 16798721298492) (lf 198961) (lf 198961))) (node (node (lf 7661178405) (lf 15416560737320) (lf 7661178405) (lf 7661178405)) (node (lf 14112033289) (lf 14045649344584) (lf 14112033289) (lf 14112033289)) (node (lf 16805844525) (lf 12666410128420) (lf 16805844525) (lf 16805844525)) (lf 200045))) (node (node (node (lf 99975) (lf 58803764) (lf 99975) (lf 99975)) (node (lf 14910510631) (lf 12804939609132) (lf 14910510631) (lf 14910510631)) (node (lf 16522794081484) (lf 58488874) (lf 16522794081484) (lf 16522794081484)) (node (lf 8813030826419378) (lf 13492657610794) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 105133) (lf 14178802244648) (lf 105133) (lf 105133)) (node (lf 15719494197) (lf 50393140) (lf 15719494197) (lf 15719494197)) (node (lf 128667) (lf 17610473231368) (lf 128667) (lf 128667)) (node (lf 17557085609182) (lf 9023990462998576) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 79509) (lf 58818718) (lf 79509) (lf 79509)) (node (lf 11126790997698604) (lf 30115198010) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 64342725) (lf 8316175283941390) (lf 64342725) (lf 64342725)) (node (lf 198969) (lf 8319482677219408) (lf 198969) (lf 198969))) (node (node (lf 14107828777) (lf 12804402738216) (lf 14107828777) (lf 14107828777)) (node (lf 31329723081) (lf 8951426453121100) (lf 31329723081) (lf 31329723081)) (node (lf 16317982808236) (lf 12254094320676) (lf 16317982808236) (lf 16317982808236)) (lf 214393))) (node (node (node (lf 51712645) (lf 30115984442) (lf 51712645) (lf 51712645)) (node (lf 16378903743630) (lf 8951009841290284) (lf 16378903743630) (lf 16378903743630)) (node (lf 7755433910044820) (lf 29985120316) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33354359) (lf 27938289706) (lf 33354359) (lf 33354359))) (node (node (lf 7689) (lf 30109940780) (lf 7689) (lf 7689)) (node (lf 5588619561984091158) (lf 28486707252) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 130783) (lf 8386543223336968) (lf 130783) (lf 130783)) (node (lf 206083) (lf 14318368225336) (lf 206083) (lf 206083))) (node (node (lf 13569905189) (lf 27690332238) (lf 13569905189) (lf 13569905189)) (node (lf 102083) (lf 30113593402) (lf 102083) (lf 102083)) (node (lf 8671741968485542) (lf 6485214337452052) (lf 8671741968485542) (lf 8671741968485542)) (lf 213321)) (node (node (lf 31319216805) (lf 13766475419688) (lf 31319216805) (lf 31319216805)) (node (lf 14651005509) (lf 17484867501140) (lf 14651005509) (lf 14651005509)) (node (lf 32409243311) (lf 16239836559396) (lf 32409243311) (lf 32409243311)) (lf 26221296698))) (node (node (node (lf 39657095) (lf 34142519422) (lf 39657095) (lf 39657095)) (node (lf 13217941772456) (lf 32257894446) (lf 13217941772456) (lf 13217941772456)) (node (lf 114375) (lf 10188747188232) (lf 114375) (lf 114375)) (node (lf 6777925770117427256) (lf 16248963387434) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 47003283) (lf 50412596) (lf 47003283) (lf 47003283)) (node (lf 14970409) (lf 12806282834998) (lf 14970409) (lf 14970409)) (node (lf 124645) (lf 7331836686534664) (lf 124645) (lf 124645)) (node (lf 202021) (lf 31703727164) (lf 202021) (lf 202021))) (node (node (lf 5299825684777029154) (lf 34132786296) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632260609156) (lf 30118871118) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16524007557320) (lf 8597651068055572) (lf 16524007557320) (lf 16524007557320)) (lf 213335)) (node (node (lf 5372023466279846922) (lf 22581145640) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8318658068976836) (lf 28355613704) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34557255405) (lf 9023439096567844) (lf 34557255405) (lf 34557255405)) (lf 26216558632)))) (node (node (node (node (lf 9735) (lf 14044991363118) (lf 9735) (lf 9735)) (node (lf 6589011495) (lf 7049404466883628) (lf 6589011495) (lf 6589011495)) (node (lf 28105874121) (lf 15972892200996) (lf 28105874121) (lf 28105874121)) (node (lf 9023792654438576) (lf 15965226039334) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 71179) (lf 42793080) (lf 71179) (lf 71179)) (node (lf 8202250803) (lf 32259992628) (lf 8202250803) (lf 8202250803)) (node (lf 113363) (lf 8314937528044552) (lf 113363) (lf 113363)) (node (lf 130687) (lf 14317294484528) (lf 130687) (lf 130687))) (node (node (lf 14952969) (lf 13768901300282) (lf 14952969) (lf 14952969)) (node (lf 49112218) (lf 14592989243446) (lf 49112218) (lf 49112218)) (node (lf 28625477) (lf 7329638468569102) (lf 28625477) (lf 28625477)) (node (lf 197939) (lf 17623895038012) (lf 197939) (lf 197939))) (node (node (lf 6587436553) (lf 30108837928) (lf 6587436553) (lf 6587436553)) (node (lf 5912387943877872648) (lf 14595405162568) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12814616116631596) (lf 15964957594660) (lf 12814616116631596) (lf 12814616116631596)) (lf 197999))) (node (node (node (lf 83603) (lf 42790964) (lf 83603) (lf 83603)) (node (lf 8468057615) (lf 14182027140140) (lf 8468057615) (lf 8468057615)) (node (lf 109267) (lf 31193878570) (lf 109267) (lf 109267)) (node (lf 16271059509) (lf 16791205077034) (lf 16271059509) (lf 16271059509))) (node (node (lf 23529856651) (lf 22590058536) (lf 23529856651) (lf 23529856651)) (node (lf 8201194005) (lf 26876088372) (lf 8201194005) (lf 8201194005)) (node (lf 32815701) (lf 7330462296989704) (lf 32815701) (lf 32815701)) (node (lf 34560926401) (lf 23907039282) (lf 34560926401) (lf 34560926401))) (node (node (lf 29838095502) (lf 34141715582) (lf 29838095502) (lf 29838095502)) (node (lf 17062196783) (lf 13768891338810) (lf 17062196783) (lf 17062196783)) (node (lf 118375) (lf 15962004813838) (lf 118375) (lf 118375)) (node (lf 203069) (lf 9023998516062316) (lf 203069) (lf 203069))) (node (node (lf 23800925861) (lf 14044587137064) (lf 23800925861) (lf 23800925861)) (node (lf 8177645701663940) (lf 17484865403980) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 14925209135) (lf 12666411708452) (lf 14925209135) (lf 14925209135)) (lf 221561))) (node (node (node (lf 43330181) (lf 17479754382394) (lf 43330181) (lf 43330181)) (node (lf 12869161) (lf 8951422158153772) (lf 12869161) (lf 12869161)) (node (lf 61017) (lf 32804497468) (lf 61017) (lf 61017)) (node (lf 64874167) (lf 32779565098) (lf 64874167) (lf 64874167))) (node (node (lf 41487) (lf 17477874023468) (lf 41487) (lf 41487)) (node (lf 24878337687) (lf 58783796) (lf 24878337687) (lf 24878337687)) (node (lf 15491736383696) (lf 13487288907784) (lf 15491736383696) (lf 15491736383696)) (node (lf 220075) (lf 16792278825016) (lf 220075) (lf 220075))) (node (node (lf 5263726380768838660) (lf 32267910228) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5840189336936548930) (lf 17487008169018) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 12674634408839208) (lf 12114504733716) (lf 12674634408839208) (lf 12674634408839208)) (lf 212301)) (node (node (lf 24876765833) (lf 16520098912296) (lf 24876765833) (lf 24876765833)) (node (lf 11688645606021700) (lf 28486725716) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288293583) (lf 16239836560420) (lf 34288293583) (lf 34288293583)) (lf 27431615564))) (node (node (node (lf 52252295) (lf 32265832012) (lf 52252295) (lf 52252295)) (node (lf 16518490708136) (lf 30115191854) (lf 16518490708136) (lf 16518490708136)) (node (lf 126615) (lf 5851894024521736) (lf 126615) (lf 126615)) (node (lf 33356411) (lf 17623895037994) (lf 33356411) (lf 33356411))) (node (node (lf 22309397) (lf 28495620148) (lf 22309397) (lf 22309397)) (node (lf 16255314473) (lf 25817575478) (lf 16255314473) (lf 16255314473)) (node (lf 124647) (lf 8177086256685064) (lf 124647) (lf 124647)) (node (lf 197927) (lf 14319978842172) (lf 197927) (lf 197927))) (node (node (lf 24607806119) (lf 6415398032922664) (lf 24607806119) (lf 24607806119)) (node (lf 54366919) (lf 28504553556) (lf 54366919) (lf 54366919)) (node (lf 16524007542952) (lf 16237689075732) (lf 16524007542952) (lf 16524007542952)) (lf 215387)) (node (node (lf 6588487205) (lf 7048854711065644) (lf 6588487205) (lf 6588487205)) (node (lf 6020121941324106766) (lf 29966235656) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409244369) (lf 22295893030) (lf 32409244369) (lf 32409244369)) (lf 13770112929836)))) (node (node (node (node (lf 69253) (lf 32263461934) (lf 69253) (lf 69253)) (node (lf 8468586023) (lf 15417635531820) (lf 8468586023) (lf 8468586023)) (node (lf 32401366729) (lf 28363487270) (lf 32401366729) (lf 32401366729)) (node (lf 9023792384942256) (lf 17614499772454) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 73355) (lf 34134097020) (lf 73355) (lf 73355)) (node (lf 8201201189) (lf 25818592308) (lf 8201201189) (lf 8201201189)) (node (lf 114379) (lf 12662652032008) (lf 114379) (lf 114379)) (node (lf 6886012573489609790) (lf 7331842055243824) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 79507) (lf 30113610810) (lf 79507) (lf 79507)) (node (lf 33603544218) (lf 30112544822) (lf 33603544218) (lf 33603544218)) (node (lf 26511909) (lf 19074667534) (lf 26511909) (lf 26511909)) (node (lf 212277) (lf 15969252575294) (lf 212277) (lf 212277))) (node (node (lf 14103629321) (lf 6556822717099048) (lf 14103629321) (lf 14103629321)) (node (lf 31327621831) (lf 32264745032) (lf 31327621831) (lf 31327621831)) (node (lf 32408721069) (lf 17614231327780) (lf 32408721069) (lf 32408721069)) (lf 205711))) (node (node (node (lf 9703941) (lf 30115982390) (lf 9703941) (lf 9703941)) (node (lf 23802498703) (lf 25814954028) (lf 23802498703) (lf 23802498703)) (node (lf 109141) (lf 34415116330) (lf 109141) (lf 109141)) (node (lf 6705727163172169780) (lf 24711819306) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 27824823943) (lf 23126894636) (lf 27824823943) (lf 27824823943)) (node (lf 5552520258781471764) (lf 32265771060) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 115421) (lf 12250336224264) (lf 115421) (lf 115421)) (node (lf 34560663744) (lf 16791473518642) (lf 34560663744) (lf 34560663744))) (node (node (lf 20003) (lf 17481632119880) (lf 20003) (lf 20003)) (node (lf 50688176) (lf 14043769247802) (lf 50688176) (lf 50688176)) (node (lf 27037223) (lf 17611278546958) (lf 27037223) (lf 27037223)) (lf 209815)) (node (node (lf 24876765863) (lf 25813905448) (lf 24876765863) (lf 24876765863)) (node (lf 8177645701663880) (lf 17482160601164) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12885122300288046) (lf 8316178236731428) (lf 12885122300288046) (lf 12885122300288046)) (lf 213919))) (node (node (node (lf 3936775) (lf 28505374804) (lf 3936775) (lf 3936775)) (node (lf 32392961709) (lf 17484857015340) (lf 32392961709) (lf 32392961709)) (node (lf 6165082517612825622) (lf 34418262076) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17487962426550) (lf 31703727146) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 21258761) (lf 13767290687534) (lf 21258761) (lf 21258761)) (node (lf 16929735402662) (lf 34154282036) (lf 16929735402662) (lf 16929735402662)) (node (lf 52837) (lf 16373517940744) (lf 52837) (lf 52837)) (node (lf 206101) (lf 9020693001832504) (lf 206101) (lf 206101))) (node (node (lf 11842341913732) (lf 63029406) (lf 11842341913732) (lf 11842341913732)) (node (lf 28642218693) (lf 30117298248) (lf 28642218693) (lf 28642218693)) (node (lf 12674634408300584) (lf 12114508406804) (lf 12674634408300584) (lf 12674634408300584)) (lf 216399)) (node (node (lf 8175442375036068) (lf 14591109146664) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 62233291) (lf 63029372) (lf 62233291) (lf 62233291)) (node (lf 34288279215) (lf 8317827504185380) (lf 34288279215) (lf 34288279215)) (lf 51199096))) (node (node (node (lf 21001) (lf 17482178690124) (lf 21001) (lf 21001)) (node (lf 5514450355327091730) (lf 17480562572334) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31765077) (lf 11288263542792) (lf 31765077) (lf 31765077)) (node (lf 66975467) (lf 12668021796912) (lf 66975467) (lf 66975467))) (node (node (lf 28493292676) (lf 41482292) (lf 28493292676) (lf 28493292676)) (node (lf 25952612009) (lf 13768355516470) (lf 25952612009) (lf 25952612009)) (node (lf 120515) (lf 9021511193108488) (lf 120515) (lf 120515)) (node (lf 208167) (lf 16793889441852) (lf 208167) (lf 208167))) (node (node (lf 31052353159) (lf 16515803928616) (lf 31052353159) (lf 31052353159)) (node (lf 54365831) (lf 34150121598) (lf 54365831) (lf 54365831)) (node (lf 28628523) (lf 9023986704902164) (lf 28628523) (lf 28628523)) (lf 202083)) (node (node (lf 14641550885) (lf 15416561785900) (lf 14641550885) (lf 14641550885)) (node (lf 32132404879) (lf 16785836391944) (lf 32132404879) (lf 32132404879)) (node (lf 32409232049) (lf 12116924325926) (lf 32409232049) (lf 32409232049)) (lf 14594746656812)))) (node (node (node (node (lf 99973) (lf 26218133550) (lf 99973) (lf 99973)) (node (lf 14914708015) (lf 7190416834196524) (lf 14914708015) (lf 14914708015)) (node (lf 32405562061) (lf 29976715306) (lf 32405562061) (lf 32405562061)) (node (lf 65923827) (lf 9023164487094310) (lf 65923827) (lf 65923827))) (node (node (lf 88715) (lf 12804412699688) (lf 88715) (lf 88715)) (node (lf 15717393957) (lf 24997033012) (lf 15717393957) (lf 15717393957)) (node (lf 128723) (lf 14311925765128) (lf 128723) (lf 128723)) (node (lf 9024756340350174) (lf 8317829114798128) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 41760395) (lf 26893958216) (lf 41760395) (lf 41760395)) (node (lf 16793233965) (lf 17487007120438) (lf 16793233965) (lf 16793233965)) (node (lf 61196965) (lf 12113703100430) (lf 61196965) (lf 61196965)) (node (lf 213303) (lf 8319481066606660) (lf 213303) (lf 213303))) (node (node (lf 7661177353) (lf 12529525877800) (lf 7661177353) (lf 7661177353)) (node (lf 31327621829) (lf 17481623730248) (lf 31327621829) (lf 31327621829)) (node (lf 16524545476812) (lf 8174890991509540) (lf 16524545476812) (lf 16524545476812)) (lf 207221))) (node (node (node (lf 18106885) (lf 17479217511478) (lf 18106885) (lf 18106885)) (node (lf 23668280462) (lf 8950597524426796) (lf 23668280462) (lf 23668280462)) (node (lf 6128983214411523092) (lf 17620552187952) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32946899156) (lf 16242520911914) (lf 32946899156) (lf 32946899156))) (node (node (lf 14177456166022) (lf 13767022252076) (lf 14177456166022) (lf 14177456166022)) (node (lf 8470687271) (lf 27680349236) (lf 8470687271) (lf 8470687271)) (node (lf 48719) (lf 6908799584595976) (lf 48719) (lf 48719)) (node (lf 199555) (lf 8598479728314418) (lf 199555) (lf 199555))) (node (node (lf 85667) (lf 27421898828) (lf 85667) (lf 85667)) (node (lf 34410426544) (lf 14593526114362) (lf 34410426544) (lf 34410426544)) (node (lf 61197991) (lf 17611278547982) (lf 61197991) (lf 61197991)) (lf 202053)) (node (node (lf 31321313959) (lf 7261747114709032) (lf 31321313959) (lf 31321313959)) (node (lf 61710027) (lf 27681419342) (lf 61710027) (lf 61710027)) (node (lf 32409245391) (lf 22027991076) (lf 32409245391) (lf 32409245391)) (lf 213375))) (node (node (node (lf 37556871) (lf 63014592) (lf 37556871) (lf 37556871)) (node (lf 25950509737) (lf 23118016556) (lf 25950509737) (lf 25950509737)) (node (lf 111255) (lf 6483700898339848) (lf 111255) (lf 111255)) (node (lf 16271069753) (lf 17618526308394) (lf 16271069753) (lf 16271069753))) (node (node (lf 13380115) (lf 23395364910) (lf 13380115) (lf 13380115)) (node (lf 94777) (lf 13219151770678) (lf 94777) (lf 94777)) (node (lf 58983) (lf 14311925775368) (lf 58983) (lf 58983)) (node (lf 218393) (lf 9023441780922424) (lf 218393) (lf 218393))) (node (node (lf 15691169481860) (lf 62995576) (lf 15691169481860) (lf 15691169481860)) (node (lf 30791801541) (lf 14595959859276) (lf 30791801541) (lf 30791801541)) (node (lf 32407669449) (lf 9019451219403796) (lf 32407669449) (lf 32407669449)) (lf 217429)) (node (node (lf 8175442375035016) (lf 17484855966760) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31867640517) (lf 62978168) (lf 31867640517) (lf 31867640517)) (node (lf 8953355324464302) (lf 8600951750447140) (lf 8953355324464302) (lf 8953355324464302)) (lf 25813927464))) (node (node (node (lf 27022135943) (lf 63029443) (lf 27022135943) (lf 27022135943)) (node (lf 32664022707) (lf 30110445614) (lf 32664022707) (lf 32664022707)) (node (lf 62041) (lf 8314800089090056) (lf 62041) (lf 62041)) (node (lf 17488499299514) (lf 23638603824) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 48049811) (lf 13768364429366) (lf 48049811) (lf 48049811)) (node (lf 48589992) (lf 14043233425462) (lf 48589992) (lf 48589992)) (node (lf 100003) (lf 8601222870259720) (lf 100003) (lf 100003)) (node (lf 203051) (lf 16383181627452) (lf 203051) (lf 203051))) (node (node (lf 8104935117636742) (lf 6415535471877160) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 9816541705) (lf 50395256) (lf 9816541705) (lf 9816541705)) (node (lf 62248651) (lf 8174203796737060) (lf 62248651) (lf 62248651)) (lf 202089)) (node (node (lf 14645748269) (lf 12804923353132) (lf 14645748269) (lf 14645748269)) (node (lf 8389164252632206) (lf 16787447004692) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34557254353) (lf 12254363280422) (lf 34557254353) (lf 34557254353)) (lf 32263460908))))) (node (node (node (node (node (lf 9733) (lf 12530341407790) (lf 9733) (lf 9733)) (node (lf 62216869) (lf 32257370156) (lf 62216869) (lf 62216869)) (node (lf 21274189) (lf 15348108648484) (lf 21274189) (lf 21274189)) (node (lf 32407659185) (lf 22296426534) (lf 32407659185) (lf 32407659185))) (node (node (lf 13766479907972) (lf 34150123134) (lf 13766479907972) (lf 13766479907972)) (node (lf 16654588003474) (lf 23386452014) (lf 16654588003474) (lf 16654588003474)) (node (lf 63069) (lf 11425702497288) (lf 63069) (lf 63069)) (node (lf 6849983639570143324) (lf 16378886649904) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 29207) (lf 24469108790) (lf 29207) (lf 29207)) (node (lf 8471737899) (lf 15421664700470) (lf 8471737899) (lf 8471737899)) (node (lf 27576901) (lf 5851894829828110) (lf 27576901) (lf 27576901)) (node (lf 201009) (lf 17623358165052) (lf 201009) (lf 201009))) (node (node (lf 5513169417) (lf 16516072365096) (lf 5513169417) (lf 5513169417)) (node (lf 14114132489) (lf 15420864109640) (lf 14114132489) (lf 14114132489)) (node (lf 16805829165) (lf 22027457572) (lf 16805829165) (lf 16805829165)) (lf 203117))) (node (node (node (lf 75403) (lf 58820148) (lf 75403) (lf 75403)) (node (lf 8468059663) (lf 12804940657708) (lf 8468059663) (lf 8468059663)) (node (lf 16522794081480) (lf 55344170) (lf 16522794081480) (lf 16522794081480)) (node (lf 125557) (lf 14317294477354) (lf 125557) (lf 125557))) (node (node (lf 27425576068) (lf 14591119108136) (lf 27425576068) (lf 27425576068)) (node (lf 7664323093) (lf 50395188) (lf 7664323093) (lf 7664323093)) (node (lf 8811378329097370) (lf 6486037360566280) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 131713) (lf 12668290232370) (lf 131713) (lf 131713))) (node (node (lf 113301) (lf 63013022) (lf 113301) (lf 113301)) (node (lf 21732013664300) (lf 25818624058) (lf 21732013664300) (lf 21732013664300)) (node (lf 64342693) (lf 19075201038) (lf 64342693) (lf 64342693)) (node (lf 205113) (lf 9023994757965904) (lf 205113) (lf 205113))) (node (node (lf 14105727497) (lf 12804403786792) (lf 14105727497) (lf 14105727497)) (node (lf 29180138121) (lf 32271079500) (lf 29180138121) (lf 29180138121)) (node (lf 16524543891628) (lf 8597240898675748) (lf 16524543891628) (lf 16524543891628)) (lf 215971))) (node (node (node (lf 76421) (lf 25007288378) (lf 76421) (lf 76421)) (node (lf 31989779598) (lf 15421662079020) (lf 31989779598) (lf 31989779598)) (node (lf 8600134121530516) (lf 31193878588) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31780407) (lf 31165806634) (lf 31780407) (lf 31780407))) (node (node (lf 12852745) (lf 32257424428) (lf 12852745) (lf 12852745)) (node (lf 24878343847) (lf 17483234322484) (lf 24878343847) (lf 24878343847)) (node (lf 114335) (lf 8597649457442824) (lf 114335) (lf 114335)) (node (lf 207763) (lf 15967641958456) (lf 207763) (lf 207763))) (node (node (lf 5262036981152760836) (lf 27690334286) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 104131) (lf 17484860685370) (lf 104131) (lf 104131)) (node (lf 119401) (lf 11289874155540) (lf 119401) (lf 119401)) (lf 214345)) (node (node (lf 24874666633) (lf 13766476468264) (lf 24874666633) (lf 24874666633)) (node (lf 5984586550283113540) (lf 32267890772) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288819919) (lf 16377276037156) (lf 34288819919) (lf 34288819919)) (lf 50415262))) (node (node (node (lf 43851399) (lf 32264767048) (lf 43851399) (lf 43851399)) (node (lf 16516476655784) (lf 15417636056110) (lf 16516476655784) (lf 16516476655784)) (node (lf 126687) (lf 10188751906824) (lf 126687) (lf 126687)) (node (lf 6777679273082794040) (lf 17623358165034) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7400970914441363) (lf 26885001268) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255315497) (lf 8949636793922614) (lf 16255315497) (lf 16255315497)) (node (lf 117443) (lf 8316999112361992) (lf 117443) (lf 117443)) (node (lf 204069) (lf 31972686908) (lf 204069) (lf 204069))) (node (node (lf 5299825134215644166) (lf 34132786300) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632797480068) (lf 27699245134) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16524007557288) (lf 19880507412) (lf 16524007557288) (lf 16524007557288)) (lf 214359)) (node (node (lf 5372024290913567754) (lf 17477328760872) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 106063) (lf 15348101308424) (lf 106063) (lf 106063)) (node (lf 32409246417) (lf 9023988852385828) (lf 32409246417) (lf 32409246417)) (lf 26216560680)))) (node (node (node (node (lf 34311) (lf 14594747181102) (lf 34311) (lf 34311)) (node (lf 8468586027) (lf 7190141956287532) (lf 8468586027) (lf 8468586027)) (node (lf 30253883085) (lf 16246159497252) (lf 30253883085) (lf 30253883085)) (node (lf 8495820645179568) (lf 16240104994854) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 11279883) (lf 51181688) (lf 11279883) (lf 11279883)) (node (lf 7664330277) (lf 24459111476) (lf 7664330277) (lf 7664330277)) (node (lf 113355) (lf 8385306272746504) (lf 113355) (lf 113355)) (node (lf 17347436095) (lf 16241447173168) (lf 17347436095) (lf 17347436095))) (node (node (lf 29193) (lf 14043779209274) (lf 29193) (lf 29193)) (node (lf 65631922) (lf 8951423500331062) (lf 65631922) (lf 65631922)) (node (lf 28625445) (lf 8314800894396430) (lf 28625445) (lf 28625445)) (node (lf 202035) (lf 17624163474492) (lf 202035) (lf 202035))) (node (node (lf 14105727527) (lf 32256321576) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877871624) (lf 8951425916250184) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6561611424266754092) (lf 16239836550180) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 201071))) (node (node (node (lf 99987) (lf 42793012) (lf 99987) (lf 99987)) (node (lf 14914706983) (lf 14594344003628) (lf 14914706983) (lf 14914706983)) (node (lf 108227) (lf 31730751530) (lf 108227) (lf 108227)) (node (lf 16807930421) (lf 17615841943594) (lf 16807930421) (lf 16807930421))) (node (node (lf 27824823947) (lf 22590060584) (lf 27824823947) (lf 27824823947)) (node (lf 15719492133) (lf 17481623703604) (lf 15719492133) (lf 15719492133)) (node (lf 32815693) (lf 8174887233413128) (lf 32815693) (lf 32815693)) (node (lf 34560918209) (lf 13492926052402) (lf 34560918209) (lf 34560918209))) (node (node (lf 29838093454) (lf 30117280840) (lf 29838093454) (lf 29838093454)) (node (lf 17062194735) (lf 13768892387386) (lf 17062194735) (lf 17062194735)) (node (lf 29151847) (lf 16236883769358) (lf 29151847) (lf 29151847)) (lf 197951)) (node (node (lf 24874667685) (lf 14182026091560) (lf 24874667685) (lf 24874667685)) (node (lf 7614145052117128) (lf 32265793612) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17074789935) (lf 6908803342692388) (lf 17074789935) (lf 17074789935)) (lf 199555))) (node (node (node (lf 51718789) (lf 26893960776) (lf 51718789) (lf 51718789)) (node (lf 12868137) (lf 32271063084) (lf 12868137) (lf 12868137)) (node (lf 45591) (lf 34393335356) (lf 45591) (lf 45591)) (node (lf 66973415) (lf 34393323562) (lf 66973415) (lf 66973415))) (node (node (lf 21258767) (lf 23395330094) (lf 21258767) (lf 21258767)) (node (lf 33200369319) (lf 34150087732) (lf 33200369319) (lf 33200369319)) (node (lf 17622443342040) (lf 14311925774344) (lf 17622443342040) (lf 17622443342040)) (node (lf 222127) (lf 17616915691576) (lf 222127) (lf 222127))) (node (node (lf 5263726381305709572) (lf 28495638612) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5840188786643076100) (lf 24997064762) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12673603213496360) (lf 12664262644756) (lf 12673603213496360) (lf 12673603213496360)) (lf 216397)) (node (node (lf 31321318057) (lf 16520367348776) (lf 31321318057) (lf 31321318057)) (node (lf 54893259) (lf 17483234340948) (lf 54893259) (lf 54893259)) (node (lf 34288293551) (lf 7331840444631076) (lf 34288293551) (lf 34288293551)) (lf 28505357396))) (node (node (node (lf 6977933276680327) (lf 27431596108) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7933291059) (lf 32262675502) (lf 7933291059) (lf 7933291059)) (node (lf 8670640303869078) (lf 11288258824200) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32831035) (lf 17624968783914) (lf 32831035) (lf 32831035))) (node (node (lf 9716666117399556) (lf 58801204) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 31748661) (lf 25817577526) (lf 31748661) (lf 31748661)) (node (lf 118467) (lf 8317823746088968) (lf 118467) (lf 118467)) (node (lf 200999) (lf 15969252575292) (lf 200999) (lf 200999))) (node (node (lf 31050257063) (lf 6556135522326568) (lf 31050257063) (lf 31050257063)) (node (lf 60658375) (lf 63029440) (lf 60658375) (lf 60658375)) (node (lf 16524007018664) (lf 16787446986772) (lf 16524007018664) (lf 16524007018664)) (lf 207763)) (node (node (lf 8200149547) (lf 7189592200469548) (lf 8200149547) (lf 8200149547)) (node (lf 6020685853485732878) (lf 14527762571272) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409244337) (lf 16240104985638) (lf 32409244337) (lf 32409244337)) (lf 14041901471788)))) (node (node (node (node (lf 71301) (lf 23396675630) (lf 71301) (lf 71301)) (node (lf 6589009423) (lf 12530061700140) (lf 6589009423) (lf 6589009423)) (node (lf 32405562063) (lf 29974100006) (lf 32405562063) (lf 32405562063)) (node (lf 124531) (lf 9020690585913382) (lf 124531) (lf 124531))) (node (node (lf 79499) (lf 11842340018216) (lf 79499) (lf 79499)) (node (lf 8201201173) (lf 14593515615284) (lf 8201201173) (lf 8201201173)) (node (lf 128735) (lf 18269361160) (lf 128735) (lf 128735)) (node (lf 6885977045520137278) (lf 8176266991667248) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 79499) (lf 32261094458) (lf 79499) (lf 79499)) (node (lf 8202775085) (lf 17484859636790) (lf 8202775085) (lf 8202775085)) (node (lf 62247653) (lf 15962004804622) (lf 62247653) (lf 62247653)) (node (lf 219445) (lf 15970863194174) (lf 219445) (lf 219445))) (node (node (lf 7663276581) (lf 13218611227688) (lf 7663276581) (lf 7663276581)) (node (lf 28104298121) (lf 32264747080) (lf 28104298121) (lf 28104298121)) (node (lf 32408718029) (lf 6486041118662692) (lf 32408718029) (lf 32408718029)) (lf 209263))) (node (node (node (lf 18092549) (lf 32260048438) (lf 18092549) (lf 18092549)) (node (lf 32124526247) (lf 25814956076) (lf 32124526247) (lf 32124526247)) (node (lf 15725791765) (lf 28366108720) (lf 15725791765) (lf 15725791765)) (node (lf 32946899156) (lf 24712343594) (lf 32946899156) (lf 32946899156))) (node (node (lf 27829018247) (lf 12530071661612) (lf 27829018247) (lf 27829018247)) (node (lf 93751) (lf 27411912756) (lf 93751) (lf 93751)) (node (lf 58043085) (lf 7330599735944200) (lf 58043085) (lf 58043085)) (node (lf 34560655552) (lf 17616110385202) (lf 34560655552) (lf 34560655552))) (node (node (lf 22051) (lf 14595950946380) (lf 22051) (lf 22051)) (node (lf 34410426544) (lf 14043770296378) (lf 34410426544) (lf 34410426544)) (node (lf 62771943) (lf 13488094215182) (lf 62771943) (lf 62771943)) (lf 222127)) (node (node (lf 23800925833) (lf 25813907496) (lf 23800925833) (lf 23800925833)) (node (lf 8177645701662856) (lf 32271080526) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12886153764576302) (lf 8386546981433380) (lf 12886153764576302) (lf 12886153764576302)) (lf 215421))) (node (node (node (lf 10228231) (lf 58818723) (lf 10228231) (lf 10228231)) (node (lf 25950510761) (lf 32257404972) (lf 25950510761) (lf 25950510761)) (node (lf 111315) (lf 17623916806252) (lf 111315) (lf 111315)) (node (lf 17345866345) (lf 14319978842154) (lf 17345866345) (lf 17345866345))) (node (node (lf 41521) (lf 14042168596526) (lf 41521) (lf 41521)) (node (lf 16929735402646) (lf 32567348) (lf 16929735402646) (lf 16929735402646)) (node (lf 54885) (lf 16785836374024) (lf 54885) (lf 54885)) (node (lf 211225) (lf 8319479455993912) (lf 211225) (lf 211225))) (node (node (lf 15691170269858) (lf 58801272) (lf 15691170269858) (lf 15691170269858)) (node (lf 30789702341) (lf 32264781896) (lf 30789702341) (lf 30789702341)) (node (lf 32407670473) (lf 6486176410133524) (lf 32407670473) (lf 32407670473)) (lf 211285)) (node (node (lf 8174891678910600) (lf 32271061032) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54893253) (lf 34154332286) (lf 54893253) (lf 54893253)) (node (lf 8953355324476622) (lf 9021514951204900) (lf 8953355324476622) (lf 8953355324476622)) (lf 51199100))) (node (node (node (lf 37385) (lf 30120429140) (lf 37385) (lf 37385)) (node (lf 5516420955310679586) (lf 14179598638126) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 45653) (lf 6907425195051016) (lf 45653) (lf 45653)) (node (lf 66975419) (lf 12668022321200) (lf 66975419) (lf 66975419))) (node (node (lf 77335) (lf 34132786228) (lf 77335) (lf 77335)) (node (lf 25818393768) (lf 8950598866604086) (lf 25818393768) (lf 25818393768)) (node (lf 120483) (lf 8319473013542920) (lf 120483) (lf 120483)) (node (lf 216361) (lf 17618526308412) (lf 216361) (lf 216361))) (node (node (lf 6415535501558918) (lf 11842330056744) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 60657287) (lf 63012984) (lf 60657287) (lf 60657287)) (node (lf 29152811) (lf 11429455875108) (lf 29152811) (lf 29152811)) (lf 209251)) (node (node (lf 14645746219) (lf 16516073413676) (lf 14645746219) (lf 14645746219)) (node (lf 32132402831) (lf 28357186574) (lf 32132402831) (lf 32132402831)) (node (lf 34557254377) (lf 7330466323521574) (lf 34557254377) (lf 34557254377)) (lf 30109943340)))) (node (node (node (node (lf 71303) (lf 17480965225518) (lf 71303) (lf 71303)) (node (lf 14911036943) (lf 7471891813004332) (lf 14911036943) (lf 14911036943)) (node (lf 32405562057) (lf 28366627882) (lf 32405562057) (lf 32405562057)) (node (lf 64349875) (lf 12668020744234) (lf 64349875) (lf 64349875))) (node (node (lf 105099) (lf 25813924904) (lf 105099) (lf 105099)) (node (lf 15717393941) (lf 28504533044) (lf 15717393941) (lf 15717393941)) (node (lf 108187) (lf 15961199498248) (lf 108187) (lf 108187)) (node (lf 17626477227230) (lf 8319478382252080) (lf 17626477227230) (lf 17626477227230))) (node (node (lf 49102491) (lf 27430829132) (lf 49102491) (lf 49102491)) (node (lf 21723557161004) (lf 24460193846) (lf 21723557161004) (lf 21723557161004)) (node (lf 64346853) (lf 12251141530638) (lf 64346853) (lf 64346853)) (node (lf 214327) (lf 9023443391535172) (lf 214327) (lf 214327))) (node (node (lf 14107824677) (lf 8949360036965416) (lf 14107824677) (lf 14107824677)) (node (lf 28104297097) (lf 15420865158220) (lf 28104297097) (lf 28104297097)) (node (lf 16524545476780) (lf 8315628480913444) (lf 16524545476780) (lf 16524545476780)) (lf 203659))) (node (node (node (lf 70277) (lf 25818646074) (lf 70277) (lf 70277)) (node (lf 31990046374) (lf 14041890199596) (lf 31990046374) (lf 31990046374)) (node (lf 6128982939130169364) (lf 17622162800688) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32946899156) (lf 17616915689514) (lf 32946899156) (lf 32946899156))) (node (node (lf 14179603649670) (lf 14041900161068) (lf 14179603649670) (lf 14179603649670)) (node (lf 7664848407) (lf 30120388660) (lf 7664848407) (lf 7664848407)) (node (lf 65119) (lf 7331012052807688) (lf 65119) (lf 65119)) (node (lf 201607) (lf 8177091893829682) (lf 201607) (lf 201607))) (node (node (lf 91811) (lf 17482168990796) (lf 91811) (lf 91811)) (node (lf 34410426544) (lf 8951424037201978) (lf 34410426544) (lf 34410426544)) (node (lf 62770855) (lf 8317824551395342) (lf 62770855) (lf 62770855)) (lf 206149)) (node (node (lf 31317118601) (lf 7472853348814888) (lf 31317118601) (lf 31317118601)) (node (lf 54367883) (lf 32271083604) (lf 54367883) (lf 54367883)) (node (lf 32409245359) (lf 13491047004196) (lf 32409245359) (lf 32409245359)) (lf 215423))) (node (node (node (lf 39654023) (lf 51216504) (lf 39654023) (lf 39654023)) (node (lf 32392960681) (lf 17477865631788) (lf 32392960681) (lf 32392960681)) (node (lf 108231) (lf 9776435043336) (lf 108231) (lf 108231)) (node (lf 17345860153) (lf 15970863194154) (lf 17345860153) (lf 17345860153))) (node (node (lf 39660179) (lf 23395366958) (lf 39660179) (lf 39660179)) (node (lf 7664855593) (lf 7471893155181622) (lf 7664855593) (lf 7664855593)) (node (lf 6381115388755739682) (lf 15961199508488) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220441) (lf 9023991536740408) (lf 220441) (lf 220441))) (node (node (lf 85543) (lf 62995580) (lf 85543) (lf 85543)) (node (lf 8036632798268098) (lf 30118346828) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 32407669417) (lf 12664263700500) (lf 32407669417) (lf 32407669417)) (lf 218453)) (node (node (lf 7931189803) (lf 32256356392) (lf 7931189803) (lf 7931189803)) (node (lf 58038981) (lf 34154282104) (lf 58038981) (lf 58038981)) (node (lf 8953355323415726) (lf 9023164218658852) (lf 8953355323415726) (lf 8953355323415726)) (lf 14594745608232))) (node (node (node (lf 27022135941) (lf 58803832) (lf 27022135941) (lf 27022135941)) (node (lf 32662972051) (lf 30110447662) (lf 32662972051) (lf 32662972051)) (node (lf 59093717) (lf 8385168833792008) (lf 59093717) (lf 59093717)) (node (lf 17346914925) (lf 13492657616944) (lf 17346914925) (lf 17346914925))) (node (node (lf 41758343) (lf 14592998156342) (lf 41758343) (lf 41758343)) (node (lf 25818393768) (lf 8950873744513078) (lf 25818393768) (lf 25818393768)) (node (lf 8530729332999330) (lf 9023435338471432) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 204075) (lf 17620136927292) (lf 204075) (lf 204075))) (node (node (lf 8104935922943110) (lf 6556272961281064) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 14112034313) (lf 34141699192) (lf 14112034313) (lf 14112034313)) (node (lf 65920747) (lf 8314941286140964) (lf 65920747) (lf 65920747)) (lf 207209)) (node (node (lf 14645746213) (lf 25814919212) (lf 14645746213) (lf 14645746213)) (node (lf 8389164252630158) (lf 15346766466084) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34557254321) (lf 12666679619622) (lf 34557254321) (lf 34557254321)) (lf 23128240172))))) (node (node (node (node (node (lf 34309) (lf 12805219316782) (lf 34309) (lf 34309)) (node (lf 31721609892) (lf 23116933164) (lf 31721609892) (lf 31721609892)) (node (lf 21274185) (lf 28362962980) (lf 21274185) (lf 21274185)) (node (lf 34557239985) (lf 13491315439654) (lf 34557239985) (lf 34557239985))) (node (node (lf 26887656070) (lf 62998136) (lf 26887656070) (lf 26887656070)) (node (lf 16655124874386) (lf 14592978742324) (lf 16655124874386) (lf 16655124874386)) (node (lf 63051) (lf 7329775102217224) (lf 63051) (lf 63051)) (node (lf 6849983639570135100) (lf 16791205083184) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 10761) (lf 17479216200758) (lf 10761) (lf 10761)) (node (lf 8202774059) (lf 16521176328246) (lf 8202774059) (lf 8202774059)) (node (lf 27576869) (lf 11289064130574) (lf 27576869) (lf 27576869)) (node (lf 203057) (lf 16386939738172) (lf 203057) (lf 203057))) (node (node (lf 14103629349) (lf 8948810281147432) (lf 14103629349) (lf 14103629349)) (node (lf 5912387943877872708) (lf 16520375737416) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12815647313021004) (lf 22027981860) (lf 12815647313021004) (lf 12815647313021004)) (lf 207213))) (node (node (node (lf 83595) (lf 62998068) (lf 83595) (lf 83595)) (node (lf 14914706987) (lf 13769710276652) (lf 14914706987) (lf 14914706987)) (node (lf 16522794080456) (lf 28371355690) (lf 16522794080456) (lf 16522794080456)) (node (lf 16808995413) (lf 15966568210474) (lf 16808995413) (lf 16808995413))) (node (node (lf 73231) (lf 30108892200) (lf 73231) (lf 73231)) (node (lf 15718443557) (lf 32264720436) (lf 15718443557) (lf 15718443557)) (node (lf 113245) (lf 12112897269768) (lf 113245) (lf 113245)) (node (lf 17347443321) (lf 12668290756658) (lf 17347443321) (lf 17347443321))) (node (node (lf 57750676) (lf 50412664) (lf 57750676) (lf 57750676)) (node (lf 8471211567) (lf 25818626106) (lf 8471211567) (lf 8471211567)) (node (lf 60132005) (lf 13488094214158) (lf 60132005) (lf 60132005)) (node (lf 198973) (lf 9023448223373416) (lf 198973) (lf 198973))) (node (node (lf 14107824649) (lf 8949634914874408) (lf 14107824649) (lf 14107824649)) (node (lf 31327621769) (lf 30118309964) (lf 31327621769) (lf 31327621769)) (node (lf 122479) (lf 9019453366887460) (lf 122479) (lf 122479)) (lf 217465))) (node (node (node (lf 84613) (lf 26221277242) (lf 84613) (lf 84613)) (node (lf 90673) (lf 16521173706796) (lf 90673) (lf 90673)) (node (lf 8600133718083732) (lf 31730751548) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33353271) (lf 31703726122) (lf 33353271) (lf 33353271))) (node (node (lf 21241353) (lf 23126929452) (lf 21241353) (lf 21241353)) (node (lf 24878343831) (lf 63029300) (lf 24878343831) (lf 24878343831)) (node (lf 34553049809) (lf 9019861925654536) (lf 34553049809) (lf 34553049809)) (node (lf 209815) (lf 16242520913976) (lf 209815) (lf 209815))) (node (node (lf 5263726381306497570) (lf 17482437426254) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 100933) (lf 32261075002) (lf 100933) (lf 100933)) (node (lf 16267907625) (lf 8596276678510612) (lf 16267907625) (lf 16267907625)) (lf 216393)) (node (node (lf 31321313957) (lf 8950596987555880) (lf 31321313957) (lf 31321313957)) (node (lf 11687544482993220) (lf 32267892820) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34288819887) (lf 16789594470436) (lf 34288819887) (lf 34288819887)) (lf 51216542))) (node (node (node (lf 52240007) (lf 14595952257100) (lf 52240007) (lf 52240007)) (node (lf 16518490709164) (lf 16517147683886) (lf 16518490709164) (lf 16518490709164)) (node (lf 126663) (lf 7328538151626760) (lf 126663) (lf 126663)) (node (lf 6777925770114281528) (lf 16386939738154) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 76309) (lf 27421874228) (lf 76309) (lf 76309)) (node (lf 31748663) (lf 30115195958) (lf 31748663) (lf 31748663)) (node (lf 117411) (lf 8598474091169800) (lf 117411) (lf 117411)) (node (lf 207141) (lf 32779566140) (lf 207141) (lf 207141))) (node (node (lf 5299825683971458054) (lf 6133923054114856) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 101959) (lf 30120443988) (lf 101959) (lf 101959)) (node (lf 8460291869348008) (lf 13488899520532) (lf 8460291869348008) (lf 8460291869348008)) (lf 217431)) (node (node (lf 5372024291182003210) (lf 11980288056364) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14919441935) (lf 18275399688) (lf 14919441935) (lf 14919441935)) (node (lf 32409246385) (lf 12116920652838) (lf 32409246385) (lf 32409246385)) (lf 17480963652648)))) (node (node (node (node (lf 34323) (lf 30110467630) (lf 34323) (lf 34323)) (node (lf 6589011471) (lf 7260510700989484) (lf 6589011471) (lf 6589011471)) (node (lf 32401366733) (lf 28363478054) (lf 32401366733) (lf 32401366733)) (node (lf 9023792654426288) (lf 16377544472614) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 11286027) (lf 34134097016) (lf 11286027) (lf 11286027)) (node (lf 7664330261) (lf 24460160052) (lf 7664330261) (lf 7664330261)) (node (lf 128733) (lf 9018624975064072) (lf 128733) (lf 128733)) (node (lf 6886012574028586078) (lf 16791205084208) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 9857679020795912) (lf 14181218163770) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 33603544218) (lf 32271068214) (lf 33603544218) (lf 33603544218)) (node (lf 30722629) (lf 11426507803662) (lf 30722629) (lf 30722629)) (node (lf 205107) (lf 17624968783932) (lf 205107) (lf 205107))) (node (node (lf 7661178377) (lf 22580062248) (lf 7661178377) (lf 7661178377)) (node (lf 28104298181) (lf 32271077448) (lf 28104298181) (lf 28104298181)) (node (lf 12815647311435820) (lf 16377276027940) (lf 12815647311435820) (lf 12815647311435820)) (lf 203119))) (node (node (node (lf 6836920372497540) (lf 12806293058614) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14910508559) (lf 30115190828) (lf 14910508559) (lf 14910508559)) (node (lf 124627) (lf 31999188010) (lf 124627) (lf 124627)) (node (lf 6705727369736931380) (lf 23906509866) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 27829018251) (lf 17477337152552) (lf 27829018251) (lf 27829018251)) (node (lf 15719492117) (lf 14595931543604) (lf 15719492117) (lf 15719492117)) (node (lf 59095765) (lf 8315624722817032) (lf 59095765) (lf 59095765)) (node (lf 34557248193) (lf 15966836652082) (lf 34557248193) (lf 34557248193))) (node (node (lf 15277104901262) (lf 32264764488) (lf 15277104901262) (lf 15277104901262)) (node (lf 21861264550958) (lf 8950599403475002) (lf 21861264550958) (lf 21861264550958)) (node (lf 27577895) (lf 16374323247118) (lf 27577895) (lf 27577895)) (lf 201023)) (node (node (lf 22726658697) (lf 30115188776) (lf 22726658697) (lf 22726658697)) (node (lf 8177095005538440) (lf 32265795660) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12886153764588622) (lf 7331015810904100) (lf 12886153764588622) (lf 12886153764588622)) (lf 201607))) (node (node (node (lf 51726981) (lf 26894762056) (lf 51726981) (lf 51726981)) (node (lf 20897309677608) (lf 30109921324) (lf 20897309677608) (lf 20897309677608)) (node (lf 36375) (lf 34415116348) (lf 36375) (lf 36375)) (node (lf 66973367) (lf 27938290730) (lf 66973367) (lf 66973367))) (node (node (lf 25097) (lf 12805218006062) (lf 25097) (lf 25097)) (node (lf 24608853655) (lf 62976052) (lf 24608853655) (lf 24608853655)) (node (lf 17622443342032) (lf 15961199507464) (lf 17622443342032) (lf 17622443342032)) (node (lf 216337) (lf 16242520915000) (lf 216337) (lf 216337))) (node (node (lf 23264053893) (lf 28495640660) (lf 23264053893) (lf 23264053893)) (node (lf 5840189336398889988) (lf 17479744679994) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 6489412817325690920) (lf 19879973908) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 210255)) (node (node (lf 31319216777) (lf 14178792283176) (lf 31319216777) (lf 31319216777)) (node (lf 31863445189) (lf 17483234342996) (lf 31863445189) (lf 31863445189)) (node (lf 34288291535) (lf 8176265381054500) (lf 34288291535) (lf 34288291535)) (lf 58820254))) (node (node (node (lf 70153) (lf 27423209548) (lf 70153) (lf 70153)) (node (lf 15449483827) (lf 25815478318) (lf 15449483827) (lf 15449483827)) (node (lf 111193) (lf 6203737748031496) (lf 111193) (lf 111193)) (node (lf 33355323) (lf 12255704933424) (lf 33355323) (lf 33355323))) (node (node (lf 55913107) (lf 62995508) (lf 55913107) (lf 55913107)) (node (lf 31748649) (lf 15420054081590) (lf 31748649) (lf 31748649)) (node (lf 118435) (lf 8388192490790920) (lf 118435) (lf 118435)) (node (lf 202023) (lf 16244131530812) (lf 202023) (lf 202023))) (node (node (lf 31052357287) (lf 13217269045288) (lf 31052357287) (lf 31052357287)) (node (lf 52792967) (lf 58818680) (lf 52792967) (lf 52792967)) (node (lf 120427) (lf 17612083853332) (lf 120427) (lf 120427)) (lf 220075)) (node (node (lf 14642600491) (lf 7259960945171500) (lf 14642600491) (lf 14642600491)) (node (lf 6020685853485730830) (lf 15352396292104) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34557255377) (lf 6486041387098150) (lf 34557255377) (lf 34557255377)) (lf 14044990838828)))) (node (node (node (node (lf 75397) (lf 26218131502) (lf 75397) (lf 75397)) (node (lf 14911036967) (lf 12530062748716) (lf 14911036967) (lf 14911036967)) (node (lf 30253882057) (lf 15972892725286) (lf 30253882057) (lf 30253882057)) (node (lf 30729779) (lf 8177090283216934) (lf 30729779) (lf 30729779))) (node (node (lf 104075) (lf 11979778972712) (lf 104075) (lf 104075)) (node (lf 15719492147) (lf 30113559604) (lf 15719492147) (lf 15719492147)) (node (lf 114331) (lf 18269885448) (lf 114331) (lf 114331)) (node (lf 34560931567) (lf 8317004481071152) (lf 34560931567) (lf 34560931567))) (node (node (lf 95899) (lf 25005977658) (lf 95899) (lf 95899)) (node (lf 16793237045) (lf 32260026422) (lf 16793237045) (lf 16793237045)) (node (lf 64344805) (lf 16236883760142) (lf 64344805) (lf 64344805)) (node (lf 220469) (lf 17620136927294) (lf 220469) (lf 220469))) (node (node (lf 6587435529) (lf 15417634483240) (lf 6587435529) (lf 6587435529)) (node (lf 31325523593) (lf 17487011839048) (lf 31325523593) (lf 31325523593)) (node (lf 32408717997) (lf 12116655366180) (lf 32408717997) (lf 32408717997)) (lf 218023))) (node (node (node (lf 9710085) (lf 32263466038) (lf 9710085) (lf 9710085)) (node (lf 32124526223) (lf 17480562048044) (lf 32124526223) (lf 32124526223)) (node (lf 6128983214411523140) (lf 29976721456) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64349412) (lf 14318368223274) (lf 64349412) (lf 64349412))) (node (node (lf 27829026447) (lf 12804949570604) (lf 27829026447) (lf 27829026447)) (node (lf 8470687283) (lf 27412961332) (lf 8470687283) (lf 8470687283)) (node (lf 113365) (lf 8597237140579336) (lf 113365) (lf 113365)) (node (lf 17695059853504) (lf 16241715608626) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 26147) (lf 30118329420) (lf 26147) (lf 26147)) (node (lf 67207864) (lf 15421665749050) (lf 67207864) (lf 67207864)) (node (lf 64869095) (lf 14312731081742) (lf 64869095) (lf 64869095)) (lf 198981)) (node (node (lf 31319216807) (lf 17480560999464) (lf 31319216807) (lf 31319216807)) (node (lf 20748875) (lf 32266317902) (lf 20748875) (lf 20748875)) (node (lf 12886153763527726) (lf 8597653215539236) (lf 12886153763527726) (lf 12886153763527726)) (lf 210303))) (node (node (node (lf 10231303) (lf 58820288) (lf 10231303) (lf 10231303)) (node (lf 32392961705) (lf 32257407020) (lf 32392961705) (lf 32392961705)) (node (lf 111303) (lf 17623919951980) (lf 111303) (lf 111303)) (node (lf 17345866329) (lf 15969252575274) (lf 17345866329) (lf 17345866329))) (node (node (lf 18702447680520) (lf 30110465070) (lf 18702447680520) (lf 18702447680520)) (node (lf 16929735396502) (lf 34124394548) (lf 16929735396502) (lf 16929735396502)) (node (lf 58981) (lf 17610473240584) (lf 58981) (lf 58981)) (node (lf 213273) (lf 8600954434801720) (lf 213273) (lf 213273))) (node (node (lf 8033879178167428) (lf 58801276) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 30791799493) (lf 26893938760) (lf 30791799493) (lf 30791799493)) (node (lf 32407670441) (lf 12251946837012) (lf 32407670441) (lf 32407670441)) (lf 212309)) (node (node (lf 8175441434724488) (lf 30108872744) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 58041037) (lf 58783864) (lf 58041037) (lf 58041037)) (node (lf 8953355324476590) (lf 8319476771639332) (lf 8953355324476590) (lf 8953355324476590)) (lf 34142502014))) (node (node (node (lf 19157513) (lf 30120445524) (lf 19157513) (lf 19157513)) (node (lf 5516420955041973266) (lf 15421662603310) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31765065) (lf 7329637663262728) (lf 31765065) (lf 31765065)) (node (lf 65922747) (lf 8175442357940272) (lf 65922747) (lf 65922747))) (node (node (lf 28183) (lf 12806291747894) (lf 28183) (lf 28183)) (node (lf 25818393768) (lf 7473130105772086) (lf 25818393768) (lf 25818393768)) (node (lf 124611) (lf 8389841758244872) (lf 124611) (lf 124611)) (node (lf 197931) (lf 15970863194172) (lf 197931) (lf 197931))) (node (node (lf 8104935923207842) (lf 11842331105320) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 102985) (lf 63012988) (lf 102985) (lf 102985)) (node (lf 62773995) (lf 6203878945082404) (lf 62773995) (lf 62773995)) (lf 199017)) (node (node (lf 8200149541) (lf 11980305882156) (lf 8200149541) (lf 8200149541)) (node (lf 8389164252632262) (lf 28357195790) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408720081) (lf 8174891259944998) (lf 32408720081) (lf 32408720081)) (lf 30115977260)))) (node (node (node (node (lf 75399) (lf 50415156) (lf 75399) (lf 75399)) (node (lf 8468059687) (lf 15418172404780) (lf 8468059687) (lf 8468059687)) (node (lf 15421268400328) (lf 28368203818) (lf 15421268400328) (lf 15421268400328)) (node (lf 64874163) (lf 23638073386) (lf 64874163) (lf 64874163))) (node (node (lf 88709) (lf 13766485381160) (lf 88709) (lf 88709)) (node (lf 8202250789) (lf 58818612) (lf 8202250789) (lf 8202250789)) (node (lf 128715) (lf 16236078453768) (lf 128715) (lf 128715)) (node (lf 17626477223134) (lf 8601228238968880) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 49100435) (lf 27699264590) (lf 49100435) (lf 49100435)) (node (lf 11126790997698604) (lf 17479207809078) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 62245573) (lf 12663458394126) (lf 62245573) (lf 62245573)) (node (lf 219447) (lf 9023580830489668) (lf 219447) (lf 219447))) (node (node (lf 14103628297) (lf 15418171356200) (lf 14103628297) (lf 14103628297)) (node (lf 31329718981) (lf 16520376785996) (lf 31329718981) (lf 31329718981)) (node (lf 8460567284127916) (lf 9019315927932964) (lf 8460567284127916) (lf 8460567284127916)) (lf 211321))) (node (node (node (lf 39129733) (lf 26222883898) (lf 39129733) (lf 39129733)) (node (lf 16378903743630) (lf 8950872402335788) (lf 16378903743630) (lf 16378903743630)) (node (lf 32939281045) (lf 16791473536562) (lf 32939281045) (lf 32939281045)) (node (lf 64342228) (lf 16283690) (lf 64342228) (lf 64342228))) (node (node (lf 14179607584394) (lf 14179339115564) (lf 14179607584394) (lf 14179607584394)) (node (lf 15986880039) (lf 32267872308) (lf 15986880039) (lf 15986880039)) (node (lf 115423) (lf 8175436989231112) (lf 115423) (lf 115423)) (node (lf 201987) (lf 24712345656) (lf 201987) (lf 201987))) (node (node (lf 84517) (lf 30118853710) (lf 84517) (lf 84517)) (node (lf 35395) (lf 32271070266) (lf 35395) (lf 35395)) (node (lf 64868007) (lf 9021511998414862) (lf 64868007) (lf 64868007)) (lf 209221)) (node (node (lf 24876765861) (lf 15420050411560) (lf 24876765861) (lf 24876765861)) (node (lf 8247326714725514) (lf 30120407124) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288819943) (lf 14315683870756) (lf 34288819943) (lf 34288819943)) (lf 217471))) (node (node (node (lf 43848327) (lf 50415228) (lf 43848327) (lf 43848327)) (node (lf 32397157037) (lf 17477865633836) (lf 32397157037) (lf 32397157037)) (node (lf 126675) (lf 7328125834763272) (lf 126675) (lf 126675)) (node (lf 6777925770117435480) (lf 16245742149674) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 47000211) (lf 24469072948) (lf 47000211) (lf 47000211)) (node (lf 14970421) (lf 15418175026230) (lf 14970421) (lf 14970421)) (node (lf 118501) (lf 16236078464008) (lf 118501) (lf 118501)) (node (lf 198949) (lf 27938290748) (lf 198949) (lf 198949))) (node (node (lf 7394316839) (lf 34154298494) (lf 7394316839) (lf 7394316839)) (node (lf 7473132551373956) (lf 32265830476) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 31332864681) (lf 12664264224788) (lf 31332864681) (lf 31332864681)) (lf 221525)) (node (node (lf 5370334616419582986) (lf 32256358440) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 62233285) (lf 34124396664) (lf 62233285) (lf 62233285)) (node (lf 8953285932850350) (lf 8390120394250276) (lf 8953285932850350) (lf 8953285932850350)) (lf 30108894760))) (node (node (node (lf 22584560772) (lf 58820216) (lf 22584560772) (lf 22584560772)) (node (lf 32664020627) (lf 17484857539630) (lf 32664020627) (lf 32664020627)) (node (lf 56994505) (lf 11425697778696) (lf 56994505) (lf 56994505)) (node (lf 17346914877) (lf 14317294483504) (lf 17346914877) (lf 17346914877))) (node (node (lf 48053911) (lf 30112562230) (lf 48053911) (lf 48053911)) (node (lf 50426536) (lf 14180671331382) (lf 50426536) (lf 50426536)) (node (lf 117349) (lf 9023572777425928) (lf 117349) (lf 117349)) (node (lf 207147) (lf 16248963387452) (lf 207147) (lf 207147))) (node (node (lf 86569) (lf 13217537481768) (lf 86569) (lf 86569)) (node (lf 14114132549) (lf 15420595673160) (lf 14114132549) (lf 14114132549)) (node (lf 62772939) (lf 8385310030842916) (lf 62772939) (lf 62772939)) (lf 209257)) (node (node (lf 46488229) (lf 13766999697452) (lf 46488229) (lf 46488229)) (node (lf 8389164117101710) (lf 28362953764) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408707761) (lf 8175441015762982) (lf 32408707761) (lf 32408707761)) (lf 26217607212))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1681b207181be633806e7bd9fd614189c630a8c4230e99e228885620a58dc63728f3a3c98f0a3688f327f7999a00698ee1588a221e799da34193222c6479f00698ee158806e5f697de076886621a99c61e786c97f7c01a7f698ed7f5c01a63b9fd67f6c3ee6665fd7180801a63b98ce01b8262666970e7f482897bdc01a63b8dee375990e09889b20b280127bd5fd33719fcf3ce9fcb39586397bdd95600698ee09899360f59ef60ef5fc700698ee098856a162990e0c082c57f0c58e07085097efca2e7d25f6723f88d97d3c01a63b89fe2889f4d7d8ca7609d801a63b82620a6828a27f8a1a2888a260bf99da67899c630e868227e8b262b25f53671887e31f5f1f03582f579bc27600698ee666970e149855a65a99e21628d7730e9e5d006de6e655801a0bf9f6264d826a7c79f6666699b61828d767d45f6764d9e6e7d95fbb04981717c7d93609c9f1e7ee99993bdcf3a3bd42432bb8b3908fc24208f805d7eede6e655801a64d826a7d882fe66d841a1828d760f05f7f30a9f7d7c7cae67c75fb728d93d135dcdee35d8e061275fb337d8d820605f7f30b9f7d7ebcaea6775fab10d849d7e9cc3a6785fa33ce8f097e7c3d24f45f9b219886a6719f8b1a09e671ef86c93cdc67e287886a1a847b709c9e651e7c7b61e78949006c08e0064dbb3d68e15366c60a18e4d8b3668db9319cc660768d8a3cd532331987827e242b309c8a360ac401b66684de678801a09c8d7a0ac8a3629099d61d799da34193225558a8e56a5f9732d931d7e4c2720ac5f8f37b8d7639386397e2c86621a86ca6715f871a086c97dbc0ca0bc5f6b29d99d57bcca4a0aac2720aa5ee309c9ef1284c2727b8401b284801a7d5d9367bdd99a7b4c60a66d4f1306f9f11363cd8e3c44e533d68dd5284c26a64d42a709c82a5006c2720068a120a9c3d20a94a1300682722848a420ac809666698ce157852a6789f4a65a4a1300684de6789f3a64d99da2849e6e6668d067a48f027da8d7637b9f5135ec2720278a4e0ac44df09c8a4a02382b10adca6a2b2401b394996a7bd82b67d8838e675835a6438a5e7b48e5265a82fe64d9f567d484de37c8d7a37682ca0069f866768a027db5f8710282b70238e5265a82720ad8a4a678852e6664d833608ddd7dbdf822b98e0226e8d8e3ba5f6379b995609c83d27d899357b4ce5265a9e6e7b4835a7bdd97a1459999394de6e65582727bd98ce0259f6e0ad8a4229299da6789f867da8e517e1c3f66664e530bf849e3828d7a394999a34186417e0cae60f05f7f31b99e17decb367ddcaf22bd89497dbd93679b9f6a7d48dee35d8e067db5f7335999e57dbc3d20bf9e6e12799557d4c3d27d45f6b64d9f67655841a66d5f5764d83d20bf9e6e7d55f5b3758f5a38142e727e805e0b989fa0178ca208085ad7bddf5a7bd93d17d8c3de7c7d9da0239f1d7d7c2722928c3a0ad802e1425f5b0a8999a1579f4d7d5c35a0e3990e7b499d629782c63768d7a37c9f530f08ae610299d97d3d9e27d2cc3a31b5f473769f433d78df17cfc3fe7cec2720a9c08e0a95f3706d84e57ccc43e64d5f2f2fe8b397caca4a4f45f0f09c82b54f4c27202382b54b3d2ce12b84b24b752cf4f484c24b35eef1a0809e29386c179bdeee0ff9f0e79b4da73758d763bb8a95362cd8a3695f2709c8a360aa5f233d68ded7bbc3fe09c80967bb99da7c7ca420ad5eef02583fe7c3997a09c82b629299e264d9eee678999a34183ea5045f1b23f896e2225f173ce8e757c4cc3a1435f0f023837e7c2c2720a95f0709c809e29382ad7c0cf0a7bfcf3a3715efb286806e0a65ef729299e215799997bcca4a30e850e00b82b57bbc5466665eeb3608ee626e5ee72c58dee3d68f017b8c502141802e27182b52d2c95e23e89952d0cb422708b49060c26a02b84420b2417f05f803a060570f63b999a15598cd3a3ce8e5c0880a5c35edf35396f15cfc27a089822e1434e8f204880e5cf4d9332a8d91365c0aa29782c9364ccfa5ed4adb2b6925d227cf4e3d48d923658e8e36d8716227821d7b6cf4e7b5cf2e3a35ed364399567b3c41664d4adb4548a8e4ad4ad72b689be2b55ecb30384d17b1c97e21588fa2365ec30c6830263c5ebf25f881a1dc87f17a9c9827a9473f099826209a9ae91c8c73e1c888d9189c6267aeccf233b89f91dac236017475f1da88ae1d75eb709c8a4e0ad5eb32bf8afa252422b089822a0174aa73d98ead2a8caa62698aa11e3c76e1e35eaf1de87fd7aac9821b5877220587f17a9c6d61fe5ea31b5897e20887f17a7ccea34f5e9b25f882e25889917a5c7721f14bbb33a8c421434bb7640994a0c89959186cbba2748bb5185c61a25186157a4cae62c45e8f2968aea2d95e8b2e58b9a05e5e8711c82f97a0c23a0945e7f136858579ec1ee075821d241c8f61738cc5224c852224890621d5e77088825179cd5d616f954579bd8ce084997979ac12a04b8949799c0960ad5e6309a844e18283c1797c1be1425e5b0988291) (ReplayFast.packedGroup 6 0x37d8f3a371828e286840667643cb018997a00698ee666853e1b2990e0f299360f4827a098833a6758a7666d860a0ef8df637b8f3a3d68dc6393864a18f807610199c6676868228c8d067e989f91b2d93601886ca65e532302b844209893220b289a626c828e7f888894c8c2623758dda3d68f5e36f8df20a389aa22246cb00698ee0c183d21b2428b0a393220a28a1a6789e666765e6305c80c62364d7735d99e13ccc1be140c27a140488b04684420f143cb0f499360f2990e018997a00698ee0c186cb09884066768a1a666853e0a38dbe3d68dd637b86ca66d4723018997a00698ee14f86391b2c5763cc43cb018997a00698ee666853e10199da2868ade64d83d209886ca0a6800666d860a7e383c91b2d99a0f48dbe3d68dee1b28dc63ce8e5636f8f5a37b806265e801a63b999a14f840667689d20f4827a045811a62f80ca11982f212d84ba66d9e62182863e6778d027a29f711b2cade00698ee0989ed20f2464b0f4806265e801a63b82620a6828a28383066759f6264346472578889190c7222b141c7098830611682c5018c1c619286ca7f586460188662679999a162990e15a860264d99b600698ee0989ff23d68e4e10199da34086411b2dfd65f78646018858e0719e82666858a64399b615a86027cc99364588e5e7c4464b666801a63b99360f881c60189936191858a64399b67cc999a15a860200698ee0989ff23d68dbe7fe864a1b25ffb00698ee09880060ef8e5f37c8f5e397865d7fccdd637b8f317c4c01a63b83e20989e620ef99de046846e62f57db26c82d11b2df12675464700698ee5f699da19183fa66646475f699da00698ee1b29ff66788a220188602098999a7fc8d0619197da67699362b986ca7fd99e26668d067fc801a63b8062180826200183ca37b8f5a393863d7f8df2236f57db0189fe208b97d97fdc27a30e85097f8c6ca09e8c4214257db5f697de5c39fe139eceda39e5fe307184067f85ff309e801a63b855a7e985097face5236f464b00698ee28382621925e6f09e89c614246470a68dc63ce8e56191464b0a6829279b86497f8c6ca09e850a7f7c9c62788b451b2dfd61b25f4f0069f9a63b570f1e987c225253cf1b687651b2c1be006970e07185f217d836612a84b666d990e7cc93cd192c30e643424b28e8c6d018dfd6071801a63b806219899b666699e609299d60e686ca1638592162990e7ef99e21568649317ca2e31b464b00698ee09897da5f78a2233f864a3958e4e3ce8f5a3718f160a69fea01d8ad61c899c51b2d99a09e801a63b85061408c2a30e81b206f99e2633970e2888cfe01b86ca319424b071806219899e66669fd609e801a09285061408c3a06f99e2633970e32a8c5d092c01a63b8a0e66699b67f5856a162990e0c3824a36f8f5a7d3424b00698ee098828e09282917d3c01a63b82623758dee3cc9935018dfd600698ee09885f215a858a66d990e018824a7d399d62838a5e0c382927f78dbd7d3c1c67c4c39a17f424b09e801a63b806e63381be7c4999a15699e1018c5f2162990e66d8592163856a7f581c609e801a63b82625f697de7d3850e7c489c627b8c426788a227f8829a0a3806201d806e0c399c663399d61c8824a09186c27fbc7a22525fe300698ee0988dbe3d68dd67f88dbe3d68f1627589c60e68aca7facbda2fc8c0667799da6798a622b8845a7f9cd1a2d85f4f17c858a64399b6164858e15a9fd600698ee098802e01681b206f84fa633806e7f999e27fa8c7a21981da3688f263729f4e0a65feb00698ee09889fe28b829a6758dbe297830e7f7cf5a3759fdd7f9c01a63b806e0988a220a68dbe3728f5a3c98dd636881da219886a6719fe628c9fe17f9c01a63b82625f697de1b187227f8d9d6297830e7f7df320b15fd700698ee64d83e26665f9b0f899353ccc43e18283c20ef89b200482d11b2d93621a99c600698ee0988a2201b829a3718f3a3958f0a1b28a3e6768d067b486451b2c86a6718866016802e00698ee28886ca7e687826768d062b98b19318c6de0174c5f30a89e2271801a63b8262288806e0a68dca3c98f323178c6233f8d0621a99e667699c62fe87be2cd5fc319f886a1a741c7655801a63b81c60c0990e0bf858a17d5ecf09e803e1425e632ba9e61071d956071858a7b3801a63b999a0fb879e7f05ecf104827a7b382fa03298be10799357b3ca7a677842264d41c7655990e7b399560718f5a36f999a7f0c01a63b82620fb93226788c3a7f099da286828e0a4970e01d99c67f1ca4621f8c757f0c27a30e9fc200698ee09897da5f78a3a799828a0a4970e2898a0e79799c667585921a0809a21f87221b15e6728e801a63b806201d806e67198ce1a0887e79953230988a22156828d071d90e65593220715ef72b88b114c8cdd600698ee098856a7f182c226980027f7879e0a441c7655827a00698ee071850a30e99e27f6801a63b8a22098999a156828e1e7cdc23d78e0a12741c7655827a00698ee098802e)) (q (ReplayFast.packedGroup 6 0x175e7f3958f3d3b0cf723b088a5799cc9232689f969bcd4a4ba92e225f896626688b64bb8d4e4bc92da44a59e726192da2358d393dfc97e20e89022644ea73df8f2e3a959e332285c279f59df25e92ea3228d2233592ed671deba188597b0888e5965ac85e252590f29d8acd633c15601758bf2629e815f7c8ca2359e81191c8561914e3b1618f4a38e4db33d28db15f6c98634e894609452db2619e753c8cce633889f93c4c4527424eeb2618cea3514ee728a8b39220c8562204eb32618b8e35041131b788d9043c10e00981113a1cb9a2e889f9397c5be1614e5b26281fe0944e4339a8e412d2cb4a3ab4e573dc8f6d387c23a2629e8218781f207f8509386c6d61d94e173d98f6137eceb23438f4a3da4567136856537cc71a37bceae377cf663a14dd73d28eb1371c1fe7a04d773d88b4b3d98f752b7ccd634349af25f8b4908dc236094429301d829126ac8fe25b88851a9c96a1a988851c8c77a7a844ef1079a6d0f2ca8229f88d90a2ccea018cc9e34e400f09d8a827c7400b00698ee00399567f68ade003995600698ee00299d60cc92da3708f5e3828412127400b2b7801a63b826235d800a27f8a320a68076671400b2b78d767d5828a6338722018996a00698ee09889aa13b800a0f2829926ac0627df99691c8cade6669f567f38e190a2cade35d8722643828a65e837629d9f5666d8412018996a00698ee098806e06d9efa0a699da26989aa26b84ee3878f262b28f222fa8bc26799fe66774d772b7999a7d59fd10a2d9b600399566668ade7d58412018996a00698ee15b832a35d828936dcf52366cede36d4d7736f8f5a396865d2b7c06265a801a37b98ed1c8c00e655801a63b8302018996a66d85827d5841209892da36f8f5a3758e160b0801613943bf29d828728a8ac9007ca2e2b2400f66d806265a8e56018996a00399e230b801a63b8a2214d841209899360a1990e11a846635d99de62f811a0f38df63ce8dc63868ee613b800a007829a26e83e629699da39399d50a1d936018996a00399e230b801a63b853666d8412098858213a8e1e3c98de237e828662f846e6778aea29887210a1c11a02b97da0f3400f0ef800e66d8412018996a00698ee64d86122b798be119990e366858237d8f3a0a14d9b66d806265a86121049f12666428726b89a60988dde38682c60a184e92b7cade00698ee0ef800e28399d628699da0538e4e1224adf0ef800e26999b6104806265a801a63b826211a846e64d990e62f861216080ae04682d27d183cd0efd9b6104806265a801a63b82622b789b235d990e1608e5e677846e366993662f99da18480ae0468a3a2f382d23768f5e37c83be0f48b39397caea64d4d7711a9fae64d400f66d806265a800e2958d7615a858215b990e65e846a0d999de29699d628b8aca12c85ed35dca5666d8412018996a00698ee0988d76677846a11b993664398be1848a5e02b811a67583ce28b8bda37d8f3a37782c20bf8ac935dc9b666d8412018996a00698ee0988a62643846664d98be184811a0f38df63ce8e1a37b84e9003d9b6104806265a801a63b8d76676800e3ba8e663808e5d366d9b6104806265a801a63b826211a846e64d990e62f8d9a16080ae37d8d820b44e5f3669935395c6066664def1499999366c26218483e67e043c32758c6d003c01a63b826266683c2003807601b89ba67198ce30a9fc50f0c01a0f098ed35dde6600698ee66683c37e6806265a801a63b852666d860610482620a68dbe3d68dee0f099351e7c9e231b47230b480120f3463b15a85ed0f2ca2267889fe2899f51018d9b6018997a0f2995618e8d9a00698ee0ca99360f5841a1c8463b018997a00698ee0f29956180999a14f83ee7f48639071c57629881c51c8c79e018997a00698ee0f299560ca92d918ec06265e801a63b83ca655832a14f82890f2dfd6018997a00698ee397872235d86020f2806265e827a00698ee5f7822e666863a3958f3a37192da0c1833a64399d6167864a097916535dc7223c482fe1808d764b68dc63ce9fca6664d77018997a09e801a35d98ed3c4cf120f29e8a018997a09e801a63b8d764b45e8b018997a09e801a63b83060ce990e6758a760bb82f612c803e14289c62b252db0a2999935dc54a1538d766334f1300698ee0f2806265e93fa397c53e666472366d8e5e6668d9a0bf9f4e0a28dc63ce8e5664d860a1c84e5f66d806265e827a00698ee0988f120c1833a64399d664d864a62f844a046999a7d3860a0ef85c63974f1366d83ca64d999a7d3860a4b64e4f2fc8a2a29d836e2b24d9b018997a00698ee152854e63399e21b2c27a3c4463f2ba845204683c50f2c6ca64383ca032846618f99360f4806265e801a63b999a14f828a3718f3a3958d9a66d464b1198a760db9f6d18fc06265e827a00698ee0bf833a7da82f10f2d93662f83ca11299b50f2d936046806265e801a63b999a14f83ca18f428b00698ee098828918fc3d200698ee09899b618283be) (ReplayFast.packedGroup 6 0x2e48c21819cb92818c81e1fd605f02f9ed1816c0867e160571a28949514cc52514605317984c219a604f2e39e9d1bcc6f2332604b2e287ed811cb8a35060433c88d3580fcc86331603b12a82d60e94d0f3368d0d80dc46a2ec60333c88d3980bc29a39fce7e3744b9f3529f992e5cb9e2e589f980aca3e1b05f9b2598ed91e5c86e7e68795809c9521e39f9a21b52d34b48cbd808cc8e3b28f79807cc3631b600f1708cc5801c8ce1d95fcf1b587ed7dfc0921af5e970248a461b159df1b499dd7a2c156058805d39ac0ca39a546f25c822a093546b2079e95519cc8e7df54632939f85517c916093545b1a388712cfcaee2cf545702f83a5514c5da331544f26f9fcd37cc6922548df221c53fb4ba887545cd45e45c896608893fa200a01d4fed45e25993fa23788f2265944e20e94614fed172088945e259946a5189f525139466801945a26b88fa20d882a3b69e8a51494563528d521b4876e51b8c864fe85da3318f3e3a7a00e1f5600703a945e51991722558c4e801a01f26588b6094601b07b85be087601702486c1804cc42797600f0538255802c126052600720d882a51494561a486d27ad886d7f1c8d6094490f2099fc51e4c7922438d09800c9560758c5a21d5fff3278d457fec0b60405ff333a8d39044c0c60445fe779a81493d1c8fa3d15fe327e9fdb1dd8b761fb5fa32c58ee23bc4ec73218cd63b28ec63de8f6a3d49fa17f5ccd63218d1d35fcd7e2a9886d7f4c07e0405fcf2758c691c6c71a37bcdee21b5fcb01e814a00e81011f9deb21f9877d4bcc5ce4bc5fc71b587f17ebc6d21f55fa72a589ba3bc420328e8b3907dc20207d5fa33478cbe3428b4e2a28b0230647d33a987d11e2c69221c878a7e6ce9a3ad5f8f07c805d7e0cc867dfccd63485f7322d82597dbca461b04c7f1dc87ed31ccc7e2718c717cdc9662655efb1db87d57bdca0e7965ec307c81c97adcdee1c45e873278d3979eca321b059df1db87d13d9c09a1b04f5f01f80862214f5b0808f4b03088d93d1c95e26441f707d805d227c8f22274f3b2969fe53cbc08e7ad4f2b23a9e793c9c55e677429328982913c5ca027bd488b09988893c1c3167b0426f09b9f35365c3263654eff09a9f813b7c2627be42c309982c139ac2767a144eb09b84e9139c26e13942cb09982c90b4c2660b442c709982c50f1c26a0f143cf09a83cd1a6c67e1a6469f19f869d1a5c67e1a546a319f86a121ec85221e428f098828d0a6c2620a647d725d87d521dc85221d486f214886d348c97a3484d1f25e8d1d34ac97a34a47df25d87dd1f4c9761f447db25d87d90a5c2620a54e2f39a8e2d3b1cede3b140233ce802126ecf5e26e4e733d78e71370cf5e3704ee33d78f053a6cf2e3a64d9f3cb8d9d37acf2e37a4ecb3d28ec93b5cf4a3d14e973d98e95389cf663894e673998f293b4ce663bf4e7f3998e7d398cf263984e4b3c98e49368cf263684ecf3d68f1526ecee226e49133b58911229cece2294ecb3b288a53b1ced22294d7f3b188a5008cd7e0085f6b29782cf09982cd349c97a3494907322890508dc98a08d49ab21589a93cdc0723cd463f09a863d7d8c2767db5e9f2619e9d7abc9827ab4bbb09e8bb91aec6821ae46c71a086c5311c85e31141cb21881c90abc2720ab42f709d82f50bec2760be499f25f899d265c97e265499325f89910bcc2760bc42ef09d82ed0bac2760ba488f215888d221c856221477f1a2877d1afc6821af46c31a086c11fcc9821fc49a325f89a11fdc9821fd47ef26087ed1fec9821fe47ff26087fd351c9863514d372618d3534fc98634f58ef00698ed143c27a143451309e8511142c27a142450709e8505797c27a797425b2628259094c98a0944d3b2618d39350c9863504eaf2408ead192c2761925e9b2409e997d5c966266c97e24089997d4c96625f890220e89957d3c1fe097c98a0975e772629e757d1c91e0935f331b49f1f1a487117c6c03e079425726282557c4de7e3315ed301e80fd7a9c9d62b25e8b31493f969bca6e2b459df15485626d44eaf25f99dd39ddfa239d4ddf1b4878e1c48dde3a54daf28d8acd228ceae2288f6636b821d677c96220b8995646c96220687c53a2cf4a3a258fb337897a1948c8e34852f33228ccd018c98a0184e833a78e8121cc85221c4edb25f89991c5c6d21c54d870088eda361428b26182893aecede3ae4f7367b98fa0c399193a7cf723a746a721586a52edca8e23b80ee1b4880e1c5434f6fb834e2ed52ef2099ea53d8ccc6169c5a63d852eb4b48cc54b9cb8e35c45a73d98f41168c5a223585a54b8ccda3148d0f18b8d0d4b7cd5619b461f247892218752d72148c4e21d4dc72628dc544ac7e205f4f6f3db91294b4caa63d04f6f2628f6e07f9e754b3c8567c64f6f3db912938ccf7238c4f6f4b7898a3db92f24b688b64b8896635689993dbd2e24b79a6e4ba92d632292d22418f3e3dc8f6e677865a4b98d5e4b386714b4d2ee4ba8c524b44b9b2e69e657a0c126))) (q (q (ReplayFast.packedGroup 6 0x5958f82200955255a86f655d46cf23a89561b381ce16d88763aa8e561e28dd663e95311e2c95623a88763af8e2e1be89665788d7d1bed59215996811b3cc723cc95ae5a7979a58f862e1368c5a75941eb7cc81ce17985b607a89661b38d4a32b8eda23786fa353887a255878a21d8eb67b595e921ed5fa822478b35389663528eda24088de255955a21d8ebe38b8d8a159965e03a8f291bec1ea25986ce3528eda24088de1799f320738cae31c8f3216d88921be878a5e7964256c973607b84da61f86f11e2c1ea25986ce352899e2008eda24088de1799f320738cae1e2961658c95e65958f8257d99e2580478b1799f3231c81ea1b389660738cae16d8d4a3b688de24086fa2249f1a3cc878a822978e13684c27389fd2067996d1e2c97a16d81ee38c86f255546fb22495c65a8965a59d81ee25e86f11b3c1ea31c85e67cc8f3207385b61e2976623988921b395c654d96a207b8c5625e93fa1bc895257f96591b3c892239885221e95b2547897a63e81ee3dd8f7a2a98ed636c8eca333821e1b38a8a03786fa5558eae240956e1d8895251648933228c86590487b31588e64fe8cc62428f3e3d08e562a9887a1a3971a08892ca63e92091e2df3207385e616d95221e288f616d81ce5488c865c4920e3148e2222491f9483c5b60739522321971254388924834e37314a09d1e2c5b60738c865c49f3217995ba1e2822248841eb31c85e67cc8f3207385b623da08e0888e3607a95be322968654896921e2df3254a8c5259a41eb17981ce7cc8f3231c8e3616da08e088878a5d995965ec8c5633781e91e2c5e60739f323cc8c7238d88f616d9522321878a63e8f7a3b58cc63148c4e55e478b1e2967a5824e3716da0c238d8d4e825962938de0c223d959658997b25e081ee57c8c5638d8e322a9894e21d60c38329685823e08e8309232832cd4e5a260c3830a0c75898d4e58a60c34aba09723d8d4e56697863148566581a001823e08e4898c8a82388f64ab920f548920e194a095823d62682389564a460bf0f583f20fb9c8d82ec3e20f99d057c6c0267c660b7025961b2929f0d224c222586478b5828c5654446f321486f23aa8ebe2a98ec23628f4208786fa33246f71db87891bcc852224887a1bd821e36a8d8a3b08f561bc46f71bd87063b08f3e33247271d187262364a6f29c8a6e23660b30f883ee71660af290840a7c360ab239a07331589524fe520f255920d21cc69221c520f81c8c86322920d81cc8e681c93fa31591e5823e08e4a4609747592a2824cc527c4ccd67c48d21823c8e682393fa81c8c56565608f3218c8a58a607331393f9806cc3e7975f3302281e606f8615556cc4e5565d7718d8b0a78459e31a4a0253e0c82a2674f6b6788dd716d979282688ea34382223e04d0f8268956316a0023758f6a343922d678d9e208891e1678d61a4784f8316d979282688ea2558c5a8008dd63da8d0e586922d390ce423e0579338e95a95d9e096561571b21488e607a95b259096a232281ee24184da4fe8f3e3d4987e75d89523b08d9a5ec97668068eae1bd973507ac8e632193fa33189523cf8f423d48e562a98d9a348887a07a9536194951d07ace5625e885207a98fa80681ee57f8ec21bd965907ac97a58995f63ab920a579825207aa07208757132399693313967b25593f959ad66a829952959ac1ce16d8e22488961b09495cb07c958b02281e5388c56663e8e563885523548958a586967a31489061598e2e3d555232398c4e25593fa21d8c8a37595225728f6a4b856073ae8e2957ec8f63528d4e5e4961a59e97863df85665c68e2a03a8d9a80655eb58d962a3df899e57a880220d882a03a95fa7cc960538cc8f635285b638c8876254a0925a1969259a965720d899d57fd6863ab966938cc97a32281ee21488f63aa8ebe2a98e323b08d8a3d08f2a33286fa57c96865a48f7e59655f319499e1556c8f63528956353887656995225668ebe3df81ee362955a03a821d578c8ea352a0023ad8ebe7b58e2e36295e23ca85665a396823df80ea595456718b8565578c8ea352962e5888f7e26795e2200883620a80ea57c9f3257f567303a973226697ad584cd4a59c96125e684da07b865232385865e2977e38f8f7e366971223ca0a932be08e32b8c56314961532be08e32b8c56314979e194967532bc1ee32b8d4a8238c56314967667897825e38e3e3df8d9a5c5a0ab03aa019823ccaa32b8d4a8228c4e56595a23df899e823955535fcd4a56a951a56b88ea07b895625e8c8e56795923df9552267885220d882a55a95761a486d235f60a7241a0a379f98f938ed63a5ef8e3a5a6609f3d892e1826d672584979a38ed8fa19481ee1368c8e38e6097585979e5e5967607b8c8a63e86521368e3b38e8f79824c6521369d71823c80220d80ea37c956d822d5825628d4e56160871b588261d949ab1ac81e226a608322b8991816e05a1d5607f3638b1581ec5ce45a60773138cc581cc6f63b0606f2ff899181ac82a) (ReplayFast.packedGroup 6 0x59d83da0fb9b1559ddb360f89c4d59cc7f22ec566f06f851159ac30e0a3565f2f38671596dcca0f89bb9595c30e0c69b2d590cbc20a1563f0af8f6d585c15617d561334885f5582d4c20ee952d581c3266bb56030e09f0957fd5925a084da58855fb29082a939aca7a39a505325788fa3b64d234148d212dccb7257dcd3e326cd423268f212dccb722df95f3799a03157acac282155e727389f231b55e3059815a01755cb09d82720ea55c7025888d56ec096027888556cc9da2798bb156bc9c22ec55830ee9c8d55ec96e220557723fa08555bc96e1e5505305588fa2578eda357905241391de34495630709e7608881e207e9e820954c3f1418c4230f8d39556c1c207a9e76088825607881fa63355373538cd654cccc679f8d1d54ac77a01746a723f86a534ac8fe1d94d230558d2a348552335586711f4c65a1f454ef02280922214d2b476808a25b8ccd1f4cb5a1b4876e1f48d29412c6325654d2334891d93cfc6228048615348d04a41181c21da812601781fa79d476b070825a09581fa1da45877998d4107ac96e79d81c208888b607e82562218126024805d058c08e82b41571618162476816216181ea564957a179951256581563489599395c12605e4d23088958e0938d5638c41572558c4e322904a4118d4e33589063cf8f424768e5638582223488d0a1968256530906205595622c2940547bcf222e6cd3a2e68d3d43eca9a43aced2374506308889720934ebf24f87c538bc8b62348761278de762358eb1253c91e224c22e18846fb2788c75187d8fa39095f108cc22218841c308c81f2094416316181ea179816216d96224aa977e23a81d643e90fe0888c725eb8c5a8008ebe38b86fa62f91fa6b681fa0958636049949e04f805d058c58607a85e623d81c243a90ee253822231c9782314816262f91fa1e581fa095861e142897204989c62789742017813e5228b4675d41635e08c52088960a322966e47b889259b82225828162094865219388d65e194ee3ac9779253c58607092911b3ce7e1a641c3179858607091fe0758c7231581ea6b6858607085b632292ae18d9712161918635284b619c41c30758c5616181ea17981c231c96261b395be18b9ad91b3d626088906241998be47e9ada07e82560498636017813e50941c30708c8a0758c5616188f607a85e616d8c72253837e6a39ada1b3852608e91fa6ac8cef1428cee188494f16d8c561b3867235293fa25387951b3d686088824e25586ce2478d4a679a0c1070c1d631581ea17986021368c726ac85020708232094551f08c9ec1546dc5e543c3d6737545b0888255058de7675c81f21404157058815679d813e7e3520f08b87962478621482dd1e06799c147ec1f262f51f7352867147bc5b6352824e2538e365e051bf33a97de34e4f6b1f888451f6c76e1f64ebb07e9f8d38fcd5a38c8eda38ec8b222d97d938cc9222479fc634e4e2b2e38c15375c96259548a77b588a5343c90220e89a11bcc16e095458707a85b634485863438c8a38a88e61bc8dd638e81ea34485863438e2a3758e32259899a47288e638f8c4e4794e3f1a4899e200a0264778f824744e331bc88e63228d1216d8e3238ecd4a3568d5e4798c4e3318f3e39598fa5694e33344896647396564774dd717981ea1618d0e38a86f2259879631584da0758c7237546f334489661e585b631c91c248c8c562398c8a07581ee5fd97121bc8d4a266921538acd0e16181ea34489661e585e647592221368c724a78c5218b824e75982261404d0f07a8d124a685e607a8d0e34491e1343cd12259879616d8c7223a8d0e38a8c5a4b04e2b25985b61e58d120759ae6075896657892c1343cd5a3434dd76ac8d7f14082260934587179858607a8d124814d0f3528d0e38e458717981ea344858647e4d132598ccf088824d161c1ea2598796179858646f479708b824d1e2c9521a48795161c1ea1798c72315920a47b862e0759ad907ac1ea1e285e647f85861e29f3207385b623d92924ab895631388763af92264768e2e15941eb33385863448c5207a8d5a2598eda237899a1e28c727c685e67cc8f320739fd235f91ee47d862e03a99a935fcc5216d8c8a35f921648881ee1bc80ea5f94d7f18b84da7594d1333381ea3568966266878a1618c727c685e67cc8f327f4920a48c92624a784da03a8c5665b4ccf07a8d5a1e2867213091dd32bc4aa19c490b3229711224d66e13696091b3d71238d966d161c1ea17985861b39205161df32161878a48b487b2c28d11161c586073878a478929a16d8956316856638a8eba23a88751e2c6ce07a46f75818565161c5865eb46cf57292d9161c1ea2598d5a3b688b222d97da4b041eb7cc81ce17985b607a86ce5a697925ef979658e95aa136865235288ea32381ee1618e3e366821e59c81ea1799f321b389665eb46cf07385b61bd86ce5468dd631695e225996211bdd5828269612259977d1b3c95607388ea1b38c5a3da8d4a33e959e56489662679f52)) (q (ReplayFast.packedGroup 6 0x758df9867c3d66e4487b25688791bac6ea2a1619b252812e1df619722d9bb10f0c9be0f0619376585566db571b5c69b5275285326ae618f3a58c565e3618b0f282f5861c9ca2768ac9851c9be8515af727b89e61a29af5860c4a2802848937cc0ee2048a8e37c617f27389de2b2617b17295114fec8e64fe6177009814985cc12685bc0b605c616b16b85a2325850d853c15685354630279461859c1ce1e546bb1af86ba7bb808628c83b5858cbca34d49133b28911857c74e2b5615b025a119855c1be143612325b888e4b3a1228054ca730c8c6e26f8ca5854c2ea0bb80d20f25ff323e86467db98116b0c6de3d858d36349ac179ecd5a7fc8ed91cdc73679e47b729387b54b5c8e64b5614f12d8679852ca2a2b1a1472748b35850c096079613f1288665812cd5e812613b2c2948d1e7c9c21e7613702d80fd7a1cd5a7a16133356866d83fcc8a83f5dab76a9b660cf9981634c21208698d184bca460249f8584acc9e35061271018b41848ca3a28f888d6b0dac20839981847c6de1d955eb23f95e9846ca427c361172929f91824cc8682460df25b92ce837611328e8c69843dc9a71683ee6c9610b25b8949841d6026e46073176a071515c3b601e94560ed6103355828921eccda21e60d72c989f9515d45604060cb8359cc521ec63221e49ab12c86711f9c82683241e34a9997a26a961e5c788f61738c8a1f9958e81c977a078a1051f9d97a5878c8a5e9895a1f9977a55b967e38d958d83fcc8658d49ab83f977a26aa102841d0f243d81b9840d0f243d81e983fd97a5878c8a173a07256341bb0889e76095812606e60fb0b78a857fcc8b27fc600f322a00d83dc36a83cc0be04160ef2928c6d83ac6161628479839c7f61ff86d621360e333a86214e0c0ea4e04e973138c5255f47933858e962568b0a1e460df7bb888d836c5ce176951575bc02600a8171386c9022088e19718c1de078805d169c5a63425c532ab8aba3c8558b562824d6f0db3a8289c5168bdcd278483e26f056d733a889154ed6d63148c4e54e56d75528c565b55a1b6969a1a0f89a2d183dc627299d6e1839dc5718e0da723860671860db184860a75860d771d8cb673460d311a8d45833c9c22748ad10b8c2e20bd52e773e9d0e21a9aa13bac7661d68a327e14def02d8cd301e8105330dff24b98ee91c3cdee1c34897330889633460cb2e49fcd349cd261f6cea61f6415f0579ead1bec9c21be60c3240882226547e725686921f9607323d81d681c60bb22b899521cc95221c41bb07e81ba01759030cc990154dcc8654d4133246813137cc8e237c4ccb23d8cc90b8c2760b8566b28396695e0c5525e060a30f5a0b93cac5be3ca580b2919809800c36a817564329a9641580c0825805f6723aa0010a4c2620a4581323e981154ac7fa1fd86e654a52eb35586693d8c8567d947e731392ea21b413304c87e52b7cc863d88add332cc8a1738cc96ecc68227b89ca25b9bb174ddcbe74d83da77c5db376ca0a2151855a6d960a37639e121539b85444dc324445db376c9bc214f9e1137ecc5a37e887570cd0d62c28ff5646c6821a299196bfc2d6121495f23e895e22056071a089ee27288fa2579bb13dcd6063dc83260cf9afd6eccc6e2205af733d894967bc9ca2798b3a0518b3561bc3820ab560767b9c320c29bb13c1d60661b8f066bd832e644478b2048789543d50e6d1604b12f86796fbc2222525b371a28686812586f581995a6cd830a6fb58470e19f25221c96e2215837428869242958132578885602c87e1b152f323da0a24bc5803602981261183ee60058130f69811602d86e60283e260d60af009803a0525f8b0248a3e7e2609f20496a5826cb862de89f9825cb5a5b257cb0549289365c26636557c35f097c9604c3d6604608f28d839202082ad7f1c37a7f158170e797e330284d524ac92e24a86215f0d7c25f8832e60557c30cc97c1822ca762fa828561cc74e04142e327682e201757cb60297ca0cf9871821ca760bd602702f80b611f6013490869248d5fc729d80be0bd5f8f2b983c55f0c34a5f05f8329e82ed7ccc0ca0ba5ec32b88b157a3c7ce7a354f735394f560ad81261b830260a5e8302f82f160bc0be0ba582329d82f15fed8227a097fa0cc982d7a0c31a0c09815608d80a61c830e6085e7f35393ad75dd30a2d6939975cdfea6335ce319492116b9c0aa5f95aab29e82f1678c0aa0b359c31c28a9965bcaea0f1570b20288125c259032838a5a43e828d635ca5a2a658cf02b845e5f94b132b88d022c4587f12f8d615fdc97e5b657e729882c95f6c12605d57b302b8a5e0b2579f0b2979b2a68ed2379579302d81755e1ca7a7d85783150854a6e3577f0199e595d9df022c5573726989b22c5571b5c69aaa1559b415c6c52a1499a855a8cb821b887ed5a7cd4e7e056831d08a3202186c51e2c8e21e25533321953159ec6ee2b1560758183320c6834a6355607581833e0c39901581d606637567759d9c8a6e083d67405677) (ReplayFast.packedGroup 6 0x27c09e57155c33ae88d91f7c6d220387dd367cc4e3219f1106bcd9e06b555b02d9ed1545cba634f52031a487112bfd202574477f2bf877d533d05231c9db9480d06a480506f8ab81e941ad61e41b906a89795c258b88f638fa0fe58d9632545a0da353a09238d865625594ce556960d186c7e218662f344d86564575f4b2929f4a18560e34ed8656196913665e9325168c27a09d85a14f8ca0a4f85e5308ea0e126dc9b60b343c72988aea11183c578fce527c8818226c888972adc8a70584426954da736982c967fd9fe794870678f593772a870664d5b9b1c19b998bbde1a726844670962eb05b8d4624f89461ff88d209753fb355a1b5315cc5617693f98b9c04201381798b8cae67ec62cb8b3a2c92eddeda2ed62df45ca2db12693618b5c47a05f62d38b391e18b2e2ca47962cf8b392c231692998b3cc52315929d60dd83642762cb31391d5880c2223e38f8a08a61ef26fa2015b4c6fa080553b54e96f65b48c5a55153ef288a1ed3a5ce965ed959e31697894f9cc0e13353d74f993ee4f59171828e2ca82fa0a270f62cb6cb9b860f79b098b1c5c6039821d8b0dd9a6e4830670961938648cba32c9e05864de1e32d9e094f6c3360c79af13c9d3da3c9a1916d0c55a6d062bf14b9d51148e2be148854e6d162bf6d485367524bbb2ee8d398aec98632788da24d8d391c6c6921c662b701f839684d62b310b8b658abc08a06e61d3258a1d18aac36e60862a73578d0d8a8c8b23b6629f3578dd58a6e28256262977859b920f99c998a4cb2a27e411311b8f6a1f8898e395861a2108d320445fb37ec88894dec0e64de5f031e187021a6472730287262b5400f22d85960034b132868b11003c00e0bd80d22365d731588edd6d2cbf20a14b130fe8b127c082996b3dd720a55ab36d29ace8a4855a1499ab16d2e2966d29b8e14e9b456d2c52a1579b498a5da826a2852e6a362936b39aae14d9ad96b3c562155853275953bb00e802a03f53af4eb806e01d9acd4ebda8a01c9b794e9c59a7f1539f1d4810d4e1c7462b5534728382954ccc3060a5531f3798e020f1c2ca00483c53f0c9460974f2b2e29e668104dab4eb93662598daa4e793ba3b2cd5e3e04dab36aa2924e14dab4d993ae4558e3e4f2997a4cc8c8e07b897a23c80ea1b4a2963b08eca36a8f7a3f093a63ca931d3f0d366455997a4cc93ae38f93ca3f18fc289790524d18d4a63e62974d993ae21493a64148d5e4ee62934eb9f524ee5b4f35789a16adc0b63955a938a49ab66a4852a6d35ab715585266ad62936e49ade14c9d698a3d9ae1c19de98a2c05200d81498a1c04e00c81498a0c03e012817982acc8682a57c385482ee29d97c189fc3b60e980be0be57ab35397a9879c2728799f9189ec0820ac62774c68a8e553450730e850589cca0229799c189bca0a365a26b1a6a26739c8dd94fac0ee20480194f5d3ea3578dd64f55d538999b4a759853e75462678999b8e1469d95899c5161499b6d898cd5a414625f25993f1896c222802825d7adc7ee1fd86e605c5ac702b842a0b2410b02f835e042416b05a883d6a1c8562178c79558d61217c53f308891fa1e5956256253e31c186994f6daba6b1855a6a153d74f689664f593e24f7d05235791714f5d3f223d8c4e45c8d5e3438f8226793d64f788021a4a1c603a86d27ad6257010804e05c561758585f104cc94204c487323888713b1c97a3b147d332387d11c6c8e21c66033327a031377c8063774e1f8848e1d894c1be850537b03a93791add61a1ad9f0d893c0ea4e1624b218885e14262477aa846e8896057216a055818cb8a81862437849c960f79d0d858cbf6858564f18a964d88fc7721fd623b2b08755818c7728185db77669db60fa9c7988dc9821dc881e5a8946a2ca8b2265a60671dca06588cc4be4ba622f1ec87a61fb622b39c8ef1889c7722059fcd811c9825a8996b27e9eba65a5c2f327a0454b4d9d66e8830a70b48774b48875888ca3e7e1531317685de4c4580b286828d026c09a602621f3998de5886c0967c262170c59ae54b3dc624b3621309e8615883c09684547131b488061c4620b03282f5881ca3e28e8881803cc5280362032748b39225c5d6225569f5a78b4a4b561ff27a8b3937ec95637e61fb3018d7187dc0b60176077239a07587cc4520f361ef019829587ac7aa7df5ea32469ea1879c9ca01746b71ad888d878c96220d8995877ca260a661db0328171875e1a62e29fd320a891a24787ee2338d35677c80667752d725592d5225ca8e22557037c69fd14e5d7022a3939582ec962206a0ba31f61d32068995873c39a2b561cb3548dd5871c692239895221b61bf0f49fe5863c90220889911b0deee86f86c1568c80a1e3464723e86453a5e18e3a595a1870c9021b588221d64c631a18c6186fca3e1035ff3024875953bc96623e94ee7fc605b20886d6240a05a38661bb28f8a2a1d561b73278eb186cc13607d61af3548eb186acb9230661a73548f81868cd523df4dfb)))) (q (q (q (ReplayFast.packedGroup 6 0x22d98bd3e1cf9e3e386763e18c3e58189663e6879679e8faa23981ce3eb8c8635396923e885b65064f9740586924044f9303a92013acc86a6b54c3f19d908e43f805b581822e259805a562467719d90fe19d8c3e3e94e8f35390e5367c4be052467736786763ac8faa3e7a29e3e5868200d89ee272804651d96063e481023e68c6a1a480ea31399cd367c6763ac80520118c3e36784b205e9459367d52265e822226286022169af625b88f6199867216d8d4a442910641990ee1948d9d38bdc8671283ee6c44c3f3ac8222262860221689661c3ce3e6bd46773ac8602216867625f89663e88e3e52b46773e88eb201480461c39bb2516867605594b619946773ac94be4b688d665e8e2e35095b230f85f619d4e2f27289da2b294be67b92da180805a27b997a144868200d804635280fe38b884a50b8e8e4e59e2a75e860677b5397078939552fd97a52f85f63ac8d6219b54bf1c39bb23ac8d620558052011945a19d94b712a8179528c8fe55e54771a080361a18046240947620e94a152bc2226bd54ab7269d120f79e15528c0fe1d6548331390a551ed81282d895d3acd0b61808eb242b896625f803621680468809af551dc6821a194753acceb242b5477240883a88e4eb3354803601480468808f8e7e688b222d8eb205e825d018c06207f8fc151cc47205e506b65e9069512dd525129b42148544b754854614854370bd848950cc1ee80898f950bc6821a289721f1541f1a499d1506cd5e19b4b6f0e4a2792dac4ce0b584d526ccb6a26c8b6d505cb2e83554131199f61500ce6638053ef15393ed4ffc38a84551971009845464c9663b251771038bc23c1516b22d9f99401d94e400c19262e4e83049a17639547d71b486921db87123a087d5229c6d222987113f7c0e603a93013f6cd4e8244fd73538d9d3f4d8e60c59af13d6cf5a6ae821a6324f5b084820e65c4e431948c8e39098f93aacf5a3d780fd397ce5e8ca942d397ceaa4644e433908e5d3b0cd528754eab504917252894b607b9006400828a38f94be187a25e5124e5f07b84da3974cdf11b84cd30fc46e5164b9f7fa977d172d1721728b9e38f8eae0a2997a30f947a5068fde3f6947e07ba25e50d861e5004c3f2e79f5252b997a38f828a2568afe52a8ff23fda0fe173a25e23d944238d94092e7df52462497720a9b4d172d4723f48fd60a2917638f997a8979476505943207b861e4ff428b0a285ca8c88d4a30f87d32598eda1c3c8b679d428b52a8c3e3528d0e51c8c3e352828a46391728d493d68a7947a17294ba204870e22d98be5118cde259997a3e0942a1f49481172d1722e785ca30f8e3e3528d0e5079a7225d8b8e4f5817e30f828a45f880e05480ea69098b620d9fc925dd41e69c91962e78c3e38f8d4a84a919245f916a25d86d232281ee23b8c3e35290528a7918245e88523138ec23aaa1c5507d41e2e75a7330f8e3e3528b9e3439175507cb8a7284b9f70b8c3d1c3cb9e30f45cb30f8e3e462a34a30f8d4a1308f6e4148d0e8a7919632e8cb21729e8684a9a7250b9422505941a1c3941d7a1e34a30f8e3e3528be62679e8681e51974658c3d728cc3e3529a737f4a1a51c3c95a1c35a2b68a841e10c9ca168ada721069a2956ed5ba586607b81e918d1c3c8e21a488061b4870d8c4c74e2134c3f30fa3118d4c4b219d634f03a99718cbc9d6328850e16a53e301a93e14bacd4a19b4c3f45c949a8d384c24ba8d4a8d4918638e943e3db93d626194064b6997a23094268548c3e8cb635346f91858d3d1728d2c28a35286751bdcc5a0759f6616f86f58d1d3da64252eb526828a45c84b24ba63436f89a321109c3d8cfc6923775bf70af9bf58cbc2be8cb633b218885624e95898cdc07e07942570968256235894634e63330bb9f320ba89da00987698cbc4da6fdc64e6fd631f2099fcd8c5c9d62b4428b0a2a31617d625b088a25a8c6c08a093428b0a2a31d465ce3e463428b45ca31a0a293d6465a32b65e91918c9e29e2d15197353919652c9c2f38f9189465cd4e4fe997a465428b8c7828a65e8d4a464917e353918a70b91957a1c91e7a1516f200a30d0a2e31a45ca31e65e81521f284128c58f6e352817e0a2a3227a1891e464916645b918a039862e3df810e62e428b352828a8c8d19635391918c7d97a463631b352a3123278d3a2518e5a46163178c585e645c63178c58d4a41496158c5d17252684c247d631352794a635394a18c3c966267630b41481558c1ca2a2f08b398c0deb605f47371ea87358bfca3280562fb11a9aa9862c8da166a1898bdca5a2a68eee39484463655fef0249fee7f95fc33038d715e6c3265e659e33948efa67885ce2a7579b2978706285979a365407301c9fc1876cbda1225f1302e80fd5e7c30e29780ae5e75dbb1ce8101643c36e643586f2978da558dc08261b56331e78b4558be22a2a84c671bb810114ec86a01c81b630b853a319561f3599f99583c4668764e7f39f8291574c8fe04355c701e8101) (ReplayFast.packedGroup 6 0x287521f458832a094983e24e893624c89161988faa619984233f855a479517f24588aa2fea06d458d8622158c71405cc72618432b0ca98312d5c86a56144e73168c52524432b0ca98560cc98420fb885609484e660f432b61083ee094983e215832a6078302139cf6e05591710cad8420fb825260f893a24d83763db832e5f19fc6162984a188983a14986064fd4253139981e094832a60c82762d597ea06794525f14b57062819a5f198522d4c07a02f837a61c432b09498320ca98420fb84e6607827616d827e2d4840e3db8b560ed4b530949832139981e09d8b525f18b5751481925fa4b53615825260c98420fb85b609f885603783b652b87067e2984d2c4c7065ab45ab2f38aee2ec4253139981e094985e3dd917d094cb4e2c48252139981e16a88ba24c87fe19298560ce921e24e893622f9f323968d464574b1309485aa2d48b1245897c60cd93324e8930e2d593c24058c0661553332d3893622f8d45458c2522d48b122d385aa139981e24d88be02f9e8229d98560ce8d464e893c230398521f38e565fa4b132d385aa139981e24d88be6198d362c49e8229d98560ce8cba4f24b1361098662d3893622f8d364cc88ba24588aa5f180660cd8b124e8985a4f08bfe2fc98522648766203937d2d4c4e6487981d094c2522d385aa139981e24c88ba45898662d487ee7b2921f0da917f08697c52d4c252458986616a84e6607917e615833a2968b52487836a4bf521f0ce90172839332215921d2d4d17e6158a5a0ce8a0e4cc84e660788562d68b52405836a487d7c601993463748ed22a58a9a32d86ee1c198627a5984d405c33a28398424cc939a3038bfa614941a616828e3748d8e3b490162a6517f16a84e66078a760db8c067a097c60cd9d75458c5aa139981e458917e29d836e7a097c60cd92fe2d6935945fd85632ea09653751633528b4e139981e24c88ba24588aa1ff864a6158eda32e96dd094d84a16a984224e89362308d1a1889866094917e19591b212f8bfa506916145fcb4e24c88ba4678b5a487922a30387ed16ac4e6607893a24d893222e88c211a84661ff825e18885aa52f921d16ac4e6607893a61085aa12888c2119825e22e893211a87fe52f917e18c9289334c74e33454bf139981e11a985e11997ea1f3985216a84aa12c88c224e825e454833a0cd985685797c516ad842139981e612893a24d86222308466097846a61788be834885e21885aa14482d644e92560ce8d1a6159866301924916ad84a16d88be230983a16a860615b95b552dc6ee1c1870a613a1ea61454af4cc84e66079902062985e40497e951dd8567e5986151cc1865fa533314f9841288ca2e6a149ff06797c5269c1a661444eb27f8a226a19861139c8561398a26286984e7e29859139c4e63768dc222f85b623082ba16b84ea0c188564cc828e01d984e7e2941a61044e722f85b623082ba16b84ea61285760c188561398dba36f94727da82ce61589a64cc8076019984e5a097c551cc306215800202a93324d197c628998565a0984d26dc0ae11582c113ac51a8929839139d842612857622f85b623082ba16b830624e8936217886214f8622144983a18184e613a801626d545301e885a218812687d544b506981a0fa97fd506c3fa0f8985943ec30a419ca62633903b8878b6540dd0fa796502f215a109014c0460148171406d6e635396e13e5c6925e54f273c98f965e09a8a1539ad9148d01a1489d51409d566204954d408c03e0128171406e2be5124f973c9978214f85466a34f770da906532fccbe4084d0b313a1c532fc05a1a1868a409882a1fb8b4e3b0903a27289ae40b90364068c863538cd644288e631389563dd8f7a2a98e163b5886e3428cbe2c08a8a423a05a3e553ff1c199d91a7c7061a753ef04987e20329471003c8d60034a1f01aa26d1b3c0761b3453b28785394e7ca167c04d1f2898d1d4e5c3364fb52032bba30546fc3a24e740732878071442cd4e7f5410b020810930ccc32317413324c8131441c0824ff50ff0ff984543bc40a57e50e76cd8059423d91a0164ec7124917125acd4e3b142e716882e521dc8e621d46b725a86b53a9c8f651442e30b882e9347c0761a847df3478ea61f742df0b785ad421c97225b9f851b3ca261b38291419c0be8be50172048b1534ac0927e287be34aa029404c4725e14faf2869e590d3db726d88caa6db43130c48fae0d383460d099113ebc3126419bde0d29bfd0c4c3123eb83160c6997d3ebc312652832673b43130c483220c799593eac98a25288c20944fa7286977d3e8c1fe85a4f9f1279f5a0b141bb088809609c81c2262825222d81e606e896e2728682815a01e2204f874949242313924d387c9c67a9470f2e9a2e919dc4120bb9bf5016c676016870e41f4c3f2169af51c3cf8619d805a4218966088898a216870d016cf8630f805a441997a62f906622d8c8a1739bb243b8e1e07397123528d4e46f9109387cf8627b87962478e1d3e6cd4e4314f8f)) (q (ReplayFast.packedGroup 6 0x4d091523e885263568505149d21e4c392f5141d306193932d140d1ee12884b61538daa15681c23e8850214193261709b561499d4d141c54e18b8505156d1ee12d854e456862e44d454f75f9b764ce854e1529dce1b29ac9141d34a4cd85c21369b5675f9d4e155855a3cc85066b8533b75f9b761469d553e8c1c207f825a3e8a32e7d8516312f84b645853338bc912d4bed21e4bd92fa4c3c6524c3521f48786561939339487d326196934d47bc4b612f8662458517f12d85f5458d1521f493a9161c9be2748585359cd6626751072068f67258899d3c5d1a247c864e48446472578f661914e4b3518be234e4e0b1f88841372ca0e0cf9e59190ca321904bab0168bb247b8ba936ec40e8288289369d99264a86126594ce73388ce63a18585368cf26855852131dd9aa66b8cfa6684b57726843e7094a234f28ad5218ddd22189d6927fc27611e48631849c9918ec63a642485f16f8565216c5e680e484b02b8a5e10a8da518ec63a70547b739a9c251b1c4421149c1d18ec33e6bc46075bc85735bb8d4e5ba452f1788e4a378452b2bb820113aca5a281834632d8a950cac35e7a0426f108996d097e22a2a6401724e8936188885e218850e60e825e60c801627f425321588ba22a87621d987aa5184017097983261080165ff816261683f602382722db945261597ea09b825260f83460ca835e6078a5e10a85723e7432b0979832615834600597fe8459475094d85a61080165ff88560e291060948d7a61897f26138d062d5426f00597fe145826e0e2983d0b3c856218a141097c0165ff83fe097426f00597fe14a852e5fca20e618425f00597fe09b9ef209797c600597fe09ba0b65fc837e085983d09bc25e00597fe618826e0ca82fe0d5837e0e1981e60f98562818cb61ed985629797c602a88ba22a984e1d887062a78eee39482ce16f95510cac01688697fd09bd7f2097820e5f1425f00597fe58080160ff97fd094c08221588620794017215886221280168cd97f1005c6c65fa80160649831005c016094983e21283961b197ea01b8a22615832a12f825e607830e02b84ea3708dda18e9f69097c32a129825260f884a0e5826e60b401724e88c21b1825e0059862212832a094983e31d981e21684a2492426f612806e2889856283832a0f4825260f856a162983a14c829a36f8dba09b8606610485b02f8396217885621682f131dc6c65fa806e28898560c38a5e02b84ea36f8e52372485b26f8c751b1c016618884a21788563828c75076c08688840170ca83d201b8a226158a0e158829a3748ed236f8e52212825260f801661381da60786c60e58da11b1ca226158a5e0c3884a0218dd23b48dbe394885660c9ac65fa8e0a21686c5382c9ce5144da32889856297830e36897ea02b8dcb0b284566124da32128086288985602d8106216c6ee06d41db2168862212808609d80be01781360ca41b7283830e45f40170ca83d201b8a226158a0e158829a3738e7a3728da236f8e52212825260f885e218886a01c86ee04382fe0dc981e076801606d9f6a60e856a1424a23212832a0f4825260f88560e8968261380762898e0a5fc8a2261885620a68dce39e89a601c4e0b4e88849295c93a51749a71bb810d212c84a61481a25f1484b2129832094983e269839a3c597c6019893a24d88be3028a56192981e612830a13a8dbe3949162134866234e86228389305295d7ea06197c5269d7c661593c261597c6019833e13a8dd23b48a0e295985226998d66174a575f180660cf84ea3748ed2283884a60c832a094983e06397ea101985a89c8a9a6078a560d99411269d7c651c884a60c8be661597c60cf8f164878f69212d7c626997c6212818a5fa484b5f193324f098563828bd61bb8f161f888494ccd7c60cb818a5fa8f164cc98564878e0a4e6cbd63da4e0b5f18e0a617521f0ca83d248753330cb806613a818a5fa8dd23b48a0e635985e4fb981e45fca5e2a64f173c5917e5f1521f1e087aa1b3984d45fc19e60c4e0b019832e13a8dc2382832a0f49faa612501710ba2153c5d7c6094983e3c5901648782fe0e68366615981e297806613a8dd23b48a0e4f08a99405c91622a86623b64f17019917e6168a1a4cc98560cf84ea3748d8e3b48f162f88c0e617985229699c13c5d332615917e616832a0f4885624588aa61989922f9985e3c58cfa405533324588aa3018c0a264521f5f184d2487833e0c29856607864a51c521f01984ea36f8e52458947113ac32a0f484ea7965163104846e119985e6b9981d0cad1620bf939a4cc921e0ca891622a941a1355163458806601b97c64e897f1458d33248791620ca825260f93f661594ae13584ce0e5836610497c66078d963768dc24d1855a61054af4e693320ca891622a941b30389954fdc39a30184d54f2ca321d653c321594b54e8c856218a3354e6c32a487933224d88be35c8d6a2f88d454ccd21e61993324e6901b40696dd4e6c93622f8d394ccc91622a8ed9287c706) (ReplayFast.packedGroup 6 0x5579e152ede18e299c17e4fe9a6510dcf8e7e6443310c816637184351edc6ee20f443710d87b619b867213085f51edd6de57385ce4a8443710c96da631997a19b917e19c40b329980b20b244334a9924626a92462ed9d1246b8496453a05246b9d12774843210984361ed4bb749184c212f918645391da0a080e66e4916266b47af2e387ad059cc461f481651bcd9ae12f84ba56f4167311997a1bc968a05989aa2ed54cb0f481491bccc46059968a1bc533f7f299ad1bcd97a1bc86721bc84be130945a7cc9c9a7099662532933e58f9425532d4d25328652774568b311997a31181662788c460598d9e5a2576b6ad99ad5a2d4d659195ce1939dd1367c2220958e3209386720228126367562b0f484d5584e28e78248232408821059cc461f481663114bb759195ce5b98e4254f46f377492662ed94d5059d6da059884677e974a2029769059c16608886f265e962a7748bb6584562b4999dd1584d4d219494c9499d68a58a864e53f416765e822238c82566318136093816619c866e070850212d808a0ffa2b60b89b9266b830a7094c476198c464994dab0398da94fed23e05491a1499d2467d492174149855469c4ae17b4f83064819e6998dee66b4c474fe98663119f567e688fa7df9dea259899e3e0926648589aa05f9a660649d121308c0a0439dd2782a28e19591a5311d3fa6198c4612c9d1206a81920679dfa69999ae02d812601e81762099ff94fed8664fe8ec22599f9a22c899e86b817e69981927448be635053fb61992ae489926e4aa895a23d93fa47f85ce3229d9a38d96114fee12a4fe8b8a46b927e05f8152699521748592214a8c5f2766526749e92a21a49265316cc5a78758c72d08ca278558b749886924a7587f49198734149f56615df7e6159de9619d24a4a9985e7858b42414a14e7d5a14a2b69e09617d0527d59f7e77a955e853985e0439863744819e66b555f49c955e1a4972a2c2955e1a485c9617c502414a14e7d5985b0438ad60ff94b5328cca25e9549b280986d328cca25264c473119dd1615e01248e4ca32c297490b7cca20b758536e1851a75856bf5bb8b0a5af584f61f866d56fc0ea03993512edc65619695bd225cbb62254d272d6880a0548d25612cd5e4145843054876d60fcc7278747b778687b6699583b7229dc210f9c1560cc18a66a581f2ba80aa2988446606c2ca8878b614cfc3ba56f82be4cf57ff32d9d011aec6ba76953c30b693c15fcd54e1f157eb298a2b15f1e2ca8b4579f581a25d54ad34254a57972809ec11a7ca0a1a74917245a3393f5c8e63f5400f230800d4e7c32689c4dcb0198dc914acbc614a492701a939d1cdc0921cd413324981315e1c46e44a53a74e9a1d9044cbe604457830c9a2f55dfc2768cc5747283979d58cca3a58c526b1149e8d37ec8ea37e4c570758c55325cca23254c633188765325c8ce3259fe1419c7ce1179065201cf2e51e476f1db8805339de66858468b1a1868a49a4b9b3398b995d0dd92719845268f48072019fad3aac8563aa56b72f99df95a4c8568819f79598d68a53f83ba52955fb7dd8b391f5c8e220187d5486ddee6df830e7045217485869248655ef7a8a18d3a7c81a31f48732d288712b3ca322b3476b1b488063a79ef91c3c70e070805a1da470f1c3816e23582593f0ca6a56b82b53c4da323c49c3d1ebcd4234f88d63f0479b1e687ae25255bb546840d3a1cba60168e852e5cb9605f55b77529bfa1609d7d1f6cb5a20287da44255b3247a2a1561ce5236555670c09b7d208c822268555f84e978d554e0e6211554f2c8a29149ac7fe01650d3043998d433d742433954e35696b5433d54e352926a43490ce5d1997a89795ee5988e42557554f1f49269191c9ce57986454fce2124fc4e7f39f8d1d3efc27209d95ca3c18fbd551c50a6ac551b02382b152fc27a09c9ab152dd9ae6e4833e78254af719844268f54776628326701532b16f932951cd31279c53a34c495454d3c3d67254e2f38b93a20f8934d4e8d3a26df545f271a315506d94e0f89921212ca0632a88494fdd3f614c95194fddaa20f59a9d155c3e20fb85566a553cb22b88b22a1443b724843a68953c34bd84794e8ce2e0f69b314d3dc860f59cfd4d2e10e4d2a19e744534b82c83da6cf53431a1868a1fb80594cee0a24ce93420f683f66c653436ce83ea6c0533b828a0be0fe9bc14cdc38e7c9532f47f922619492b14c9d3266d49c660f59ce54c9d32670e83ee6c153270f883da6ca531b6ba9aee0f69af14c3d30e6f583d66f8530f0fb83e26f352f72e4805a8264c4748991ae19592b110ac42a6f544fb27c8c9601784fa311476b7a28769084d2f6083821264952f7631821a6a6521f020835e7c245531549d1d220d5ba22051ef0d89f25458c0827c2513f14086653e8c5023db4dab03a913d0f2c3ca7a04cef7d58841156d052079450314084be12d9151140c502149c1c208e8dc6141ccee185450312f84b64c683fe12d84be12891ee4588502))) (q (q (ReplayFast.packedGroup 6 0x15e9a65186d39e3bc8e724f8938915ec46e2f987e25e1861a39581fa4b6428f11a83564049a6606396b613240037268ae61e083e615e99ae3dd9c260c38f767098a5e72683e62b98a027ec9a662c58f023c28e527bf8ef63eb828e2a5800201b9f6a6b785c28ad9d9915eca021e0976637240230a68012029857a7098a6a2f69e161e090fe6e49c9a2b983e61b382fe0c299ae5569a6602b811a2228df60088ace77a402301d80211b3d0fe6e49c9a0f98a6a2f686ce6999e3e36f8fa60a499ae77a839e2b3c7422b346cf2f6846e1b39dfa06899ae0e78fa213446cf11b90fe6e48a6a2f687821ea87e277a8bb21b389c259e457b0a680122f680a611a836e05184c90a6c0120299e1a15e829a3e099ae2e79e0a3639c260c98a5a66b87821ef9dea8a38a0a097c25e4f84d8f004857a0a6835643b4b9f004857a465829b15e80a66e4829a7828b9e70987b21ef8c4677e9dea39e86fe3be81b5311ca0e1e087b21ef9dfa77a80763114b9f786829a7828a5a6e48a0e15e8012029878272687b21ef9dfa77a80761bf869a39b8e7a3b38efa49a8a9a6998d8e52d429b6e48b9e15e9e1a00480a61e08bf23939c268bb87b21ef9dfa77a81d266b839e06c41d328980760c280aa1c0a26a5f941b3132955a12240237c59efe098867e2898d1e008829a21981b2074a3366b74b9f15e8406004457b0049e162e783d215e9c9a0f9a10515ecb9e0f49e1a7858012029878266b8d96726808e43f9e0a2808efe53485793bfd0fe7829f061ea835677e9c2639dc70a5e04d978a58b9d15ed9ae15e9de92e7de1a785801202987822e79e0a5e58f027c88e7636599ae0e08082726863e84d9a65365ce7678680a61e097963c29f163c08e524f89dea3bf9c26365845a7744eff00483560ff9f0539dde1a02987825e58f0a7bf8f027c88e520049b9237299ae726863e6998d8e709830e0f14d8f119836a02d8e568898ded2e7cb9e43f80112e7de1678680120298b9e66b839e6e48a1a2b887827268d8e6999ee618f4d8f2868dee1bb874277a9ec201d8e761a64b9f6e48a1a78680120299c9a3639c268bb80aa0c28a622e782c9363ca1a1e0864a699863e3808d8e7b04013004963539fceee3bc8e5239c82ca00086992edc6fe5d149130f49201048c6fe0488699004c57e244801261880a67859e0a52a8a0274487822c79c260c68a5e02c9c992c7c08202f835e03f4b1b0f49f09244c0122db98611a8c0b6041411f1d38bb502ccae6105a07e4c74013744955e7859d126e483f2286986202987821ea9dea01d801278283323eb8e7e37488663638ed25cd8b1e2a58c4e60f40136e480767859d120fc989a6288b5270983023eb86ce39f8dbe2388e527c89c9a10384163db9f8e02c83a2004811e766457f1ec80a515ee28e4f8812388a98d5047cae62858dbe3738dd23949f2239e8d8e0b09f8e3bf86a22c6857e15e811e048895633689112edcbd62ed47b71f287b5001c26e0019e59166c59a236563f3748ed2635474b302a3111cadf12041872a1d2a18958ddd12557c1aa77e54d30bf9f094e2cf2e77a533f0d59f09485c3d27ed517f1058a5e2a68ed24c75017405a21e5fa51130f48f2d3e0ca42100963537fc3d25804daf0c39e3e36f8291361c3d28464c471bf86992edca6a0e48dad264c3d22d046f328fa01510dd9ae6e494b60c28a2a6439c2510cc30e782416715d9f69029c432259816610d8bb63df810e66b86f231180a67448d863db917e2644d870cb83420d29b9276693367824993104860226440a70298bfe8c340a731184122598f7e04399ae1809e163e09112709846611a9a667869c9a029811a2b8826a0f38dfe3808d8e4859f067d29dea51e9e1e19f806a4de8d8621a81b202381e66b752176e494b628683e6302a2fe2c59dfa1e19de9444c30a0c99b9243f9e093e0cf6e72683e66e49f267c19e0a8a3938a2c29371311c4a631146f310c843625981662ed8f7e04399ae1bc91127448f823db94aa45fd0ee4d251132598f7e04399ae1318eca3a081866994f830cb83160d29b927099e0a29d8caf28d8ad11bcc16610c84362ed86f2311dd122598f7e3e046f32598f7e04386f12edcbb62d09e164448c46135a2de7444c47884a25e6174bb73118bb610486021019c9a0f49e163bf8df67bf9f560f4810e66b83fe6e48fa62b594b52edcbb61329d1219ca2dd2edcbb6311dd127d58f812edc4d27d5985a140443710c8966059822e62798a62ed843612b92a232b917252a934a7dd8a422d14a6720a8175264de167449c9a52a8efe37d9efe2649b927f2808e66b814a062812669949933e9933d10dc4362598c4632b92a2299917220a899222b9fda52a8b46290934932bc9663df8436414a14e4854c4710d84c261c4bb710c81662ed8cae3114bb710c8bb645f92a38c2867945fc16610c8c4710d987d2edc16610c84362598c462ed816610c8c4610d92153e3c3820e19611311c4367d584b64149f7e77a8b42) (ReplayFast.packedGroup 6 0x31c849e54e8e067259c2278f9a610b5c35e0b58f8e3e88cba5bd964a5be95d652d86526644317104808e0bf93ee7fe81260ec814a0f485f231c856a2ae410b000901a41482fe259897e003810a0d6853a1be822231c83151bed4f62ef89d65138cf6212a19914ed12a08893d1042c002406905202382fe7bb896625f800e1be9ffa0429fca040813600f9f1a31c877e212853a7ac82220c5453b00380022ef89d633d850e252853a08893f91bed01a25983b23e78a7a4fb82222ef86fa0c54b7b40689663df905225f822e3c08c2620a805a3eb955e2e18b7a580835a11d808e09c8132049996a0a88149580c3b211c82d63e88f8e32e9e71557c22e0bf901a259897e3e7835a4f494f62ef944e3b688b653ec25a0c554f77ac86fa21253d3259a2993ebc22e0238966040803e5624f9f406897e0ec8a7a4fb8bbe3e89eb21bea192623989633e96f53c0c572406429b0a68f01307c3a629ea27d2aed53a7819c222978f9d212d88a60997ee212989515ccbd68c344df125935d0b2caba2dc400f0b2800e0008f8215c9d0230784dd364cd927438c937e688fa31c44df7418d921379d0d307dd027418c924a88c1e1814c937419196307cd927438a4a324a0ed15cc2ca30785727d58ad515cc00e3e083626f883926538c1e4a882fe0b29d0a00085726079c3d307c2ca3e0951a0e38fad0b2c2ca3e08c1630795193b8cc727434c1f0e386790b2cc1630780023e082ca20d881e0168a3609c8b7240642cb3e08c1600380020b2838e17f42cb3058a363079d0673993d220e8ee22b4810e29d994e6f8831e0b24ee330793d220e9ce63058a3674182fe0e4836265382cb7429be2298826602a9eee73e8a1619f8ae20239c3e60784460b28dda3b889ba30a94b67a483d251e814a31a8126743847e32c950952dcd4e03a96ad4f4cc1628d827240ed01a42b8b712a1ca62606400f0008f8200394b62a193d130cc08e0519f092a1c6725b69e9a53d8a860438c312a1c35a0e296da4239e9a53d897209c86063b68a8629296aa5bb80ea40e54f70e38ad67a696d94f4c67a00380023e094b64f496da051860653d8a4e292947a3a59e067658cba84a9e7153dc6064f496da7a6814642da2de25c82724148eda22c8a865bb96aa34d835e03a8ce231a9039534c8be24d8d3552dc00e3e08c164f4ca3605193d1311df1a03f4c334d885fe0d04a8722b88b22a1a0410c5d53a4fe9a61003c3160038f820008c1630c808e19c8c454c2df560434c4703fa136809843a5364c330e2867a305838a5b690522dbce9631c9e063119d950c5c00e2db8f81004cae2419400f0038f82000801230c83166678fd30c699090c5c34a0c59c1530cc0023e0800e3f480130238c3211f843a004930a0ac8c15004cc320048c1610e847e53c92a2536401330c838e10e847e52d92a200454b719e94d54e2d4fe53d94f9465d7a25ea97a5324e01e3248d3530cc08e049814a0f4819e64a99a664284161278e0e3818d822b3df220f1401302382b200496ee28d96ea2b39ede30ca01e34d401328d8c1e2b08aae09c80122b396f655296b2176a34d2b3c19e40e40131e78c724148011003cace0038f8114eda5a6939a066989a3a33e85393f4c08e3f4503b6688cfa66a400f023903a19c808e3f48c160bf97f60239f9226f800e79d924940ecfd20d0d03a6678342762503b0d2834665c4fd30bf82b12b3cf820008ace3f48c1640e5003067900140ec6724d84fd35468acf0d8835a2b38c168c38faf19e96d92b3c362305835a0238ace052812604b8f8e3e88cba55492a25ba4acf0d8835a09c83d20a88acd3e8d9720629a3d10ec43a108841e6974f8f667818a6954acf305866a3e39d8a7649d8e75f9c662b8841a7ea8ace3ce4f8f31190b67229e02770842234694da2e696f13e0cdba0004f2b0659a31328cca26e1472b02f807a1ca4f0b01e82fe84d4f0362e819a6664eff3bf98e60d29b813bfc3320cb999d3bccfd20cb83026424e130669a55365c07a7fe4d8f06a9df1311ccba5ba4bb332e9d912e7c37219a4b171bb9ff906dca2601d869a88a81b52b3ce66384488b2968a6270546cf0649a59100c40273f443728697663e944030639a310a6c1a60629a51029ca6240e9ae5009c18668c40230629a1d004c83e40690ae3ca4003004829a00080223e0840229099ae6119e0a02982fe0c982ae70980268be40a7004800200880a63e099ae1e087be43f90ee77a9e0a0d5837e3e38a0a4f89c267668e6e39e8a5e67840230a6801200080a66e480220bf843666b8f76709830e5909e09186c07a7c444376e48aee2f380de0c294b610d9c2629a864a7aaa035008c0020a68012029802266b9c9a3dd9c266e484061869a664809e0a2978c468998181186c4062f3846e33784ca15fc39619b4023008828f0689df9008c57e000c29a00480a6785802278280026e483fe0a3960266b428f0009b920ff87820a39c261b3861a77e46cf72687821ea9dea2878442)) (q (ReplayFast.packedGroup 3 0x1058b8e107896686882d63098966868810e0b5800241483b22598b8a2e38539107c4de53544172e28b8e02384160d79ab60c594d62598f7e414810202e8c7253e441740083432e2805a2e382723a082a22dc43170c59a261059a1d042c67204243171078429042cf82003800240689663df810a04382d617f83420c5453b44aa28208895890ecc5fe0d08fa23e38cba4d943174da9366353936d0b5ca6a32b410b3e0800240689663df800e4148b7a3c08c2620a810a0c582d60e28c7254e9a6231c953a60c42d740689663df90522de8f02309831610482fe0b583b27f283d2) (ReplayFast.packedGroup 0 0x3b3042800219c8dd6406410b19c800e3e0810a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,67174460),(1,1409960439649960800833573),(2,14317174956040),(3,17624191819836),(4,3912966606966287),(5,108074),(6,14315832778760),(7,16868545252520),(8,5850371998370825),(9,12113702576137),(20,26218151055),(22,105667),(24,17626459618958),(28,22280832846357),(38,32935873173),(39,16797136145029),(41,2003333144297623049),(44,515680534697786913607719),(66,4620181697323890737),(67,52514953),(68,2374719880105242485391),(71,16455282543241),(72,1025689331948080877572),(76,32131618447),(85,28504847017),(87,16383070527115),(88,121509),(89,5299931857844981254),(90,4042592845553278599),(95,27694546063),(96,10351220562611727),(107,29216527621128),(108,4331841709309774985),(109,3699591431343653),(110,43335317),(112,81555),(113,10351841726713381),(114,12252775786643),(116,1025256141130255059465),(118,16315023723145),(120,16522772804173),(122,14663329332884),(125,6838365632402564),(128,16868546303148),(132,24734928938),(138,13353362459780),(140,65631903),(141,41757835),(143,6838640511356036),(144,16524814698668),(146,64349421),(148,15971291318920),(149,34426666638),(150,41757838),(151,970295056187289522185),(155,10492577332614666),(161,16524545215656),(162,45154860),(163,17620136917001),(164,20075359784997),(165,10280715587439108),(166,14312745760817),(169,44124717),(170,30646816933),(171,15691170269828),(172,31316855428),(173,16524813650088),(176,10347922430381574),(177,10351222040580135),(178,4620674626027606690),(179,55397013),(180,10351222040579590),(181,16455280185509),(183,15898943250070),(184,3284542999021292676),(185,1144975072032375490286724),(186,12530342776454),(187,15829952975015),(188,15828877659782),(189,15829951401606),(190,15829952974470),(196,8175442374234153),(197,11426507809327),(202,15828877396617),(208,2365785408939793664655),(211,2365586930111887994916),(236,4620639442053396529),(239,16524545183911),(240,125671),(241,5378642594998538279),(242,2051487102957728377993),(243,10492234943714826),(256,7330463097053193),(263,15418978291761),(268,4619857596908850725),(269,1967304209571269129),(270,16374310134319),(313,7470923440745004),(314,12674429056479793),(315,3751996576701373995),(318,2310247085608601717892),(320,25950509608),(321,25146504338),(322,32528492178),(323,32529540754),(324,16655125669522),(328,16792295131189),(329,95903),(330,17693851638444),(331,10387643768006696),(339,6556959620233269),(340,4401709954073124885),(341,6202628171389477),(342,17622424167556),(345,2843054472614098266644),(348,17624595288801),(350,32132915855),(351,17618136552073),(353,9024754725782690),(358,2051487104609281724054),(360,48328355),(361,6795940444041697372),(362,8425382369387182),(370,30244114476),(385,34154315905),(387,31722100795),(389,95922),(390,44117641),(391,2310319747458951702),(393,4151347050741056666),(398,4185192348230111782),(399,20493313791503),(400,2273281190502578358934),(401,15490524221603),(402,31319215759),(413,1087826157248697011297833),(418,62490254),(421,11406619798704197),(422,11406618723912196),(423,11406963394220548),(424,13766481482372),(425,28642218644),(429,7508381876430980),(430,619973046514319764314163256),(431,14595962014340),(432,7191382288587396),(433,8385296055686671),(434,32932193941),(435,16236883769393),(442,8671741968469127),(444,31863181509),(445,8601358593589),(451,17546997218948),(452,5911824375046506504),(453,5912387943879447048),(454,1071787896534285455880),(456,15489718099083),(457,2273154701308775977110),(458,4006599574488698505),(461,61186757),(463,43599907),(466,8213379964560009),(471,15970888681608),(474,28391767314958),(475,22962928652814),(482,7985977137737),(483,11687544483519044),(484,7516516383606217261),(485,57767572),(486,8811376986659482),(487,125675),(491,9024755113737870),(493,15421267811913),(500,67224223),(501,2996110820121608),(502,2292234982895410702),(503,1182883749945193304590),(505,16589230019247),(507,16383207118022),(508,14321487285390),(509,16383207117966),(510,16383207115918),(511,16383071587470),(513,30254913701),(520,34418826953),(534,8176061791425188),(535,5552840766824147476),(536,17616110385211),(539,11970670340647492),(540,26330988319252),(541,1182775522678407211540),(542,13378874284209709),(544,7755433906362533),(545,29046966420),(546,15965227896380),(547,16797136160916),(548,128187),(549,2310108300318108201),(551,6795092920142669832),(552,12006060325873672),(553,285751209015147019488996360),(577,25855734900791),(578,2310249382204698132),(579,16589230019214),(580,32140284461),(581,211),(585,22279761463817),(586,114363),(595,113339),(599,32808217284),(602,153009814998457154985993873951766),(605,16591649611457),(612,32274487341),(613,30256771280),(614,34418833609),(615,34418833616),(616,34418831568),(617,44110409),(618,34423014063),(619,59091664),(620,25168269057070),(621,10348541979414031),(622,7083676930625537058),(632,17626474831519),(639,31990046371),(644,12806297311397),(647,3699591022661129),(648,2217814715790440091784),(661,108180),(665,4349400908119741574),(667,8213862748890262),(673,2273726967945645574),(680,24755145314344),(681,213845),(691,7017952859361398823),(693,32273436840),(694,16519562083433),(695,605636534121101682309176),(703,63007798),(708,7050084690987529),(709,19229116489),(710,22591899693),(711,43862665),(719,8460705125734572),(720,32274487468),(722,196437),(724,31327604361),(725,9018623884294191),(730,8457468049184935),(731,4331633010947457596),(732,9024755127649442),(741,1206439822641313962605711),(742,9024753373896354),(743,9020485780459145),(746,2365515122253315021986),(748,4293909650802790972),(749,1894366525462956559),(750,17626476144274),(775,2208571743717568369316),(780,53825701),(783,8952115813512346),(785,14591116776068),(789,4511930545908277),(790,4620279818109614133),(791,64349417),(792,1097585026463819270525060),(793,18423023689),(796,125652),(797,4620287241299982344),(799,16383207119558),(804,67234529),(805,2282522399502236216994),(806,4620675313902388386),(808,2217868582234633566244),(809,34156178102),(815,51207214),(816,8988949989127855),(818,25854794059831),(819,57753236),(820,16039733695110),(823,8460699072551055),(825,1206513645965821207741602),(827,9023722183040204),(834,11971292707461705),(835,34423030473),(836,59063956),(839,22276404709925),(840,25952604724),(841,2310319543990647855),(842,8354667072948872),(845,17626477227246),(846,34426713334),(847,34426713326),(848,34426711278),(849,34291182830),(857,8953353441747136),(861,196477),(862,51728549),(863,15143297181332),(864,203559),(865,31852922925),(866,221977),(867,16245742139441),(868,1211143488344467911768112),(869,52502153),(870,219929),(871,9024755121357471),(872,8601641915861045),(873,12250336228872),(874,26887666697),(875,1893942594608318991),(876,215833),(877,193305),(878,16241461887548),(880,201509),(881,49114783),(882,20080191621641),(885,34423030477),(887,1660426326808758280),(890,217897),(891,26887659145),(892,4263160532193812),(894,4512205958838325),(895,23799861805),(898,8460701361344655),(900,8172546470213681),(901,213885),(902,15973171958408),(903,32677941928),(904,605636533941257971198484),(905,213813),(906,4620674626440224943),(907,14317316513837),(908,34426698399),(909,605618015212231006646325),(910,34426696351),(911,34284602015),(912,8813154168373),(914,17557085610673),(915,31870771879),(916,199463),(917,27694538374),(918,48053914),(919,45152300),(920,204607),(921,208751),(922,32125832847),(924,201541),(925,2003299476452429321),(926,207685),(927,1705716888382521411653671),(928,14183638325391),(929,8988677133917858),(930,215881),(931,4582848250959426124),(933,63023221),(934,217933),(935,16385488820934),(937,13238136807418933),(938,2272956472969282801801),(939,59087561),(940,4256613390003505724),(942,6836922120737924),(943,8847524773337796),(944,34288812751),(945,25814917679),(946,16591650660033),(947,199535),(948,208745),(949,215929),(950,34418833624),(951,10281334063778325),(952,14592181827632),(953,16524545479340),(954,1996074744839839223940),(956,5851894030295593),(957,203625),(959,8174062588158505),(961,8174891275718697),(962,37556777),(964,8385994259718191),(965,6768205737049151),(968,8989294401258658),(969,16792291452981),(970,12113708087344),(971,51730597),(972,25012299413),(973,22280833894933),(974,6597816280586419758),(975,25146504341),(977,34418830032),(978,4439367835568378503),(982,24734928956),(983,15147331818117),(984,8670639898856598),(985,34418827469),(986,8460703375923343),(987,23129511976),(988,4295601049061874729),(989,32124522121),(991,17624591612105),(993,28504570997),(996,11546532788345417),(997,7467624224297541),(998,8950256612211321),(1001,10281332988987913),(1002,17209450118810),(1007,15973029594760),(1008,8460704583081128),(1012,2995182450789077512),(1013,4477021452532792),(1014,2292234984099442741),(1015,13767293295625),(1024,19094599729),(1025,12113722505224),(1028,32122162831),(1029,3912760048242185),(1030,34150121601),(1032,23395378831),(1033,16520107303476),(1035,17209721459866),(1037,970295055908645915140),(1038,4620181150256678017),(1042,15401365563437),(1044,67224277),(1048,53821076),(1049,3912760448536079),(1050,32262929974),(1051,28639315103),(1057,30659676804),(1059,31734471363),(1075,28507678796),(1076,4618735559811035144),(1081,34288804035),(1082,185125),(1083,62214309),(1086,1025706569880248262153),(1087,61170341),(1089,34418826957),(1090,26267918594670),(1092,51726893),(1103,25952344616),(1112,23129574025),(1114,67224215),(1115,67224145),(1116,50419756),(1117,2227144306486047477801),(1119,501541105224551053938727),(1124,32405561025),(1125,34154332289),(1129,8492652691022511),(1135,31329710729),(1147,31317905061),(1149,50684033),(1150,49102483),(1152,32140284588),(1154,16791210354750),(1155,95892),(1157,61164077),(1158,4186670233060145193),(1159,23129311881),(1177,4583551327052299327),(1178,12885122160547343),(1192,17622435717289),(1203,4403021346264126598),(1204,2143575159334322085929),(1205,23381431069204),(1206,66928278),(1207,34288796344),(1208,6849983639429609013),(1209,4402421487757457456),(1210,50688129),(1211,16593392079502),(1212,4512343268554295),(1213,8531211577286306),(1214,4582214044959669800),(1218,34418806921),(1219,12116919864357),(1220,25813905977),(1222,6203878944295972),(1223,3746602165178009931815),(1224,938299795181423119),(1225,12668049059885),(1226,6767928949369384),(1227,8952248685640767),(1228,4582213494395928104),(1229,31321315493),(1230,31721605165),(1231,12186476694148),(1232,62496963),(1233,10281059184822788),(1234,17615851421741),(1235,8592966314908197),(1246,14595416696841),(1248,16519562022921),(1249,16524004139688),(1250,17484857541166),(1253,20081805642249),(1254,8425106686974095),(1255,12673878489058825),(1256,25813873204),(1257,2282522573839517162633),(1259,13491067975685),(1262,44111497),(1264,2236405646241302401698),(1266,16386434642598),(1267,8178677569393288),(1269,23398997036),(1270,5851883828957705),(1271,16591648806956),(1272,22279223282185),(1273,9056771813760172),(1274,7329706381972009),(1275,32132910735),(1276,29578851999),(1277,3212765562724964901),(1278,14182027705359),(1279,2180467588098120782405),(1280,188203),(1284,15829280312975),(1285,4367980190405057186),(1286,6201801790736904),(1287,2364718857424806908424),(1291,31730014915),(1292,1182882762717430052407),(1293,4295531781314124934),(1298,16246159473197),(1299,64343764),(1300,28362481289),(1301,8176542962242212),(1302,81550),(1303,32676090024),(1304,28507736741),(1305,13449243309407287),(1306,8495681052187332),(1307,7226149638835332),(1308,25817600057),(1309,2253823276285522374697),(1310,15490522110117),(1312,7472512983429749),(1318,2165570139425099270),(1320,32805065412),(1322,9023440707156013),(1323,6483690697809447),(1327,32791930933),(1330,27416660013),(1331,9022685866682424),(1332,34426707155),(1339,15490524221588),(1347,3212766662235806251),(1349,17626477207215),(1350,61165733),(1351,23932512403),(1352,34288796336),(1354,4294759441364491396),(1356,1182883750152165175352),(1357,2292234987870138424),(1358,55672949),(1361,4404040383354446901),(1363,4367980190407951522),(1364,4331844944100693134),(1366,44113545),(1368,48589876),(1369,3752770632618889767),(1371,55932564),(1373,8495405234754184),(1374,32805857988),(1376,8310941585006125),(1377,26745981390345),(1378,29583553682),(1384,22827235056196),(1387,8460704186473646),(1388,34425663201),(1389,6486178827104311),(1390,16249115466408),(1391,26893963273),(1392,595841864647958121852769412),(1393,52499078),(1394,15966585308808),(1396,29181169801),(1400,3735817413582200452),(1401,125603),(1402,8494098757800584),(1403,17622439400078),(1404,4620674144597542050),(1405,9024754724996258),(1406,2217886738614036551834),(1407,15418175057971),(1409,59091651),(1410,7894104538110507),(1411,12185803234954),(1412,4619862280056640060),(1413,55669430),(1414,32928516740),(1415,17487018438848),(1418,16518490705965),(1419,22349963628584),(1420,32945576108),(1423,10316663003058216),(1424,32140284584),(1427,6768197922744877),(1429,6203733590430247),(1430,4619860079953345069),(1431,17624595290817),(1434,10281059185872421),(1435,16655125669525),(1436,1135576565281500757056654),(1437,15966583967789),(1440,31328406153),(1444,2217886527369828997274),(1447,4477021452532756),(1448,16592452820682),(1455,16520105220653),(1460,16868546291884),(1461,130747),(1472,28506663561),(1474,15420864111181),(1475,8812409389685402),(1476,2310249386641485844),(1478,6486178581737525),(1487,63530651),(1488,8386544015536175),(1489,3699313055910415),(1497,10316525698324524),(1498,4618945975493359624),(1503,12530342776479),(1504,2003299475244469769),(1505,16452052925583),(1508,14177456166025),(1510,3842321375841801),(1511,15490519745695),(1516,10351427123695119),(1520,523249332865300922278940713),(1521,55655541),(1522,14177451138575),(1526,27690344070),(1527,64845471),(1528,8212346883627176),(1529,10351839440555526),(1530,12885122293981735),(1532,586260312361920717789430946),(1534,8178122433841193),(1535,4185541234463371824),(1536,29976774701),(1538,10281334063779877),(1540,30254925972),(1541,8212346883627145),(1543,4440864526978569),(1544,16035036089990),(1546,7858231926880297),(1547,12530342776457),(1549,7473132550848581),(1550,15965226039343),(1552,22962928652847),(1554,32405564097),(1555,8952249625698989),(1556,4257672150975017525),(1563,2165429058339360262),(1581,7472852017125957),(1583,49102486),(1587,20218434833935),(1588,16242531438700),(1589,12674015933009960),(1595,14311925762056),(1598,26268053304887),(1613,3753900386864370218),(1626,566865534806481813436712090),(1630,93855),(1649,8108099708470426),(1655,22967089928777),(1657,34426713247),(1663,2365478844541708590153),(1670,8314800894401038),(1674,15962004808239),(1675,8601226628356141),(1691,17005043355816),(1700,9019453372170293),(1706,16447352950406),(1708,16791486146613),(1709,27694538377),(1712,8670639898832007),(1713,10351221367918095),(1715,1025597568283200200196),(1721,10351839440555529),(1727,8386479889666702),(1746,16317849100968),(1766,1921997983236976035849),(1772,56732355),(1787,8811378329097375),(1804,8458294292183661),(1812,4602519490029769378),(1816,7507624615810182),(1834,8174200843958319),(1848,6768202503454263),(1869,8317829114798125),(1883,23395376773),(1884,10281891470002709),(1898,2180901626364667392041),(1900,8601229325293621),(1901,9023441780895789),(1902,14388847512708),(1935,13689750181400079),(1940,66942623),(1942,10280714513697284),(1943,32528492181),(1944,1163753641890540521332362),(1945,8989020060222626),(1946,17209723298955),(1947,30783661714),(1949,81558),(1950,17553723327163),(1951,7892861567433256),(1952,15828877659785),(1954,3500961729889246852),(1958,34418825929),(1959,34426707131),(1962,27836912270),(1963,16383070510219),(1965,4294759446740548746),(1966,8847113526539938),(1967,15489719176334),(1969,16935246204054),(1970,9056771813760168),(1971,32528492167),(1972,44110470),(1973,217929),(1974,193353),(1976,16861283309733),(1978,7155734524663464994),(1979,27432946341),(1981,10281058111080964),(1983,203557),(1985,26486067365),(1986,23129574020),(1987,30646815364),(1988,22588232324),(1989,203589),(1990,55650951),(1991,3026854291336740506632),(1992,199467),(1993,31317905573),(1994,64313509),(1995,9058701609624236),(1996,12530342776463),(1997,59093200),(1998,45174949),(1999,46485669),(2000,201515),(2001,65877140),(2003,24603604110),(2004,63292105),(2005,67224265),(2007,16860746438821),(2009,45666839093),(2011,16863704746628),(2012,56966798),(2013,8354875116201114),(2014,2217886738614036568218),(2015,28507738309),(2016,16448428265639),(2018,62236869),(2020,30645766788),(2022,67224280),(2023,59853357),(2024,12709063000365100),(2025,567737355584182770225186),(2028,1913118077396995599),(2030,23395376774),(2031,64344755),(2032,17691025178801),(2033,31320526473),(2034,27432933513),(2035,16383207118025),(2038,16592989691590),(2039,32677140652),(2041,4511425704498387076),(2043,4511425704496552090),(2044,7614145052086405),(2045,32931145362),(2046,26881102468),(2047,34291178679),(2048,46485129),(2049,8706511870202504),(2050,27425578628),(2051,6777926045390630453),(2054,33199580821),(2055,65923812),(2057,16378903728775),(2058,16313948932740),(2059,11441799867419140),(2060,4620673869442281122),(2063,6777926182836940856),(2065,298910405483810527054027113626),(2066,16591643570349),(2067,17626474837679),(2070,4187377981426866377),(2071,44125833),(2072,17555867409038),(2073,16589230792334),(2074,4620181425272742063),(2076,4511930544069173),(2077,6777926045398510136),(2080,17622442811591),(2081,16036109831814),(2082,17692776288423),(2083,31317904009),(2087,15420056707661),(2089,4512343271700023),(2090,1182883712488643258900),(2091,53565575),(2093,32928516757),(2094,32002907853),(2096,30256766665),(2097,8952248134857270),(2098,4403832715773007914),(2099,31602348200),(2102,32260026937),(2103,16796194261652),(2106,8386755977633967),(2108,13766487773828),(2109,13767695733380),(2110,4439931887864606383),(2111,17487007117943),(2112,17555863729847),(2116,32946903764),(2119,8177645701632135),(2120,16799417866388),(2121,32274487473),(2122,34426707127),(2123,32939022533),(2124,34284602040),(2125,22586135172),(2127,25952345773),(2129,32274501324),(2131,17620690885289),(2132,4006810749039628455),(2134,31854774933),(2135,16524002021513),(2137,57767445),(2139,11978432910473),(2140,23395376777),(2142,7893822547978281),(2143,32273420451),(2144,4294617743824342148),(2145,32273434280),(2147,17622442811081),(2149,55936663),(2152,17555872135369),(2154,4349789523488366767),(2156,6838367111687812),(2157,17626474835631),(2158,8354461990884038),(2159,4511425704498366509),(2160,15489718126728),(2162,34288812749),(2163,16523999670961),(2164,30255718093),(2167,10278585284708868),(2168,32405565645),(2169,5922332856618116),(2170,28509049029),(2171,32274501292),(2172,5372203513187933706),(2174,17692237070513),(2175,16524543875235),(2176,25810504836),(2178,15829951401615),(2180,95907),(2182,23129574037),(2185,31998188233),(2186,185157),(2187,16387099433670),(2188,17555863728301),(2189,1140123200426475392943258),(2191,16383207119502),(2192,8601228238944301),(2193,14252499100335),(2195,13766475403273),(2196,28501166741),(2197,23396695183),(2198,15145710468758),(2199,15487969608863),(2200,34284612289),(2205,8458015777018420),(2207,2143972110662565974692),(2208,27694540431),(2209,53565603),(2210,53577388),(2213,9023439096543277),(2215,32405560001),(2217,32405557953),(2218,16035440316038),(2219,26080788117),(2221,12736898866825),(2222,9024751764336278),(2224,4618171372370163753),(2225,9857678891559956),(2227,28495637045),(2229,8388060435266703),(2230,16518488285741),(2232,1967161272925441551),(2233,27694548623),(2239,31326310597),(2240,4294759099380866698),(2242,17622435721897),(2243,67224272),(2246,57750661),(2247,16593392080073),(2249,4349824847988490924),(2255,1660426739395105288),(2256,6203875995443247),(2257,2996169743513440806)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27633,get4 s27633 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27633 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc7fe12e828a2f9873e12b901a2e28e8236ec19632b4d9f2808a0e6e148272099dfd364c57232b844206399291ffc7fe4068b8e7e09012018c0624914d1b77b9b7e0cf99991ffcbe64068b8a2e38bda3469ab64d794d672a87fe0c39c120659a1d346cbda045935d115c456687843e6894457115844a6f54ce363999a20f99929147cbba6d1851e6a24bbb146854a6ab4b6f6929c0a1109c7d1ffdb0a6bc844268444e313888d91cfcb6e77c46fb7809c8a1149a551b1dc7e6dd83e677144e30c8830e6d4410b042800e0ff808e13884c27c244e3042808e00383fe0528126138463b0ff9f09138c00e0ff84e213183561b194d5138c00e0d0c3fe02384ae7c243336e29a121189b750b4c0b605cc07e03f41171be8639042c0020038172304833210484a612b84b20a2a28a8a1a0ae0428d1684aa04e2ee8cae2f5873e15c834202b807a76e814a041804a04586ee1ff8b7a2098a0219f8a5e5d19b8a6c28ae22d88f1e3c68d827ba9f420b48c2a0f384e2144c5126d14bd784a85860bd4bbb0a2846655683434d78bba0d0857315c9c19209db820f99c891ffddfe6e1974670646fb2ee83430c383266394333000800e1be83321308172304a0ae0a28bd632b834284a82ea1b1825684a9e9e0a2919e34f891e2518ce2093966e46a91ba2c2860d0d0e0ae4e286c60ba82f265e8a8205487fe20992860d092891ffc83e1ff9eae33bc91a250a31a0524caf29f9a592f5c4c282b9fba65e9f32367844e4e243331be800e00094d60cc8bd67839c8e1149a592f5c00200386fa0cc94d613186c60da8bbe0a2818629fda120f99a250ccd01a05c84c682b81267ee814a088a12a022807a0cc82fa29f9f4634d4bbf64a99a611498b92eedb82667830a705444f2ee844e707843e7244bbb71f9dca1119c091bec00e12e84be000901a53586fa1b18ab7534898684a8d4222ca1511bec00e12f800240694d612e935e04f81721be4aab31c8a51236dc166bc833a6fe46fb84a9f3284d8f721be844f116844e6f546fb7709c0a0c999910ccc5f20eb417330283327839df26e19c8e2ba86fa13084be12ca0ae6089c1a111817269687ce43e9ed2668417312fa0ae12c9e0e05c9fba65e822236786227718d1a49946fb7238aea3029df2624988e1be841212984ae82b8aaa7068ab669687ce41990fa0c199a2763807a041872e1d4861a4e988d92adc41255699a2771830a02a8d1a2a14aab12ba08686d90191bec6fa131836e2aa46fb3029df212e86fa2aadc1a11194d51bec64a29d9e82696818e668433330286fa2ad84c212f84b20a28b6e34fa0ae0a283322aa938a0bc86c60498e827ee814a8c78222022891a09343338bf8b7a1e197560cc974d2adc6fa270cd3e40646fb302893e1be8ac27f38ab62aa89c209da28612f84a6535a2e61b1c6c67079bd61149a1d270d3423c8901a12f84b20a2a0ae05c938a0bc8bba15c46fb1be89ce277a28612e8ad11bec93e30286fa2ef84be12c828a05c8b6e1fd89c12efcc0a4d09c5224f8bbe129828a2db89c21fb88ce3504bbf24f94d62e189c21fd864a84a85fa51c9c6676484466fe4b8777d9c861148446694864a70446c72e186c61119a5d2eecb8611183e66e24b87724845e6894b7b6de83e67204b6f72183e66df46fb24f8c0a40684c212f84b20a2938a2dba0ae0bc857205c87f61be89c35c289c105ce0ae24f891e395812605c87ee234a2592dbc28a5a88a763a085721be89c22c288125c849c35bf880e5ce46fb77d845e69445736bc83e66f5410b12c9019003c5720b2810a000800e74189c229a86fa36e49c33649d011beca361be45730b28572309883620e810a7409d060008dba7bb9cfa4148ee232a8cfa2708f965d849c332a8cfa5cc457300385720b2484b2978a950b2c2ca270477f0c2994d181dc3e10f9cf50b2c672000800e18182ca042800e000877e740901a2e294d64d79c3e2129a321129cf5212d0126ad9be20c9994d1dfcbd673f901a2e281a265381966ad9a310b2c00e00082ca19c86072e390190b2c6720b24343353928d0cccd4e5d442cb042800200385b20b28dba0cc9d0e0d081467ca43432e282ca36e9d0253586067398cba5b281520d09a31181c35a0d0a3410ccdd027418caa33e97ad0b2d0ae0cc82c916cd01a000433309c8db90c0c3320c0831a6e043336bc8332705410b000810a16c86061df867205090b21c392491dfc9c2051814236e877e4a89f091dfcec653645b3212810a003800216c8dba27086721df82724d8849642d94da2e68a4e292895e17f8b6d2b1c19a687830268445b336e89c24a885b22aecba633ba30d16cc08e5ba90b65368ec604d954217682722ae835a17c8316327997a07d85b24088bb92aedc661069d7d270c6725b6484b0428606000477f28d82b5181c67218146fb7d58ac514ecec612692fd137c9be270946a2ef442b0889245105c98a57043b33ae8259042c00e000810a0ec8b8e19c81460a28dd612494d5) (ReplayFast.packedGroup 6 0x15e873e15f8f9d057c00201181460b280d6003803e0a284ca0e78a2215e8fad035c00e00f80d311394f100fc2ca000800e0b4803e0cc919609592a500fc00201181460a282ca00382d212a8ad6891a18685f813a4ea91962e6803e11b8cae1aaa15e16c403f000828a1b1857212a8e1e7a7a12a35080d22bf88d655685824b68ce205d830a00f8511034c4aa32b8dba1aaa15e1cf40470b280460ff808e4cf82ca01180d60df80d20ff808e43f814a049800e00094f22db9caa32e97a1035c046023863a0b240d3011808e0b283fe0039f0a12a96d9011c2ca00382d20ad8002057841629e804612d836e0d9828a82b88261d282fa32e997a4ad4047003815e0ad841629e80d6211898221386d67e082f2034804609d800e0009196327a0328ae9ac21cc87462aa441705782ca0b482b6000841612d836e0d9828a209874a32e800e00095025d691965ed9e9e2c295825a3441705789c20ad415f0b280d6003884621386d60b482b6128846a11995520578ced035c00e0b280020ad82d21058abe3dd919603584b646740d729e90127e082f232780d634e893e2be96712afc2ca00082b60b4841627084b60da919d270c00e27080012acdf3265e960d270cab646544171288466105474b7199d8e0f99b511aac18633844171aa82890adc00e00091960ad82ca0b489c253c84161d284b60a2882628c8f6a1134a3300084b60a2825628883962db8cba4ad474b0b282d212da0ae8a2a286000828a003884e1d28abe2ac8f226799fba288cce2115c18632b441753c8416113939a11549c3211800246595162e9891e251a31a86042b700380020b482ca27094f20ad841612d828a1cf8f723eb42b7270800e00082d20b282b612d839e46742b700094f246584ca2b5813e1138a6a0ad8fc20078a321b594a2115a13628888b238e8d3a408891e2519589270c00e00091960b482ca12884aa0a2a2868a293aa2e6857216c88260c38ca116cc002128828a1cf85b211b8db916cc73e12a8d4236e88b2233955a2884417132813e4ea845684d81150ccc4aa55681164ea42d300396d9097dc12721844677d42531059e61042c10a8d19bf9042c10a0c293da6d4410b639830665c400f00382ca09484c205181427c282ca000800e04e81460a2825213084b204288321cf825e36ea16e0b49061097c00e05180020a28ce2042883216c410b0b28252130800e05081467c2800e0b2825209789c205180020a28142130a0f2338810a2f9901243e410b2098d9e12c84c21e08c1220787aa186810a32b93e21c18e6e39e8ece3c38efa0cf9b866e283326dd8b0e2c18f393bed30205493752c3db866c28ae62c349c30038146000828a05082ca09484c2097a0f23388c0a19290f9097c2ca09484c200381420519f0a0b2825e2f98bda09484c2000800e051828a1cf88262708dee36e49c30a28116338870a4df425f0b28252130800e05081467c282ca00382521308002051828a2708c121ea810e09749c31308c0a04391a91aacdba1cf45b3068873d097c782045825d094c00200381460a282ca2708be6094846a3dd84c60d5873e338901a2e2818e1868cad094cefa00382ca2708be650b8bda000814625c85b209c901a2618b7e2e384c60e0875e09486aa3c8842a7fb45b300381460b289c216c8b8e1318b8a000828a2f688262f994d649983966ad8cae2db815232e96c9499c00246ac146467c28a3ebc73e3e7c1a23384efb00382ca2708be62f68002051828a3be8f9e0d58f761cf8826338870a5a94f9f0b28efa12b89c22f985b22e294d63e78d937049c8610f9dbd1ffc7fe3644f9f5a9880e5b14efb270800e05182ca1318b8e16c4bb32e69019270c00e05182ca27088323048ac243f80020a281421cf81a23e7a13636e49c3000800e051828a1e082ca2708c121ea8fae0bf919e0d583660da8ce22a8c8260428d9e1c193e239e8efa2a68aa22968bb1467c2ca3eb84ae236c44e535425f338882615c810a3678a5e1c1825d138c8da1389d8a0c19b813ebc00e05182ca13189c2304881e016813a0508fae09d84660ec92453ebc00e043814627081424d79f0a0454b871c39245270c00200381460a282ca30290fe270839e12b8ce253581a22e149c300089c228c8fae406512b6d4830a6fe50fb1cf818e32b4faf69b8d41270c00e0b28c0a00089721f1893e2704fa36e283e67244f9f0b290fe000800e0518ce20a24f9703a9371186c0ca395410b2de9ddd003c00e042861a3e3c4c212f9f393e0c7fe7768d931c299951ffc6fe1c0999d186c10a00383fe023933e042800e0ff861a12b87fd2dbd4ae6fe47ff023814a04994d6115c4562db461b0429f3e003410b000800e04287fe12c84be130a0ae6aa84be0a28be61cf84b21308bda1868f823b88b8a3a08d924c14f830a28f7301e814a0498db93c0c8124df4ee34ec9e7e4ed461b0a2857220981160c3807a1869b0a6dd814a08d843e46b47ff000800e1ff81093b1da560c39a11)) (q (ReplayFast.packedGroup 6 0x57c1b2018815e55641b319c80d2018815e4048402003815e43b80d20188672032a08618e935d057c15e034806203282760e981b2395901a42b8b8a84a85860be41b30e981b205780d201880ca09d800e049866a0dd85e6348815639a82fa30889d627687b20f083be01781de84843bf00b808a55143a75b680d201880ca0578e56003866a17982fa2a08e6a88ba1450decc2e7e943333e08745057c06203482760038472057837a0dc866a01e81265b68c221ec901a42b814a2cb8b99057c0d2018847209d800e19c96da0cc83760d6901a42b8d422e688b22338a3e28e8b2e1d8828a59d815e0e98caa5ab433301880d211c86725b6827600383320ed8a2a2fb93422ec43335b680d209d800e29090390a1cab640640630cc80d280080d20cc83be0189e8229e982e84a8481018c3be018828610e94d5018c33203483720d7837a0ef8c1e0a1806240643330ef80d20038332105844e3938ab63b891962ff90ee107444f10583320ef800e113829a43b8bee10e869d120c43a4e2444f10583be10e94f1112c9be127441f34681a206598b9105c3320ef800e1058bce10184c9105d64210584824ea43330ef80d209d800e0bf80260db8366112868a16a84ba2ff84c2535901a16689865348bbe5d08cba0cca0ae1078bbe1d78b1211345ab11280d200983660db82fe0ef800e53c96da12d8b422ef86fa5d08cba0cc444b03480260db83be0038aee29e8bce16a94f25b684b62ce8b4228f9eaa1cc859a1ff9c86694844a76f459b695999e0639ded105cbca0a643bf0ef80d2105846a1a28276003840616684ae4068bd657d8b2a82b459b5b683bf034841611a868a09d84b212a83be02f8bd646543bf10584aa12884b20ef800e2d090ee1ef87b21d793aa3468f825c744170ef80d2003841619c90ee4d7a05e18e45971658599105c3be10480d2003828642b96da406841630887ae009835e0dc88460a296764c98cba49348472cb8b2609d8c9a339477f290840a2d142870348b9e009415f0a196761c1815d120d0ee18e441f28f8092421841e2d1440384a90190efc00e0ef8bc22fc84810efc40200383be0344403034800e0db837a1008bee0a6440310096d90a1c2866534403034836e10047331ec884d1a7c63a4c1449f2748b450ccc7821ef8332113dde2693845272043a7743934e6e3428764a83d6639415f6de828673e406b01a869d034c00e03487321278b8e2e2815e0e98b2e2ca8e810e9c732034849e2e28b8e057800e2f2a2e64398b7e2bb95f1057c0d2003849e2f08bce06c83021cc8b8e057930600380d21278bce0578416003849e06c80d22f08bce0ea88460e981561138bca0a28e2e59d815e2bb8b461ef81aa1df444f28f8a3a2ca844d211c00e12780d22f387322e3815e4078732034849e0038b2e2f290e62dc449f5b6800e034849e19c840684987be13292021ec94f219b839660e8d921d787ff1ff971d1aadc826a7886a725449f1cc800e0348ba62e8884619c84aa11b84a248088da4ea849e1aa48db003867212887b22d048472bb82722908ba91dfdbe268c9b2e73f8bb673e474777b999a1c19dd51ccd196003901a59780d1135c0827e4444f5289fc90a1c3d672041b3058800d034c00e05880d219c88da11e80d306c8286034441f08a9f7506cc1b212a96da0a1c1b212b84c223641b306c828611e81b24ea81b210784b20a1c44e4c141b306c80d601e84d60039f120c080d660aa17e85782861d194525fb819a61a42870a18ad61d48a6d01fc07e31141b3135800e10181b23b989d26d241b306c8115135c4d6035847a01e9f121cc877e4b6a1711dfc00e13583022fb87462b18f291ccd38a125877d135c00e1078bf22ff84b212f8116113901e4e2807a4d08b723508b2a22c88ce82ba1ba041441f1358732535841e1dfdbe270f8446742474773f956670443030c09be25959d01035c0d63bc9be11ccc47a135d6da135935e0038bf255681151aacec668744d71aa800e10184d51aac00e2fc86aa6879a12695830e4d746ab4d7800e2fc8bfe127c1964864007108849e3838e067bf9f22001443b10e8f1118ecefe6cb994e0cf9d01100c37619e429b0a6840265345b30d8874e020a0f1160c45e2b88a8515fda5a0f79a25144ca024e78ae67e844571739591009c02640144174068b8e535402740080250ccc70658b93e10c5cfa643a939d0bcca0202b8cba117986d0b4c1a277c42cb02e8f490add1be7c48a6d057c3168d040d73bc877e6cb40470c299ad00fcf7684a982d003c2ca00f8046051800e03584ca0df866e5b640d70b2800e011803e5b684aa30c403f0b2804604e803e0358146003846a09580020a284ca0db88260d9874a32e815e4654257583997a39a415f09592b5035c03e0b2a0020008046051828a338803e1e0800e0b280d613282fe0db83662a887aa3eb40d7000804600f81460a282ca119845500fc2ca035800201181460a2815e209800e00f84ca0b494f24658a32) (ReplayFast.packedGroup 6 0x19942ef1758fd906ec5d685e40cf57883b102ec0ba12f861e548822226280ce1598156228896e0938c3e19381ba440a2ad06ec222548898a055896e30f824e65e88c234885b68ab81ba57982ee18b9d566dd853677342ef42282ee425464f1878566055896e08880ba12f952226280ce30f824e65e88a219ca2ae06e840e2f189fe193905e41d8656402464f1939081159c566187464f193865219c8d5e53f461f1a280ba187915a4ab88a3357a309187c0ba12f88a21a2861e229c5e6453461f02e80ce16d85f60558d22187984a4aa92b248991fe3538475187c96e355a262230922647f862e1be861d211c2a2211468b1a292c224a868a0bf80ba4b2897a321897635292ae2598eca8a9a29e3b690524a2926236a9276237929e37c98b62148206229497732180ba05191e649da0724a7984a4ab492b02e88e312f95211a2c8e202e84be05191f616d868a47892aa0838d5e41492991a2d5220bf868a22891d91a2c62e1a2a2a6357930a36a99ad1a2d26e4ac88f62568689238c0ba12f80ce48988a33578671187c4da18b9d6902ec61e14080ba65e961625b822209381462629e7606e88b65a4840d187c2fe02e856765e85f502ed2b64ae92a625980ba17980ce1598d4a4148eda2679f564c28e9631c938648a861e0399381187d9f266a862e21345674a980ba17980ce16d8566898922a45488fa23d91de31492be3218e3625692723aba1d249788964a0456703380ba17985664a5820e477456748891c229b9135083ccda22840bb02e920602e961608380ce8989052352922e4b18e42558420f4aa80bb2bf961625b80ce4a9a2624148d4a07b956223080ba48c861e4b240bb55881ee4148d4a89888fa32285b63a98c523d08e26385922a136862e18785664b89d66073820e2568ca665980ba49e48c33cc8d7d228c62e37e489b1be9e09217c1ce217458f18b8c5911dc652187889a3f644635648d4e566423b34099f505ae0c658840cf08e861625384a2884816a228822e093814622481be04f89363cf997a16385921628a2256284760339ec508ec16a22885b61188dc608e8e3e88497de62f88b6230a25e5e7896624a824e7e689ca276803632f81ba3578aca2388fca3f18fce3ee8fd61968afd118c16a228814624a8462456896608b824e0739e7a16d915e455912e45089061d8914a45188fa25d915124ac96608b813e0938662185849706f8559118c16a11884964a7905235792b9125c16a2599e7a118814608b824e07392ca16d867235292c2479a0aa49d446305a896608b9e7a09388a224a86723528d5e4af92b646c80e616d849627089ae20081af47788f631488e63f695363d3846206b49c34758c7201fa2ce658492b05a896608b824e0739e7a22885b6219867231c807e352892a24180e65f191b6125996124ad2c629b91e9241cc8635397110d4c9023ba416b241822e2288352884892a12896d6224861624d89c283a858e13c858a164814611d813e84d8a220338a7a3d8816a4538672358917649b93ea4964a7b18589c2253822e13c958929bc0e60754353228914e5b585b646b92aa47692b24ab88f635380e61258c523f688e607595363d392922d38b5a1168dea4a9927e0d48a8a2a3925a4bba17255d4a3336d88e50bbc8f63f642eb0bb82ea2759ecd238c8e23c197fa7c48f4a03f4a2311d8126253892a0178a2287989ca7de840d288c47a11d8b9205d490765e8905270c22e3cf920d241c8a217d48e73218ea5169cc863358d4e31385a681d48e360b97c1236cfda19691b1233c96e62fa1964fc48a305585e608b8f3e55b486b1428521213e27656748472cb840d075c5da075471b25487191ffc36a00f472b0dc87291f6c08676e40d335380d114fc53e2ee453b0f485391ebca02635461b11986191bcc7be1bc476b3db84c245c46770bf8675155c5564fd476305487d913ec9ee13e47474c393191ccc16e0169e89003c00e74446fb352800d1a9dc6a086992d1a7c76a3a4437723883751a2cc8638d466b20aa30d16ac8f203a88127c7459b4ad92ba35392bd030c0c27af42fb25582f9075c8f625581d5161c1ee23d821e36d890502ecf5e1a980ba04041d70759f662288c55127cb0a49c40bb02e80c27b1448379d80ba571447316e95d9113c97a50c443b49385da471441f3ae9e75105c65646844034959ce247c43a720d908e2f193410ddc9528cf42fb25690cd0a1c96679d88b626542572599f7226542371fe87f622b81ff246899506cd23e4958b5a468415f03a938d034c95631388e62b74063283963e3724003000800f0348062057846600381b207f8bce0a1800e05781fe2f381b201880d211980ca12e901a84a82fa26f8a822ff8bce119861a88b9fda2d141ff5b681b3018800e05780d211980ca06c8bce2ff84c212f94127cc89be2748a822d18c7e05f817a07f823506cc0d2018815e11981b24049f3284a919506cc0d2018815e11980ca00384b6465a1ee0bea12a0498255))) (q (q (ReplayFast.packedGroup 6 0xf682ae1309d3d175cf9a42e45cb42d80ba1e0a289171c78217185ba42d45c714d805a3b0882a4d08b4e17185ca35790ba42990c6427910a2d28d09172c5c6016853620a878227b89ca31a86822799e4279287867958b4602e9835171df5214dd0ae16e853643d45c332d9d3d14dc05a20789724d0942e14d8bc619c45bb02ea289014c05a27b89f61a189ca3a79ebe3a18051163d10601645431bf99b914dc05a1a0868651a8bce88b44bf12f94aa71683ea75045037109be61109a3511dccbe42d80ba12480f10a2dda26b8854277341eb0239f2a1ada0dd03cc28a07a8e5e45c85ca1408536313895611d81ce03c8c865a7890621d85b62a386663db876a12a93d6196906a46240f307a850214d8e5e11d81ce4b58eb67b5858e45c85ca03c896652ca29e3b2947e3e4948511dc1ea259824e088918a07a91721728966093822203a850211d85361bb828a8a78d5e7df9fca5079179140d18e16e850207a8ffe3fe8e5e0888e5a897942a51186f650345bb07a8ffa03c94ba0a2940e4638222396979e50a8e42511458f07a88f217244e7070873251640f345c81ea259a26238f8d5a79e916614085ca397828a1398c72163944607585da03c94ce8c28f6d07ac5ba50f8fea3fb828a39785c2509949e23d94061bd8c5280385024618f4207a8e2621745c365e918516ec5ba5299e5246145bb5278c863979406527828a3a98f422a99f6614088ce461453f313a0a514dc50211dc476898917111dc4764f794b111dc4764f7918911dc8fa397828a4f78ff23fd961e897997a41a94428368476502451726b87aa604450352285025258fe63f8828a45c896617294921bb88ee460a25e088997a50e824e50898fa07381ee17392f23de8a8e36c948e3db821e357a29e1da81561c186b9140d48a45c8e3e46044f30fd83de7229c9632d9c6512fd4aa0f683f673544b70c88849123e2961239bc60fa9b25123c3e20fe9cd50bbc2ee6ba845268242ef117844668342130fa9a0d078c21263483ea3d641af3cb8881033d71a14f85421459a81014e2560148b9502ec1ae02e80ce078a04a65e92b906bc0ba03381e284ca04a65e859a02e80ce078a04a65e92b6033997a07880ba812a13e84c85ba14088f606b92be47791b248a86560bb41af14085de039848e02ea132259a13e812997a08b861613c958a26b88024af81ae46c41e307880ce128d97a4aa42fb5c788125d2425304fa1b107ed58e5de820e59f41e307880ba4ba41e314d814602e92de0789749033c0ba07ea04a2bf80ba4ba81fa0be825238f80ce445911a5efa25e5a68e4256a40cf02e81fa81282fa051896604f8252088824e04d85ce12884820339f7e12d80ea65d975e1a4978d12dcc8a5c1971681c9555128cc8a2598222093868a38f814602ea04a830805a12d84be17084a25dc45c340ca2ad12fd0de8ab44b701691268ab42530be868a07e8e3e02ea04a12d8d4a1759f9a4148252853930a22d82be17180e60969f3264144b707e89660be822209381ce04f868a38f814604d80ba812897e12d84be03386465d685c230f864e19694665c988725e2464f40aa2ad191d11e448a2ad12fc4b6259868a38f80ba812a0c212f97ba323864654084a25db464702ea04a0518e3e5ee9666390956912dc966088824e073813e051813602ea04a32285ce5c4864e03384b655f40cf58189ae19181de0338841193c966088824e0738c8a17388f61a28e3e05180ba812a0c212f864e12d867655c8762531467701690428ab464f193895a5a58e36569464f01690e28ab45c325982223cf824d12fc966830805a884a25d0bec2fa02e81fa81292b9128c65a34942fb02e81fa812897e0be8d4a8c39f9a7d5905219e8252853930a22a88b222d872617180e62b6997d0bec1fa0be80ba81292b50bec5c207e814602ea04a25984a212f879653b82fa4778c8a3908c5648844bf02ea04a07391de12dc8f63228ea63d48d9a12f84b5170c1fa02ea04a4ad81fa051896683084a202ea04a84f85c2473919a1d891d1170c8f617388d9128c1fa1288d5a02ea04a4af44a302e9f561288251159cc521708e2112fc1ee8b144b702e913d128c2fe17180e6434425302e850219e41fb12881fa12d88ce14d896e088824e3cc813e04d868a262885602e92da516866622d88d223585026ec8252277908a40a905641c84da19d44b74aa81fb128884e14d813e23381361a2898a21580ba23892da516866622d88d223581fa12d85020ff84066ec82525df80fe177a17e579856676a84be1938d06416484f213853702e8535213c0ba88c92a51a2c0ba84f44631189595128c0ba128853512fd47676b44a302e866e16e83fe04f814614084b612884be261891631c80ba5b5864e1a2822251692da070977e562a13622d88d2235891e35181123ba8ad621390264b4468b31c83fe19391d916ec0ba19941bb06e959216e9621193c5223cc8f25187c0f684745d75408d4e541456744a997114dd84e) (ReplayFast.packedGroup 6 0x1f4c3d28a147930f49619080c3d208046c31b080f11adc3d282345db0f49815170c3d27c945a70f4a0b5159c3d27f2453f0f49f05145c3d27b844cf0f49f5d102c40a03c429f0a780f1132c3d27c343ff0ff80f1101c40603c413f04f80f10aac3d20aa42af0f482ad131c3d213144bb0f484c9129c3d2133444f2c980f10a8c4ba03c421f12980f107bcb3203c41d70f48b4506bc2a203c41472cb80f1034c1fa034859a35287d1034c1fa02e80f2034814644397b64ad97ba5d686b641a85c25a3414702e80d203c81d64ae81464af927206b895a02e80f2169929626b880214d88e631487923d041d702e8d128a18655034ceae0349726497972a432972e41a8d121ad81ce594856614d40d33ab80ea0758802206844e23092ba4af928203481af1768535034cc8625980ba03c81ae4a5971203481ce18c879648a41af03a88f207b8afe335896602e88fa14581ae07385362398c52225889e54c91522a28b5a21691b107bc96607b85ce14f929614581ce14d8a3208748c323c80ea65e906a344a0fe07b85ce07387aa0878d8a3d58cc6312895e3a5444f23c80ba03c910e5ed92b65ee976e1ad906a12086d25a386325f3844d075c96626588b60759e764ad41d725980ea26588b623689ae79d9296075853514fc5ce14f88c224248db79d92b907ed6da07e906a4a9456b1be9d9907ec5364a9856a08881fa47e850507ed6da02e80f25e986361be90f200d81f9233c6fa72648c385992291aac0161aa83da0f5980d1aad86a0f89805136cd1210044274b986aa0f78eb2777435b1d7883235c41eb0df838e0e2835a0f4815634885e63cb8a1221988c210983d225b81ae23f81ea856a0b620183d23cb95fe23384da5a18c5289048cf58995de3149e0666a870677944277379d5675699666fc9d5e01a84265618e6d230c156348827218a863600d9231228c08a091970e7f94883039a24d21edd8e32d9dfd21dc3ea710487321d887274e48770f683f6731458f16388760faa2425ff9ce521ddc5670e8cb671348730fa9c4d218ce522b3485f1be9e1500dc03641b425300d8251213c03657843b300d83b1212c036325484300d8b991dac0365fc476300d954d1bdc0362dc46bb00d94151adc036897468b00d92cd1a1c0364fc468300da23519dc03665a465b00da045195c0368ab464f00d9c6107dc03607d423f00d823d191c03651b462700d99c5184c036799460b00d8f2108ac03608a45df00d9eb9175c03618945cb00d89f9017c03601745c75ed8a8e5ca45c363e8d7621e45bb0f6a0c9163dd3a1709cf115bc9ce87f43376369aea0c79b050c1c3fa0cd99820c199150cdc3360c29c01153c54e6eb83e2731454f0fe83ea6c545330f698d9147c3ea711451b02e9f3912ae30e406449f1749329105c416495441f18d9369103d3124d942e704e81420a0c036107414b489862a476414712792b903fd51e1cc407f05180f1014c05240f89f209c8032273827a0108f8a8808e5a17c807d033c0ce1474057103933a03c405327c82720158032273827a052805203f90521568c7a6ac40ff014828205289f209c89ce09e866201fcc6e148405302e80f2052827a18584aa27a827227386fa01f805214685322189b460f99f2e183405300d827a18589f227a827201580320138276273858e03f900e014866215382e6417856e56d40531be82762d5805101fc0ba03c814a09e861612a86fa09c807e4d244ab18d862a424407f09c80ba03c933a27389ea2d187a62ce980209e861605289f22fa8d560928cf652f8da20918fbe40b815601f428302e80f227a8272273933a8c98b3903fc27a18580ba03c827200c804212a8fb20a080fe03998e5163c27a18580ba03c827209d9d567179bf26d1843e163828240384aa3ec4533146814a02e80f218a827a18582720158032184854e6dd866214c80521569ac9146c14a02e80f218a8272015803209e9c5e6c2851a14c9c666a78662218855a1be458f09c827a543414b14d80ba00c804e052a29e411453700d904e56391de8ab8d1111dc632719413704d80f10e9c9be56b416f2478ebd016d65a78240531be9dd100dc036581853500dc03643080ba016853627989ca42380522ce405b00d85ba430403700d805a14d80ba27989ca2ce908e8a2405b00d8536357805900dc03652090b9016c53619a8059014c3a6375403714d89ee2728c6a0168036163805220a934205b83a64239e1e7368b322f380f20f69d4505bc53627b89ca31a89e642880ba03c8d5e2d19e1e73683ea795405300d805205b85ba428416f14d805a27989ca258908e2068b3a02e8d65014c53627b89ca31a805a279868617180524239ebe05b8e3e2ce84761019e527439d1e715860a41f45c7163803614d89ee2728c6a27990a22cd80ba3569c32795458f00d853635285c6435858e14d45c70168ec2175a29e3a390d900dc53627b89ca31a805a00d89e61e085c61728ec217580ba03c8b462c29cd268b9e12)) (q (ReplayFast.packedGroup 6 0x619a2110fc0ba086994264e98fe1518cb627e857617898b23918e5226d42c70b19d7e08699910b1c5a60b19bfa7629972719843e5e6911276042c7086999e66a990a64a8a0632d8576297843e0b18de63b484b50c7c52e0c7833719e9d8d0c7c0ba0cd831e08699f514bdd9e08699bd0c7c0ba0cd821a0c7993e10f99150cdd98227e8186691431f086854667a991632d8576297852d0c1c4b21f981f9036c8ae22d80d907cc1f21b142136868a7e0fe8211042c74a042830621183360c783ea6be473f1cf89060fa83fa6c4490772f83e26e948db51692a5211d8da0fa98f5084c21268647e712c87891e9dc7276283e243b9b610a1c2861e2866e41487e60a180ba05587a620988372ae84b9209cd4256c8d3d1f9c67235687a70a180d11e2cd5a034471b7339e0e0f89bbd19ec21a66845f768b83ea0fe9b210a1cd5e0a1866d153c54e209428717d984a055a2a635780c20a191928c3930a19e878a12c8c0a1c6817e45687a603b8a8e630478b02e878a1f9849a03b8a8e6568bee27683f11f9c156456478b1e280ea08e478b0558b022fb87e603b937a3e58c4e1e247e702e87e618d803519ecd5e61281564c2a30e0a185f68a9867a1c686711f9d99e66b8caa66a471b2ff8daa08e467b0a1a2a649845f76128c71149c80602e40372118036357867200d88461c68d5e13085f619b402f012802e53244772c682aa00b9e6d115c3ea6ba444b20d934907cc1f20fa83e26e541f36c383fa72941bb2719e5d00dd1da21181f214980360888916262871a02e87e606e845655884c219e8bea89f89d2275844a33d970d115c71a17d884607c852602e9512582952e11584765654853412952d06ec8461f98056130871a02e85f61d281ba4c547e721180ba07c87e6124851a1308d220589216270858e564471b65e8846476a2a6476884635791ca414885244c80ee4788a8e47680c2473881247597c61c64853476884634884c23578679211d53e08291c520dc16212f41f365e84b2558866500dc2220148d564b68e3207c803656247e7466820a53047df27d9ed11e7c2a221143bf02383bd171c5c64ef41b327781b107ac1ea02e41670c881651e3c076877462709d879d164c59280645cf8848625161c27a30e85c90f5c5ce16140b30f780b10e8c31a45f40070f580050adc3a20ad469f1198ab10ddc80a1a48376062869e1e345a33ad8e9a1a48952568428725980c202e8d5e45a88d9082cd12081c05219540c320d828603041ef50698dd06cc9d626f84ae4f040c306c8dd60309ebe22ba1e1030c0c22e4a0b9030c12620d82060308772258a30275ba2564088be22f18bd21e7946a07b807e44483a9081c77220d89027aa86d61f98b2685c876506cc7de8a785a206c81ee12b923e20da29e23da1ca49589ae7d492423e1923621489561b4896a0828206241452f14b82c506cc1b21f7e29e49447a75f291b906cc5a23758d5e87287a64958d4a3358c864fe81b21f7923d1e9cdd635786777d49235168cdd6357924d14fd8ba0fa98b107bcc328a7883601f85fe8c381ee2fe8b061d241ef8a781ee20d807e0a18aee17f822e87888b6258897e015853e2ca8b221e985a20b786752bbc07e8788902043a29e20d8b323eba29e01fa1e22408b3204388362bb98e664a83d6137994d2bbe1e2240a29e56f44df2fea30d07be1e2240810e22ba29e2588836872a30e01f84c605081ee0158e2e2f1a22e2fa84de2bb863914fc5fa51c9325137d352203935907bc53e0aa90ee13781ed2cfc6fe1c299320f898e92bbc10e2c185fe56f8aed2ced9820fa99251d2c74a2ce9b060fe9c752cec3e20fa9b652ccd25218c9211005d44a005988e0f9980d08ecc762cc823a6804b3333f8d0667e4b2f2f4899d2c9e2262f49e992b3cace1fb4b1320a82352c3c8ae20a9f352c1c40e4e84aef63883ee65243f32c183f22bb98dd0fcc3f20fd98e52c1d95e63d83ee6684afb4d488124d54aef0fe994d2b7c82a2faa30d07fc1fe1fb4acf22b9f352b1c39e13449e72ba811a87c479f04980ca01741d71e781d5174c38a279440f174840d030d5c602d80c1154c5526a94a2310592110bac58a0ba44ef72784ee2884abf219a1112aac98a6fb4aa31cc83b129edf7628f81d529bc0520b94a332808a5e0c98a9921dca3221d9d1a0f69ca521dc3f621d4a337719c7e0f79cf5288dd166fa843e71242af02e81ea19e41ef07b82ae28d8c1907bca420ab81ed284c6fa6274123282812127fc7b28c348a31958d110f4c3d222842430f4824115bc3d27f742530f4856d03cc25203c484721180f102ec0ba03c444b0f4844927ec3d280249f70f4a0ad201c3d220149f30f495f927bd5ba03c49e70f49161276c3d24cd49cb0f49479270c3d27ca497b0f491ed25dc3d2487495f0f48ee514ac3d214a46bb1ae80f124ac3d22da490b0f4a21923bc3d23a048e70f48b3d238c3d258c48df0f497e1236c3d289648c30f48cdd227c3d25b4485b0f493e5) (ReplayFast.packedGroup 6 0x301839a58a44ab1549ce9127cc06873445700d853510ac4c60029629107c27201543bf1ec89910d0c84e243432704e864d002c342002415f039815d0bdda5a1e19a4d09ac08e27e421f1c684720fa83fa6c7400b09a84b2491821e65e89e2002421f0bd8c0e0878bfa068873d0bdc26a12c842a12b821e2fe82f612c826a0c9800a7d392450c9c4ae12c821e09a8bfa05b9ed201e80422e142f7556816d09ac21e12c84ae03089f60829ed209a8bfa05b80e644e426b12b821e03089f67b4896612c8f7e8c38bfe56f816f33888460fe83e264f40cf22c88ae83e400b002820a033400b05b800a2fe821e12c84ae00d85ea1278749002c00a79d80cd002c16e12c800a406848e087400b23488b609a84b212b8bfe2caa1ba002416f12b84b2087826a290901a35a85fa51c9db5033c34209a89c626f821e12b80ce2f38a3a2ca89f60bd80360ef89fa12240cf0c9826a27180ce12d886a00d40cf115821e12c84ae0338c0e10740cf09a8a4608784b2033816e07c889210040cf00b80ce0918f3e10081f1033c0367fd80cd115c21e12c84ae12a832611594721378749115c4aa14f8be209a80c227389be08784ae00b808e27e952a115453f8c384ab20a8be6030826a08784ae26f845727d97da50d441f123874a00d841e1be434f6959a1e14f979a693432712c91a50aac1961cf427f09f866e0c9884509ac4b212b947217e84562fe8bfe09aa30e15a426b08784ae12c947217e82aa1a9845619e87a62ff8bfa10486c609a87d221084a909acbfa1b18bce1e080c21ef901a4d78d161b89b066da9b5a09a8aea296867e1bf8a0a2d88f1e3bd9f167ba8a921a58c2a2af834d1b8c30e0f8833e6f4a00264946c771e83e26dc445712b845608746a708784ae2fc84570aa874909fc3fa0f8827e153833e64f43270c984551a7c6fa6df8c0e6e4467b1d28bfe7619b5e0f89c6d11ccfa21c6441f18d8472107400b002a09e5ae400b04395be002466f6be9bae0c998f5198d7b613096f5149c09621643a777f8a1e77740db84c80ba14980da0e943077d58881036e132414815620980da02e88362f9a30d036e13203683067a68962030858638f80ba4148eda26781564e1866d0e9c58601543070238305036cf6620689ce7a68962030858684c8e3e02e898619c88264148eda5e183a605588aa22c88b611a872604380da198866f2b6854d198d05205580ba023890a1914527149808e190c1562c645e3220823b08e85c6078458727f81ed15bc63659340cf0339719156dcfa6539d022879be1155c10e05f93fa56f98b914cc0b601742cb24e82ca08a452b2808a5e02c450b14298a90b3c2ce295450b0fd98750d3c34e1429bca32e9bb5142ccb632c9bb912dc31e06f843f14880350c1c4ca02e41ef02e87d205681ee198830619589922ffa30e00082fa00d43c363c83e264e430748380ba264856e00b816223880361439ab10bec6364ab420302280ba00b855907bc052080816219c865604241d707b83ee075424b6ac8035080c0ba058802e15b899200d88e26ac850a65e810a19c41d714c98dd056c43e19b410b0c183c202580ba04283061aa98020568a3a092a01e5c3856d056c09602e810a0568bf638b8bea357830628e852a1aa980224889460f481d61e087be2c8858600d855659d822e0be814a6e29b7a4eb8121075ca3a07580b9056c09602e810a0c189921ef82022bc815a1aa98020f4889e60492a510fc09619943070c1878a4a983070258306199431f3c980350c1c0ba025810a2fa967635783060c782fb0bf9676052863a59582fa7b4431f02e894e18588921e58c42797803616292ae1d18636595430735783062538616224879631088a6797430702e8d56357914e34885e64ab92aa0528c524cb9dcd0bec0be1d1415b1f08991042c056025c0960c1866202e843e0c786c60428d56056945a79d88b623484b61cf85e227e82fa01e9ff1178de76234822225c877231f8d2e3ea44b784982520b9415b260815a1a9a12609489721dc814288f87f234b88ba1b983d2191415b12e89820499fba85c960e03189f61b983ae25c877231f8a6a2448d3200586421f1410b178815a1b184b6025830619880ba12e8bfa07c873e4cc867a049a1725838109056c4b60c780960c1866202e945a65e815a17884ba556869e2fe81f204292f9178c4c217846c710f8c0e35886c6303843e4a9945a79d857a2358d451b1c91e251824e0818c0e10f92a512dc31e10f8306884894e22496d61e5893e33c865612d852e3038d6114bc7f21fd86e22f88bad12dc1263588be23039eb50c7c0ba0c1831e355843e14b431f025830612d85e230380ba0c780ba1a9c67a1cf431f0c788ed19ec19608445e310f8d6114bc52e23b88d914bc31e23644b710f8bfa358443f35787890c7c17e8b982e5025cf8e02582721e282c70b992a5078d9ea66783ea64e4097058851a0d583820e182fe19880ba07885a6025831e0b183ea1a9843e2ce89fa)))) (q (q (q (ReplayFast.packedGroup 6 0x127806a76c842a76383ae614854a28b9ad60229e5e1b2973e07d82de173406b6e1841201b99a20e784667069ae63768dc2007848a041849e3798e663b49c8e2ba8a62771806a7858f3a77f839a237406b777867e39c8dc20198262352809612b9dfe28393460e9870601a895226e8a9e3208c55041c7aa02489f901bc39e01b8521021c82a217406f6e1839e8ad9ad601b857e131801e02186ee1d39dfe2838a5a40d40870e58ded007c39e6e19df20b499a202d85c23c2807215fa2b60e5801e1319ad677f806e2838a5a7bd8dd23b48a9a1bb86fe041808677740731639df1007db868ad9ad601b857e131988e62491be0ee9dde289807a37b82b61bb84827858c060079e12154a02e01c45f77419dfe1929c19170c39e0b499a2148dd8e115850f6e1985215280526b581be14c448b372829277f8736777445f1ca9d8d114c19a77c439f0e786ce741439f6969b86623989203799a201e850e723863e37d9efe360839e77c8452117848a7068b5283d872a77f873a7638a0e777833a01d9e59117c2fe0da845d122d8ce0c3a15e77f445330382a2217883a043439f1439a5a723863e3808e661148aea03799a21f3926a77f839e0028b661488a62706439f03799a21439c8e696863e3808e6649a9dfe0e78df67bf857e01e9b866239892134848a29d9fc683d872e1d487421659dde0079db21e3448b2d38489143c0de668857e696842a14382fe0da9df270690662ba9c8d15fc09613d885e13080da034450f03799a26969b8609885da10a84c677f82fe0da9d8e2838a5a70698ce3769f4215f802e27d9c8e1f68aea2799dde180867e01d89ba6b38c2a143985115fc2fe6969c1a6338dda39c9d8e6e187821ea9dde01d869a3479ace1bb886615297026b540df0379a5a06199a113dc0964c2885d128c42a127c096057885d0eec7425a0849e0ee448335289a21be445f6339c190fee30e21743f30d2832e77f85c26e142877bb94620a18f610eecf4621743432f38bfa34d42ef6ea9dfa0f89cc10b9cf024e442bf15f9a310aac08e2c692160aa837e37f9d8a086999d0aad216058827f77f9d020f79c8908eca5e39f8a9903bc10a35c402b00a8056303800a1cf80ee087c1a2065816e6ad821103bc02a0158be2303873e012813a00287728c79eb6068848205b404b015804a27e821200a8c0e0aa404b015802a303804900ec03a1cf402b015802a03b848e1be85f633f821e05b81a21cf8c0a1538caa5eb421f10a84c60e7874a1538cba19840ef03b916e03089f6082802a015800a7ee873e20a816b4fe821103bc20a00a80c205a80ee19d86ee03a873e1598c0e0fc416b030802a48e40ef00a820a2048675039d4e25378d4e539404f13d961500ac056052809612386fa17d8cfe013910200a404f01580e6302804b1cf807a00ec1a205b402b03980560028c0a2f68096052848e1be85f633f802a53282e64ab402b087873e015803a00a804a01381268aa952a08487ce53a82ee11784520fe9bd9039c056153800a02584c2123814a1be80e617d803a00a804a013812604b8caa33f821254293c605492c25dd8342041973203b816d052c05613080960308239039c056025848e130854e1be80e617d8caa33f93c609fa00205283fa0c383e26f6414b01e805613093c6002950a025848e1be814a0fa83ba6be969a5b58169052c05613093c6002950a0529aea05ac056025848e0af84a205a414b01584c24f1800a5429116025848e1be87fe6ba82be58ea102052427f05b8056025848e1be827e06181a2084873e207861909fc27e15340e7015809612384c21f494ca024807a294816e1bd80e63b845e30028e29171c706732453301e812614c45870709791148c0be8aa44d7114863e1f3940226c44970e284d50c1c9ce27a8b36107428722ca005080c0c200b415f115810a414820202e9f9e15882860c1815608e80c2057430702e82027e7810a1488f2602284950a1c10a324423b02e82860c1930a05b415f02e848e0369e9a0438ad608e854e178815e35385c5158c10a161420308080ba20186c60a9420308081ee01489be271867a042896202e83be2674203042871a4148966271856231c8a521b880c208082491c6d052259899a87a899d1b8c10a414899a2b586c705581591a9cbfe2fe8f451a5db9a63b467b1d881ed15bc56e5498632552466f41e863242f414b0a08149150c54266d9e221c19e29150c54266c870a78945431c08541199c10a35a464f18d8455190dc4a0fa9cfd042c0960428665141c66e193410b025810a015808e02e850608b81ea2c64507025810a015850602e808e093896e190450702e8246242815617981ea077850516ec3da64f458f06a9d0513cc58e19b84f216e8879193e2421939d3d19be2420fd83da734464f0fa9c55042c1ee29b816204245eb0329fb9158d73e09381be562455315785626e1453f0208d8514dcae60e844df1b9823d131c39610a44b32f68ac5036cd5a03644af) (ReplayFast.packedGroup 6 0x1be801e018809a6999e0a1238a5e8b888cd026c06201180d201c806e1be8d160078be23559fc20608112297809a697a2e2724409b0269a261119305037c06e1be805601880de2f8806e1be8062037804601c8d1606080ba7f081120c3811f1a79a126e284d66c241136959e0277b84d672240df10c9b91018c04601c806e1be8d163018c0a2f69e1a6999dfa06084d67264047015806e0348062047823a01c86fa345801e06080ba0119ab61f281120ae9b92786a2c20c380de8ad9e0a3c79ade7bf9d723b79e1e7ef9a91011c2ba0458c060119b9108ec2ba1be8b8a08e8be22f69b920c38899047c062034807201b86fa0478b8a4049c262f8823b6ad80d5047c05601880d201c806e1be818208e80ba044deca301955a0928115018c0d201c806e1be8056044818202e811e08e9eca301955a0929af27079c12705990a1c28061092df32504861a5a8893e7ff423b2ad9c25060c42a355848d047c112015806e1be8d16007811e06088023038c0a1a79e1a66b889a2b88fa610d8dbe37487823b38ed203787b628c41830478112015806e1be8d16007824a301818208e8ae20288a861119b0a2b88a86111992a2b88a861118fa610d8dbe3b380de2029c85092de1a66b981e726423b04781120348d160078e561f281820378f1e3c68d827d083c67219b0a722831664a41836e29df6780831666940df2b880dd047c072556411301580d201c806e1be801e2e28be22f68be64049b92123889a77e9c260c59769037ca622d740db092858a0c7407301c80d30028055026c0ae160407301c8055020ca1a5d9980901cc2a213080720bf806e1be8d16007848e2f89fc230184721cf854e2b88a02296808205b870a1eb8eee3b38b622d787ce084861a15c8e761169c7d020c01e2b882fe0da9ab6084906615c407301b86fa2e28072818805613082a21f4802e12382127f0952a01e873e063816d01cc0720a8805501ccb8a1f282fe01b86fa345801e11c80561238ae23038c061cf854e2968b5e3c78ef61eb86ee1c28d9605b406f01c89668688d520828ec203680c2007925248e8b0a2568082744923e48d837601b407308280da49380da3b0820a01c923d020c00a0a8855501cc01e0828d523b080da259a1a249480c248e8cfa202923603a807223d8d5203685e286d8a8a47c87167b68cc901cc0da48d923a4fe87d601bd052490401f0209d061b3808201580720079e0e026885e2f78f6a02087aa4fb9c1a0499d067719c8e10687e21e0841e01b83a6668858614c406f01c801e7838082741811e01b409b0209d061b3808210788a201c801e78387e20209d06049979201b407301c80830079e0e0208096217a30e0368be6034406b0df8069020c01e7839c8e0209c1a026842a0bf80de6968196061844277c99a22f985da01e84c61299dfe7638a5e771818215d8de2398865e183827a1399249037c09a0079e0e15e88c22f883f9026c082706801e78380de668809a77c819669680b611b8e5604482a22f88dee208885d044c082706801e78380de668809a77c8196696823a77f8a5e0ff9b86283846e044807a1348396763850e59a8dd23b48b162a69dfd08ec46e12c41130079e0e0bf830e1348bda77f409b0ff9b860079e0e7238112696809a043874e1ce9dfe36b9ddd026db860bf839678f93227638dbe76c854a0a49ad6777873a026411302d846e1f88e55037c01e783988e62481a20619df26968be601f8f6a38281127d540830079e0e3dd99a202093ee03740830079e0e3dd82d2668401f0079df202082b606899a1020dd06363801f00799a20c2819e741401f0c29d061b38b4e007823a02e808209c812609a9ffa88982825e4423b007808209b9ffa0c2801e0cd839277f832e706826e7419c8e1088aea0b786ee1ce82390cdc32e706826e02d830a7419c8e1088aea00780820b786a233486ee1ce9dfe08eddde282823a0e8878209a432f2c7801d09bc30a723801e0209d060b79a5a046832e706835e83c85b21bb873a77f9dde28298d63bb9f2225d826d0cbda5a7419c8e2ba82de0078b4e0ae8a626b1847e7ec8de614e86b63b4838a77f9d8e13a89c2784430b723801e0cb801e02382b666883860d59c1a111818669681260ff94ca04187820e942b700783820ad42df0b782fe0cb801d0b7c2fe74182de668834a0fc89ee77f42df0079d060b79a5a0bf8b1e0439c1a0c69dfe1d384510b7c01e0b799a20bf830a741832f12883fd0c2c2fe0d2951a77f42df00782fe020a1350adc4f601ac42a0ff401f6e1839e007806a0ad99a202d82fe62398923349dfe0c3833a1179c190adc33e0cb830a17d41f707085e901ac06a01540872059ff901bc19e668406b01a806e668801e0e79b8607d80ba1228dbe7238862706861a02183660cd40871349eca02141f712784a6216885e030882a23b406b6e1806e6688066007839e09884121199c1a7238a626b98aea0498dda370848a0419dde19f8a2626e829630a8052)) (q (ReplayFast.packedGroup 6 0xc2c09610e42fb02593f90bdc0965af42eb0258f150b8c09640642df02589290b6c09623742d702588c10b4c09654e42cf0258cc10b1c09642c42bb025935d0adc0963ed42b302590a90abc09610a429f02584d10a4c096129428b025923909ec09648f426f02596c5095c0965b3425302596e1092c096591423b025907908dc09617f421f0258d6d080c09653541ff025924d076c09649241bb02591f1066c0964904183025921105ac09646841530259251051c096495411f02596dd042c0965b9410302595cd03cc0ce001882a0398c1a2dd802209c80f206b829e04087f21378659040c022033800620a80e63068b8209c80f206b85de250862103cc0ce20a80f21b5890235e875503cc09605780e6033882a030810e03c801a2a393ea5b0401b025882a03081ea2be801903cc82a07a995a630819a67540e720a8ec2008800a03982ce030897e023a1be0ff40e724f8cf21fc852e8204023008882a2c48be22674023033800620a8c1a2e48ec200880960958a2221d4023033800620a8c1a2e480c2008a0c27bb815e3b0882a095810e013402383080960309eee0578036033800620a8c1a2e4879e2e08ec20958a2226b804e31c832a125970212a811e00840cf025882a09c8ec2030897e28da0c203980ce040893224f89421de87760518aae0e48386172808e86f89ae0958c7218880f27c6810a100953a48240f30e180f1051ca362b482d629c87f903cc09628d82723b0882a0e383920a6803631c811e136884a03c85ad040c82a1fd87f22f4a081033c82a2cb882a033812626b820a408a3022509589039c36206e40cf0028b9202382b20d88479001cade001404f0258a22150400720aa30e2f18bfa0138e1a20a80c21bc8006054877e2bd8acd001c04e2f18bfa20a840a03981260408b0e1fb891a24f894204f820a26b8146093800603386ba7c6810b31c84f9033d3ca03385e9001c096051882a0138e1a26b820a04f8bc62fe840a04080e604986f200186ba844810a4f285fa03284b60b840070258e1a27581820eda20a51c81ea3c198e2652998665d99262898005051c82a2f18b0e07f410b0ea82da17a410302582765728f063ed40e720a8bc608d404f20a807a0138bc6039804e2f1810205180c220a89ae816410301e80c204a89fa4bb404f20a80c23d18102013a05a04a8409040c9ce051820214c95ee04a40e70409ffa1b987f9013c82a3d180c281681da04a844e101882a3088b8201e8f46030a05a057810e7fe81025158372082804217280e60138109039c09681a8ec2288a06a20a8ec205a80e67489a760669e2d05ac50205a9a29039c096039416b13b85021bf819a69a412b0308565005c0960058946250893a24880c22aa924500fd1121ef800a00f80160258946250893a2488aaa08b8a2207c403f005812a1ef827200f822e08e412b0928016251812a28f8b22184834104ac12a2e28096005824a0028946250893a2488aaa05f911205a412b005812a1ea824a0028946250893a2488aaa7ad9112087873d092c7be444805508ec09619b401744487be00a87ba005887e09340171ef802a0058a4630d8c79005c7be08e82ce005423b1e887ba030894a025898a49141ef1be961107ac09656f415305481d71d7815d06fc7727f3815d06ee0ce5178a7628d85c9060c09617c417302585f2739415f057809648d809642688a1057c0965a9415b0258d72000415773f994e1c09cf9054ce2e59d870a0758331052dc361c19c29048c09644e411f0a285461579abd042c22e17540bb02585ed026d246025c10a026856202681ee02e809609482c5025c09a05681ee030809604e814225c879626a8b2a884861619c889206f85922f38bf213085de0ba86ea017409b02680ba123811e02e809a05280961be894e5b584621a182f9047c09a02e848e047815e025411f884894e5b587961958599044c076048409b0268519037c50a284409f61e98a60fd98ad026c09e185815a1798099027c1ea056409b02e91121338476055896e027888e06e84c9025c0ba03686fa025809a0429349026c0ba025809a0a9409702580ba00080db214863618a9685034ded255680420ec40b302c85ba65740b30fa83f6648409b04282ad01cddee72e83e26e8406f1ec8055018c20a29940230089a260669c85008c08e0bf806e7048022066806101bc06e3849ded01bc01e2b98a0229783a202c9fb21bb878269486c20bd4063687832a62e40471819be100fc06e0078d1601c804600f8062355802687e8be27f0842a047842a044809a66998ba66684d664a409b10a833e3728dd23b4809a6979a521c287ad026c09a0639df5026c42a3728dbe3b38ae22968b620548b5d018c06e000403f0188046034807201b86fa345805600f8be23559fc2060809a6879c1e70484d66f5409b261982e7a08c9e26f89d62a08e4a247893602683ca165859e10f8eaa31a409b02f8172574944e036403f1be803e70940630378056011806e) (ReplayFast.packedGroup 6 0x3280d204182be06280a5011c0560078082009819e485805609a8782032810601180d21564083020994d035dc821c09c85034c0e6034819e03587b202940d726480a5034c0d2030800608289f65f68025034c6fa039819e66b8bf6029c01e020c3de64a404b20c815d00fc9f627e89660228d1203a97da863815d003c6fa00399ae4d2818a09a9a6500ac412149829200a803e001883a082810e23b815e03598b900fc41214982922ff86fa123402b20c80c207b815d006c01a303802a0068bde303803e0018026082a2d500fc03e012803e0068c0e2fd801e2f780821bb819e029403f0068c0e2fd801e2f7994e6f89d0a70f844600f40bf6538302740404b00687aa20c815e04a8bde04c842e1e08bf60078c0e00f8049029d94e642999e64a8a020f78535020c15e7bb883e04a81321f28ae22228082653992a10b97ea39983de4c7408302990161119c3d00fcae202a8a863458665006c01a039829a024812600f816209c8a4e30680827bb946255d88fe1d98c6223486de08981de8a081ca1a28c3a4bd408303981620078782005804a0209d026f89cfe1449c3d020c1a67049dee14a9c85012d94e642999e14a992900fc01a00ac3aa018401b2f88bfa00682ae007802a1bb813600781a2055402b00682ae01f803e00680e61af804a3d18029012c0e600f86be006800a2f889ae0b9999a0978fdd00fc092039402b1be82e677e401b03982a200f801a0249eee80a9f6e00a401b03982a200f801a5189f8a84b8049006c8fe1d988c618793ce03986b21ab88560a8803e1f494ca421822a79a860a29e9f5203982a21be801a199848d006d1120a8401300285b602f801a02080e60458be22fe801e04f82ae00f83ae5189eee57a86ee05988ee00480d20639a5d059d99a055dc1277d9dee2809782721413f006808204582a20184137642999e66987ae3bb886264a41171be828e66b408300686fa02f85b63038bfe2f9889a66b9c260079e1a02a82ba0a883ae02087ae3bb8e520599dd1020c6ee07b803e7bb401b0208019043c0060be40d30639a1e6958a0239d9a25004d90a669999a00498b9020c0d22fe801e02f8c0e0398be203085b61bb9eee0eb82ae07a99a6639999a0ca8ae22048081034c00603080be16d800a259820a3df815e0349eee0eb8335034c00a05f80be039961204a8bfe2f9801e04c80ea03440d7695870669340d366782f262e40bf0028bf23028bda02f801e00180d264299a66668ae241998ba082817d034cc060348ac203a815d034cd0e07a40bf30186fa66b8c061be8c0a0a340bb0639a2501ec1aa3ca406302e807a03580be04f8136018810e0349f52026406301e815603580ba02f813604f8062303800a30183fe0458172666819662e81f618941730689b7e0cf9ded055c12208282b9018c062032c2860c44063009841e3008172067999e055819e082806204880ca3f44173107994e055883a07a41570a0809902fc2ae1f7802609a805502ec07a030809a01f814204e82ae00580d202e849a0ae40bb6539cfa0689cfe20c8c0202f815d01ec07a02e807e0ab831665381a273f87aa73e815a3ab815e2b580bf1c19d0102ec07a05580d600782f604f8136076822239680be0cb80ba05c819e65c415709d827285f81160ad40bf0a781c22a8407b7b480be055823e01e8236138407b043807a4ee80d20268eae1f79ed202f8156556823e0ff83060ba82360b44307740819269542eb0d183226f842d37629ce60c69bf908fc23e04340d703582d20ba80250c0c70673e42eb0b490ee7b4810e02f81560c0823f1d387524ee807a0349f3602641574ee807a0348121035c1560b490ee556863a82280d5055d55a08f81567e287be0248a3e4218122215898a0889f79055c2d2049823e05587b20ba813e0c1828204842eb08f8991055c2d208f8156057875e28a82e90c4dcfe068994d0bac156057875e0ba875a1b68ac90bac90207e42d30ab8405055c1560a1c1aa067999908fc23e2fe828606a81a2556994d0a1c23e2fe8bf673f819e556999908fcbfa2fd823e06a8192694423f3ca9cfd06bdcfe74086fe73e41336699de21c19e0104ad90a703870670540f773e851e74b40f30ba8875039c75e0cc815d033c90226840c71c1815d025c0f6057404f266815d008c9020574007001801b7d4815d001c6ee008801a001805604a82a2043402320a89ae20a80c20089f7e02486d60d4402331c801a0018056008866a2f88c06870815e0028ec220a81360829eb6013893e2244023006800600a401b25982720018ec220a80c225f80ce008809603983fe306820a2dd81321fa9fba85c85ea0318e1a0a1815e013822e19681ae08d831200640e7002a1a9025c0220308269008c0ce20a827200180c200880e63068b7603c808e27d94ca08f877a1c8865a7bb8a4a27282d2141406b02580690d0c09612b433b025856d0cdc096155432f02594710cac096103431f02583590c5c0968b6430f0258415))) (q (q (ReplayFast.packedGroup 6 0x1ec801a33a808612f804a2f7a0263194003050808e1ec841e00684e6032800200d8636054408f002801901aca6e054401b00682922ff80c2303803a123801a0a480c200e80160128c0a3038bfe37f800201a83ea72d85c6651401b01b801a023806d006cd86006800202c80aa1ea83da0fd80ca0299cb102ac7aa00680b203d80ca029c0c2012803a1c184be3008091021c03a08784bd006c7b201b86b602a810a006804a02980ed006c1421ec841e02a808604e83b201b86b604287aa25c89a60e2810e093822e034801a03c8c9e1e48152031888e141863226384264a4410f01b85a61ec84f203392a9021c1420219ab502ac0ce1ec803a12f8bde03240830079be20f79bd501dc8ca1e6400b00280c9019c066075407302a80c9019c08201d400700180c900bcdc60344027009802e019402b01c802a075410b30580c902ec8b623480b9041d6d603440fb33a8665038cc2603240d730680c9034c24a060823a22840cf03080cb0b181da22881f9031c92e0b240b302c800102fc9c201540bb1d5815d02bc0fa05740ab20e815d029c82e057401b0068875024c87209f408b00e9349020d9361bf870a64c407772e9cae1c09939003c75e0578076020800e65540831bf870a65440771d7815e74c995a1c09d2901cc00201c875e05799360f8869500bc02e000406b79399fa1c19e39019dcba79183ea77b402b000802a01987026e783e272b40670f0800100acb3e00040270008026078802a1c083ea72b40471909d3500fc03a042824a390810100ec03e00e825100fc2e2794809900ec1fa00d86fa18b824900bd9360fa93fe78c402b67a870278d40271c286fe67283ea64c401b0c38181004c14a647400f749870674c4003004815a009800200390fe039807629289ca00a878220b815e006803a894806500ac00e00989ca004808e00b81e6011401b003800200990fe01a82ae0d580120a4841200f801e00a80760aa8a4a0bf812a03887065268cb67794013000802600390fe03982ae0d582fe01a801a004883a65c9d820319d8901ddf9e009403b00f801e00e8002009800e43f82ae0d582fe01a9996669997266799aa6328a162228cb63cda22a2a5406700f801e00e8002009800e43f82ae0d582fe01a99966699972642999e66a996619f8a162228ae20998cb60de4047000800e00990fe039803a02389fa532812e554896609c89f608a824d00fc002003802643f807500ec00e000802643f80e62f9803a29087b2239403b000800e00990fe0398be60a4841215e82ae0d582fe01a801e0d3803a64a9972642999e2b9811a02b97b23769f420f38602369851666a8cb6526403b000802600390fe03982ae0d5857a2f98292104801e061834d00add8a760979a6fe40270038002009802a11a803a0398be60a4403b11a8bda0db84b900ac02a00080262f680be05b82d6011402b000802600380e62f983be00380e6000802a007816e15385725e68b79009c00e000802600f809200e99a6778808228980660ab829226482fe0e6836e10487821ec9d927079df602a87020298699020c00e00f807702480d100ec03e0248026003803a034800e665807628997d65f4809200082ae26482fe0e6836e1f09972642895e2bc83d2632854a0a58dbe39481c6664403b00f8092009800e0008082039803a0ab82920e6836e10489921e08216032403b00f800e02080e628a809200e81a262198826949ad2049808a53287c209189f100ec14e00e408300f87b2024899100fc0260038002007816e11c83e6720803e7268082149804610482ae0bf867e00783e62868ae2098846615c80aa5e68a625f9854e376834237089ba1d28c2a4e58c5e725408300783e6000800e05b803e7269c820399c86301878602e864a0a4857210481d100fcd4a1be803e03580ce057403f1be8d4a03a815e20b803e01140276e2800e6de8026041800263980821cf82da0e6821a1d24083020801e249818e39b9a12394864a0ab829215c82fe1049ae5020cc0a3019b7e123818e1be808268441070039b7a009801e2859b0a6398002039854e200870629682ae05797820bf9af21eb8eee7c88ece041883a1a741072ba82920b784121198afe2d8821207c8652279402700398e60248026034c3be039402706880266df40cb7619d8276481d26fe40bf28a8241029ce6e39e8e5237382c216f8295024c00e0008bfe2fc80e5006c2fe0d5837e0e1801a029403b0688186694400f44480921ea800e00e40934448091029c01215a409302489fa003816e011c186084400f00087be00389922ff8bf234a400f7e286f21ef80021b786d61c789920028bfa1a98e561be9a6677e818e66b400300080461ef8992032800201186f21ef800d011c046032408304980c2001820a27d8175011c0021ec802603480be057800e0ef8001009c7b22fb8991003cbf620e800d000c0260208056011897a02980be05780ca09a882e0c78001029c0ca0418025020c056011897a) (ReplayFast.packedGroup 5 0x23e81fe00280ea0538012054895a377868e221957a0738c4a11583d622581ba6bf8121006c01a3a88e8a01c86d2082814616a80924148199006cea23a28ed601c86d2082801223c80ea16a8712066868e23e957a31281fe0c2a03d004c012352803a259804e08288f24148017000828a06689521a485a25f1886d004c03a003c20a0018279000c07e003800a00382ae00d8002033801600e8012039838200a8142009801a31986fe02d8196693401b00380ce00e80120ab8002005803603983820da8032009802a04e8782025819600681b60074033709808615c40270168086153401f77a9c8202183e6007401b033803a0009a126e4817a02081bd004c00e0ab80120e583820068096014814204e805e19180c20c98c71006c00200380ce00e82ae004838200a801a009402b0bb80861cf402725c8016033880e0328032029826d004c00e033803a00582ae00d8002075802a01980260d58076021801267f8446080400f01a801600d800200f800e19381ad003c002005803600f800e010806a033805603580e201186660129ab6041863201e40570058036000803e003853e00f806a00580ce00d80021e0808a60086aa59d8e2e01b805618c8032034970d015dcfa0189b2e74282fe044403f03382b201a801600d800200f864e039403f033809a00f808e000801600d80ba096403f02380ce12682ba025813a02b8492080805605d809e65e870e00f8455027c73225c8016000820603f809e02880be02c40a324f80c5023c002015808e12680ce0ae826e203819269480a20fb835e68540a30338492080800200e9a7e69483f669e806e121408f02d8142319405712480ce01081420808b1602a4043000897200580a2033803a06f806e112403701f804202380364858055023c0ce4858089010c0ce00e804202390fe123807d000c00201f40d303e80d100fc60200f40cb18080d9005c01603240c708c80d1030c4b603240bf06c80c902cc76a03240ab81980c9029c0ca1a080d1028d46a032409f13f80d1024cd52032408f30180c9021cbfa03240832f880c901dcbce032406f2f180c9012cb8e03240432fc80c900dcbea032403308b80d1006c04200c8c65000c7b200d833a0078002050808e006841201b921602480be0a989761748a020bf808213c986e03280a2319804900dc0ce08b803601d801a0b3822e00d803a1ec808e021879a199809d021c03a1ec808e19980dd01dc8be01d403700e8002050808e)) (q (ReplayFast.packedGroup 2 0x1158002001825623a82520049f662a98f420028102803811d002c01200080060958252083802e0008099001c0060008206026400725b80023338099000c20a07f88f6000800e082802223e8015000c9662658002082828a082800609e820a01c801a610816a6778b4e1db820a23c8016) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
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
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  intro h8 h12 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u16 (R u12 (R u8 (zu 15 0 [14,11,7] (by decide)) 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,31] (by decide)) 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,47] (by decide)) 8) 12) 16)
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
  have good : Claims4 f s27633 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1134,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨Z2049,(R (zp false [17,20] [46] 0 1 (by decide)) u85 85),Z2049,Z2049⟩,⟨Z2883,(zp false [18,27,53] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3173,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3173,Z3173⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u15 15) u56 56),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1466,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3525,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩,⟨⟨Z990,(zp true [19,22,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1850,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),Z1850,Z1850⟩,⟨Z2734,(R (zp false [17,20,23] [] 0 0 (by decide)) u85 85),Z2734,Z2734⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1160,(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),Z1160,Z1160⟩,⟨(R Z2098 u72 72),(R (R (zp false [20,29] [40] 1 0 (by decide)) u85 85) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u85 85) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [14,19,37] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1319,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u56 56) u90 90),Z1319,Z1319⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,20,57] [] 0 0 (by decide)) u85 85),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3262 u95 95),(zp false [23,53,63] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u15 15) u32 32),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1543 u14 14) u32 32),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3579,(zp false [33,57,63] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z1006,(R (zp true [19,28,55] [] 0 0 (by decide)) u56 56),Z1006,Z1006⟩,⟨Z1879,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z1879,Z1879⟩,⟨(R Z2784 u126 126),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1198 u85 85) u95 95),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2202,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨bk43.2.2.2.2.1.1,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u85 85) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [14,21,41] [] 0 0 (by decide)) u15 15),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1371,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1371,Z1371⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3322,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z894,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u15 15) u56 56),Z894,Z894⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1027,(R (zp true [19,35,55] [] 0 0 (by decide)) u56 56),Z1027,Z1027⟩,⟨Z1943,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1943,Z1943⟩,⟨Z2819,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1245,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z1245,Z1245⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3074,(R (zp false [20,39,63] [] 0 0 (by decide)) u85 85),Z3074,Z3074⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u15 15) u90 90),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1417,(R (zp true [26,28,55] [] 0 0 (by decide)) u56 56),Z1417,Z1417⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3489,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z3489,Z3489⟩⟩,⟨⟨Z957,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u15 15) u124 124) u126 126),Z957,Z957⟩,⟨Z1780,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u124 124),Z1780,Z1780⟩,⟨Z2673,(zp false [9,27,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 42 0 (by decide))⟩,⟨⟨Z1064,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Z1064,Z1064⟩,⟨(R u70 Z1989 70),(zp false [3,17] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2867,(zp false [17,53,57] [] 0 0 (by decide)),Z2867,Z2867⟩,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1148,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1148,Z1148⟩,⟨(R u8 Z2062 8),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2887,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u126 126),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1306,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u90 90),Z1306,Z1306⟩,⟨(R u45 Z2312 45),(zp false [3,18,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u15 15) u32 32),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1477,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3551,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3551,Z3551⟩⟩,⟨⟨Z994,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u90 90),Z994,Z994⟩,⟨Z1859,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨(R Z2756 u56 56),(R (zp false [17,20,39] [] 0 0 (by decide)) u85 85),(R Z2756 u56 56),(R Z2756 u56 56)⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1164,(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [20,39] [40] 1 0 (by decide)) u85 85),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2959,(R (zp false [20,23,53] [] 0 0 (by decide)) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z310 8),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u15 15) u56 56),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1323,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1323,Z1323⟩,⟨bk45.2.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3298,(zp false [24,27,57] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u15 15) u32 32) u126 126),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1585,(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),Z1585,Z1585⟩,⟨Z2574,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,⟨Z3599,(zp false [51,54,63] [] 0 0 (by decide)),Z3599,Z3599⟩⟩,⟨⟨Z1014,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z1014,Z1014⟩,⟨Z1883,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1883,Z1883⟩,⟨Z2802,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2802,Z2802⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u8 Z1204 8),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u85 85) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u15 15) u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1390,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u90 90) u124 124),Z1390,Z1390⟩,⟨Z2482,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2482,Z2482⟩,⟨Z3335,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u15 15) u48 48),Z906,Z906⟩,⟨Z1742,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1742,Z1742⟩,⟨(R Z2649 u56 56),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1031,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1031,Z1031⟩,⟨(R Z1967 u6 6),(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2823,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2823,Z2823⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [37,41] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1252 u72 72),(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3078,(R (zp false [20,53,57] [] 0 0 (by decide)) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z469,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u15 15) u90 90),Z469,Z469⟩,⟨(R u12 Z1427 12),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u56 56),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,33,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3496,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z3496,Z3496⟩⟩,⟨⟨Z962,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2678 u124 124),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 42 4 (by decide))⟩,⟨⟨Z1095,(R (zp true [21,22,31] [] 0 0 (by decide)) u32 32),Z1095,Z1095⟩,⟨Z2017,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2871,(R (zp false [18,20,27] [] 0 0 (by decide)) u85 85),Z2871,Z2871⟩,(zp true [21,35] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1152,(zp true [21,26,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2080,(zp false [18,23] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2891,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2891,Z2891⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1311,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1311,Z1311⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u85 85),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3234,(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [14,28,41] [] 0 0 (by decide)) u15 15),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u85 85),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3563,(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),Z3563,Z3563⟩⟩,⟨⟨Z998,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z998,Z998⟩,⟨Z1866,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1866,Z1866⟩,⟨Z2763,(R (zp false [17,20,57] [] 0 0 (by decide)) u85 85),Z2763,Z2763⟩,(zb 54 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),Z35,Z35⟩,⟨Z1168,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u56 56),Z1168,Z1168⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [20,57] [40] 1 0 (by decide)) u85 85),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2970,(R (zp false [20,24,53] [] 0 0 (by decide)) u85 85),Z2970,Z2970⟩⟩,⟨⟨Z343,(R (zp true [14,21,22] [] 0 0 (by decide)) u15 15),Z343,Z343⟩,⟨Z1327,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u90 90),Z1327,Z1327⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R (R Z3311 u124 124) u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u15 15) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1669,(zp true [28,37,41] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 30 3 (by decide))⟩,⟨⟨Z1019,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u56 56),Z1019,Z1019⟩,⟨Z1887,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1887,Z1887⟩,⟨(R Z2809 u56 56),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z88,Z88⟩,⟨Z1229,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1229,Z1229⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [20,30,51] [] 0 0 (by decide)) u85 85) u95 95),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u15 15) u32 32),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1407 u95 95),(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u90 90) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R Z2486 u80 80),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z922,(R (zp true [14,41,62] [] 0 0 (by decide)) u15 15),Z922,Z922⟩,⟨Z1756,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨(R Z2653 u56 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1035,(zp true [19,38,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u70 Z1976 70),(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u56 56) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2831,(zp false [17,39,51] [] 0 0 (by decide)),Z2831,Z2831⟩,(R (R (zp true [14,55] [32] 0 1 (by decide)) u15 15) u56 56)⟩⟩,⟨⟨⟨(R u8 Z148 8),(zp true [37,62] [16] 1 0 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1267,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1267,Z1267⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,24,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u15 15) u90 90) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1435 u32 32),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk113.1.2.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3503,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z981,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z981,Z981⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u48 48) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 1 (by decide))⟩,⟨⟨Z1100,(zp true [21,22,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2032,(zp false [3,51] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2875,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2875,Z2875⟩,(zp true [21,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1156,(zp true [21,28,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2087,(R (zp false [20,23] [40] 1 0 (by decide)) u85 85),Z2087,Z2087⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u15 15) u90 90),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1315,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z1315,Z1315⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,20,33] [] 0 0 (by decide)) u85 85),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3242,(zp false [23,39,51] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u15 15) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1528,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1528,Z1528⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3572,(zp false [33,39,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1002,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1874,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1874,Z1874⟩,⟨Z2776,(zp false [17,23,39] [] 0 0 (by decide)),Z2776,Z2776⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1193,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨Z2177,(zp false [23,51] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [20,27,51] [] 0 0 (by decide)) u85 85),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u15 15) u32 32),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90),Z1362,Z1362⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u15 15) u56 56),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1023,(zp true [19,35,37] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2815,(zp false [17,27,63] [] 0 0 (by decide)),Z2815,Z2815⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u56 56),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1236,(R (zp true [21,55,62] [] 0 0 (by decide)) u56 56),Z1236,Z1236⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,6,20] [] 0 0 (by decide)) u85 85),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3065,(R (zp false [20,33,53] [] 0 0 (by decide)) u85 85),Z3065,Z3065⟩⟩,⟨⟨Z406,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u15 15) u56 56),Z406,Z406⟩,⟨(R Z1412 u95 95),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3434,(zp false [27,53,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u15 15) u48 48),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u126 126),Z1772,Z1772⟩,⟨Z2664,(zp false [9,24,57] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 41 2 (by decide))⟩,⟨⟨Z1040,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1040,Z1040⟩,⟨(R u70 Z1985 70),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2836,(zp false [17,51,54] [] 0 0 (by decide)),Z2836,Z2836⟩,(zp true [19,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u56 56),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1292,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u56 56),Z1292,Z1292⟩,⟨(R u43 (R u12 Z2251 12) 43),(zp false [3,17,51] [] 0 0 (by decide)),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨bk109.2.2.1.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u15 15) u32 32),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3519,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z985,(zp true [19,21,62] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1840,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u56 56),Z1840,Z1840⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 1 (by decide))⟩,⟨⟨Z1108,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨Z2044,(R (zp false [9,20] [40] 1 0 (by decide)) u85 85),Z2044,Z2044⟩,⟨Z2879,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩,(R (zp true [21,55] [16] 1 0 (by decide)) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u70 Z1137 70),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2050,(zp false [17,23] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2884,(zp false [18,27,57] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R Z190 u72 72),(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1302 u90 90),(R (zp true [22,55,62] [] 0 0 (by decide)) u56 56),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3176,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u15 15) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1467,(zp true [26,38,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3545,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z991,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z991,Z991⟩,⟨Z1853,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨Z2743,(R (zp false [17,20,27] [] 0 0 (by decide)) u85 85),Z2743,Z2743⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u90 90),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1161,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨(R Z2099 u72 72),(R (R (zp false [20,29] [46] 0 1 (by decide)) u85 85) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2942,(R (zp false [20,23,33] [] 0 0 (by decide)) u85 85),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1320,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u90 90) u124 124),Z1320,Z1320⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u85 85),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3263 u95 95),(zp false [23,57,63] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u15 15) u32 32) u48 48),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1544 u14 14),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk113.2.1.1.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3581,(zp false [39,51,53] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨Z1007,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨Z1880,(zp true [37,41,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2785 u126 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1199 u95 95),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2203,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2203,Z2203⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u85 85) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u15 15) u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1383,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1383,Z1383⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,27,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3325,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z898,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u15 15) u124 124),Z898,Z898⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2626,(zp false [9,17,27] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 35 1 (by decide))⟩,⟨⟨Z1028,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨Z1955,(R (zp true [41,47,62] [] 0 0 (by decide)) u48 48),Z1955,Z1955⟩,⟨Z2820,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1248 u72 72),(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u90 90),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,9,20] [] 0 0 (by decide)) u85 85),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3075,(R (zp false [20,51,53] [] 0 0 (by decide)) u85 85),Z3075,Z3075⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [14,25,31] [] 0 0 (by decide)) u15 15) u32 32) u90 90),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u12 Z1421 12),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3491,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z3491,Z3491⟩⟩,⟨⟨Z958,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u15 15) u124 124),Z958,Z958⟩,⟨Z1781,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u48 48),Z1781,Z1781⟩,⟨(R Z2675 u124 124),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 42 1 (by decide))⟩,⟨⟨Z1065,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1065,Z1065⟩,⟨Z1990,(R (zp false [3,20] [40] 1 0 (by decide)) u85 85),Z1990,Z1990⟩,⟨Z2868,(zp false [17,53,63] [] 0 0 (by decide)),Z2868,Z2868⟩,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [22,37] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1149,(zp true [21,26,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2076,(zp false [17,51] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2888,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z194,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),Z194,Z194⟩,⟨Z1308,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90),Z1308,Z1308⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3211,(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z579 12),(R (zp true [14,28,35] [] 0 0 (by decide)) u15 15),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1513 u85 85) u94 94) u95 95),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R (R Z1513 u85 85) u94 94) u95 95)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3553,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z995,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z995,Z995⟩,⟨Z1862,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1862,Z1862⟩,⟨(R Z2757 u56 56),(R (zp false [17,20,51] [] 0 0 (by decide)) u85 85),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1165,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,51] [40] 1 0 (by decide)) u85 85),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2962,(R (zp false [20,23,57] [] 0 0 (by decide)) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z340,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u15 15) u124 124),Z340,Z340⟩,⟨Z1324,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1324,Z1324⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3299,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3299,Z3299⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u15 15) u32 32),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1587,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨Z2575,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3601,(zp false [53,57,63] [] 0 0 (by decide)),Z3601,Z3601⟩⟩,⟨⟨Z1016,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1016,Z1016⟩,⟨Z1884,(R (zp true [37,47,62] [] 0 0 (by decide)) u48 48),Z1884,Z1884⟩,⟨Z2806,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),Z2806,Z2806⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [28,62] [16] 1 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u8 Z1207 8),(zp true [21,41,62] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u85 85) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [14,21,62] [] 0 0 (by decide)) u15 15),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1394,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u90 90) u126 126),Z1394,Z1394⟩,⟨(R Z2483 u80 80),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3337,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z907,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u15 15) u56 56),Z907,Z907⟩,⟨Z1752,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Z1752,Z1752⟩,⟨(R Z2650 u56 56),(R (zp false [9,20,23] [] 0 0 (by decide)) u85 85),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1032,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1032,Z1032⟩,⟨(R Z1969 u6 6),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2827,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z2827,Z2827⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1253 u72 72),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u85 85),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u12 Z475 12),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u15 15) u90 90),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1428,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1428,Z1428⟩,⟨bk113.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3498,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z967,(zp true [19,21,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2679 u124 124),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 44 2 (by decide))⟩,⟨⟨Z1096,(zp true [21,22,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2018,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2018,Z2018⟩,⟨Z2872,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2872,Z2872⟩,(zp true [21,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [22,55] [32] 0 1 (by decide)) u56 56),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1153,(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),Z1153,Z1153⟩,⟨Z2081,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2081,Z2081⟩,⟨Z2892,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1312,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u90 90),Z1312,Z1312⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u85 85),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3236,(zp false [23,33,39] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u15 15) u48 48),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1517 u85 85) u94 94),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3564,(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),Z3564,Z3564⟩⟩,⟨⟨Z999,(zp true [19,26,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1869,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1869,Z1869⟩,⟨Z2764,(R (zp false [17,20,63] [] 0 0 (by decide)) u85 85),Z2764,Z2764⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1180,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1180,Z1180⟩,⟨Z2155,(R (zp false [20,63] [40] 1 0 (by decide)) u85 85),Z2155,Z2155⟩,⟨Z2971,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u85 85) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z344,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u15 15) u90 90),Z344,Z344⟩,⟨Z1330,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90),Z1330,Z1330⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk49.2.1.1.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1020,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1020,Z1020⟩,⟨Z1888,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨(R Z2810 u56 56),(zp false [17,27,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1231,(R (zp true [21,47,62] [] 0 0 (by decide)) u48 48),Z1231,Z1231⟩,⟨(R u43 Z2225 43),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3047 u124 124),(R (R (zp false [20,30,53] [] 0 0 (by decide)) u85 85) u95 95),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [14,22,35] [] 0 0 (by decide)) u15 15),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1408 u95 95),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3418,(zp false [27,33,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u15 15) u48 48) u56 56),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1768,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u48 48),Z1768,Z1768⟩,⟨(R Z2654 u56 56),(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1037,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨(R u70 Z1979 70),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u56 56) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2833,(zp false [17,39,53] [] 0 0 (by decide)),Z2833,Z2833⟩,(R (R (zp true [14,59] [32] 0 1 (by decide)) u15 15) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(zp true [37,62] [32] 0 1 (by decide)),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1275,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),Z1275,Z1275⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u15 15) u90 90) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1444,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1444,Z1444⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3506,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z982,(R (zp true [19,21,55] [] 0 0 (by decide)) u56 56),Z982,Z982⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 2 (by decide))⟩,⟨⟨Z1102,(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),Z1102,Z1102⟩,⟨Z2038,(zp false [3,57] [46] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2876,(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),Z2876,Z2876⟩,(zp true [21,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1157,(zp true [21,28,37] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2089,(R (zp false [20,23] [46] 0 1 (by decide)) u85 85),Z2089,Z2089⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [14,19,28] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1316,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1316,Z1316⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u85 85),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3258,(zp false [23,39,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u15 15) u32 32),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1537,(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),Z1537,Z1537⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3574,(zp false [33,51,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z1003,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1875,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨(R Z2781 u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26,62] [16] 1 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R Z1195 u85 85) u95 95),(zp true [21,35,62] [] 0 0 (by decide)),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2178,(zp false [23,63] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [20,27,53] [] 0 0 (by decide)) u85 85),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [14,21,35] [] 0 0 (by decide)) u15 15),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1365,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z1365,Z1365⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,27,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3318,(zp false [24,33,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u15 15) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1676 u80 80) u95 95),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,30,63] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1024,(zp true [19,35,38] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2816,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2816,Z2816⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u56 56),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1238,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1238,Z1238⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3067,(R (zp false [20,33,63] [] 0 0 (by decide)) u85 85),Z3067,Z3067⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u15 15) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1413,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1413,Z1413⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3437,(zp false [27,53,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u15 15) u56 56) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1774,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1774,Z1774⟩,⟨Z2666,(zp false [9,24,63] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 41 3 (by decide))⟩,⟨⟨Z1041,(R (zp true [19,47,62] [] 0 0 (by decide)) u48 48),Z1041,Z1041⟩,⟨Z1986,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u124 124) u126 126),Z1986,Z1986⟩,⟨Z2837,(zp false [17,51,57] [] 0 0 (by decide)),Z2837,Z2837⟩,(R (zp true [19,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨Z177,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u56 56),Z177,Z177⟩,⟨Z1293,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1293,Z1293⟩,⟨(R u43 (R u12 Z2252 12) 43),(zp false [3,17,53] [] 0 0 (by decide)),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3153 u126 126),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk113.1.1.1.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3521,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z986,(zp true [19,22,26] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1841,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u124 124) u126 126),Z1841,Z1841⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 51 2 (by decide))⟩,⟨⟨Z1110,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨Z2046,(zp false [9,57] [46] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2880,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z2880,Z2880⟩,(R (zp true [21,55] [32] 0 1 (by decide)) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zp true [22,26] [16] 1 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u8 Z2053 8),(zp false [17,23] [46] 0 1 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2885,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2885,Z2885⟩⟩,⟨⟨(R Z191 u76 76),(R (zp true [47,62] [32] 0 1 (by decide)) u48 48),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1304 u90 90),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3179,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u15 15) u126 126),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1468,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z1468,Z1468⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3546,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z992,(R (zp true [19,22,55] [] 0 0 (by decide)) u56 56),Z992,Z992⟩,⟨Z1856,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z1856,Z1856⟩,⟨Z2754,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2754,Z2754⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u90 90),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1162,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨(R Z2100 u72 72),(R (R (zp false [20,30] [40] 1 0 (by decide)) u85 85) u95 95),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2946,(R (zp false [20,23,39] [] 0 0 (by decide)) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (zp true [14,19,41] [] 0 0 (by decide)) u15 15),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1321,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u90 90) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2328 109),(zp false [3,23,27] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u15 15) u32 32) u56 56),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u124 124),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3585,(zp false [39,57,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1008,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1881,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u56 56),Z1881,Z1881⟩,⟨(R Z2786 u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R (R Z1200 u85 85) u95 95),(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2204,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u85 85) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z359 8),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u15 15) u56 56),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1388,Z1388⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,27,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3326,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z904,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u15 15) u126 126),Z904,Z904⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [28,47,62] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1029,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1029,Z1029⟩,⟨Z1964,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1964,Z1964⟩,⟨Z2821,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩,(R (R (zp true [14,31] [16] 1 0 (by decide)) u15 15) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [35,55] [16] 1 0 (by decide)) u56 56),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1250 u72 72),(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3076,(R (zp false [20,51,63] [] 0 0 (by decide)) u85 85),Z3076,Z3076⟩⟩,⟨⟨Z455,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u15 15) u90 90),Z455,Z455⟩,⟨Z1422,(zp true [26,28,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3493,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z3493,Z3493⟩⟩,⟨⟨Z959,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u15 15) u126 126),Z959,Z959⟩,⟨Z1782,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u124 124),Z1782,Z1782⟩,⟨(R Z2676 u124 124),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(zb 42 2 (by decide))⟩,⟨⟨Z1067,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1067,Z1067⟩,⟨Z1996,(zp false [3,23] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2869,(zp false [17,57,63] [] 0 0 (by decide)),Z2869,Z2869⟩,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zp true [22,41] [32] 0 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1150,(zp true [21,26,37] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2077,(zp false [17,53] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2889,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1309,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1309,Z1309⟩,⟨bk109.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3220,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3220,Z3220⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (zp true [14,28,37] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R (R Z1514 u85 85) u94 94) u95 95),(zp true [26,41,62] [] 0 0 (by decide)),(R (R (R Z1514 u85 85) u94 94) u95 95),(R (R (R Z1514 u85 85) u94 94) u95 95)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3557,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z996,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z996,Z996⟩,⟨Z1863,(zp true [35,41,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2759,(R (zp false [17,20,53] [] 0 0 (by decide)) u85 85),Z2759,Z2759⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1166,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),Z1166,Z1166⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [20,53] [40] 1 0 (by decide)) u85 85),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2965,(R (zp false [20,23,63] [] 0 0 (by decide)) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z341,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u15 15) u126 126),Z341,Z341⟩,⟨Z1325,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3300,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u15 15) u48 48),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1590,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 30 0 (by decide))⟩,⟨⟨Z1017,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1017,Z1017⟩,⟨Z1885,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1885,Z1885⟩,⟨Z2807,(zp false [17,27,33] [] 0 0 (by decide)),Z2807,Z2807⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u8 Z1213 8),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u56 56),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u85 85) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u15 15) u90 90),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1395,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u90 90),Z1395,Z1395⟩,⟨(R Z2484 u80 80),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3339,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z908,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u15 15) u124 124),Z908,Z908⟩,⟨Z1754,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1754,Z1754⟩,⟨(R Z2651 u56 56),(R (zp false [9,20,27] [] 0 0 (by decide)) u85 85),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 37 3 (by decide))⟩,⟨⟨Z1033,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1033,Z1033⟩,⟨(R u70 Z1973 70),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2828,(zp false [17,33,39] [] 0 0 (by decide)),Z2828,Z2828⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z139,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z139,Z139⟩,⟨Z1255,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u56 56),Z1255,Z1255⟩,⟨(R u107 Z2241 107),(R (zp false [3,17,20] [] 0 0 (by decide)) u85 85),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.1.1,(R (zp false [20,57,63] [] 0 0 (by decide)) u85 85),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u15 15) u48 48) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u12 Z1429 12),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u126 126),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3500,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z969,(zp true [19,21,28] [] 0 0 (by decide)),Z969,Z969⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u48 48) u56 56),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2680 u124 124),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1097,(zp true [21,22,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2020,(zp false [3,39] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2873,(R (zp false [18,20,53] [] 0 0 (by decide)) u85 85),Z2873,Z2873⟩,(zp true [21,37] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1154,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨Z2083,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2083,Z2083⟩,⟨Z2893,(zp false [18,33,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [14,19,21] [] 0 0 (by decide)) u15 15),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1313,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u85 85) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3237,(zp false [23,33,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u15 15) u56 56),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1524,(R (zp true [26,47,62] [] 0 0 (by decide)) u48 48),Z1524,Z1524⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,20,51] [] 0 0 (by decide)) u85 85),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3569,(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),Z3569,Z3569⟩⟩,⟨⟨Z1000,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1000,Z1000⟩,⟨Z1870,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1870,Z1870⟩,⟨Z2772,(zp false [17,23,27] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [26,55] [16] 1 0 (by decide)) u56 56),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1181,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1181,Z1181⟩,⟨Z2175,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (zp false [20,27,30] [] 0 0 (by decide)) u85 85) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z345,(R (zp true [14,21,26] [] 0 0 (by decide)) u15 15),Z345,Z345⟩,⟨Z1360,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1360,Z1360⟩,⟨bk109.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,37,41] [] 0 0 (by decide)) u15 15),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,30,33] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1021,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1021,Z1021⟩,⟨Z1889,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u56 56),Z1889,Z1889⟩,⟨(R Z2811 u56 56),(zp false [17,27,54] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u48 48),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1232,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1232,Z1232⟩,⟨bk107.1.2.2.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3063,(R (zp false [20,33,39] [] 0 0 (by decide)) u85 85),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [14,22,37] [] 0 0 (by decide)) u15 15),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1409 u95 95),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3432,(zp false [27,51,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u15 15) u48 48) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1769,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u56 56),Z1769,Z1769⟩,⟨Z2660,(zp false [9,24,27] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1038,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u56 56),Z1038,Z1038⟩,⟨(R u70 Z1982 70),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u56 56),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2834,(zp false [17,39,63] [] 0 0 (by decide)),Z2834,Z2834⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u15 15) u126 126)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1276,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨(R u43 (R u12 Z2246 12) 43),(zp false [3,17,33] [] 0 0 (by decide)),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨bk109.2.2.2.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z512,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u15 15) u90 90),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u90 90),(zp true [26,35,62] [] 0 0 (by decide)),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3512,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z983,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z983,Z983⟩,⟨bk107.1.2.1.1.1,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u56 56) u124 124),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,18,20] [] 0 0 (by decide)) u85 85),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 48 5 (by decide))⟩,⟨⟨Z1104,(R (zp true [21,22,55] [] 0 0 (by decide)) u56 56),Z1104,Z1104⟩,⟨Z2041,(R (zp false [6,20] [40] 1 0 (by decide)) u85 85),Z2041,Z2041⟩,⟨Z2877,(zp false [18,23,39] [] 0 0 (by decide)),Z2877,Z2877⟩,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [22,62] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1158,(zp true [21,28,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2092,(R (zp false [20,24] [40] 1 0 (by decide)) u85 85),Z2092,Z2092⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u85 85),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u15 15) u32 32),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u90 90),Z1317,Z1317⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,20,51] [] 0 0 (by decide)) u85 85),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3260 u95 95),(zp false [23,51,53] [] 0 0 (by decide)),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u15 15) u32 32),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3575,(zp false [33,53,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1004,(zp true [19,26,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1876,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),Z1876,Z1876⟩,⟨(R Z2782 u126 126),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2179,(zp false [23,63] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [20,27,63] [] 0 0 (by decide)) u85 85),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [14,21,37] [] 0 0 (by decide)) u15 15),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1368,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u90 90),Z1368,Z1368⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,27,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3320,(zp false [24,39,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1025,(zp true [19,35,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u56 56),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2817,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2817,Z2817⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u124 124),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1240,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1240,Z1240⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3070,(R (zp false [20,39,51] [] 0 0 (by decide)) u85 85),Z3070,Z3070⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1415,(zp true [26,28,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u49 Z2505 49),(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(zp false [27,57,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z936,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u15 15) u56 56) u126 126),Z936,Z936⟩,⟨Z1778,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u48 48),Z1778,Z1778⟩,⟨Z2667,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2667,Z2667⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1044,Z1044⟩,⟨(R u70 Z1987 70),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2838,(zp false [17,51,63] [] 0 0 (by decide)),Z2838,Z2838⟩,(zp true [19,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z183,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u124 124),Z183,Z183⟩,⟨Z1296,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1296,Z1296⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3169,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3169,Z3169⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,26,41] [] 0 0 (by decide)) u15 15),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1464 u76 76) u124 124),(zp true [26,37,62] [] 0 0 (by decide)),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u113 Z2521 113),(zp false [3,53,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3522,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩,⟨⟨Z988,(zp true [19,22,28] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1847,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u124 124),Z1847,Z1847⟩,⟨bk113.2.2.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 51 4 (by decide))⟩,⟨⟨Z1113,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u90 90),Z1113,Z1113⟩,⟨Z2047,(zp false [17,18] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2881,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2881,Z2881⟩,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zp true [22,28] [16] 1 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u8 Z2056 8),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2886,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u124 124),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1305 u90 90),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3181,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1471,(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),Z1471,Z1471⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,17,20] [] 0 0 (by decide)) u85 85),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3547,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩,⟨⟨Z993,(zp true [19,22,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1858,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),Z1858,Z1858⟩,⟨(R Z2755 u56 56),(R (R (zp false [17,20,30] [] 0 0 (by decide)) u85 85) u95 95),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u90 90),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1163,(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),Z1163,Z1163⟩,⟨(R Z2101 u72 72),(R (zp false [20,33] [40] 1 0 (by decide)) u85 85),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2958,(R (zp false [20,23,51] [] 0 0 (by decide)) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z300,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u15 15) u48 48),Z300,Z300⟩,⟨Z1322,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90),Z1322,Z1322⟩,⟨Z2329,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,⟨Z3265,(R (zp false [24,27,30] [] 0 0 (by decide)) u95 95),Z3265,Z3265⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u15 15) u32 32) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1583,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1583,Z1583⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3598,(zp false [51,53,63] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨Z1009,(zp true [19,28,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1882,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1882,Z1882⟩,⟨Z2787,(zp false [17,24,63] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1201,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),Z1201,Z1201⟩,⟨Z2206,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u85 85) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u15 15) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1389,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u56 56) u90 90),Z1389,Z1389⟩,⟨Z2478,(zp false [3,27,63] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3328,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z905,(R (zp true [14,38,62] [] 0 0 (by decide)) u15 15),Z905,Z905⟩,⟨Z1731,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1731,Z1731⟩,⟨Z2648,(zp false [9,17,57] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1030,(zp true [19,35,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R Z1965 u6 6),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2822,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2822,Z2822⟩,(R (R (zp true [14,31] [32] 0 1 (by decide)) u15 15) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1251 u72 72),(R (zp true [22,26,55] [] 0 0 (by decide)) u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3077,(R (zp false [20,53,54] [] 0 0 (by decide)) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z459,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u15 15) u90 90),Z459,Z459⟩,⟨(R u12 Z1423 12),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,33,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3495,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z3495,Z3495⟩⟩,⟨⟨Z960,(zp true [19,21,22] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1784,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),Z1784,Z1784⟩,⟨Z2677,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2677,Z2677⟩,(zb 42 3 (by decide))⟩,⟨⟨Z1068,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1068,Z1068⟩,⟨Z2006,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨Z2870,(R (zp false [18,20,23] [] 0 0 (by decide)) u85 85),Z2870,Z2870⟩,(zp true [19,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1151,(zp true [21,26,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2078,(R (zp false [18,20] [40] 1 0 (by decide)) u85 85),Z2078,Z2078⟩,⟨Z2890,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2890,Z2890⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1310,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1310,Z1310⟩,⟨bk109.2.1.1.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3232,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z3232,Z3232⟩⟩,⟨⟨(R u12 Z589 12),(R (zp true [14,28,38] [] 0 0 (by decide)) u15 15),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u56 56),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3559,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z997,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z997,Z997⟩,⟨Z1864,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u56 56),Z1864,Z1864⟩,⟨(R Z2760 u56 56),(R (zp false [17,20,54] [] 0 0 (by decide)) u85 85),(R Z2760 u56 56),(R Z2760 u56 56)⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [26,28] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1167,Z1167⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [20,54] [40] 1 0 (by decide)) u85 85),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2968,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u85 85) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z342,(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),Z342,Z342⟩,⟨Z1326,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3310,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u15 15) u56 56),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1593 u15 15) u32 32),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 30 1 (by decide))⟩,⟨⟨Z1018,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1018,Z1018⟩,⟨Z1886,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1886,Z1886⟩,⟨(R Z2808 u56 56),(zp false [17,27,39] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [20,30,39] [] 0 0 (by decide)) u85 85) u95 95),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [14,22,28] [] 0 0 (by decide)) u15 15),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1400,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u124 124),Z1400,Z1400⟩,⟨(R Z2485 u80 80),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3395,(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),Z3395,Z3395⟩⟩,⟨⟨Z921,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u15 15) u126 126),Z921,Z921⟩,⟨Z1755,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨Z2652,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u85 85) u94 94),Z2652,Z2652⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1034,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1034,Z1034⟩,⟨Z1975,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨Z2830,(zp false [17,33,51] [] 0 0 (by decide)),Z2830,Z2830⟩,(R (R (zp true [14,47] [32] 0 1 (by decide)) u15 15) u48 48)⟩⟩,⟨⟨⟨Z141,(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),Z141,Z141⟩,⟨Z1258,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1258,Z1258⟩,⟨Z2242,(zp false [3,17,23] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u15 15) u56 56) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1433 12),(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨bk113.1.1.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3501,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z980,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z980,Z980⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2681,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1099,(zp true [21,22,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2021,(zp false [3,39] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2874,(zp false [18,23,27] [] 0 0 (by decide)),Z2874,Z2874⟩,(zp true [21,37] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1155,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1155,Z1155⟩,⟨Z2086,(zp false [18,51] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨bk49.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [14,19,22] [] 0 0 (by decide)) u15 15),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1314,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u90 90),Z1314,Z1314⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [3,20,30] [] 0 0 (by decide)) u85 85) u95 95),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3239,(zp false [23,33,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u15 15) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1526,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1526,Z1526⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,20,53] [] 0 0 (by decide)) u85 85),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3570,(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),Z3570,Z3570⟩⟩,⟨⟨Z1001,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1001,Z1001⟩,⟨Z1873,(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),Z1873,Z1873⟩,⟨Z2773,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2773,Z2773⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1184,(R (zp true [21,31,62] [] 0 0 (by decide)) u32 32),Z1184,Z1184⟩,⟨Z2176,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2176,Z2176⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [20,27,39] [] 0 0 (by decide)) u85 85),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z346,(R (zp true [14,21,28] [] 0 0 (by decide)) u15 15),Z346,Z346⟩,⟨Z1361,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1361,Z1361⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,24,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3315 u124 124),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u15 15) u48 48),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,30,39] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1022,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1022,Z1022⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2812 u56 56),(zp false [17,27,57] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1234,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1234,Z1234⟩,⟨bk107.1.2.2.2.1.2,(zp false [53,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3064,(R (zp false [20,33,51] [] 0 0 (by decide)) u85 85),Z3064,Z3064⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u15 15) u48 48),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1411 u95 95),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3433,(zp false [27,51,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z932,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u15 15) u48 48) u126 126),Z932,Z932⟩,⟨Z1771,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u124 124),Z1771,Z1771⟩,⟨Z2661,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2661,Z2661⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1039,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1039,Z1039⟩,⟨(R u70 Z1984 70),(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u124 124) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2835,(zp false [17,51,53] [] 0 0 (by decide)),Z2835,Z2835⟩,(R (zp true [14,62] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1279,(R (zp true [22,41,47] [] 0 0 (by decide)) u48 48),Z1279,Z1279⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (zp true [14,26,28] [] 0 0 (by decide)) u15 15),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [26,37,41] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3517,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z984,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z984,Z984⟩,⟨Z1837,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u56 56) u126 126),Z1837,Z1837⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 0 (by decide))⟩,⟨⟨Z1106,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨Z2043,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z2878,(zp false [18,23,51] [] 0 0 (by decide)),Z2878,Z2878⟩,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u90 90),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1159,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1159,Z1159⟩,⟨(R Z2097 u72 72),(R (zp false [20,27] [40] 1 0 (by decide)) u85 85),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u85 85) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [14,19,35] [] 0 0 (by decide)) u15 15),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1318,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48) u90 90),Z1318,Z1318⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,20,53] [] 0 0 (by decide)) u85 85),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3261 u95 95),(zp false [23,53,57] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u15 15) u32 32),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1541 u32 32),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3578,(zp false [33,54,63] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z1005,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1005,Z1005⟩,⟨Z1877,(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),Z1877,Z1877⟩,⟨Z2783,(zp false [17,23,63] [] 0 0 (by decide)),Z2783,Z2783⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1197 u85 85),(zp true [21,37,62] [] 0 0 (by decide)),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2201,(zp false [24,57] [46] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R (zp false [20,29,30] [] 0 0 (by decide)) u85 85) u94 94) u95 95),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [14,21,38] [] 0 0 (by decide)) u15 15),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1369,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90),Z1369,Z1369⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,27,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3321,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3321,Z3321⟩⟩,⟨⟨Z883,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u15 15) u48 48),Z883,Z883⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u56 56),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,39,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1026,(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),Z1026,Z1026⟩,⟨Z1939,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1939,Z1939⟩,⟨Z2818,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1242,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1242,Z1242⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3073,(R (zp false [20,39,53] [] 0 0 (by decide)) u85 85),Z3073,Z3073⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u15 15) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u12 Z1416 12),(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3488,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z3488,Z3488⟩⟩,⟨⟨Z941,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u15 15) u56 56),Z941,Z941⟩,⟨Z1779,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u56 56),Z1779,Z1779⟩,⟨Z2670,(R (zp false [9,27,30] [] 0 0 (by decide)) u95 95),Z2670,Z2670⟩,(zb 41 5 (by decide))⟩,⟨⟨Z1063,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1063,Z1063⟩,⟨(R u70 Z1988 70),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2839,(zp false [17,53,54] [] 0 0 (by decide)),Z2839,Z2839⟩,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1299,(R (zp true [22,47,62] [] 0 0 (by decide)) u48 48),Z1299,Z1299⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,18,20] [] 0 0 (by decide)) u85 85),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3171,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u15 15) u48 48),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2522,(zp false [3,54,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3524,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z989,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z989,Z989⟩,⟨Z1849,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u70 Z1133 70),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2048,(R (zp false [17,20] [40] 1 0 (by decide)) u85 85),Z2048,Z2048⟩,⟨Z2882,(zp false [18,27,51] [] 0 0 (by decide)),Z2882,Z2882⟩,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
