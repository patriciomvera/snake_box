import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s23449 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134986279256293392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 16107044928) (lf 130303739125925) (lf 130303739125925)) (node (lf 974937) (lf 8560081960708442816524) (lf 974937) (lf 974937)) (lf 134706483601589)) (node (node (lf 1155085) (lf 918833285130780700) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 8265069198701746569292) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956932425629850) (lf 1062953976402378814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 6493974569610265067656) (lf 139648580960286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97926681079912863791333380) (lf 950367284521107492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 8707908131370195288106) (lf 15906676901) (lf 15906676901)) (lf 3440975)) (node (node (lf 15100813457) (lf 8855337969871575646252) (lf 15100813457) (lf 15100813457)) (node (lf 100344827939109294114897932) (lf 1044923083607834632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057627309) (lf 98966985670684))) (node (node (node (lf 872488965) (lf 136349106503696) (lf 872488965) (lf 872488965)) (node (lf 7449485351) (lf 138552693194836) (lf 7449485351) (lf 7449485351)) (node (lf 2023635) (lf 792711605111881742) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 15033171996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388647) (lf 1062965519663857672) (lf 12282388647) (lf 12282388647)) (node (lf 16980353237) (lf 8781397866791225835556) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 12147925125) (lf 918833285130780712) (lf 12147925125) (lf 12147925125)) (node (lf 1630279) (lf 14966669354) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 134152230699056) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 1026919682631049378) (lf 123157382692916) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100949364644900102929465414) (lf 8781397851398063046664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735759) (lf 89620801388574))) (node (node (node (lf 13221666949) (lf 8855446040869469945872) (lf 13221666949) (lf 13221666949)) (node (lf 7583703081) (lf 1080973869248479296) (lf 7583703081) (lf 7583703081)) (node (lf 1777877) (lf 104463537258516) (lf 1777877) (lf 1777877)) (lf 1693419988264583272)) (node (node (lf 711647915559436422) (lf 1135017065582231580) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8389140509) (lf 14966423564) (lf 8389140509) (lf 8389140509)) (node (lf 123709958095064) (lf 11006509092) (lf 123709958095064) (lf 123709958095064)) (lf 3326245)) (node (node (lf 1319063) (lf 15033172008) (lf 1319063) (lf 1319063)) (node (lf 99135754527527676485877828) (lf 1044951124778221630) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117024664621465828) (lf 15570108496) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3441009)) (node (node (lf 26940786647049) (lf 9298059832039456702516) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523123217) (lf 104462731952136) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488510992464) (lf 100066497396790))) (node (node (node (lf 9731907717) (lf 4295295004) (lf 9731907717) (lf 9731907717)) (node (lf 11289920812058490978322) (lf 1008922871206674496) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1007643) (lf 11141382182) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 10035244958226898321416) (lf 1144052852273938460) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 69823216672799) (lf 1044951121959649300) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 1044926379995037734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 34636696870935) (lf 1080987063388209192) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893214411) (lf 1071986467847127148) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 3219847)) (node (node (lf 3020251149) (lf 139650191573046) (lf 3020251149) (lf 3020251149)) (node (lf 1728707) (lf 765699906978791436) (lf 1728707) (lf 1728707)) (lf 7852679219) (lf 112161125400640)))) (node (node (node (node (lf 1335429) (lf 918813493921382416) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 778311) (lf 104463000387596) (lf 778311) (lf 778311)) (lf 136905641205973)) (node (node (lf 80999653353768227677749252) (lf 1116991671687872540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702322573461) (lf 8855446074954330406990) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 1062957274937262148) (lf 8389402717) (lf 8389402717)) (lf 1148555360443547838)) (node (node (lf 792721505079378056) (lf 954849988058808350) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 112713432342661) (lf 1071972720797663268) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 855780691592855600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)) (node (node (lf 352291) (lf 8265069181109560524844) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 6493992579054663139336) (lf 130306960629957) (lf 130306960629957)) (lf 139104127393965) (lf 548892))) (node (node (node (lf 4630618117) (lf 918813493921579024) (lf 4630618117) (lf 4630618117)) (node (lf 7449436199) (lf 138553498501216) (lf 7449436199) (lf 7449436199)) (node (lf 2023575) (lf 747685509006147604) (lf 2023575) (lf 2023575)) (lf 16712130803)) (node (node (lf 1171471) (lf 17046683676) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 950340894631034892) (lf 16577388711) (lf 16577388711)) (node (lf 1040479) (lf 8560054952304818077732) (lf 1040479) (lf 1040479)) (lf 3375389)) (node (node (lf 1237015) (lf 1135006070465789992) (lf 1237015) (lf 1237015)) (node (lf 13490512007) (lf 950367285326413872) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8560172060188781084734) (lf 66528037642313) (lf 66528037642313)) (lf 3490145)) (node (node (lf 3691323431) (lf 139650057355316) (lf 3691323431) (lf 3691323431)) (node (lf 100949364644899552838074382) (lf 8560054936911655288840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1080995317913796814) (lf 10939269160))) (node (node (node (lf 9597689991) (lf 900806791724777500) (lf 9597689991) (lf 9597689991)) (node (lf 35737416572945) (lf 927853678659469376) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885001) (lf 765702107344224292) (lf 16711885001) (lf 16711885001)) (lf 1693419988130267224)) (node (node (lf 927828394321764486) (lf 1117004865827602460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8388976669) (lf 855762000096509966) (lf 8388976669) (lf 8388976669)) (node (lf 123709958062240) (lf 129753378816036) (lf 123709958062240) (lf 123709958062240)) (lf 3162419)) (node (node (lf 1777813) (lf 17046683688) (lf 1777813) (lf 1777813)) (node (lf 99135754527527676485861384) (lf 1062965523690389572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621449416) (lf 130857722298476) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539313)) (node (node (lf 1400875) (lf 9298113875234985246772) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1044909887320621064) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488242360368) (lf 13423370312))) (node (node (node (lf 900799099506311300) (lf 810742494416699420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 1144030862041055296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810635) (lf 882798996190953514) (lf 1810635) (lf 1810635)) (lf 139105067245805)) (node (node (lf 10035389090457605750792) (lf 94568603549726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 17047216310) (lf 14161182740) (lf 17047216310) (lf 17047216310)) (node (lf 7852630117) (lf 129753513033766) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 11543248940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893197963) (lf 15973736558) (lf 13893197963) (lf 13893197963)) (lf 110016382146554406048989228) (lf 3359103)) (node (node (lf 26941055082509) (lf 954863182198341686) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 10738565132) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138) (lf 136350381572160)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 139651667968076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 974871) (lf 9395896332) (lf 974871) (lf 974871)) (lf 139104664461493)) (node (node (lf 112709673787531) (lf 100059853537308) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322458773) (lf 950349690455752712) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 1310800) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 12013707411) (lf 1134993975837982750) (lf 12013707411) (lf 12013707411)) (node (lf 125908377247941) (lf 950363986120392742) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 8707746005082144538672) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 1062970472097464516) (lf 8560027915313891016712) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826572574799) (lf 112161125400604))) (node (node (node (lf 9463472261) (lf 1116971880478670864) (lf 9463472261) (lf 9463472261)) (node (lf 4228177935) (lf 139654083887216) (lf 4228177935) (lf 4228177935)) (node (lf 5973385289) (lf 6567779561946705330196) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 5301854223) (lf 116553870213148) (lf 5301854223) (lf 5301854223)) (node (lf 2039991) (lf 1004399483322499084) (lf 2039991) (lf 2039991)) (node (lf 2089183) (lf 8707655926492527198244) (lf 2089183) (lf 2089183)) (lf 3359007)) (node (node (lf 1237127) (lf 954863182198259752) (lf 1237127) (lf 1237127)) (node (lf 8486430125394151096454) (lf 14966718512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 1098982770468323390) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342691)) (node (node (lf 1035927981061849222) (lf 954862082686713908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998050958) (lf 792708306576998408) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1974385) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 1008893184392282140) (lf 11208417415) (lf 11208417415)) (node (lf 11879678096) (lf 1117004865827602496) (lf 11879678096) (lf 11879678096)) (node (lf 761931) (lf 90170691551268) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 26939175854093) (lf 1117005965339246620) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362592311) (lf 1098994317085540366) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 792724799251415078) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 2080612379) (lf 116553870213160) (lf 2080612379) (lf 2080612379)) (node (lf 1044953874296258756) (lf 14966882372) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040960235) (lf 3252619)) (node (node (lf 1053936882281627786) (lf 9372080995515052818484) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750395921) (lf 129751499767816) (lf 53331750395921) (lf 53331750395921)) (lf 132507192074417) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 954857684640038940) (lf 2885804043) (lf 2885804043)) (node (lf 3557187605) (lf 1144050653250650176) (lf 3557187605) (lf 3557187605)) (node (lf 2056415) (lf 11409817642) (lf 2056415) (lf 2056415)) (lf 139105000128732)) (node (node (lf 97316511015053) (lf 819741997895434270) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362592305) (lf 950350791846445092) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 96768432144426) (lf 7852564517) (lf 7852564517)) (lf 3375433)) (node (node (lf 8191075032088930599054) (lf 123156845821996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928820162629) (lf 8707493781512778776584) (lf 59928820162629) (lf 59928820162629)) (lf 132507057873069) (lf 3473791)) (node (node (lf 3020201997) (lf 1144014369366474806) (lf 3020201997) (lf 3020201997)) (node (lf 134704738771141) (lf 8707601870102859120652) (lf 134704738771141) (lf 134704738771141)) (lf 66528305913909) (lf 79167521783824)))) (node (node (node (node (lf 1597579) (lf 819734301314039824) (lf 1597579) (lf 1597579)) (node (lf 3288686607) (lf 139651802185806) (lf 3288686607) (lf 3288686607)) (node (lf 1777863) (lf 134149814779916) (lf 1777863) (lf 1777863)) (lf 9298276040563618382004)) (node (node (lf 112711552868493) (lf 13422362652) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 950357387037261832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 46732801187861) (lf 1116987273641295912) (lf 46732801187861) (lf 46732801187861)) (node (lf 7822338331541218279556) (lf 1098994318696153126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 11811815472) (lf 15638257831) (lf 15638257831)) (lf 3359067)) (node (node (lf 88255274414894044026257412) (lf 12080119860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 6494001586253917896712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735787) (lf 138546787147804))) (node (node (node (lf 10000375941) (lf 8265042144118633463824) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567661928462) (lf 918844280247222336) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8120901705) (lf 93468420816916) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 113809185431687) (lf 138546787123228) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362510365) (lf 1062965519932293132) (lf 4362510365) (lf 4362510365)) (node (lf 12986944728738600517712) (lf 8560145024297365651492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 12282224791) (lf 524328) (lf 12282224791) (lf 12282224791)) (node (lf 57729796874309) (lf 1071972721737187378) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 134153170223166) (lf 136905372803301) (lf 136905372803301)) (lf 3309933)) (node (node (lf 57727112241189) (lf 1135006070465888308) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434573) (lf 8560090965708674318344) (lf 62127843434573) (lf 62127843434573)) (lf 62129856716849) (lf 1135006073083625524))) (node (node (node (lf 40134926016521) (lf 1144001175226662940) (lf 40134926016521) (lf 40134926016521)) (node (lf 131953275011216) (lf 1008919572671742016) (lf 131953275011216) (lf 131953275011216)) (node (lf 1007699) (lf 1098968479770247204) (lf 1007699) (lf 1007699)) (lf 17114833147)) (node (node (lf 26939175837705) (lf 1135023662652096540) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523358271) (lf 950350790772703252) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 7231979452087373643814) (lf 1990887) (lf 1990887)) (lf 3178813)) (node (node (lf 1946329101) (lf 138546787123240) (lf 1946329101) (lf 1946329101)) (node (lf 1044953874296258696) (lf 1826896) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943787) (lf 3449251)) (node (node (lf 3288703019) (lf 123157516910646) (lf 3288703019) (lf 3288703019)) (node (lf 62127843385361) (lf 639588118269378572) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367919587504) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 1144008871808172060) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 8855355999663247949896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 1044932980823097394) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 88520417976457) (lf 123155906297886) (lf 88520417976457) (lf 88520417976457)) (node (lf 1630403) (lf 1004399484933111844) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 107763548586026) (lf 15638241477) (lf 15638241477)) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344237589254090412032012) (lf 6051198663690790535176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091621) (lf 9664225296)) (node (node (lf 97318390292645) (lf 13690830912) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 8707628891700623392780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641320661) (lf 918813493921284112))))) (node (node (node (node (node (lf 1106053) (lf 1143993478645252112) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 16643981376) (lf 130303739125901) (lf 130303739125901)) (node (lf 729111) (lf 8707655913298387664908) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 42333143965709) (lf 954862082686615580) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170901) (lf 8855365009061525962828) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 12751994942) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 720655664502898824) (lf 900806791725056030) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97926681115941660810297348) (lf 1044951123033391140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 127554758180906) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 123156108132496) (lf 9150485875051465343020) (lf 123156108132496) (lf 123156108132496)) (node (lf 130305886871749) (lf 10738532360) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605) (lf 100066497314844))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (node (lf 4228259855) (lf 139652204838996) (lf 4228259855) (lf 4228259855)) (node (lf 1827015) (lf 96766553096206) (lf 1827015) (lf 1827015)) (lf 8523817079)) (node (node (lf 918828891648401546) (lf 16107044892) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388631) (lf 1071972718918615048) (lf 12282388631) (lf 12282388631)) (node (lf 16980353229) (lf 91270471270436) (lf 16980353229) (lf 16980353229)) (lf 3457297)) (node (node (lf 14295408773) (lf 1008905279020367912) (lf 14295408773) (lf 14295408773)) (node (lf 5302198343) (lf 950357389721616432) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 104465550524466) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 131953475846196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100948774286038799349235726) (lf 91268592222216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485263) (lf 900809546275553310))) (node (node (node (lf 13221798021) (lf 819741997224149020) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 1117002666804314176) (lf 4362477585) (lf 4362477585)) (node (lf 15101272265) (lf 9932767252) (lf 15101272265) (lf 15101272265)) (lf 1693419988264583256)) (node (node (lf 7600770206283894702214) (lf 1144024264971190300) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557138461) (lf 950340894765252622) (lf 3557138461) (lf 3557138461)) (node (lf 1013431976714764448) (lf 8707908128071660404772) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162411)) (node (node (lf 10805747849) (lf 16107044904) (lf 10805747849) (lf 10805747849)) (node (lf 99135164195684672269221896) (lf 1044957721847988286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 15838576720) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457393)) (node (node (lf 57727649128485) (lf 9298077846437966217268) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192783) (lf 882780299124572168) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992432) (lf 1144014371850010678))) (node (node (node (lf 110510650499205) (lf 112155286634524) (lf 110510650499205) (lf 110510650499205)) (node (lf 133602945179827) (lf 1080980466318344256) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608356753915930) (lf 792727003643379754) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 10035389073414974177288) (lf 10603528222) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8523341855) (lf 1062965520469164052) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 11140726822) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 10551960965571011592206) (lf 1135030259721961512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15772262603) (lf 15839420524) (lf 15772262603) (lf 15772262603)) (lf 68727060930637) (lf 3391869)) (node (node (lf 7315234859) (lf 900819985864589366) (lf 7315234859) (lf 7315234859)) (node (lf 1990867) (lf 882793497290637324) (lf 1990867) (lf 1990867)) (lf 16577896691) (lf 113260637044800)))) (node (node (node (node (lf 1597573) (lf 1008885487810969616) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 778263) (lf 8707745985290935238668) (lf 778263) (lf 778263)) (lf 136905641205941)) (node (node (lf 81000834017446539126980612) (lf 1135006070465789980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056213) (lf 9371954912317672259668) (lf 12148056213) (lf 12148056213)) (node (lf 6510321693) (lf 13154648132) (lf 6510321693) (lf 6510321693)) (lf 1148555359906676926)) (node (node (lf 792721505079361672) (lf 1008893184392560670) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 125908377215173) (lf 14161313828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 104465416306736) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 417827) (lf 8265096202707324796972) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 6567779555349635563528) (lf 121509793800333) (lf 121509793800333)) (lf 8855504637150434525356) (lf 1597468))) (node (node (node (lf 2483200005) (lf 927820693310537744) (lf 2483200005) (lf 2483200005)) (node (lf 4228210703) (lf 139653010145376) (lf 4228210703) (lf 4228210703)) (node (lf 9076798002143725928598) (lf 765699907515662356) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114800375)) (node (node (lf 2080514063) (lf 109955995140124) (lf 2080514063) (lf 2080514063)) (node (lf 9076653868811560468630) (lf 1004392886252634124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778271) (lf 8707628904894762926116) (lf 778271) (lf 778271)) (lf 3391773)) (node (node (lf 3691241495) (lf 12214255656) (lf 3691241495) (lf 3691241495)) (node (lf 15503843527) (lf 1044957720908464176) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 107764890763326) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 100066766635142) (lf 900818886352961588) (lf 100066766635142) (lf 100066766635142)) (node (lf 131405532684431) (lf 8707628889501600137224) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788374734) (lf 138546787147816))) (node (node (node (lf 11208302727) (lf 918821190502694940) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 954875276826345536) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777865) (lf 792723705108496420) (lf 1777865) (lf 1777865)) (lf 16712130805)) (node (node (lf 927828394254614662) (lf 1135019264605519900) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1423172670111186972) (lf 950363984509779982) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 106994141370981130044981282) (lf 130852890460196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 1319049) (lf 109955995140136) (lf 1319049) (lf 1319049)) (node (lf 128106595147973) (lf 1071972722945146948) (lf 128106595147973) (lf 128106595147973)) (lf 7449976939) (lf 3195253)) (node (node (lf 10994736873683535806474) (lf 9298167918430513791028) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 9127460872) (lf 62127843418185) (lf 62127843418185)) (lf 13577312604388730732592) (lf 13691805772))) (node (node (node (lf 1138699) (lf 11543085084) (lf 1138699) (lf 1138699)) (node (lf 1089970077883973778) (lf 1080987063388209216) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056413) (lf 1044928582776586282) (lf 2056413) (lf 2056413)) (lf 139104664527069)) (node (node (lf 10035389090457605734408) (lf 98966650126366) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 139650796011678) (lf 14966489108) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315693637) (lf 792726998274670634) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 86441664369572064459407374) (lf 109962706092076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8634004080183119200394) (lf 16376291444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110016824868412175078228012) (lf 3383707)) (node (node (lf 3288702989) (lf 1008906378532094006) (lf 3288702989) (lf 3288702989)) (node (lf 102762974726248130400632900) (lf 6272631652368769122316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157) (lf 139648916504640)))) (node (node (node (node (lf 1597575) (lf 810727102059282448) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 123159127523406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038938879508502) (lf 8707908114877520871436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664330421)) (node (node (lf 112711552835723) (lf 1008906378532012060) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 1004392885984198664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369933) (lf 1062977066146562152) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 12013723795) (lf 1144001175226941470) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 1044951123167608870) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 107763951239216) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 1466531) (lf 819754092523339828) (lf 1466531) (lf 1466531)) (node (lf 990904631520952460) (lf 8707601867903835865096) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523751535) (lf 123156241842204))) (node (node (node (lf 10000343173) (lf 1134986279256588304) (lf 10000343173) (lf 10000343173)) (node (lf 7449600039) (lf 138555109113976) (lf 7449600039) (lf 7449600039)) (node (lf 8120901717) (lf 9002749779680795328532) (lf 8120901717) (lf 8120901717)) (lf 16577880247)) (node (node (lf 87420906365067) (lf 123151745286172) (lf 87420906365067) (lf 87420906365067)) (node (lf 2039989) (lf 950367282910494732) (lf 2039989) (lf 2039989)) (node (lf 1826975) (lf 96768029491236) (lf 1826975) (lf 1826975)) (lf 3408159)) (node (node (lf 1499287) (lf 1008906378532012072) (lf 1499287) (lf 1499287)) (node (lf 1646665) (lf 950367285460631602) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 12751339582) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 1035927981061849222) (lf 1008905279020466228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 8560081958509419560968) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946281) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 1080950779503951900) (lf 13356032135) (lf 13356032135)) (node (lf 16107577516) (lf 1135019264605519936) (lf 16107577516) (lf 16107577516)) (node (lf 1007709) (lf 1044925284241702948) (lf 1007709) (lf 1007709)) (lf 8523849851)) (node (node (lf 44531361898509) (lf 1135020364117164060) (lf 44531361898509) (lf 44531361898509)) (node (lf 35738356211743) (lf 14161133582) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 8560081975002093977638) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 10671579283) (lf 123151745286184) (lf 10671579283) (lf 10671579283)) (node (lf 972888033719779464) (lf 129756532932688) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846266603) (lf 3375481)) (node (node (lf 1053936882281627786) (lf 12214337590) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418129) (lf 130851011411976) (lf 62127843418129) (lf 62127843418129)) (lf 132507057856689) (lf 15033983072))) (node (node (node (lf 9597722763) (lf 1008900880973791260) (lf 9597722763) (lf 9597722763)) (node (lf 7852171315) (lf 1144052852273938496) (lf 7852171315) (lf 7852171315)) (node (lf 1826971) (lf 1044931881311469616) (lf 1826971) (lf 1826971)) (lf 139105000063196)) (node (node (lf 88520417992841) (lf 7822239229252087496734) (lf 88520417992841) (lf 88520417992841)) (node (lf 175926223028272) (lf 1004393987374891044) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 104465013653546) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 131952938975276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 76974940848136) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639757) (lf 3506559)) (node (node (lf 7315234853) (lf 9371900852629469298742) (lf 7315234853) (lf 7315234853)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461) (lf 9663905808)))) (node (node (node (node (lf 1335443) (lf 9664200720) (lf 1335443) (lf 1335443)) (node (lf 7449485355) (lf 123159530176596) (lf 7449485355) (lf 7449485355)) (node (lf 2023641) (lf 738678309348737038) (lf 2023641) (lf 2023641)) (lf 9150688575524852891828)) (node (node (lf 112711552835717) (lf 13690830876) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 950363984107126792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 7010510435711887654948) (lf 15101305037) (lf 15101305037)) (lf 3293453)) (node (node (lf 83418980840616371454885892) (lf 12080021544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8412634141899923931268) (lf 14161330214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 8707908134668730171440) (lf 16577847527) (lf 16577847527)) (lf 3391835)) (node (node (lf 99517413499013) (lf 112162266251316) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097415308) (lf 6567788562548890320904) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192090831) (lf 810737553727979550))) (node (node (node (lf 11074117765) (lf 8855337954478412857360) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 927851479636181056) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 96766955749396) (lf 15101272277) (lf 15101272277)) (lf 9372063017957968363702)) (node (node (lf 113810124972175) (lf 139646432968732) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389140533) (lf 1071972719187050508) (lf 8389140533) (lf 8389140533)) (node (lf 1585320401457348696) (lf 104464611000356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)) (node (node (lf 10805764245) (lf 13422362664) (lf 10805764245) (lf 10805764245)) (node (lf 44535120437257) (lf 1098994319501459506) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 13153992772) (lf 132506789388489) (lf 132506789388489)) (lf 3342701)) (node (node (lf 26940786663433) (lf 1144013269854847028) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523155985) (lf 97865662087176) (lf 44535523155985) (lf 44535523155985)) (lf 62129722695729) (lf 1144013272338382900))) (node (node (node (lf 9731907719) (lf 98959536488476) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 1080977167783411776) (lf 1466419) (lf 1466419)) (node (lf 679963) (lf 11007164452) (lf 679963) (lf 679963)) (lf 16980599027)) (node (node (lf 44531361882121) (lf 1144037459110920220) (lf 44531361882121) (lf 44531361882121)) (node (lf 69823350956063) (lf 950356288330924052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 8560145025396877279270) (lf 1892547) (lf 1892547)) (lf 3309885)) (node (node (lf 6241361933) (lf 139646432968744) (lf 6241361933) (lf 6241361933)) (node (lf 1044953874296242312) (lf 1062977069569114216) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16846250155) (lf 3473785)) (node (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 78074720927756) (lf 62128917192721) (lf 62128917192721)) (lf 132507124990128) (lf 16913031292))) (node (node (node (lf 11476787339) (lf 12080021532) (lf 11476787339) (lf 11476787339)) (node (lf 3557072917) (lf 8265069196502723313736) (lf 3557072917) (lf 3557072917)) (node (lf 2056395) (lf 1098976176351641650) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 97316510998665) (lf 131951999451166) (lf 97316510998665) (lf 97316510998665)) (node (lf 1663171) (lf 950357388916310052) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1044928579018293290) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 10805829777) (lf 7527172396562072010796) (lf 10805829777) (lf 10805829777)) (node (lf 100344827885064449117683724) (lf 81372987424776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057823917) (lf 13087408144)) (node (node (lf 97318390292621) (lf 13825065024) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 93467883945996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320629) (lf 927820693310242832))))) (node (node (node (node (node (lf 1138821) (lf 711647910256951312) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 16912449600) (lf 97318390243469) (lf 97318390243469)) (node (lf 680007) (lf 96766418878476) (lf 680007) (lf 680007)) (lf 139104933028053)) (node (node (lf 42334217707533) (lf 1008905279020367900) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154611) (lf 8855446073854818779212) (lf 16443154611) (lf 16443154611)) (node (lf 6510321749) (lf 107762877595716) (lf 6510321749) (lf 6510321749)) (lf 140204310388927)) (node (node (lf 792713258540826760) (lf 918821190502973470) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 117111747322053) (lf 1044957720103157796) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 129753781469226) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 303139) (lf 7600977387255553949740) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 6125057697579801018376) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573) (lf 286748))) (node (node (node (lf 1409392645) (lf 139647641436176) (lf 1409392645) (lf 1409392645)) (node (lf 7449600049) (lf 131956428636256) (lf 7449600049) (lf 7449600049)) (node (lf 2023623) (lf 855761999895183374) (lf 2023623) (lf 2023623)) (lf 8121147447)) (node (node (lf 918828891447050372) (lf 16643981340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819292327) (lf 1098994316682887176) (lf 12819292327) (lf 12819292327)) (node (lf 794719) (lf 6494019616045590200356) (lf 794719) (lf 794719)) (lf 3522833)) (node (node (lf 14295670933) (lf 1080962874132037672) (lf 14295670933) (lf 14295670933)) (node (lf 13893181639) (lf 950363986791481392) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 134152364916786) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 1026919682161262724) (lf 136351522422836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929465358) (lf 7231889363602151653384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452495) (lf 98966985670696))) (node (node (node (lf 7231862348606289805445) (lf 10603446300) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 1135017065582231616) (lf 7583834161) (lf 7583834161)) (node (lf 16711950553) (lf 130851816718356) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 927820697673220230) (lf 927853678659469340) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389042221) (lf 950349690858405902) (lf 8389042221) (lf 8389042221)) (node (lf 1013431976714764448) (lf 8781695104366632828964) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)) (node (node (lf 1319061) (lf 16643981352) (lf 1319061) (lf 1319061)) (node (lf 99135754527523827993837576) (lf 14966833214) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117020816129425608) (lf 15972810832) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023)) (node (node (lf 57727112224777) (lf 9298086853637220974644) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 8707745983091911983112) (lf 53331750412305) (lf 53331750412305)) (lf 111225344864161882050265136) (lf 1335360))) (node (node (node (lf 13490004101) (lf 131948911853596) (lf 13490004101) (lf 13490004101)) (node (lf 819754100241744018) (lf 1117009263874179136) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1827037) (lf 801734202898137130) (lf 1827037) (lf 1827037)) (lf 8389566573)) (node (node (lf 82209907429028706310520840) (lf 86865713889310) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 140200551833759) (lf 1071972719723921428) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 8781695105466144456742) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 10551960982613777399830) (lf 98967589650476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758980235) (lf 1099009165123027054) (lf 13758980235) (lf 13758980235)) (lf 68726792233005) (lf 3416479)) (node (node (lf 59926403964941) (lf 918834384642506806) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728659) (lf 87970326118412) (lf 1728659) (lf 1728659)) (lf 16846332147) (lf 123156241842240)))) (node (node (node (node (lf 1138823) (lf 1080943082922639376) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 136353133035596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 974919) (lf 107761535320076) (lf 974919) (lf 974919)) (lf 136905641074869)) (node (node (lf 81000834017453136196747268) (lf 1144013269854748700) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154597) (lf 950337595827666952) (lf 16443154597) (lf 16443154597)) (node (lf 6241820749) (lf 127554087092304) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374)) (node (node (lf 3422724115) (lf 1080950779504230430) (lf 3422724115) (lf 3422724115)) (node (lf 117111478853765) (lf 14966620196) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 882802289357127728) (lf 7449944167) (lf 7449944167)) (lf 3424597)) (node (node (lf 1351843) (lf 9150593961442522431532) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 7010501413119470108680) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140) (lf 10939269148))) (node (node (node (lf 4630683653) (lf 1008885487811166224) (lf 4630683653) (lf 4630683653)) (node (lf 7449600043) (lf 136355548954736) (lf 7449600043) (lf 7449600043)) (node (lf 1777753) (lf 1044923084413141012) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 43432789811215) (lf 112155286831132) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499317) (lf 950350790235832332) (lf 1499317) (lf 1499317)) (node (lf 1843423) (lf 93469494558756) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 1237139) (lf 100059853537320) (lf 1237139) (lf 1237139)) (node (lf 13893165191) (lf 1062965522348212272) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 1044939574134571070) (lf 62129453998121) (lf 62129453998121)) (lf 3539297)) (node (node (lf 126456052375714) (lf 918833285130879028) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978770998051014) (lf 93467615510536) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1144046262788341966) (lf 139648916504616))) (node (node (node (lf 11208351879) (lf 927828389891653660) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 1008918473160097856) (lf 62126769446929) (lf 62126769446929)) (node (lf 2040025) (lf 801730904363253796) (lf 2040025) (lf 2040025)) (lf 16712114409)) (node (node (lf 1187857) (lf 1144026463994478620) (lf 1187857) (lf 1187857)) (node (lf 11658900736126092673052) (lf 950367283044712462) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1892581) (lf 134151425392676) (lf 1892581) (lf 1892581)) (lf 3309875)) (node (node (lf 1777825) (lf 112155286831144) (lf 1777825) (lf 1777825)) (node (lf 128107668906181) (lf 1098994320709419076) (lf 128107668906181) (lf 128107668906181)) (lf 7315742763) (lf 3277173)) (node (node (lf 94569476931722) (lf 9150666023434607001652) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388905489) (lf 8781695088973470040072) (lf 44535388905489) (lf 44535388905489)) (lf 132507192107241) (lf 13826023502))) (node (node (node (lf 1006739467) (lf 900814488306286620) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1144037459110920256) (lf 1482805) (lf 1482805)) (node (lf 1810587) (lf 1062942981286101034) (lf 1810587) (lf 1810587)) (lf 1139548161054703836)) (node (node (lf 79724190736521) (lf 9297969747952281223198) (lf 79724190736521) (lf 79724190736521)) (node (lf 17047216286) (lf 116011228725310) (lf 17047216286) (lf 17047216286)) (node (lf 7315693605) (lf 8560081977201117233194) (lf 7315693605) (lf 7315693605)) (lf 3260741)) (node (node (lf 105014166282395) (lf 112161729380396) (lf 105014166282395) (lf 105014166282395)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (lf 139104396091627) (lf 3408255)) (node (node (lf 7315267629) (lf 1080963973643763766) (lf 7315267629) (lf 7315267629)) (node (lf 102762089264516544363790356) (lf 6493992581253686394892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727597867093) (lf 1144030866671910996)))) (node (node (node (node (lf 1204363) (lf 9297969740255699828752) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 136353267253326) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777875) (lf 127552744914956) (lf 1777875) (lf 1777875)) (lf 9298276040563618513108)) (node (node (lf 95117487743109) (lf 1144014369366392860) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 1004393985495842824) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 15570567272) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 9371900839435329765406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182341) (lf 1044957720237375526) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1044931877553176624) (lf 16577798375) (lf 16577798375)) (lf 3424599)) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 1062962225558880396) (lf 8781388844198808289288) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211023) (lf 131952334995484))) (node (node (node (lf 11074084997) (lf 1143993478645547024) (lf 11074084997) (lf 11074084997)) (node (lf 7449403407) (lf 139654620758136) (lf 7449403407) (lf 7449403407)) (node (lf 6510288969) (lf 90169885884436) (lf 6510288969) (lf 6510288969)) (lf 17114783975)) (node (node (lf 113809185431691) (lf 131948912050204) (lf 113809185431691) (lf 113809185431691)) (node (lf 16644489396) (lf 116007872626700) (lf 16644489396) (lf 16644489396)) (node (lf 1843297) (lf 9002812838871671652388) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 10671546515) (lf 1135007169977434152) (lf 10671546515) (lf 10671546515)) (node (lf 40136939708425) (lf 1044951123972915250) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 127556100358206) (lf 132506789404873) (lf 132506789404873)) (lf 3178861)) (node (node (lf 26940786663461) (lf 1080962874132135988) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523156041) (lf 8707655911099364409352) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946225) (lf 98966985769012))) (node (node (node (lf 7305658333200028598407) (lf 1116979577059786780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131953275011216) (lf 1144026463994478656) (lf 131953275011216) (lf 131953275011216)) (node (lf 761883) (lf 1062939682751217700) (lf 761883) (lf 761883)) (lf 8523833459)) (node (node (lf 26939175854089) (lf 1144027563506122780) (lf 26939175854089) (lf 26939175854089)) (node (lf 69823350956087) (lf 116009215361044) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 96768163708966) (lf 1876131) (lf 1876131)) (lf 3506487)) (node (node (lf 10671579275) (lf 131948912050216) (lf 10671579275) (lf 10671579275)) (node (lf 1044945627757707400) (lf 134154579509328) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726059) (lf 3408249)) (node (node (lf 128654337392778) (lf 112162400469046) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192777) (lf 134149546344456) (lf 62128917192777) (lf 62128917192777)) (lf 132507124990184) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 1080958476085461020) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 7600977402648716738632) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728715) (lf 1062946279820984368) (lf 1728715) (lf 1728715)) (lf 1139548161054703836)) (node (node (lf 97316511015049) (lf 10603724830) (lf 97316511015049) (lf 97316511015049)) (node (lf 565315) (lf 1004396186398179364) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 882798990822244394) (lf 15906709733) (lf 15906709733)) (lf 3457353)) (node (node (lf 8191210140627843104910) (lf 136350985551916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928820162573) (lf 7231763262812585050120) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639725) (lf 3539327)) (node (node (lf 59926403915789) (lf 9298167919530025418806) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406084) (lf 91268860657676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676543674628493180980) (lf 79169132396560)))) (node (node (node (node (lf 1597587) (lf 116557896908816) (lf 1597587) (lf 1597587)) (node (lf 4228259879) (lf 131955623329876) (lf 4228259879) (lf 4228259879)) (node (lf 1777815) (lf 855771899660582926) (lf 1777815) (lf 1777815)) (lf 9298262528114529304756)) (node (node (lf 774698310208405636) (lf 13825064988) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503480342) (lf 950367282642059272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980386013) (lf 747687703466000420) (lf 16980386013) (lf 16980386013)) (lf 3375377)) (node (node (lf 12147925139) (lf 98960341893160) (lf 12147925139) (lf 12147925139)) (node (lf 8412670170696942895236) (lf 1004399485335765034) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 127555160834096) (lf 16040911047) (lf 16040911047)) (lf 3473755)) (node (node (lf 125906229502117) (lf 113261777895476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (lf 140203907735783) (lf 10940039198))) (node (node (node (lf 13221601413) (lf 8265060158517142978576) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 954873077803057216) (lf 4362477609) (lf 4362477609)) (node (lf 14564368585) (lf 9002812830075578630164) (lf 14564368585) (lf 14564368585)) (lf 2039929)) (node (node (lf 113810124955787) (lf 918844280247222300) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362444829) (lf 1098994316951322636) (lf 4362444829) (lf 4362444829)) (node (lf 1585320401457348688) (lf 1044925280483409956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 1237141) (lf 13825065000) (lf 1237141) (lf 1237141)) (node (lf 57729259970569) (lf 14161428530) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 129755526299716) (lf 136905372803273) (lf 136905372803273)) (lf 3285391)) (node (node (lf 57727649128487) (lf 8855337974269622157364) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 7231979435594699227144) (lf 53331750412361) (lf 53331750412361)) (lf 62129722499121) (lf 12215148598))) (node (node (node (lf 110510650499207) (lf 100059182333980) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289650596080848748562) (lf 1135020364117164096) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1007691) (lf 801732003874881574) (lf 1007691) (lf 1007691)) (lf 16980599019)) (node (node (lf 44533509398541) (lf 1135039055815114780) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228309023) (lf 950357387842568212) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 8781505954281794551846) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 954873077803057192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 1071984268823871592) (lf 1663051) (lf 1663051)) (lf 15772246187) (lf 3506553)) (node (node (lf 3020251173) (lf 136351656640566) (lf 3020251173) (lf 3020251173)) (node (lf 696403) (lf 81373255860236) (lf 696403) (lf 696403)) (lf 132507124957360) (lf 17047249022))) (node (node (node (lf 11476885643) (lf 98960341893148) (lf 11476885643) (lf 11476885643)) (node (lf 7852171301) (lf 8855365006862502707272) (lf 7852171301) (lf 7852171301)) (node (lf 1663131) (lf 11946688562) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 97317584773261) (lf 136350046027806) (lf 97317584773261) (lf 97317584773261)) (node (lf 1613893) (lf 950363985986175012) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1062942977796210730) (lf 16443613413) (lf 16443613413)) (lf 3359055)) (node (node (lf 15100813471) (lf 7600959372857044434988) (lf 15100813471) (lf 15100813471)) (node (lf 100344827939109294114947084) (lf 738678308946083848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091597) (lf 107212047908880)) (node (node (lf 130304007577771) (lf 14227767360) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 7231916387398939181068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213) (lf 1008885487810871312))))) (node (node (node (node (node (lf 1204357) (lf 819734300642836496) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 17046683712) (lf 130304007577765) (lf 130304007577765)) (node (lf 679959) (lf 855760900383555596) (lf 679959) (lf 679959)) (lf 139104933028021)) (node (node (lf 42334217805837) (lf 1080962874132037660) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 8265096221399022469198) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 1044942876427747396) (lf 6510321741) (lf 6510321741)) (lf 1148555360443678942)) (node (node (lf 792721505079378060) (lf 927828389891932190) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 125907840344261) (lf 1062965521542905892) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 130853293113386) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 319523) (lf 8265060173910305767468) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 6272631650169745866760) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845) (lf 1335324))) (node (node (node (lf 2483134469) (lf 900799095143661584) (lf 2483134469) (lf 2483134469)) (node (lf 7449485327) (lf 136354475212896) (lf 7449485327) (lf 7449485327)) (node (lf 1630359) (lf 9530114062) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 918828891648401540) (lf 16912449564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282290327) (lf 14161084424) (lf 12282290327) (lf 12282290327)) (node (lf 778319) (lf 765702101975515172) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 954862087049461892) (lf 1116991671687872552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15503794375) (lf 1004407182319927344) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 882809985938522174) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929432590) (lf 765686708812726280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374758) (lf 1597480))) (node (node (node (lf 1006706695) (lf 86865713807388) (lf 1006706695) (lf 1006706695)) (node (lf 7583703057) (lf 1144024264971190336) (lf 7583703057) (lf 7583703057)) (node (lf 1843417) (lf 747687708834709540) (lf 1843417) (lf 1843417)) (lf 1693419988264484952)) (node (node (lf 927828394321764490) (lf 1008918473160097820) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389042205) (lf 950350790370050062) (lf 8389042205) (lf 8389042205)) (node (lf 123709958095008) (lf 127554355527716) (lf 123709958095008) (lf 123709958095008)) (lf 3506479)) (node (node (lf 1220745) (lf 16912449576) (lf 1220745) (lf 1220745)) (node (lf 99135754527527676485877768) (lf 1044951125180874820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621465800) (lf 130857453863016) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506545)) (node (node (lf 57727649128457) (lf 8265096207105371308084) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 107761266884616) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510795824) (lf 1597504))) (node (node (node (lf 13490069641) (lf 138546786926620) (lf 13490069641) (lf 13490069641)) (node (lf 1089971177462849698) (lf 1135023662652096576) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1810643) (lf 855777398426681386) (lf 1810643) (lf 1810643)) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750796) (lf 954849988058611742) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819284126) (lf 1098994317488193556) (lf 12819284126) (lf 12819284126)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 10551960982613777399822) (lf 100067101294636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772278987) (lf 15973638254) (lf 15772278987) (lf 15772278987)) (lf 110016824881924623630630956) (lf 3441021)) (node (node (lf 3288703013) (lf 927841584031465526) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1044923083876270092) (lf 1744981) (lf 1744981)) (lf 16443662515) (lf 131952334995520)))) (node (node (node (node (lf 1204359) (lf 1116971880478474256) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 138552156323916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 581655) (lf 1098955282677628940) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 95117487743115) (lf 12214255644) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154581) (lf 950340894362599432) (lf 16443154581) (lf 16443154581)) (node (lf 8389369941) (lf 129753110380624) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 3422740499) (lf 1116979577060065310) (lf 3422740499) (lf 3422740499)) (node (lf 125907571875973) (lf 1004399485067329574) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 8560172052492199690288) (lf 7047274567) (lf 7047274567)) (lf 3473749)) (node (node (lf 1368227) (lf 9150666019036560490540) (lf 1368227) (lf 1368227)) (node (lf 130306960629901) (lf 7231862342004387381256) (lf 130306960629901) (lf 130306960629901)) (lf 1957999) (lf 109962102112284))) (node (node (node (lf 4630814725) (lf 1080943082922835984) (lf 4630814725) (lf 4630814725)) (node (lf 7449436175) (lf 138554572243056) (lf 7449436175) (lf 7449436175)) (node (lf 6510288981) (lf 10738630676) (lf 6510288981) (lf 6510288981)) (lf 16712130743)) (node (node (lf 5301739535) (lf 113254932676636) (lf 5301739535) (lf 5301739535)) (node (lf 16711606453) (lf 950356287794053132) (lf 16711606453) (lf 16711606453)) (node (lf 1827023) (lf 8560081973902582349860) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 1302679) (lf 927841584031383592) (lf 1302679) (lf 1302679)) (node (lf 15503777927) (lf 1098994319367241776) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 1071961172301447230) (lf 66527500509225) (lf 66527500509225)) (lf 3162467)) (node (node (lf 126455045701766) (lf 927840484519837748) (lf 126455045701766) (lf 126455045701766)) (node (lf 999912930287337614) (lf 7231916385199915925512) (lf 999912930287337614) (lf 999912930287337614)) (lf 1144045712696983758) (lf 810742501865848876))) (node (node (node (lf 13355835527) (lf 954849988058529820) (lf 13355835527) (lf 13355835527)) (node (lf 132503030833297) (lf 1080976068271767616) (lf 132503030833297) (lf 132503030833297)) (node (lf 761939) (lf 855774099891798052) (lf 761939) (lf 761939)) (lf 1121531563521933528)) (node (node (lf 9346855575561) (lf 1008919572671741980) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564735) (lf 1062965520066510862) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7010555472807673069606) (lf 1925349) (lf 1925349)) (lf 3326259)) (node (node (lf 972865490509791368) (lf 113254932676648) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 128106595131529) (lf 14161576004) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491) (lf 3309941)) (node (node (lf 128654404575394) (lf 9372026952319524274228) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192781) (lf 127552476479496) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107185) (lf 14228676692))) (node (node (node (lf 2885787659) (lf 918828887084204060) (lf 2885787659) (lf 2885787659)) (node (lf 3557187621) (lf 1135043453861691456) (lf 3557187621) (lf 3557187621)) (node (lf 1827019) (lf 1098971778305130538) (lf 1827019) (lf 1827019)) (lf 139105000128748)) (node (node (lf 88520417992845) (lf 100066161770526) (lf 88520417992845) (lf 88520417992845)) (node (lf 139650796011678) (lf 122608298491966) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564549) (lf 8707655929791062081578) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 105014166282383) (lf 116559775957036) (lf 105014166282383) (lf 105014166282383)) (node (lf 59928551710789) (lf 7231754255613330292744) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873101) (lf 3441023)) (node (node (lf 59926672416781) (lf 1116992771199598646) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 8560027917512914272268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727597867061) (lf 1144052856904466556)))) (node (node (node (node (lf 1335435) (lf 100065222246416) (lf 1335435) (lf 1335435)) (node (lf 3288686631) (lf 138552290541646) (lf 3288686631) (lf 3288686631)) (node (lf 1827033) (lf 129751768203276) (lf 1827033) (lf 1827033)) (lf 9298276040563618513076)) (node (node (lf 112709673787525) (lf 524316) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437260579116744491030) (lf 1004399483054063624) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369885) (lf 15839002732) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 1220629) (lf 11543085096) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 1062965521677123622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 1071953475720052784) (lf 15638257863) (lf 15638257863)) (lf 3490135)) (node (node (lf 88253503491431971867082756) (lf 9297978767246163886132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970472097464460) (lf 90169080578056) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8523735119) (lf 136350381572124))) (node (node (node (lf 13221568645) (lf 7527172381168909221904) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567661961230) (lf 139654889193596) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8120967257) (lf 91269397528596) (lf 8120967257) (lf 8120967257)) (lf 17114783927)) (node (node (lf 87420906365063) (lf 136347495432220) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362510381) (lf 1044951121422778380) (lf 4362510381) (lf 4362510381)) (node (lf 12986944728738600517712) (lf 97867541135396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)) (node (node (lf 10671546503) (lf 1144014369366392872) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874311) (lf 1062965522482430002) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 129755123646526) (lf 136904835915977) (lf 136904835915977)) (lf 3244397)) (node (node (lf 22542605918217) (lf 1116991671687970868) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 96766150443016) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913457) (lf 1008905283517022260))) (node (node (node (lf 1122313) (lf 1134993975837704220) (lf 1122313) (lf 1122313)) (node (lf 16107577488) (lf 954876376337989696) (lf 16107577488) (lf 16107577488)) (node (lf 680011) (lf 1071946882005975076) (lf 680011) (lf 680011)) (lf 8523833451)) (node (node (lf 44533509398543) (lf 1008922871206674460) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362592287) (lf 950349691261059092) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 8560090982201348735014) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 86871821664394) (lf 136347495432232) (lf 86871821664394) (lf 86871821664394)) (node (lf 8560262138234951729288) (lf 1728592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987) (lf 3424633)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 6124958620587021942796) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919587504) (lf 16644595832))) (node (node (node (lf 11476770955) (lf 1116987273641295900) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 8265060189303468556360) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 11812470832) (lf 2056403) (lf 2056403)) (lf 139104597410012)) (node (node (lf 97317584773263) (lf 116558836432926) (lf 97317584773263) (lf 97317584773263)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8560172049193664806954) (lf 16443580645) (lf 16443580645)) (lf 3375437)) (node (node (lf 8191210140627843072142) (lf 138550008840236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551661581) (lf 78074452492296) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029) (lf 9663963152)) (node (node (lf 7315234829) (lf 13422362688) (lf 7315234829) (lf 7315234829)) (node (lf 8117540287063797563540) (lf 6494019602851450667020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028083) (lf 900799095143366672)))) (node (node (node (node (lf 7158066364012550996100) (lf 123154966773776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653839) (lf 136353669906516) (lf 3288653839) (lf 3288653839)) (node (lf 1728711) (lf 10738581518) (lf 1728711) (lf 1728711)) (lf 9298276040562678857908)) (node (node (lf 918813498284261508) (lf 14227767324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819292339) (lf 1044951121154342920) (lf 12819292339) (lf 12819292339)) (node (lf 14832804045) (lf 8560036937906308562980) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 14295408787) (lf 900818886352863272) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172895966150788) (lf 14161362986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 129754184122416) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 116560312827956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 61028197556295) (lf 8560036922513145774088) (lf 61028197556295) (lf 61028197556295)) (lf 132507192058063) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 8855355968876922372112) (lf 11074183301) (lf 11074183301)) (node (lf 3288670225) (lf 1008916274136809536) (lf 3288670225) (lf 3288670225)) (node (lf 16711885013) (lf 97866467393556) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 113810124955783) (lf 927851479636181020) (lf 113810124955783) (lf 113810124955783)) (node (lf 8389140525) (lf 14161117196) (lf 8389140525) (lf 8389140525)) (node (lf 1585320401457315920) (lf 1062939679261327396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 10805764233) (lf 14227767336) (lf 10805764233) (lf 10805764233)) (node (lf 57729796874249) (lf 14966734898) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 130855037943876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375473)) (node (node (lf 57727112241161) (lf 9150485879449511854132) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 8560145008904202862600) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665) (lf 13087719478))) (node (node (node (lf 13490004103) (lf 327708) (lf 13490004103) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 1144027563506122816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 614427) (lf 855775199403425830) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 44533509398537) (lf 1144050653250650140) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341879) (lf 950367283447365652) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 104464745218086) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1302559) (lf 1008922871206674472) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 1099005866588143720) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610) (lf 3187075)) (node (node (lf 59926403964965) (lf 138550679928886) (lf 59926403964965) (lf 59926403964965)) (node (lf 1745107) (lf 738678309214519308) (lf 1745107) (lf 1745107)) (lf 132506990739632) (lf 109962102112320))) (node (node (node (lf 13624500363) (lf 900818886352863260) (lf 13624500363) (lf 13624500363)) (node (lf 7852171285) (lf 8855446071655795523656) (lf 7852171285) (lf 7852171285)) (node (lf 2056347) (lf 104464342712382) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 97317584773257) (lf 138549069316126) (lf 97317584773257) (lf 97317584773257)) (node (lf 46734412161093) (lf 1004407181514620964) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 11409162282) (lf 15906676933) (lf 15906676933)) (lf 3408207)) (node (node (lf 123705863954577) (lf 8265042159511796252716) (lf 123705863954577) (lf 123705863954577)) (node (lf 100344827939107644646129676) (lf 765699906710355976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104396091565) (lf 89620801110044)) (node (node (lf 95119232770189) (lf 15033172032) (lf 95119232770189) (lf 95119232770189)) (node (lf 729159) (lf 792710505600253964) (lf 729159) (lf 729159)) (lf 139104664576181) (lf 1080943082922541072))))))
set_option maxRecDepth 524288 in
private def p23449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1424584a506be39f434e86a30ed61d1437e872707460ffc25c4e818806100414e4e7f87ba10cc08c85f109220fba707c3df1c1d39f604183bb01cd36d61ef8db49cf708f473947438e8a1d0a73cc4a30afa19b2316c62d0a66193a739c4a51ce50fd618583f49cef1ca439586e51c6708f416c82f29c57181471547318dbe0bca36ec3df094238ca367c23f199d132e2518672821f132c08787310dba1b3a73ac1a9053939ce7258e369ce308f41794e6f847239b63b886c58e8a1b12735c4a30ce939a61ef8e329acf12a46b34e679cae190a732c08302b9398e1b084809cc3047c00f4dd3886e353c2f88dd29c6b129424486531c69359e6b381649cbf18dc71fc4b11c7d39760b28dcf9b9e0bca262c4470989396e2208e129bf711b42328dfa9cb312b42634e579af21d5272ac06100b6007a729c5f10c8539461ee82ff07d51b463b586d09bcb0f742428d4f0be23792727cdf50ea51c4e3b5871308253936318863509c1392e6f082f29c9311846f543f988820fe2723c4ad08861302373c6e90dcd391612182f29c871dc4381c7450e0539062be83969c7f19643444e3d894219c271dc1510956122c25d87210ed61ac471cc2dd00f138de21b848b097538d633e8df70975043e14c829d021e0982719c12507f138c629486469bd312a41718de8896f10d41ea84b69c5f02ec6b84e2d886a0f5c25c4e2b89420fe2305c6df0dca1dac39586b10e52182c0b24e298b2617226dbc3df1b6d1aee37486ba9c4f126c2614e2588fe19c2711c27d196d38863ac86d29c3f18b431484e09c3b1b7c372876b0e561ac4394816508aa12ea6e6cdcd0ed1386e2d083ac9bfb37f43584e198cc2197c2704e1787c6197c2f44e1581760eba709c3df093e0fe2708c3df07f1383e18283f49c1b0f7c1fa4e0b8e561ca26e0c5510b9a3702704c11104c9381e24e86709bb314e46ec45438a2613d42a14e05895602ac0b4460b880612ea2fdc5fb0c161382701c24505e5380631584b10bee180c32c86871bff16642ce84e09bbf12a46ef4dfd8ed61c826fdc13902e5377e25d87210ed61ac43b48dde9bf3055405981708daf1ba436b4de18e521cac372470b9bc21c2a6fbc7211beb1dac3b44df38a7a177a6f8c4a30afa19ca6f7c4a90c4e0b5433e4ded8e42353a6f5c4a90c4e0b8433e4de98b2619fa6eec4ad1bb9379e19283588ec71d943b14de59af60fba386c7590e19378e1ee842f07de35ec6a74de18eca1db26efc165082219f26eec4451ba9376e28986869bb318ac258853309c219842cc86869baf17dc30184e08d731cac35c46ab8eca1aaa6eac49d0989374e3218dd18e521cac3ae4dcf8d6237363b586de9b9712c431586889b2712b46c94db5893e0c141fb4d6d86d235b2291c0771b291486291852108551d3e31b86888363063c29181b08553063c3a782a90856148c6da474f831e06b415a862d0e9d372601c80a49b8f01dc04e4dc58a060fcc30f4dc389ea15026e0c4f50b15074e2aa80770406074a053c07d0901028e0518005014d36fe2aa81ce9b7b174c27a85190a8136ee28c8da89b13106420d8d889b73144c2d34db789320fe26dac053035d36ce03d81d09b63000c060471f83260a142f382688ddf1c7c3774daf864e0d622b5c54d0ad51cd60fd81d28b6716cc39a4dad8652007a6bec2f507d20c0a3b0c06d01a202223afc43d0855150e2e685428363014c0d8474f8a4610aa3a5c0411af91cce3a587610e650c7e17b838d063d0e0e1c4838309011a4e23d8396823717d408d86930e9d1cd62a5850d0e5f159c36cc4cb0e6a1d7c39746c98db21b22337c66f08d619da6d5c2f7063d1d3628985408e7b1cf43a646d98ebe1b626d4c04d035d369e0d581ad001a135c0ea473b801e049a34ac6950e7536960c680430a0e06921cdc18d1b4a068c26684cf073536960018005035e135c0e84da38aaa074212ec10d04b9368617b80430a0e0c6a353c2f70086141c18e46938d261a9a1cdc1af001a07421cac39b08d20e526cfc365072d1a6e38f869a8dd71d443754d9d831a010c28381a29b371cdc35ec7510d7900ae276802b033136662ae807f03a5365e2f3826a9b2b15640e846c38d861d7c39a4d93893210ec2614d918d3a260e3b586b0819313fc33640c7818e00340644919923214b44c14d8f80f615540ea4d8d8c46191c6c5c2f30eae1d643704d89895a1a1c23d83ac9b0f1d6c37ac7450de9152625684430985151e2a484cd0a8d2e460de81b5172136162568445098935be2578d6e869b01dc0fd809c86970d341a5842a9b07156c0e84d819abe05e46bfc155003d0d6e193832903650d561ad841906a935f617b83f30a060c7a6bdc7231af31d943854d7789220fb40ae86ad8e1a1d643564d758916057425c86ab0eca1c8a382c35f06f11a5e34b87049ae7110c2568d6d08d21302205c411081619f26b8c4af064a0d841d74d6f864a0eca6b6c325095a0eba6b5c4ad093613026b4c361072116b62ac81d48b5716b426b85aa9acf19f46b2c6b90e561dca6b1c63909c1358603e81d29abf04d40a981789abb13dc29f4d5b8ae6160c2704d5991420af44b84d57849a0f4c04180e69aab12ac0a88d509aa715d42c284e09aa30b4c03c4d4f894a10bc24284ba80f304ac0b2407580ea01e42404d4d822209a26a5c039013d) (q (ReplayFast.packedGroup 6 0x59e255816684c3129425f425f8316097a0e5c18b04c106260c481ca86030bd4180430385ea0c0a0ccc18503310e8e25383a287df0f741f743eb87ba0faa25ec4a5097919f6254867c82d712ac0b541638956058a0b4c4ab02d119fe254867e8cf712a433d468389521a0a1d4c4a707510e9e25383a68743129c1d043a5894e0e920cbc185032d1a46395869080031d4400046fb8e8a1bea351c7450d45104e3ac84128e331d643ab47158eca1c5237cc7650df11c5e3b5871688c71c7423147178e32118a38ac71b08c5104e38a84128d231c5c20940018d22000225bc4a5096d3b7e09581658956059225cc4a509710a8e14285e702260a8c1344e0f887a127c7074edd825e05ca340c4a90d0135462558d5087eb12841fa4ddb8962376a765c44b1d9538260c98e089bab12c46ea4db3832236ca6d4c18f1b51148e0c885229b1f06446c74d978326365a1adc18f06b5360e0c88d828b5b06442d641a7831a069a0d2c18d03490c5e17b8316863b0bdc18e45e987c617a26b0c1911ac104561f28114834306340d041a3831a068a0cfc18d033d06ce0c781b2839b06440e644c3895a130a260c4ad098106be0c781ae835b063c0d641ab831e06aa1fec3df07f90fde1ef83f687f70f7c1fd436b85f60daa18cc2f706310c6e17b831a875f12bc1d744c9895a1322198c2f9066107560c881d4839f06440e741d1832207421d8c4af07610eb625783ac876712bc1d9468f89621a3a343c4b10d0d1a2e258868a84d7064c1354269832609a2132c19304c9099e0c982669a9b064c6a64177896605da0b8c4b302e105ce259817282eb12cc0ba468989621a22346c4b10d19372e32c8dca9c2f18c470b41d38322074a6ddc18f1b7536660c88d98873707e41cd4edb888635aa6afc4b31abd3b66096814e9d5f0f347574179896605e276bc32708553b560b1845f07453b4e1b083969da314f43274ecf9bf2007a766ce4f0c8537ee1728dfa87eb0f7c30783f49bb718d46ed4ec98c1e17f46ff4eb98cb21d3a75bc56d1c9919de2bc86110ced3a7e2578325085539ee16f8e349bf312cc6fc4e7786ba02041cb4e6b87d22cba713c4ad1c4d392e25684490991191672b86449c7b02cc05b801e9a170d541a984f70a2e1502358c76b0d6238e24c6c06706a512ee25284ba9317054471c49878c4a190a4b6c36109360e42309c64f0cda149c2b085c48b870ef474f44178c26105c4b4896d089a111c2e1897092e70f542e4496d882e184c75c8969122e1964315896d1b960b3c258868712e625bc4c38971093a19c433986030aa235ac2c54987849625e67258d4e92db181471e47298a563a922e1c917094a1964258897512e610dc71b824b0a561ca4739872b059e1d743a386470c9218842f585c30b1e1a3a474cdef0de3373417946138de2184c22389708c271bc420b89690c26245c4b9897912e2092c2568dd51d160604474825905b6342c15882ea8de714bc3234613882e25a448b897512e625e4125852b0de6184c4b784331b1a0b5415689668de3245c378844d08963ada4b5c65d0cb613822e1c5c90b860f3c2b08e6b12d91bc64b4891712f21bc4379c2b912c91bc6309896f1cee353a374c7590de518a62708dd70c52193a20bc41712d20ae41598964882f25a448b8eb90dd2105c2218e7b12e1105e48b8eb90dd225ac32c841b082e1a1c2d0858f085a111c220897f131a262c4c4852f094e0c8c7618987076a0d7c17f83a10de20d02761c6591be11ba62258ec28d5f1ba43574ec3888e3adc4b84e7b92ea196473d874f1d91131e24e84c69d7325a448b8eb91d863b347678e4712e13b3e4ba8e7b894a196471b87210ed61ac425888e91aaa259c31b8e7b0d113b36745897112d23ae476186590e9e245c76489749d9704bc0bd8067029d3b262528e370e521cac37289671d8f08f4762c2d105e53b0e48b8ec31c8f12747234ec392ea25c42528e370e521cac3728e3312f13b061da89869d73245c75c89711d7f12b424e84c09d7b191c3a987698ed612a43b4867c9d7712b46ea4eb99d6e25ae32c896b086a12c425289751c6e14bc39087290ed61cac358875d0c8e3ac4310841112ce1a243a782cf11d205440b24eb79d6e25aa365c7510d953ade21a84a512ea25e471b852f0c463ad66e886469bbf377c20184011acd131e256817f098d3ace25885a10d0e1a2c31b82e69c2b12cc1928e149d6318943234eaf8a5e016417f83489d5b1104309474f89660b943a74eab81020df2754c4b30b4202ec343842507651bc637e86f09d4f025c00f43ed87ba0fb272ec4ab1cb93a9625582f30dbe1b843b587590d621d5c0b28ea38822191a369c6b50eb21b4c73a4ea18a5634724c0c52b0a5e260274fc323068d3a7637e869c9ccb12547324e9b8b961d063ab87590e813a660c085489c5710fc7154e9784960bca36ec2ff0681184e30986dc9b2b06446ca4e9589ea13821fcc3df09420fe2749c067021139ee1678e7a80f312ac17080789d23053c09982b49c7312ac71c4e1b864a386a747c44b00ce042c0848073014a00f401c83531743109c0a746a58dd21a925cacbcd172a06e45d046fd8ed61bf2744c4a90c463a226d1c1911b453a3616f8e749d171274262c4ad02fa1312744c5930b921a04743cdf50e7d3a163278e171bb138ae1ef8e2a9d07) (ReplayFast.packedGroup 6 0x40a603b809ea04f00fc02183f69acf04ac312843705c2359c797cf2f097538f63398e3d0ce13b8621b83d51dc238c222bc6b70e061ad425580ad0646104c22b83a2a04b354c3394fa785c23e9c03c4e4f8ca6190c727867aa04725ac30b4d5f8006027a5c8cd5f026e05e45c8847d065a0eba09bc427026e0ebc810c369003d36d621e8db497ff027c1e9808317fd407e21e8358a03b149c32341d183a215642aa85daa01300e401e83f69aff40246bf4e3d8cb23adc7464d7f9c7a05d6804817702ea04dc6bf501b9c9a1a327ecc03b1fb1406603980c4a02f16842ee500f86460d04374900ea02b11ec1c8501380f616b27d4c41d084e0d5a76fcfa91dbd404619680b9075d403e3928faea01b188c63d500b8c4e38d2804c153026a05ca803c5f30e8904560a98114a00b128c775c5890ce51d96217849107a2020c25c87650e46117c37c8d7906fa3bac1f7500380ee4006018809e9fff0d7c1d24ffd841e3fee10a8ff980ee075279bc4331e6d3fde2bf86729feb02ac12380e69e0304dc7804f8f9f1e191a733c5ed1ccd3fce24d8e589fe315fc3374c8b85fe322a733ce6707d53fbe1b584809fdb1ae436a4fcf8c4a3f3a7f5c20d1b1e08527f4c57f04292fb65f681e703ba07c45fb4bed9fd22fb40f08ca49fd307640f58bea9fcf14140d34fe585ba0b7c4804fe38afe083a7f0c0411b553f7e22984ba9fbb1a046fb84b88a2f12341f745158a2e14542154fd1890a0fba7dcce5707dd388e27b8fb89a4b07740f38cf0999b33341398e22999b34946664c599fa231627edc5f118f53f461398fd09fb3140410581a698f712147a54c5998b231ea766c6531d9a19f27ebc6431fab374425c4fd3800a074237dc2ff0df531661378c589fa309f46264b3f961a09bc59f4d6788aa114c6b34d2584de34927e7c4330bda123c7a54fcd87b612f27e5c6890d1618c475b8dff1f9318443374fc78afa35a25e7c52f179d3e8e0958fa29af735ec73f4fc5894615f41c84fc39ece0e9a7e0c5ed0c853efe03c86b90ee63efa775c5eb1dd53efe17086271dcd3ef601d809c9c53091c7144fbb80f6007a7dcc4f50cdd1ac635887209f6f11a42604f2f9e5e1c827dac2fb09013ece02c80e89f630bf41c94e0585c638127d7c48509713eb62d083ac9f57260c39087349f5337f46a74fa79aca1a027d2c247015603a273dc6271cf53e8e16e8e049f4338643434e498daa388435c876f1c913e7e01d81a69f3b188c3214f9b89fa3e662a884e081c702b40714c3b815a058a2d2cd1307d230ea2d1c5a50b4613827cbce111c1a19b40918f9589fe0c6a3b5c2ff02321daa383c6870d12163c1678707074d3e4e0aa80bd02e101e60a880789f230cc421546fb891a1c1437d83ea8c8b19141f54be385fe2f8a383c7070d76059a7c7c6910eb93d967b281629f1b02ac0b34f8b8eba3e2670584ba8c2f179430b4f878afa15e418d4f85884a0d627c1c32507593e067aa87229d6f15e475b4f7f86be1c5a214c41b0852053a7bec03d06313dee01e850306393de61918e369eef121421783c905fe3c127bac31d09fe0e5a7b9c52f1d613dc605783a29e8b3d1433a4f6f8cb23db631586869dfb189c77e461f8646187a7b5c5071b553da63128dd29ecf1c0c3934f65881e0e8a7b1c3b71c6d3d86293863e9ebf0d4c17e83ec9ebb0b3c2c7868e9eb715442c54f59888613227abc2fd0bd638327aac0831e713d4e17281729ea315f47a7c39108f619d27a6c2fd06f13d2e73383ee9e9300f418d43438dd20d0a7a3c37d08ba199a7a2c47b07313d0e31b82e50d1d3d063448687059e163c0b483a50e061ada79fc6530cf53cf620886429e770e4401e831c9e73125435586f902ba117c1bc4f379cfe17c473342638c66098c2f44f3588ba19ea799c4610cf93cc618683529e5f260c6fa8e499c9201e2796c4e11e570d9c2cd83ac9e53194c311867a9e2b02ac17181691aca19f26aec4f71aba136430a4d7780f63652380c6b50e0235da6f5c2e11e2a37aa793ce4d0d0d3c96311867c9e47165c3404f21864a0eba316c62d12d619c278fc2ff1e1d3c761b283929e37188c71a4f1986460e8a78bc03706313c563b986b902d13c4e22284c09e23194c3334f0f890a17b46a78f0d9af60faa785c48b09760544390898302c53c261f68d790e4612ea37dc6fb0e1d3c1e24285f11dd93c161f68d790e4612e2781c6970e8d3c0609a801e9dff188c77ec6530cf93bee2b185c6866b35e4209833507d93be6281831a9def0d841d64ef586460e9a779c49d1cb1187e2ca83a68c33187c26886189de311142644eef86be0e8a776c4b91af60fba08ac135022906ce28f81b29dd715843374ee98cb21a2a773c5930d013b5676a863e9dcb126421d84c09dc7010c28381a69dc337441304ed5881a0d02759c3411d5f10343234ea98b423a8632c86869d1b3b243434e3786be0e82716c041063538762c982df0d01378e27c83168003000434c4dbf864a0d426c0c43f1b01369e019803707ed360624c84c09aef129c76a4d759d523aca252c4a51c39182e252860a972312cc6c0476b87ba35da3b2c4a51ae91d662188eae8eaf092c75047518c4e3a323a2c4851bc51cd62528e2c8e57129471b471d8322369a38dc1911b7d12fe0c8873484bb06ec5c8418583160972015c1850055))) (q (ReplayFast.packedGroup 6 0x43fe1db9030834f14040d340a180ee028287ec0c10092379a87dc505034943e61b7876c9e4f168479350f799e2079c65650f58cb219ca879c4af064a1d7a793ce1b202e11ec1b3853b1e4d43c621b84870be2199a877c57109c143b62f58ff09e2333fc0f18d428acb17b42b28f10a1d7168432c86871d6e19ca864c3b714b53c3619290a886df1d8c6bc8493086617b41f5836f2191199e1e482ff1e1a12e21b7c36f0ccd20ee1e4883aa1d3149c1ac50e78a0a19d2075c33d01d543962308166a1c7369c0a750e185a62782846d08d12011bc616c86f11dfd427e12286230b260b6484f50df87a6165486e8f031df543762ca8ffea1b7000c00280c0a1b3110c6f34d8d85b643542018d8c9d373a6c32350d784d60aaa86ac62305b60bcc72e86df08c21da2869c9831bea059c2308f24a1a332c40ee8cee937326e42f785ed136126e64dc85f114cd16de5968b5b0b6e2d82867c2f907c210aa866c4b107be128432c8074811f023c04a801e9db3110408f8ed89b87370c27a90829a6b2f0469a81c519752e8620c8ba0a1970d641a984f91b55394e2198e52a1930f742468714a18f3ffc78185c88c8319042008648a18b04c402f814e9ccf124c17f8e66a18711b426150c18832130a22cc4591e4910762618419083a0ebc85fc47d02e142260c79088a17b122c7974e4f8c46393a806c43720193c7e21a8f1e9c6310d47184deb825637aa7a8c4a31ea13c1e21b8f06a15b1554856508585aa421253eca7514f941961e190649c3b189c70e4eed890a3bb2787c42f1e1d327e2588c9ea177194c6f74db180ee36c2853c07b03993d4e09c8f529c3712c470d502183fa1c6a782c42f090a3c12672c43b214d331624e8f1287eb10f41fa4caf8ca60b6c6ef4ca187660ec419690208d1718d43188e191bfe1a2a3afc3df0ebd0e861de83230741327e1f082f9089a18ac2154bcd8c0e19ba5cac76d0ec6199a5c2cb85172a06fc0e28ca0973f11fc3394b85979a33940db8cc484bb2e14657825d193e07045cf4b9b84de2e6a85cc67d216f10440b250b5832a07cc5f850b389620f8417c90af8c6e42ba7e2c2f705f63f127d6c2f705f2019c225835299a70bec17c8fac995f2e145d98caf036e334a858c43f07ed42be099842aa15b07f42c544bf80ee12fa855c6231ba542a605a8369075d3bee1e98efaa14f12641fb50878a26155c2704f23888e375258ec151210d2be625e8dfd02cd2bd635d87751e452aae55581d315f207640f38af495f32be40ee8b1ca14b429448b431f807a13fc18f50a5961a079c59850a395fe079c59350a1800600140655099839a073c0029098a13f0bcc6e68680a13b1294179509b80120292825c03b2095426626781a2a12f01dc0e6509589f6424e01d81a2956303dc06341cb8bc2072a555d0931562079c555509383e207ac57c509189f6423e01a81a2a107135c2c5507987d223625a2c90905fe240a12fc5e1021a097a587d079152e2d12579c51f03590b3616680890db71a6c36d404d809a06aa54bd083096212cc47a8a9585c6281a549ca93161e2a5c0db8af895272a540da81bb15252a5654a81c115e5422628c90889657012c0d74b15809606aa582cb2b160a2bcc0e18b14960b06f40da8b0496572be459581b9161d119623884651fed422e6b2868295df422c577508d85b60b54477508b895a12cc0c15089835e004c27050878ca6377a842c2e111e9420e25884b321030b6416b8900a0ff0334063507d895e12c42d5507b854a0bba83cc4b109660bb283bc04b003d15de2bb84e0a0eb156483a415d82a2122c0ae4faf885e3eba83ac51f0b5d41ce28f8da8a0e3009c0cb429980f6013406542978532104414b506f80a601341d7506d8aaa07f46d9506b9b3615a2834c4470302389a833c5970cfd40ae19183bd07452a0e01880ed205529f653e8a79077a2a0a53ac3cf14e941961dc83bf14ed29d61e183d514e929f61db83c914f9418e21f84a10c0a3832830c59f06560eb282fc34f09f200dc18e40e38776038a356c3ef0d5a399282ec4f509fa193a82dc435077a12e22d9c43504c1138e27185b2a0b3093c2ec505787fe103c25c8dfd02c941563b887730e06382c1d083ff0971414e22080610246053a7fdcffb039d41462aa85010402162a6d8c1ff0076029266bc7430e4d326625084a31b552e6627f85030cdd2e264928529123d2e165c481c3037a071c5c24b89971207140dc8b9898f331e466b4b8999322e2266bccb303e2301263cc1e703d62fca5dcc077131f36c404f4981800e027a48cc917130224644c74b9b977207140dc8b9a9773335c0db8bb8989b313462e81b918f1413e8278cad03e22fea827c1e103ba2fca5f8cbf103c207c46554bf197f207745f8504d9a060774663503b8a0240ec0d1504b8a02068a7fcc5591ff13bb62178eeca0931a943965047810603aa5f0c50503412f7e5f081dd17bd0326250860f01923832822ccb317e607bc66441e597d2325c0f28c709ac335842404fd59faa191a821c559039d32660df8c98a08310dc2958eb59d6a12ea81fc0752012027281ec501034100e601c8126a07700240058e4ca07310dc25d5037894215e4307866ca06b0e9422884b8a0671a2c34686351c3140c624384b8a05f121c1e784b8817f02fc05e801ea05b00f4815c073013d) (q (ReplayFast.packedGroup 6 0x259c450815113b2447c09586251aaa217415c86b513421c647108ead053a286c2198647037a25024b3c2ad12770ae44d0432992760ca44b38e8f0e56057c1758721130635544f082db19053a3e4548d67111d259e21b8067238e0ae4454862305b6374c44f896708a6121c792889b0ede459c38c901c92cf0b6c21b84bb0e421cb486986e722e10ca68cb832912ce471415c888e92cf465c194806723163ab474790c10e421cb44c186e7219a0b5c4b3812b22e543063958d4f113d259e4478e730476430415e8966a19b226c86689d49d1f465c194806723920ca48c58ead086e121c25d8721130646fc3918d79022e145c2f58437090e12ec39686e70e4a1c6439086d113060db419482d705e608ec74791cb025618946aa829d0c8e06f442f51cb9256092c4ed4e8f9fe23a3a8e4d19702be10a489c51bf913e35544eb518b932221ec866cd551bcb37f43954329886e112c0338133029e045c8e382b90652379444f43298f0e112c8598637026612c403383df09423b64829875f06523a7c190801f219a46fc8c5889aa37f22741b6848709761c8437e91bf07470d7c1d151c780ce112c099814f022e0ab443d872b0e461cb415e86ab0dce25940ae8081222a46f44d150e185b643826c6c24b0a563632504c6e508aa3e2249dca0911320b5c739823d1275335e66b85c8a38b10dc169916104e60a6a8e1c52b049617228e0cb991b5546fe44e83b7113546f616b8e028d73188c16d90d30d721a028d8c6591cf1467629591b0a32f465c8ce51bb80ce053c08b815d058602048c851ad855a254c8d689b2a37305645f451138c7a151c5209113129546de21b86b122b946d62c0824f0429462e1b2918aa3670b8c0b351b19d621d4c3688e74a35f22d42958860a35b39fc72b9130a32f45e48cb51ab9db2007a73ac12b05ba39d28d4c4ff09fa38328d3c63d056946964d5891d1ee6264a8cfc5ef130d465e8cf91970e6646828d1c52f1271468616389988da704ac16e86d31c71467e8cb8733055a27fc0a8843722ba1c844c18e3913a546763998a04a33736d41478e0ea3330edc0588ffe9e9b0d7c7a651978e66225a8cac63d0a8e32548c9c5290a5e25528c7d18f0eb9464688a8968a31f382c8b5518d9c16416a8c5c30507254626024801e9f8310cc7e051878bda1c3a733c4391ccd3dce21c8f72a30b10cc2f68986a303236446082ff119545de7ef8f249eeb3dd41c94733a2f21cca72ec5270c812176169812b1cb91cce42e8a2922ee4604395872113060b5c6aa885d1ce608f449a45318bea1ccc29851838122040a6c8cd9102cd4606453885d858221728bec1a918c121768be9177058221728bfc43722ba1cb437391258e421b444c1912490bb10dc8ae872d0dce1c843688983224a0b5c179823d10b9134e269801ea2fb45e445046018c0217a2273c4e70331457e21b82d30256457a8bdc2ad111d45e622384c8a2ef0ab48a65175818e307a781c5951e0545ce0b4917185e602a411d8108861b402404f4045861a369c8049027008945be11e88649b1336242d0846908d60eb48b6c4250d0d3de61da8f78a2d710dc8ae51698a5e19028b3c30500ce0d528b2c3bf0b91458e18283549a17383c18280671a15430604c810a9def126c8608ef6a2bf091484e46b9844e0bca1a1c3430e490a6e312812b05361b5470586b922bd45864c387530eba260c705915f9aa2115425d46178c3211ec2358617062213f41c8515d891212ea8adc4891faf10dc7eb51598e321902781c5c91e060e9a79ec4031e7945564d3915522af0b0443d515585720aec453515385ae059a8a8c2d71c8945368a6914f85820aec43d514d934e452e15c88a68e1f0f2c3875149847a36328a3c24905e5449631282d3025644928a2c6232081450e16782f29ddf0edc7774e9b8c4a3a6a4aec52912b9450617089d2a27f0bfc89f470f891a0bfc294870ea25b0d7c896513f886612341f5513d82620ca2067cc05176e033c611513b8256435276bc6391dad02860ff80a0862f13fc18b470f88721c3a1d1c0b1074544e632c913785ce1a2288ac24f222944d619290caa26718442ff84e08c8b10cc3224f4781621c1a755c20f041a15847554ed59b423d1c18d470f87d61c3c6bc86f50eaa3b52898c52b0c81362e6c58642a25f15741b5470587761c12378c2430de144b61dd83a28b5313342d44db7887636da890c443064a0d4a6d6c2f91b593d1e27f820e8ec71be43b18f469eaf25ac890464980ae43621a0c7190dd219247ab83409b2336440734d898b423624260512b9bfe1a1a894c6370d0d258611e824512c1449e1718efea24b05a414e821f05e5448e32c8ff6a24319cc33885fd1aa51d0632087410b81118e3818462a23f0b4c4ec511d8b420ec2155cd970555446e01d90fa8a7f145429f511989aa13742a04f4b88663d2a88bc0730092030288ac0670215444e2958c949ed7010c7b5511197320c5a887c03f034944360548d6e84d704441354e898a523a22885c4cd0c7501460d581ad00a21482884c7531bea3872883c07f03a90ca6194875ea20b079c6644381831a0644106437b86f611441c04e89848e3a224aec52b12b90a0e2d8852b171109a6088828304d1424e282820521251b2636482ca8d1b18dc346510386be0edc2cb90550d0144062cb80af1ffd) (ReplayFast.packedGroup 6 0x15f4099905308521104834801100ce383c1828ed90bd60d4c1c8864106ca1d546d686ab0fca46ec3c6401186520a7c8cb84a30afa04cc829815f0022032c3119069147e10dc38888aa819711043f580cb148d10a622089ab0f6a032e03383051db20d4c1c883651b5900467e286590c6e1a1c8d8911f1d92004400b87df0196459c2e88e9286830cac215429fa32e0ca414f8ef313fd0a7e19483410dba0a7c3d489e51ed2292a14fc6dd096a0a7c1998429086e0ca44d683c9090e12e4392871923491b761a084b5053e10a419486dd129a292c45689b59af6353a4a6c329096a10a414f83410dba10dc8cb83c9090e43c425c87250e3222c44a68a690c461bcc4a8494d82a210dc24383c909721c9c3a187250e321c844c190f1052a196431b8eaf14c614a4323841102ca058c16791490d1d1b7621b89ad13620f2424382ff09721c9438c86e9123a14bc7594341896a0a7c21484370652465c25083410f5222b424586dd097524b619491768f5312d414f83c919211b76392871908820ccc21b91a50dba17ac7068e111b4a010418d84d11a9a316236ed169130e24b21a0d197096a0a7c21b832906821b7452a894d115a188c297871189163ad236ec487065212d414f919709420d0436e8623079210dc25c87250e32468c32346dd886e121c1e484b90e4a1c644ad852f0c8e103436e43f59376247431186f286831284220813307be10dc2588637216610ac19083f50dba1f844568151091612ec6ed8725059e0d047ae83d5149d1b7621b83c9090e12e41a0872487eb196422084a1066614a429787a912aa3a347cb434188820d0214fc32913fe0a7c886863d08520ad41fa844b00ce10dc21483290266053c08b86dd14aa26b452586231fb51b761fa8067086e10a419484870dba1c4425d89b50e4635e473f8a6914c645144a846dd890e019c2258133029e045c21b83290dba290645888bb10fa17c480643f587ea0ca4321d17719290fd6225843708520ca409983f514aa26b44a688ad0c46122c25d90410e46293c35591ba87eb019c8cb83f50852128402281a5086e0ca42438a4109762e0c62d87250e3226d413e86430c82188c0e2895a936b26ec4da9145123929062438067089604cc0a78117086e0ca464a86dd89761c8c355815d0102021c8c846af890e440a14fc6dd06520a7c03389f6853f0a7c35749af886e12142f88fb922611abe19489f8874726d47298a62853f10a431e82b508520a7c2438329074626bc357471188520ca438888b4935f18f4214844b1d22045c1948a01079e27f478389988e230f3c31e844b1d22045c19487111e0e21f2388c32911611abe21b89ab1296290451e8a390be212e46e89130874704cc2208429096218dc1ef842b06420a7c2438437065227dc74f84bb0e421bf428b83a313f5145e1e790c8853f18f414f829505690a7e8cb8437065218f414f8eaf056a465c21b8659065218f409986370d0e447c2c78f6708963a4408b8517090e10dc71c4517889610dc19489af0be2145c38886af237622ba7b3c4871c7228ea757c4870cb227a431b8687223e163c52b8e3981620edc7ff8f6709710a7e8cb863d02be0ad476c844109420f7c32c84b10c6e42cc3438689223e166414f8e39002e055c7f74e398cb240dc7648e179c2e37fa36ec32913fd10a619489ff085210e47f08151091612ec39089831c723f842458429087212ec39286e90e320ccc8cb8ead06520ab44f283c9125a14bc75786dc9fc310a421c83291fc222b41e490310e4a1c647b988609fc30ab4448442986523f8421482ad231511663a886d108b21d4c19090e91d614656820892ca31727fc8bbc43713a642f45034429885244328b9c52b1d6139d63128e74a27304b408e814e8853019c15691971d5a057c89c844b084a10a409090caa21b0ca44fb4fe1a32e0ca48b884331fc222d445688b3079e40c43928719235e0ca41568eb111213f868cb832922e210cc7f088bb0c4622b445988ab00ce112c1568891025644343a987210c8e40c429383b71bce22ba886c2e30c46260c6fa86811e4a163c2cb8461115e44340b54fe1a32e0ca40af8ead22e6106c21288ab00ce0d641a984290a763f828b9c2ad227145c675688b0a293163c11185c8a23f19646ba50c180ea02927aec659206e1a2a77cc33323291a2e34586889d4b18847ae4a3987aa0f3c51c4ea3877a296a4f1c4ff1b551b764f186dd13d1325619488968dab00fc09346b987aa1ae2348c3d504c1116631186d51c421a443b784589413190c4b3c75312ce1d7235cc7210b650ca61948a090d720ccc31e8547192a14a44a149738a5225ca4a4c24f1fd124f61fb8ef91c211ae68cb8ef3141225048cb832914123a8c39587211306355439686e71bea0544495893d0d72252249ec6590c6e35d449e8323077a3d1a751ca0910bd376e390872513061c647518164941328240a883290a5e10e48604a09a32e376c1948ef30a5e28248a488da94130b5c2978439047a3a9450482f29f133e243724f8b8c463af432384531f153af63118ebca19b128c04c85891da5376e8cb83290a5e0ccc31e8659192a376c7118544a1830b5c11e8ea4a03b0f544514329a32e3bcc19440b5a26a02d46b84e8f886e3a3a022c44b02460112747c6df0dca259e6fa8e0b22ed0ca619491971142)))) (q (q (ReplayFast.packedGroup 6 0x312089c2651c12044c0a74f5f82a23b7a7aec1511ea318943694f0b886e3f52783c1a509f60d5a3a0c52b0e813be621b8f0a95f3054457c429f82a20b8c14f4ed99bd63b2682480e689a7063426981a4971300d44dec4fb03490a0e1418b890a5e26f275ac4410246438a133c5e704cd3ace0978df902e204240a98e549d5f0a448874ea380f60752749c0050189381e7039044868f100c20783469d1b01641e68bca9cd311047344e638dfa37d46854239835208e272bc5a11edd394e1d683b1065a0302720c00d035d02260128159011138e614690fa9c2305644374e0783ce07cc0f88c029c0b19647034e038c4e0a722adc55b039d37ae24383d10979376e25384871efd36ce25086590cd935ee1ef83e30c39358e16c8ee6995f0ba46574d5185a2380a1cfc405073e1c52347c6370d1d342e1d383a5081a3cd220ec0bb083a05fc234846d075e3386213817099bb13d42a24cbd82d2059c207841108be11841d48e430d0532be097817d02ed325616f81a919b9069e10081a6992315546d94c7b891612ea205c2db08152f2615887c097070b9c6e5440b9bea260c205424984923eca05ac6b7016a1c0c1ff83a694d7122425e4a6387724372527d0e1211910760bf841c949710bc7e84573885e15ca520c44b218927b62ae91068d5b124435649b387be40fa4d8c489195d115e1e08456826f04d409b49af886631ea3b5c4310ed50a1e14385e70c39254e171898312a602ac872440b82ce05a4230840a93570f5c2d94967930637d433f868108c242da252c2db0dbe1b942528df51c163f7c20549539bea260c171840b1c09253e39084bc929b3e8c6fe84bc925b2f6406c8c20904f10fc70947e38a7a0d523efc0ad1bd51ea61719066846f02ac12182368e2310dc4b346b18a3618ea29dc53b0d61028601d80a08537471414d46dd85ae39c214dd15f05351ac629a84e08d570f847da464383c233c2298c581072d09861ed82608a1f209c1e28a3a889f0f5c1de882a866f162433a429b886e4584169829b0bc204ac25282f322fe189425591250976353c1308455089e354435a87191c42104c323829d066e139428781bd0a6115ce24283ea8853194433a43ef86c20ec21a4c4af1cc50d0e37e898308c211747b2431386260fda194c5ed0c7d0c761b08f82853f059c11b86c50d6d05767f6816881970d7c0568f64816b1adc4c187030e4240d2008d19706520a7c8348011016a0fbc02b80cb136605740a3906912a614bc459831d14c217c473f8e570c810c7683489530a5e128c2208e1307ee17ac17e86ab064629641b0846f1df10576834809911660b0c4b440cb868605741f7806100220ccc8cb829f09460ca431e831d0a8e464c065431d80c2128c2be846f072a11ec18e85030ce90d0e194829f013225a405a8c95058626620aec0b50c7a0ad41f78147232e0ca414f801107de11041ef80570872128c70983f70bd60bdc17e83430c8611bc8c986410d561d6c19086f506920f5421483970fce12bc2b9815c88df128c720434385fa10e41b0846f0d5614bc430894f09160ef41a1905a8d5710e43208d87068911be1b1836108de0bdc1ef832106461f8c0ae4643816a004421c829f0652026464a8969091612ec39291590a5e0b0c48e43ef853e0ca483483ef13fd116635884b888530f5475143f58be23ebc6e8916887df0ca40088ef9232e0a7c2be80110872128c1948c9502a2122c25d87210e4a260c37e871907de040c1cb80a906ba0d840b1902b08221bcc4a743ef992a122c008843909761c9438c80b5053e0ca48cb809912d23b0c16183f487472f2465e81b719c105760998441062210ac3198d62816b0ca414f906913fe004419480b51df1032e1998c8d1eea0f541de836114b502d619482ad232e0a7c76186428023004405a91a6802302d40658011053e41a4194815d136629ac53085f1235a22ca0aed10d00ce112c099814f022e02d40658011065210dc1f78151091612ec39087230e4a260c355871902ba020408180a902c610441d1904112a226d448e43ef90fa22d445889af10c102d614f80cb002241a419480b514d629842198329053e41a415689eb0c4a46744a940b5816a05448868067055a0a7c06583290c7a10dc24584bb0e421c8c4c186ab07de045c0ae8081020602a40b18411025646544f643ef80ce112c89c8fad218a053c5d0812906b20d4c0b19119061202a48c1801e816b4434033844b055a465c14f80cb002241a419484ab22e222d444888b3090a04ac05a81170c4a10cc1ee88b510c246bc8b98f8f0eaa0c846bc8f5e816b10cc3c690691166019c22582ad112244e47d690c5174221841a9917306121d7400f8e0b016a3ebc1e188ae819718f406582b5221a112c03380cb232e0a7c0089069065212ac1f78ec3125a29b44f58a6105c204ac219845912a50fbe886844b00ce465c14f80cb065212ac8b88891086604ac16e8ec31176116443040cb80220a7c8348329232e04cc886806708960ab40a7811701960fbc4b48ec30586290445943ef81324452065c44b0266019c0a78117055a0a7c8348329232e26cc4d88437090a353c3918d7907de0fb42f582fd1ea100460088441053e18f468580110652444a008c63d232e004475682b480230ca414f80110a4e459c4fb401186520a7c8cb84a31d5a) (q (ReplayFast.packedGroup 6 0x1f1c8b387dd0f161cac39287190e4635e421b87a7130e1efc89587cf1cfe0ab43d947a78f9a1f5c3e391670fba1e2c39587250e3204bc21b84b30f4e191c3108625219e1efc22087cf0bda3ae43ed47a78f4e149c17b82f90a5e1f242258350a2cf1e2c311872b0e4237d4845c59705b21a02170c5971e51059e0a8816680f30b84313908b00f141560118c748f971e2c04187ca9cc71f6c160878a9c6f126c0bf8d84929f398c4a7467b890e0d7c82a8e370cf61c8420084b8a2bf30440688d188faf457c3eb4f358c4e3cd28b0c0ad183d457e3c587c705660ae43d94f358b223cd28acc0b12365452612682f2a28b112c4dc513782fe3fca619c09918653dc61da835f06463dc2895c3e105f211044dc5125888212841fb51158b0240c209cc2e50271199e2178666a16b10d41de845897d742d45f551138c5644da3f7c4451ad51fb617b87ed20c61fba885c2e51b9526be22089aea213444c88a4b1d85c62c722e1c4350b853b2676484b8973f11b45cf50ef8b2a297a86ec4a11c1940662bd90ee850f14141434329886214a41944d5f80e6357c80c46158bc6442c30a4e93824e000c7494df79bee40e2316c62d05ee418a316c43f0c5940f688491729f8f189c16f86ae9c2b05c423e8e1498d30f4c6344faf8bfe43724bbc9771eb712747a2c44709813b066b290449cd30bfc68949af824a0fea2f8c5f10c4a26ba6a3c6271a8d37b67d28dec9c93089c4b34827824a209a701c12b1c92380a071c3bb01c538f637b837c987717ac734445b825e0ba40b944578c4e1a02209c4570826116c61d4d7d82a23d14732468d85ca1a322d4c5510b523d6a637d0271fcd31a60a880ab18d1179e2518fc68513179c144455f88d6157a22cc48b02a21162634c24701063642632c2dd1f5d318e2588af300a211dc7b64c2b854a2bca355c041063118d60c08ef08c5b418c30284a1173218b20abc1ad15e618d4750401d803200740ab86aa97c313dc30a84d90a8925fe81e8be10cdd25ee25086591c791cf639e83bd1d811cf64bf83b712f5162e2a885cf0b1517d672980c683bf0ebc2d7402d88823832011c1e303be15840eb8c4900460ccc39e8c6903ca00ec0f68c63005a067c1458c2a805b00b42fa473d83be3124376c1d71b39008e0ef8c490ac2075c0118c6b212a0792011c1df1892075c011803f0516067a011d12516fe077c62481d71b3a31a419e80232256158461581e50beb367463484eb0076424c0cf8c6f04da0fa46be86ed0e7a19942fa85e105023192892d125225707b4631512583be31240eb80350ac2079407d9124813b003404e5125986202720e5c10d0395077e0ef8c70a22b31240f18c54a22707cc0ee8c6c81b70dcc06d8836a21f07840f88c48a21b0784635510797d231dc0ed8c708d87075c051411b821a178413c811a8313062427686c30ad5440e0c08010a1e305f46c94fa585b6259a6f4d0451aca37a2350c4431f6e3e0a1a3cf01085505a61ec8fa501561a7435089830dd20d1c0b4504986460f041d34e858c563a12124d049049143a631190c8a1cb388474050e384863a3c1794ecd886617b43118ecca1c3438459645bb8b6a16ec5ae50e18cca2cba86ec65b04c5432682d85970e421bf46fa8f359e6a0e82862c2d1048639ca071c08301961a7407148278c1a209a85bc00d013d0dee332837a8d07165c3414f81892a020c38249b182a226c26f5cdeb07a23e02859c605205942be0c09178a11b0ccc17f83cd17ca3df464246fb887217b437d5045815646ca81fc60d1cd13e3676484bc9e8b032c3544eaf85ae3e326a3c2d90d5d0c2623e846d0612025c1c94d3f894616247a24c9d88920d6214fc0ab053d0e8e2828eae832b065464e81bf074506560ca81c507452f4e5e98d47067a34fa67ac6230d012e9e67a833d174d40de29786231e1540d66718235184d40c624f830507213cce79985d49e97188c7a5502d9b2605146db502b847e08e2806cbed041a25a27a5c5f11e9535866cc85551ac121760a8885c9fdf0b4c4ee4fed825e05c2781c0af1e053f8616b82d111dd26e625890ae8be726e45378a650be626da7efc15502e13f262bc8fc89fb7166c7c14ab182fa45e20a6c16f156105060a6814108550a9e15380508cef196424e8e050ce619dc2ff8eb7225538de37e8df51c6e103433d4fd5879e12f27e8c52f077a3c2a7dcceb70b9e3a827dac57f17993c6e3118d628e2b10dc78d44058d661adc38a8703080a0ea26fdc17d088e37ec261405380a606ba799cdd90cbe3db2305c72d0dce3542252c6df094a182c6fa84011e653ece2c98966996b369c49e42a98126026c00f41cd83ae0732153c2a7055130f60f9802a986716041ca4c31801a0014034427d986209ec13e826f187930c6618827104fe32d2618cc3104e630ca5f8c2c112ed2fae5f881f703c62faa0bcd02d15060d4a09cc1390d1e11fc0bc4f5982fe3d627d7c0b11f2f04ac0b44f8f89f215127bfc1811cb13dd62258dad003e017c1a94eb381763aca7b4c04920313d9e0a9817081971bf44c1815101953c76098817b016e05c26a6c0670896127c1828db5008a0d4c08f8dad01223c7265bc2db12a6090c398456b83be15aa63ec1b70382335261fcc2f04ea31f261acc3f186a09c465b4c3f84f609bc61f4289851235327b2c00f002a) (ReplayFast.packedGroup 6 0x76c58f841f0842000404481bb021a046c03582010a4a4244553411b811206d4585410d83d602240dd81b50476020423a83df08ce043456b821f15222c1c82f839916020ddc10a8e10821b07ac044821d05020a34040846708ea097c1cc84770cea2d8c0c3810d15ca2b7c56e8ae70a22152c17a84eb0096178436c410d82b204341108b64821b061c33284e90f32232c1bb8b4b166614442da854b0bc21cba044c0011635012e2da854b06ee15a2023c2271589000600082cb04da07ac023851902b2012c58a8295021a0a841528afb01122bf2086c29503860a841528b351682022617881848097012c0e181c1153d012e54881c71605011e000821d165606b402582a5008d012e02582251611012e0e082251545011e57e81c1153500060ed8b1f00960b2c10e8001032239040238aa31b52089c546404787c20f9401a9076800301ac0e3828d02b207ac012808101122d7c1408dbb04be2cec5688b4d0316043403680470ec20bd4000408988ce11dc33a8159010202246dd825f02b20f7c140811b166e2ccc332907882370564012818b021a139c1f484ef02362d8a273c1eb16922b34332806d008e1d843cc800084bf11d41ef8467072e3daa044c23b16ba2d6c2da86650bb22372035c19107c60f842aa850109c1012e165821d03b62c7c1ef850b0a32012c0e38b5d05020a3459a8b5f031617840f5815900d608046ce887107d22d1a035cb5f08ee119c33a8b5b0b6a152c33284e90ace1e6436c404b8a320b2c10e81db163e11dc233804b15462a7c0f5815905020a3454c8aa5031617840358201154219d4332879909c501ae1ef8d9d10e20fa454e404b899a08740ed8b1f03220f841f280350096068c00f820100f601ac5b08227159d01ae0ed8b1f099a00d40d183e107ca0644025801f0e3a01ec100847708ce01ac14682a50cea2b4456586650d9101ae0ed8b1f099a00d40d183e107ca0644025801f0e3a01ac0eb82cb043a0a541368281051a034404486990d96089c59c825f16c90b2e10e81db163e064413683e107ca2b9416584f10a322b840e38a8f006a012c00f807b09cd13c610e8ae516562a3c0e38ae11b76139e1138ac2859706441f183e107be009c56b81e9038607045708a8f1b76146482f8ac315be01b406884f303321afc34d808b0db6155474a421d95d2076c58f90130439087e0da90de843b08740f58159043e0b2c2738ac5158e070428f8b2b1519139e10e802703b62c7c11d80810ec21a6435e84e7042a13c2273c1911bd2139c7cd851f15e2070c58944e784da0a4c2738af105422bca165c21f03d6087401381db163e09b416587610d321af483889e315e10b2e4f18ac6843b076c58f821d2026087e10f8ad2843b087461581db163e0a3456c901305950b3634d86cc8597056401281eb04da11dc2339073208616b458c8ac7040201ac0688675162e1994433823d059908760ed8b1f04da404c83981eb043a2c4456c8ac705e200940ac82cb0ec141ce2ac819107c60f8483950cf83ae410a839c51f09c20674821421d843a087c56549e38a3e06bc00685ac8db72b8c1bb8ade89e3076c8218b1e89cf139c0cc84f116bd009e013802515ad085e1ef841f082a278c18b803706b1076e10b81db00de09b40ac885f047e08f404482cb8db60b2a10bc21b15ca41cc10b8ad8a0e741cc8674f9b87c60f847cd50df837a2c0a867c2191585431e06680d100d2012456146c985e228120c2c6c903091b561ef83e50da93f6e01b89e29bd3144c6f44e5187c60f7c27b864d0c3537a61f183e109ea3e62677c03107c20f9403991889807127c1cb4bf7980607dc0f18bf69807300c0f08cee9a7b07a40f78b0694f305443298de88b4f133426785a694ef0f5c1ed8a788c9310c472840e18c9203821d5c3ab07a60f3c41c43ab906e0f6c53b414da18e05bc07b814d095e060c7ed8447098211a423586850d0e0eac0a04685884a1a141d6437388d20eb21b8c371181a34ec1ba8d3c81b70cec06d437186e2350c1b98c1686e30dc41bb8c109b9b01ec0604bc3879a2f0a33fc2f31b9a19fa863c16f05d9412e173912905d9407e52282ff14cd3fde7ad81829fb7119c07b816f1e8a060a7c5c243048a2102252c5ed227d102616d84a4873f10241cf4e4f886e3e2a5f8c2471c9d199e15e8bf08ad713b42b54279890e199a0e5c27903953d2e0769116987b09ec61e436786ce3f6a399c6630e653b6610290949cc7082c825407f80fe44ba669ccd30025159624985649c9f02bc86f4e358772431a379c4390de5348604c91b48d2310d43484c85893a3fda5eec2db22812be61e88ed88493092439a47d7825e414c6bf411b8cca046a2d2c03d063e0e3480f8f948627127c18941a18b4a34820cfc1a1033e133c7e947cd991e0ddc64247cb9a3230440f78d428f93112c032814e8f4f30446a181f519811dee48889090bda243a061c4351c690066058915280271f243e987a70fae440c3d387c90fa6057c3e680190026030c3bd80ad088e35ac3bd800b0032027c3e58bda8f931f1c3d387cd17ba1e2c7d687c9077a122c05882d715f12f763d384b502be060c3d3815f0f9a006400980c322c21dea3eec5ed1c9d1e9e3cf87a70fa61f1c223817d1d76398a3edc49102323d2a3e7ce0d05220fda3d9c3e917b91e9e3cf87cd0fae))) (q (q (ReplayFast.packedGroup 6 0x1a2c22381c111ee42bc40e88e711e605f465780a91c4e282c6ab869d0d4637d43718f1b1aa227ca479d09f1229239e4fe868b038223dc22388e702fa375449048e791e60b446a886df0dc21b4438c88e911cd257624d84c491ef440c40e824d10ba275a0e0c68b13fa25bc857881d049a23dc0be89210382095c4ae854718e52a8e2238d6a92df440c40e896f103a054475786bb14461dd478d496f9242127472f8659059e0af4339896f0b1231a4505468b93fa1a2c50d872b0e5a1b9c6a889d691d306a474091728d1723a44fe4055816e01521d2c15105c61a2a073c595078e02bc2e383a501ce158473b454b8a96008239dc067226900ce019873b00d12a7e814820e8e7b14ac39e4a9d8776309254dc9bd10392a666028bdb01ae3042548c003216d2a3e041849506be032c71e4a8d81062be2369c6270da52886234847b0ce11d862d08760815b02b419183c10e0d278e2f38b990cbd27264318a1a937b05444c4d0451aca449a345cec11dcd061e0c3868a930b14a419182471e0526061ec8e88929b0f6c4a6480990123d4a4bec2e9190524b62458fcc923f1604619905f0bbd218e44f89fd123e0ae4431899f0566287a490c2c11441247e4eb88e985720ab44cf486385a2218a434c2b310d1187e058861e91bb3eac822487185a206a48a386df0dca1b447058e81097521a615c82c11391219e63c81d30db5218e395872d0dce39c449f480988fe1d3a3ecc48b16391f3e0488ea68f9b0b8c7d947b591d20bcc2298f8884c309846f091488f5f05ec3b047ab8afe175222cc06708b11e968c687728f331e640f981f717dd1e6660981f119851e066d087ce83d3111c0be812f029d064e0c68193052607a43d747658f0e1f6416087c48ccf45544cc44d397da083448b427d807626f20f4c193031a09f209bc3c90b6504266eb866e820f02ec34c817b025e1d840b8817708fa0ebc3b28137032611f41d78765202216b42d082e909a60ac408481470cce041c12785cf17d607a2333c19301f630d463b87b5047a1e92084c19308fa0ebc236810302122e8412785cf1b922e7c6b48dc5199a1ed433387808ecb0184829810300722e820d8caf303620eca006d01106c200323b0c0bb07620ecc23e8ce0826f02ec00f8137217e404239ec6251e151ce60d482968e6f2aac48b472f8882051c65a46eb9246247c1e489208c77178c31d400d8006003405246438dd6190c602469985f61a62375c1d903d62fea36dd0f71a4a076465942f985f20bec1d680128db31b6436d81d903da32aa36dccb103c6329236cc1e703e64342366c07703a6360c33946cb875a35dc6cc83ae8d933f6c1a846499fa6068a246c48d0c911b062ed85130bbd1af6250865b0bfa19c234dc73d131226141e4897c8d330be41d780128d2b005c84d4661a026176a32fc47b20c225aa304cbf703b207b40f58bf88bc313ec28085de8b83136431c90d68b77002400d81268b6f003c00181268acf11042b345b5804631b22b4c0bb0761159e2508ee318de43721fec4a107f914962a885cd1b71144628a85448a1714147cf40d58476037c06a892c89f3324c6448339191d13de2908b2a89e340d46a24015802a2602277c47f08da3baa19bc4a3066d13b635d87751c3913ae31580290d1113a62c4839489c7238c271892b1282251442f8151236d138e159891b09c6217a273c0292225138e15c893888b3112c6f344218b0230cc04c8d2104221a9c4f68c0287c33d94749439988fa11b404b80bb072600dc081424b8e561c9c3a1848b049641048e18ea51ce50a8670082a086eb04643b243319d0e1702180c9a50572229217acfef11f90bc67f089d305ba23d2165c41710d10a86224862b1da1097e03d80c4843f17441ac421d840e36720f4cc350f5d076e2669082838f128c1cb41c1893a15220d6c43f0855065e33984a3013d062e3e68be4830f197c3308dff203506162c08099072d04ee78e8ece80db10fc08d86090c9d00a6036813b005246820b9c4370bde463c4c3413b8052225a08dc4f909ee3832086c43507aa1162045c2f7193e04ec858406d80521964502406b800e01a2014c6590052269c0149156809739540a74029857600a2023c51d066100ae097817d02e500a632c914a804f0d8479d8ed2804313b4835802a800309b40008021004e00a402381970d821a5410e804b04da000401080270052011c0ed8b1f032e1afc34d8ae902b21d846c78ad280972d9c5b184ed0b6a152c2b4837516ad011e0108b0a805307a401081db163e34f40eb821d16123244023402183d60084000821d03b62c7c11d8917040200a457185b7009500a60ed8b1f0002245c10084670042087411d84770b760a0414686750052012e0ac85d910c900a65728ae115ba2b9c0c585e10cca1eac271402180420204035825f011242440eb80350102119c035847504be0e64000821d10c605645728ae315be2b54275804b00521cdc39c86eb0d360c0419990c71012022c079806d15850086040846700d611d412f8399000200845478a9d154205641bb886280430204035825f004202265a7837716c500860f5808108ce01ac23a825f0732000410e886302b22b94571802115be13ac02540218042036439c869b0442022c56c806d0a3236a4561406b83b62c7c10084fb1b4600140d14001843a) (ReplayFast.packedGroup 6 0x9f40ab86d300da022c8598a2e811701b44ed8d550d761dd424c903f2176139c15c89ce80db126481f806d05820ae4859899680db0b0403690b3093240fc2a1406d8582355435b870305a6126481f862b069600a46c2808b205a1a1c0368f7f0bf20ae43dc88150b46270c4e28edb0aea2702369d0b3093240fc479461f8302364a273c499207e139a2a1cd550d761dd415c8e1d13a109f600b87ac832f055c369819704fa181425085430c3e3ab43cd82b90e611e6e0a8848b05b6377c32886708e630d2c3dd862c8c3f3ab415c879b0c59150e75682b90f6e18b213ec6d3032e005c431827d1f6a2b620cbc2b102ae1b4c00b82b30e6224ec475895f0696187c0a882b9217a065c4d1434ba0c638ac302843f07be12c43158f6f1b66193c09e834b0a851cc643182b304f91b4e158899b05661cc4369848b1362102415c89291d8e265a369c1510582258c36989f48e630acc0ab89650e61266e159815711e525e61da8f1892cb0ac415984e6901314f44d2431382460c4a3d8c59522c909f615c89c682af2ac40ab8017101209f44d089d71d5a28644bc8e2b022e418c17e860509160ae43d882bd0c5a25944d183db1f9a1c843918df51eaa37bc4e4899a94333ab456349d790c626824e4c651066d268649d8ead143520862cb8ad69013005c13e89c910123ab430f4809904220224bec2c113bd25d62d08f6c85ef02bc741415782ae005c3d6827d1d5a0bdc4bc495f8572264217bcead20c60bdc33c829505721ec44a2c17b05d21f5a083d0a9020d1fb6709828b1a411eb615c82b3133d187651885951431055e00b81570c3a198c3f68a2307be10fc7159063008205ec3d6461d91ce055e30e801704fa055c404c6590c5612cc1ef843f0c0a38ac83180c90c9e38b4097834a82af372c17289d702f6055c4048c60927f0ee450948fd86160fea404c1a9127d187671b861c8f8714f48b1461d802e1134097817b11fa198c404861d0fda0f7c82987ad856212cc174897700a235fc62f87c303521eb2404c17b089a20844048c6310c6257c8be89d691fb27244138aaa90431814407c4a30cb219c2398c2b912e918764318a8a802f005c4078300802f203c41080cd002e268430e82db12a61cc200bc80f11fa268416c8945002e0ab40be897c946b126c2984821901e20844a2880f088e060475d8586928b203c4a2830094673d9c0834a2d879234224a2c2ad128928362f589dd88da38924a2ca0d1a9e1cb4373880f13ba3b1c4a24a2786ce4184899401d803a37b250acb9f1e3a0a12506c80f144d268600b880f146923b62f58278901f203c4d082b3141a0ae466288ed145a0ac450a4a2d85b618d46aa898305821b7c40a914712512856160899691db0ae466288ec941b0acc4d0880f11d6054416d893b1dbe25e615c8978934b019c64e49a1802e0acc30f48e7858228da407c80f002e239c4d082b10566283430f8d4f0e5a1b9c15c89a4941b0acc745893a934b26948a3891a934b0b544c849a185662b1c0bd82b105d23b74236847f15b215fc127866d0c9a177a473cab1002e0acc47389a10572269a4d0c42f13e645743908df5134242ec4bc49a193e625d24bcc2b1132125de16889e092eb0b044e849258a7a36fa438c53d089236fa407c27d198a203c5668871101e353c39686e705723b1c159892490e32894407c2b3002e091430f82d912f224ea3eac6271f4d187e15c89a88c23378474b440b82fa0ba4015846d1cb1009e24d802680a710ac290805284fb0acc555419785b6100c20081651aca358a00ec2270815005e15c8017003a26920c9c5a11add00761568017032e187c791817d03021964258849d003a0bd470286730faa23f441090050c2217fc2b0827d141a064c2d18a148c3f005c2c3c2c1146515de2c3857685eb0af41608976832f005c0cb82f513ba289c7af88fc850b093c142828d051e04547f18fe90322023a0cbc61f032e005c248880f13ba20844388944901f005c0bd880f049e31dc11e8944901f10bc24884bb0e5a1b9c00b89dd1aa228b230fc017144d065e00b81968c3b090c11e880e8b7700a43a74575877e187a26fc49b1da5135612e84d284fb3a842ba8e4c832f0af44ba419387762a3a018c0311862027a00bc9a1089a18ac1f382b300523db456a84d5002e00240c6819109be16ec0c9864d0c3a09f42e78ad9049e065c1094ad9857a105a13ec4df07ce135430e8191031a002400b8ad90bbd064e0c8864f0b9a174413e819295b315f42bf80a517da105a0c9c191031a1b640c94ad593420acc0148f6d0b42004c2ce844d0c5609943278e01155509961588013089a18ac258853d0c9a376474283e315aa099256bc0af205509f6107827d04212b56007812d1f212876107911b042123ae15c88ea93432684275c2b309d62ac450e49c398d2270a566c2b113b52b2e16088fe958f0ae4408456b9b3615aa562c2c1145126864d082b30572268a561c2c1145d250e11e894293432684217849109761cb437382b3048a2aac8a18dca95570ae43334aa788f205c250ec2b105cd268615c82b3134127ce08c900693970b04411496f81760fba48ac52d0b9123de2ca83a091e70ae4476c2c111d9239e15c82c113951c1e1af80b10e0e103c7a046138bd61d0c30941c183822872345c595015e41220e0ca1f13fa)) (q (ReplayFast.packedGroup 6 0x218411f87f48e9f1d3c45c480d901a08f411f882e901b20341218954839f075c0e7434789660d1a28dc51b0b5d207e28984fb0a89077e809855913da077a25fc559097d205e0ff852283ab01ec1b381d48347075c0d1480b901620461e88a76840f1404103908e9017202c1e7883a901720fc1ea8836900f13fc7a447d5900a091c48647d3912e22a416a888e8f7b1ef444b47d1912e1efe16c88a88f7b0b4444747bb893a43d23d7d06514f60f2c540479f879620f23cec79d015602c4415479d900a02bc4834779919a230c1da88d48eef214c42a852910911d3e45b85ed11611ca6482856312211b76501801111e9195e00b8495092e294a32aca6f00222442323cb45120917e64fe8a030bda28122d5c017100a020c482425583ae09520ddc1bb194516761718af522b1143673786808223044401c44e3802e27da160c01713f50af62c9859714b50ae600b89fc8473090411c41b1802e1f120c3c0171409043e00b88f48117005c4cc402b802e281a00ec01713fd006650080178032061c08782ad002e167439686e70e42260c6aa91bd13b5006600c82ad021d006600b859d0e5a1b9c0c382d7057a1b7448b87211306059c05481511d5e00646aa810f0116201c497824f036200ac49a8ead1262447c16b82ef126e3e9400e8235846a333a015c0170b3a1cb437386dd011600ac2714187821e005c2ce872d0dce022c0c388fb1aa20ab44774187821e005c2ce872d0dce022c3cf879d11c639c471982cf15961eb4480410f802e022c475859d0e5a1b9c15c86dd1235005e3a78017021e00ac2fc82ad13b101b602681b0802f261408781510056005c036899b0cb21d3c7568faf05ae1f444a08a1b047a10cc3948a250a1a44a2036c985021e054415c82c1011600ac00b85ab0c8e3ab40368cd31f920b9c3e8818680db00ac00b82d702a201b44b081c10866195442e89328cab1ca44734647932a3d4449145ab92c63d444fa450d9f9216620bbc06706b1043e01588f90117022c0bb82d90b56005c2ce87250e3210dc7ce85eb0c46191c27287bb0e5a1b9c3908df50da21c5467a850d002e3c9432a865719ea163c179826d0c4619e484582210f5e0ab4174810f02f6277476e410f8ef21ddc08788168f5f272c3d78a168f77167439686e70e4237d400b862305720b6484582f319ea2674121858f0f5e2042370c50d0cae24a22d5c2d90b3a1cb43738e4482ef0af40bb428582421f220bbc08b0e9e0ab40bb4013802602ec34c417780561d3c370881f12e219e4174812f02f605dc026802b0176004c05b8edd158a284c4ee89d91282165c64a82850b551b863a780170c4600ac3708ead14360b644b88433213e090c6c590ed14491d3e015893a8dc300ac00b86f1145116ee82991aa81170af404540a38146127c4d9424b9f2a0852045c5bb0dc2022c3e9874f0f7a19642ce87250e32005c21b84170f7e1eec49589db2262092c2f583cf066e27523ddc59d0e5a1b9c6a882d112861eea3dfcff10bd6261c3df899f102d1f4e2ce872d0dce0ae448d8ec713211ef62ce872d0dce0b044ef8ec7128d1d3e3de82ad0e9d1ef63a7859d0e5a1b9c00b87d50fa619643de89db07b6092c49547bd8f7a1efc3d682cf228e24aa3e9c7d512f91d3e014874f0faa257a370c5bb12420ba44bb86e1104a05ec64146e18faa27822a0c11b0a8116ee37082ad0dc216ec4c246e180562764405802b002e265c4cd89710fa60b444cf8a251aa21b7c37086d10e3223a24cfc57f142a3fc2405c02b13b2202c00b802b1f160b4417986df0dc21b4438c8a2511d323a44a0480b901600ac4ec480b805625c44cb899b1fe23ab42f5802b002e0b4440586e30866286a4cdc02b1589265e03682b4903f00ac40f4985805628aa405c243047a202a4b2c57d0bb124a61108655021d1d4e3a9864691ff3b0479248238922125450546ab9a763df460841e99e2e1aac0f4402b9eb600aa371c6251b1500ae00b802b22061b8c01582c1196e208a015c2c100560ae415689a680570b0447f844702fa1b8c33c82e9218600aa371d0af05821b8c4114921857224a2473cf5113b51b8e12186e302a20b5c6e78eae8dc7248447382c111fe090c00b8433088e37ec4ef82d105e61b8437187190d4625945619173128d25966c48d6b142e25945074979878e26124b2c0af1cf924a615689a892433b9449048f39e9a33923ebc17b0fad19ee1db867a84930f5c1244869877635f217cc2f9194120560488d9e8fab431400b40cb8776032a3ddce73002d0c4e22083128b3b1cac00b406d8c7a01b22ccc59d0b32168400984e08ad316842b4847b1ae91ee67b785990b3a395c0098dd68f6f0f9c84647ad8cb23f2a3cdc5cf22bd1cc617c8f328df70b64871419580ae0652369c3b50df510ee24c843b042a083c186c077061918ce31c86328bf30b6c2fc4633884a18cc79640d181a22dda1a2c52908720d122b8c215041a15c40ea45f99c06217411087d482af15f42739030802f01b400b8a1f00da055a2c3c39d015e45d21a0c4af0c720d022a1c3c50b2e253a273c3651b6a0c1408f8f7486030d7c4bc42f5886a4572025c12f02f637e4025427d8ca239e20cbccd31f71055e1808ead0b0d022e15685ba80db005c0cb806d1dca022c15c89210c0e267a045c2f51fe221a2036c2b1032e) (ReplayFast.packedGroup 6 0xd2c1638a048233004c00b8a070c561f140a9844d091610bc18382b30cb23dbc4cc82650b1e04641ba8a01048e27e41ed84a309723bb43098726860f005c50289f3056626620a9c9b1089a004c00b87c51036281c15882b318c6274c49c8265035228044be8ce282431f14090881a820f1b0c60240eb82323dda009c4b30916005c3e2895f0026280c31180eb019a40e43918153060e27f423780a313f20f4404181070bd63f5a183c1530896005c0098a03091603ac81c872d0d4a1c8c6bc87c512be1f1c73f8999061227ec2378367060e27e41e88939047e411c23e80570bfe14ec6f3447d864a2a340548a21075d0c1e18e84a30bce0d842be859f060e289c4b5867488df005c0098a030916188c500904112710c26245854301d5054e00b80131406122c81c87250e32188c4fb86f31271041e22083f921ba045c17e8f3881d7005c00987c50cf2257c245881b02a604840bd8ead1406188c4fb87af1402041c4a24013802e257c00980eb13fa418c3028e2b05fa045c18489f71c1e37ac4fc4309802e19e44af80eb13fa38ac08b906305fa3ab44cc801309161cd41eb87231eaa0b0c4fc89690b12185a075c309089a122c00b842f1a9e1c843918df51af203ac159899902320fb417e89251402387433640eb8026005c4fb83d71a9e1c9c3a1872d0d4a0c244af82b3133204641618f051eee25a417e89f90bce13a450080811c52091c07543098026005c245854313f5004e00b87c50cf2054c1f3801282a727040a98017140627f43ed8998847308e470e4153889a27044d9812f0916005c3e3893713fa26640bd82b10232268c4e9846d08f211fc0a9804b024e00e4184891f02aa15ec4fb430988fa27ec23789f706123f1c4fc446f9eee416c4fc872108de1bf46fa8f351401270e2938e4e827704bc0bd813a93830acc4d9812f0916005c3e3893713fa05ec08e89f7128a02ec0b8846d08f211fc0aa89f9141a09e24d9c017140e257e4d88017140a280c00b82c7133210dc73d895e8147466c0514945940627dc87489fa8027005c009893713fa0ac44a240bd889a14f46f3806500be007c05e83691e41150e057854293630acc00b91a1140919b615889d28c2f12847158605056219b423f814508b5099622687b90c56395c132864e8a1f093c6f9439983263c9c054823b1d910bee1cc8e6d0d05028e2258157093e0c1470782fb0726185c88a80a2878b0f1411f80af1f19113e227850e82433b2c08f80671f5a04bc0bd9053088237e4090483d8c4a3f42090c7d7134e0a9441e411d80ce3b2c225812f02f637e4090811d055a26c2074c247015e03a24d8c83d134d26a654f8214934f007c6d68054934b12dc1ea852d19ad268e0bd845a923f02ec70a483d896601345538050904346e461747ed860a0d5a09ac6db0d9a31e2084c59f0b360422083c7ed084e04d408347ed817637e451947af87aa14a478546838c4e0b7c341477d8afe026441e460d802e24e221fc43f0c1a1fb2125cda1049515ee7bb89f88027004c3be44e7802e0b2450244cf899e06742bd8ffc857b16c415e42fb85f6139a0abcfc502ad1a664108df0876b1a645c843ab8f5e0ed20bbc0cd075502762258176801b003404e43158c1e0c522b3cead0acd201e1c6880681cf091c07342658a660992273c31309cd055e189815690433f144f14421849e10823dbc17b1d650ff61b687b687330b7c4104349849e247a11cce6d047105561b09011069205540a98399003d0c5618a83fc932f0ab44cb89d29343261c4e9497d92fa0f544fb497d87860f3c4fd8e2f13f1244e32c897c88130b6c204489393d6005c449485990b2005c489499f8fb2225a4cec0f70bb52146485801710a1102636f8409130637d422a84532171266e539801711c1006600c88a2932f262c47a4995824a11044d78e1305fa3e044fc49918046325a47ec43d11f926163128f36882702c4209497da0963ba24bbcde3062e177a380c0170e0125c677884450a7a052c6f340d181a22dca4b1c01713f125866c981c092bf0ab44e94701954627e2209c323087212ac095862508261c02469c8d3002e29724aac911002e215a30ec5930c3924c65278930928f005c4e94943802e22624a0c017114d243677f8efd13dd1f86247890c8f231f8400b87909277242400b884e926f246c40d48499206005c424493586c23ec2499c15111e90af615e90ee9263281c5ee908511e124be00b88a49257005c4224929802e22a23dfc0170f7d248e00b887a9243005c44d491b802e1fca1b2c365012628d2486c493141523ee00b888e91bf237c1d948f99062290c1e68a5091df22bc3fa83bb1159237e1d8841908d2130a468c8df0b2e2342475c2011b3923a6280820b0b19239e42e8a4c8c93155410085010c91217642e83c9076e28ea212c419084a4172471c3bb07a22962432c8650f2522d60768f68876b29f453f8a85076a2a220bac19105d205d23d7ca750f5d219600b87e48d0b04d47b3432b875a1a141958fa090bb28fc1da8a58813b000c04e485580ee07fc7de482f8cb240123ffc7ff002e20ba429c03521f520fe419805914891a4e2358692907b37c423d81c69077255400b886487570f641d541ad87be06b241bc65b1c46421a412d16f116917a60c68e1f0bf60a042f447f1904a090c11e87f0904b))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc76b85150c7210ac197802d09ba136c25086690016201c03a8e6107ed002e004804105620f7c22081331dae145431c842b065e00b43348567094201f4005872f09a901f62b384a107be15f46b08bed201a134c20b88770eae21d2016c567099a12841fc802d023e051c716825d122e01f41c6871b09a501f626e84db1c0e1f3c2f3404588e219ca020c04109ae3ff475684a108dd010675684a108de16240048133088212841ef804104060114016807d1da9011602085890afe18e426e84db001204cc22084a107be19a402280751dae10ac49e832f023e023c6a5404584062cc4590907d04362da2020c5890afe0024250820d008219a4005907d0b120834020857f008901062c48133088212841ef83f9005a010403eced708e219c2022c44107be04cc1a080091d5a12843348ebf0016108c5988b6916b22c3456085b9075603740228aeb02b209ec443404588820fcc4c687fe801711041ef8133068201fc31c84dd09b63b5c2158481127a0cbc03e8e60801304cc2208ead09420f7c0918313008a40248138e2b059603540048341023a3fa475f83ab00150476004813307be110430b8639085614742508123062a0b2c71580450a2204743d58256823b04cc22080d51d5a12848138123059638ac75a804506260604127855d0017330408e827b188500260048123062a0fe42fe800b0596128423e40d587be3ab422081330942409c09183150c2e0a9c71580450a22369c06a816d832a2f2a06ac3df088204cc002800900160c4c2509009204e048c18a83f90bfa0b2c1b58e2b008a185c2888eb51b4e001c75685a302fa05ec06a897b0afe3fa4109823b054e05b422780170f7e16b43bc82f3170a165c4688e8f119d05b625083df0cbe18cc240816d0555113e22788e68b4712840998eb51fee157622081330012002c18984a12012409c091831507f217f41658eb5008a06044a484a107be0eac1a0847c86d70dac2708d530aba084a165cee50012002c1898123062a0fe42d18e2b094201141ef81330882185c28890272012369c0038ead1b2e0b2a2d1c5fd0942196431b86870b32168c2d48672859730d416586a50dd51ae620b891710e621bc43b88790d7221b2375c85b110a2234440888910fe1ae624383c9206d1a9600b82c3123a26b4043866d96e62fcc0e28c148c2f048c1fc85eb1c5612842209027201201141898617161a2b040f8866c8c2f12bc256869b0afe185a34dc471094219ca336c4af096212b420b869b10de21dc43c8873090e188c7eb461787562d621b5c4d706820daa309c8bb05c6211a2dad05503b216d20f3c61303ce07cc63a4613989607b462a44f983ee347a011c02309f115c62b888a88bcf381c6e386d8823b151c08e86eb1a8115ee8878bde83eb316c64b81f517d115c617188448a87228c1e7889a89db090448a44e98f9a1ae206ac0d5101620e43cf884088ff12847ab447d92d64092237c4411b4a409c87d802c887f188c21b8f0b08a63af20bbc4ed1f450356408817714fe0f3454240d1815208e2067c0cf01aa03421e2cb6b169e0fa4574439993060b8c72491b280a72c9c592805286eb164c7148e871e7d0d1e0d48e1d05be40f4872876e84730b7c2c9823885ef35b4800428388ee25ac28e8346849700140cd80950ae10106020824a83770bdc1418c7d03750ca621987dc8613110c865430797aa2f1c1f48b7a85ef0a0c5cb81b517450a0e5db8c7d1965099644588891d9a22320a9c05118bd04861e183db0ff504761418927139a14b44df41198b0230cc21f85df0d820c147c7406b801e01aa074c6250651004e00b80e9023a004c50381190f8e1f14090897b1409048600b91a08233005c08e8ead13661f1409280e9023204bc2598a03140a10dc8b587250e3204844fd82ad13a624e43e38f73130e27dc2f583250ebe0d9c47e8e4c8243046400b8a03023a3ab4502848b01d226cc090916b0e4a1c6439186f9086e26542f582648243048440d89f7055a05ec3b089d313f620f449c411d82320bdc08e81531d72005c50189fd13a626144cc4153823a0464009801714e229a44da89ba823b03a417b81531d86005c3e2811d0232280c21b848b0f8e27f44fc83d101060c1c4fd8ea907323adc4fb88ed0cdd0c1e041801709160f1449c411d81d20bdc00b8013140e3b0c3e287c713fa206c4fc817b023a27dc8888c8a85ef005c08c8a03140a45ac392871913fa27cc4cc84370bf2099615689a081d3054c08c80171406280421b826510360f6c49687230e4a1c6418483df088203a417b89f7064a0c1c4dc899913a6467c4c38a050bd60fe486e8e0f022e0bf47aa89f885ef005c0a98a0104ca206c1238119140624b439387430e4a1c644b9858f0d1a274c3128e3081d30c2400b8a010232280c0a98265103627ec4bc89f70882005c49687270e861cb435287210dfa0f6c1238595015e03a417b83a70b92015c4fc83210a4e1fb2184c0170232280c500815304ca206c49687231af227f473f89990e4a1c6421b83079402280c156830684cb046400b8a03086e1f1c3e2848b12fa12e4392871904ca1f5c172830793a645cc49c42658916046400b8a03086e25f425c87250e321c8c6bc87c70f8a27f473f8999023a0ab44fb89d31ee624e20a9c013005504660098017140e04644fe82b31332) (q (ReplayFast.packedGroup 6 0x1f7600b8bd3057e234c2cb88e08fb70d5441088af115622ec2cb8bd28f6f063405b857f0166007c02187370f6e0e523ebc5cf0c851ede059875f0c850a463db8896822b0a4414381148f8f063400f857f0f8d1f3e23d846b00761f1e02183928f8b0a2c14081148f6f0afc45343f3a3521632106c623086e28220ebc1d707e5065610681948bcf075c2f345318a620652125c24b03291ece7f5819485530aa40ca4185830a065208cc11903291eb64d481948a1f143c0ca44cf899e065209ac1d702691df63be819486cb0d940ca47ab83ae423a3d4c82f03291e7e0eb8dc0887710ec0ca45778aee06523cbca3503291e5650e81948f17075c860469583ae1a52006c1d700190d261a481948d97075c365450b83ae142a3bcd0cd0329108621081948ec3075c84b475f83ae368a0cfc1d7033d14ee29d81948eaf075c64847379866065239ac1d712fd162e0eb858a8e5f075c771471b9d560652379cd3f0329156e0eb855a8ddf075c7f346eb990a065236cd12303291b360eb871a811f023c0ca46bf83ae370a35ecff103291ae60eb90908d4b075c84a446588ca065234dc1d721311a260eb8d768cef41640ca466983ae40ea0e8c1d703a1197e0eb90a68a47075c291463983ae3662319c1d71b05082e10581948337066c0ca41ff83fe0652102c2050329026e04d8194840308040ca41f983f206520fec1fd032907ee0fd81948c53075c6ac409381260652128c1d704a1094e0eb8252849f093c0ca45818b0206522c6c1d70b1902960eb80a4842b08540ca45858b0a06520cec19d0329025604a8194866f0cdc0ca45898b12065204cc09903290576095815c8c2f3f7c00f460d963e07640ee8af68c1307b460945fd975a07845b945fb8bfa17ec68d45fd83b207b468045fb83c633b223fc559089d0836106847e8507083414142a9841a0aa205fc20d017d17a610689a6817b083405e4109841a04220aac20d02a9170610688368657083419545bb841a18a20bac20d02e916e610685e88b53083481945a3841a18ca025c20d009515de10685768aff08343e74567841a385a2aec20d1c3d0a8610682a08a8f08343d6453b841a4062290c20d0f6d1476106897a8a3308347804515841a19da279c20d0a7513be10690ea811f083404744e1841a408a26dc20d1afd1366106896a89af08342fd44d5841a3932269c20d1c3111f61068d5a889f0834270401f841a007a20bc41719860774680441783e6078c654441183a62ea21fbcd1b03ee3002162c2c5056e22e21f9cd9503690eae482801710950e0600b82c710650dae5948e6b15b50d3e60c87b318190d161028d9c86270c4c5f981f719910c4e0f98312862b0c540fa434198b607746384315a04215ea189c1f1182d0c462bf81948607005c3cb42d9802e1e1a165c4ef03290aae0c8818d07022fb40ca420f841e1b640ca429f88d64052135c20d03223eea12ccf290e161292109c24512e5084616786890c6e0bc2106c78b002e1f1a104cfb50329080e19c8bbe83b707cc65941c38c1208440ca411d823a33c40f18d1e836b084c5f58194836306c416b8a948363240416c88f4833330fc62d419590d6005c4b4413b847e0a7a091c4111ba5047e3d48d65197904760ec81ed1a09046e08d8cc903c632b208dc1dd03e6341203ac07501ab06c43c340c98c1a217a03fca4d002e231a03ec017118901d632c86371d4244ac22080090192128433986bd1f310116250860f02360c442844041925e280a017c7e500261e32005c7e7002e1e52004c00b00120c9c26c84db09ae137429d809d07be11040998ed7096212cc1768a9715dd002e1ef84410266002476b8471094219c402083df088204cc0048ed70666002c26e84d91d5a12841f3804504d60fcc5a8846f161a2cfc01784f306061bbc35f819903ae076c6a68258808b0f7c22081331dae36d4575846f03b62c34104827b1582056443d404187be110409980090d363b5a004c0090016094409983df088218e4005800904ae1194215851d0a2a1eaa016c017002627fa004cead0882002c0168e2b00820024250893d07ee01147c38074808b1a4c339404181fa03ec748402d9d5a128409984dd09b6002422083df023e01140168040808b18e44dc851d1d4100b6022800b005a01d62c4825280a70b0c15b8896805b01142508f7f08820f7c09983411d5a0eac5ac802c808b12847bf82b1023e3ab423784dd09b6002c4bd824f008a15f435c8053161a07c40ee8ac103a62c82029c11f008a128426d84dd12f615f4756802d82660f7c220863908560cbc290811f0b820bb4397802c808b136c26e897b001204cc2208ead09420f7c020c673173e11c409d852105da1702016c4dd09b605ec6fc85ba801701042b38639026611041ef800b0a4214641528a9715fe014c8518b430386245a005c2b10082159c22084a100160114016807515262c140a3834f07ed01d625080410ace002c39b8044805b159c85284a115262c14397857d0a8d002e15880410ace18e40048133088212841ef8ed70a2a10ac190851d065e00b42f5800b00ea381c20b891704ba015c0a3872f07ee259417e887710da21d48b48d87068901d6005804105620f7c22081331dae145431c842b0a3a159c25086cd0bae1b6448c8917198e34740da8ce68017002402083df0882) (ReplayFast.packedGroup 6 0x240c32383cd05620bbc47882df1a4e3df460341c987ce02840b080951b1202ac17181c9116e22ac1e682ff05620bbc6128d2721b60c620e4c2e30156020c0b386b30df235e427183cd05fe0dec24641619eb602546c4895514de22e45398a53106625c404180ab05c60ac452282ef02770f346128bb9180d028603d8f5b009e02546c480a112aa22e45398a531066054482286b50dd20444522875912b104460a590d88143111c02780951b12028450340b990b220d40558a55026604fc09882ef13e243646e682dd03be3092050c0a111ea194c31185ed07ce1f84219895313123c54384845f02a2103c1f588ad02c20bf46df88aa8143194c2548829100a1fd4893815121f101ee7ad80951b123bc46c9807b106a20cc402881d10620b8c766407b9b263d6c04a8d8900f60284458890914d226f453340a19eb60254502807b012a36240508905115a26f452a40a180f6111c26184691de202546c488f50bda10cc05088bb0c263b32050c15101061ab41fe811703aa29046e68f2080f73bc4020404f809e174428b8f4500f611a42fa404f9eb6362402780a1017201ec86d87ad0a4a074205cc0b902220eba05ccf5b009e028405c87ad000a085480085170b1e0c9401e843b012a362406d8201046e04ec52a8a4714d2256c05582ff00b22dd209dc095009e3d6c05080b9087608543d6803d064a362428b858f000a400406d8201046e07240fe88b10276254211bc9051206191c47283cd047e34320fecd89012a013c7ad80a1017210ec19285170b1e1eb40028215200200f406d8201039207f4455813b129507f66c48095009e3d6c05080b908760c9428b858f0f5a001410a9001007a036c1008237115a1fc40fe42378652194c04a8079058e08dc4f782b3132508de15682b1136d080641a88050fea194c03c82c710320ab440941d59156075452141df91f20f34455884903ab26f452340db948a294c80f883312b220fc5e140b99b12149428b40a18aba1602027c04f0322028401a8b89056602e46b9881e817335bc03582f8814302847ad80951b12033c4148835106620143fa84a90ca6054405c82b31062449c3b6836f1dca207205cc833058e204a027c07b009d025606d849300f6025405c804f8182013c0ea41d18bea04462348f44812b025406d807b09360d843cb875f1da502e60e8824f022202e477280db03be363c789846b0a72064429982011bc6025410a85db0ab211fc2dc801706e2232c15d888084030c4437585c10bb5077e04a81df098211a4830854519ba178410a41df81b610640eacf2b1d45074606d86390d9610640e880f70991074606d807b03a1044606d807b02221a243af85d48223093c08882010bbd044612780950f66036a05cc1d501b5025606d80950172036c03d849306c2404c72940b981de02643448ef6812b036c249807b131e02e432f80948173036c249807b131e03bc6c98ef31de202e46d88f4b1b12420400b826b088e04b40a791390222186462c82651105036e06d8639219e0ec206dcd891252362424990810cd20c940ef801703920d9406d8ee50a2e163c67a876d0ee235e4362823710ae0eac42784a5109108de7728017046e42bc40087f90fee129440e40db9b12124c84080db125d0d961f783650b59036e28b858f0cd20c9406d8ef103be124c6c48ee50fde25dc00b81810fe2137c31487f9103a39a43fb462992ee005c31488cb118246041e68d0c89bf21644668803118607f605583cd1841036e33483250926362412781fd03f6137c4f687bf05da0ec42d68ee5000a30c418c80da8cd327b41d741df9b123afc28b84190b3e077a249c4931d7e10647958ea3075e11ec31c86ea8927124c0be8ef08c53194c121867e8927010420e893712821bc46c4892882c310e431186530952124c1ee84a50e1237d438b871302c23bfa2c0ce070bce1b0c01e896c8abb155427a858c81b734cc6958bc101b6302228bc3b3076210647db41ef97d2325c0f78c7688ff144c23f405380a6022a273c9eb0026224226dc82d00261fd21ffc9830e421adc38190ff07fe3bba1e8ca0b103a0f441dd8a86880b005c4318a60872b32b46658229194509de69c8cbb04ee348a1c7c4a708090d262d883cf078601f41a4436386c629641e3882c86c70f6c1e1882a8693145c1e18a48865f23c44238985121d0c1670d847b12e9022e045887a80ab146402a801e852305ec26d41ad85a227fa08cc62913fd007600e88a080971134025410587aa0f0c45f40b7865e0412059c0b7049e1cdc6d280b302321a9a082c55d035902ce05b8099049e1cdc0598105060a0d2205bc10b052215f405980b709461bb40d1829f21cd0a46251857d0dda0e5414f90930ce9042e2738290816f00ec01a8104816702cc05b85810ebe0d8c08580f7071e190a085c363016e0e241c7856f0b021404251846b01761edc3d5803f0216174c2e78668816f02dc34380ef0dda0e52343c0b70dda02dc1ca80f10bb61a242da40b7816602dc0c687370086007c3e28da486c71a1c00387b70f8e093c0c2809906c63a8c0e147c78d0e001c3db86ed03460e5427d80f10bbd1ede28081a30b011a1e05d80b3016e063400f857f0f8e00fc02180350f9e0d8c39b83950ebe15f43eb87b70ba603dc334c7db0cd21a1a3edc3550fb6005c3ee82bf1181))) (q (ReplayFast.packedGroup 6 0x37bc3b98e0b0d2109f621a80c311460f540ab87f31152189c14a87d31fba3cbc2c78591108a25bc44e40c382ae1fcc4548627052a1f4c3c38357114e3534061889882af127c44b88a9052a1f4c3c3826104fa229421b87150e22229c4c381570afa17ac214427d912e22a413e88a70576209c045427d912e09843c3860504fa055a168c8a3112e182c6a7426191460f6c44b824d05a209842008437085e010444f83630dbe1b946fa8e0b1ac629ac454834b114d0d8e179889684c3225c168826086af1df4756805282af37bc3b98e0b002e26ac0ab8898868b24cc44b405588320152198c1a911210b360f581ed182d07fe1dd81fe8243048400b83628517142c0e1421d867a35020c2c2cf0d1e0bc2070c0e10309086e2a884d4823f0b8c08f421986621a020ffc495010621a406581170dee23ca0fec08b0e6a07f20efc5e503be002430d41a3834607cc0ee8baa8397307c0698be8837f23bc26d801311c601fa0deccc103e230420dbc47b20c2134a070c0e119b606dc5df40e1838a03820c2ccb9193606fc5c640df88d2157a06bc1f1157d02966638ca3037e2e5a047c4c901fa1b0a046c07701490096146802481131c0c1d4406f858e225a02ec0fd04a9009623b84670a0a0f1a000c21900ba1bb4145828d00ba010c0ff83df1ed6063423a846700021edc298818521c201bc3328b55126e037c06b808919de2b42000c05d05160a340ff83df1ed60634000831f01324384012806f96a624dc06f80d7154233bc5674025804a19945aa40258b7a2032000c28b051a0a0410e81ff07be01747b5836d078a19940008adb165a2abc591802511d6056458f806f011a0b340e5400185160a3410e83c503fe199402e83df1ed606341f18001157223ac2bb8b1f04362aec289851f156e2ab404781bd10750a2e6d2805c843b017402183df07ca0a2c093421980ba0f7c7b5847508ce08741a2839683ff07fc02e80431c7107fe02e83df1ed611dc3768337030f061c453408f800216fc55a405d87820a2c02e40898cca2a9202ec3c1051a107c20a8353011e017404481ff163e2cbc0c68cef0725023e0448391083e105476c820506ae03ec361405d81120e44047836b04320174361421988ee0f7c233820b0cea2cb4332837680bb06341f2841f082a0d4c1a886b900b9023e04481ff163e076404741ff872236c2047c089031a07fc1f38cef163e0864569405d80ba023a1f3c41f082a0d4a044c41f082a02241a943c5957a0004597437791b2005c53340898782022410383c507ce0dac1bb800115790f9e1ef889e878b0f04044820707be0fac15c837786d600041f34089872211dc1ef84670cea0ddc00b83eb078a19945338a5301120f9a1e2cab902b22b8a1bbc39108ee119c33a83df078a282c46c8b6307d20ddc3328b4c87d3199455e43e795520fa455943c187820f9a1f5cae702b22af21f3c415083e0d5c36a83e708ee119c728867107d50fbe120882487d739448a683df157e0f14574815911610f9e01d841f082a0f0478343c78ce635ea1e0c41f082a2e241a8439384322b421c8c475083e119c20a839107260d4c1a886b904150e065858b0d090104861c08121078e233a1c0c1210ff90dfe62981f117cd0dee62881f3191d0de61bc81e303e6329a1bcccfd03ba32fa0d1cb8703c62e4a01fc501007e068a1b8d10d18d62f9c0ee8e6318a50dbe1898761023507360f18c16814f18e42ad80a703990d96491887c834f1d7c00281a6865713e4602432996fe07745be430d90e214f42248de7006e18b434c91c085df0b8c177430b879a1aaa17cc2fd1e1d0bbe4a987212072115422988fe85ab0b543da42c5992e07cc62d414392ea11ec2d08731075a10940a1426ba2d6378476242658e7e1d1c37e8e0b11ee114425b424b890e3f5211bc24f049508561e0841284033fec10741fd85860b12022c5830089077e06a84e083ab0edc29782ff086e403a0e8c6590f723db4315864f0b9a19ba0e4c4991275058626885b882870cac2d4413f8776309a08fc0b10b2e047a09dd0af1235044670382148173266c05c88ba81c306e45ce40b9802e0b1c4dd40a197aa19945e8407b915a0b1c529404f95622a8c04a8d891eb60284088804f116224245348a9b14cd013e04a8897012a23d404a881b1eb6195c2238499061a362404a8111027618f4027808301560384539807b03be2f6486d82c7127a04944dd407b9b120254027807b022218f47ad8a7301720f7c22384ad032243646df830b1d3e400c02f84f712b6168c6e68bd7035227c2070c0ab010605443118953208a2624171869d0d521bdc35d8e650eea045c792868119ca11742c782fd06fe0de42b083cd0bae291411d80e0827724144568a5314aa26f441441118142025409d811114a23604505413b916e36044584111809e01ec0508111012a362409f8ee505622424534881d147a0bbc17180ab010604ea09fca711062243c47c808302a202ac1718d91047e255a088c447012a36240c890d912e236fc09f814300be29946db8dcd061643cc6b785a30bc61ac2050c07b009e04440508161012a072452888ad058e0acc4d641c9814202546c481c910b222ec41a8a71148e0544041876b056626ea0e4c0a11eb602540e487f510620e041598812839302841f380951b120724423890f0b56) (q (ReplayFast.packedGroup 6 0x189432c8787223e02ec4518fed0f5e11b423c848702aa226a13fc17f1e45084e09c8212849300344574213940a225c0098e8b003904e609c8213126e007427580410492225c137817d04fe2a8c6c489f913f6364c04186d313f909fe223817d04de10e450083d90a52389c6fd89f9048e274c2b18e9a849304e400e8dfb027200742758041002e09bc447862502fa2a8c44d8d931cce227a11bc6e71d89089e02c80c8842704e4857801c827309bc0098435091204e444b88a3003612dc29487250e4e1c643a18eb1111e1a342c782128273004c44b801b002e0aec1b28139044e1fcc12a917a844f005c331876505760d9415f8237052104e600b826f003604e426682bb06ca0afc172888f0c4a09543f982370842092209cc26f00360a0c00b82bb06ca0afc11382e5111e04e431287f3046e093c21084cf0493226c18d83c91cce456c44f85eb135d089e331826f00360a0c3b2801705760d9415f84890492227482d87210e5a1bf4373827f02721fcc1278421099e226c26983011e86089c762888e8493198c3b2801705760d9415f81390fe608dc05d83b48273005c2448255111e04e4054824901910a0e15f80170b1e168413fc48904de22741de832320b61c8437e8f631dea226c05784210fe5006e0208229002e228c00d827f04de0a0c122801705b6165444e401b8036010413f826f0ad20b14275856905a2163c11d8017003a228c16dc489134a0322168c0bb1eda11ec1d842c5858a005c1838d18858b010413784eb0553005c80e801c8037010415880411236005c275801d0452006a13fc27f05070104275801c84ff0104114801712820d2c885889f05a2223a13dc2af03a109be4a189f684d7127487a86d9032e0f12084c24f062204242ed4255848609aa091c123213908a615981d0820f188c7334085819a0db41288085020d078602c81df977609c45bd41dd9b2e30d20e8c0d5089a074403741b983ba09bc13d81b9189a0a2461641dd988e09bc13d8c5d051230a20edc2db08120bca0c4c8ad002601fa098c0fd058904b651c83cf07aa0f1a093c2db05e64354204812b1125048632186cd0599046613c827f1eed04164338054818b156c0e984cb0d85015606280552209031602a8d1e81831b0c18940b78d4a0b32038c6cd0c8501760ab8bb480ab07b40ed404599fe0784608400f8946136400785ff0ce1003e26c847d0995002e04d82b30015003600b801314b1002e00786db008a017405b800f001a002c1818055209e0e3407d80fd06aa3fcc43283a900220f543d180130f1d015600680b722310036022805d0b0602dc587800f001a00847f9400d823201048278071071a025c04880fb01e203f41d480110182228c006904d1b7a211428c86850bd2015429f400d8a4e0d543bb8685020a00342bf40c1802e004c36e409381fa442202ec0b7041e06d4007805d012502de007857d0235007e096801e81370114045800f0236413c36d857d01e203f41c383a900323fcc15b82c311660f541e188ab1e4222ba022c045001e046c2be825481274424007407183ba2c7a022c6db001d008607e904e80370984447400f8b121ea4010800f06da0114331801b0362007400987d0808b162425181b5013213147fb8e588037310465d8cf3003634da010caa30b1206d41078021008a026412b404581aa1a62010c4a30b1219cc32e866f0f5206d404d80930042146c2d782ed099a1374141829f07e2112c7bd402189461624339865b0cba003c0da809906da0a7c5cc8045024200642ea9089072a008461c8d071a0a09ec2a5402180e23524622854d004101c62a78229186e33a4010c27b004101163318cff1982350c621801b8ad630f2007c589036a003c038801b01aa0aa404d81270c0a02dc19b401b80e216240da800f0136049c220804500360e4415a81df1be102de32e8471024e11040228131016e136200dc589003606d2038c589051e19ba00dc09904ae083a007caa30f52003c2c481b5012602641b6866300e2006c06281450d09006e2c481b50132083c00d869904ad01c60c180c105da06c46338c4f190230742a6807103110ff6326866e86070c0c3f443ef9a06078460a43eb87d20fac19d8bad03b22eda1f5cd1303b233e21f4cd1903b233fa1f3c13b103506b63de8017002606b427343e5859a205c08e43db916a012412f81b4878f005c45e43c59d861b0c15582c30a2a022a1e0c3e30c1a06442aa844e83bb077458543a99982077467f43978236148c189406f8cce4534037439381f63b643768354869f415c7a341cd839a34140fb8bfa839b07840e641498292051c1ac4307803209141c941a181f6094206cc1a1060e03641a74275967a2c2c13a8ae887270fbc43043918b1219ba037c06f14090dde20d8f8486571b3482740a583e20292166c2cd06550dae0cb866e86c7129c896835f08c50d5e498802d0fa5080e1018bcb1a4e0cf4696420384062ef419f8d2884070cec10142d583d62dc20abc1ed03ee2db2061c6d70186226c243889711520a543e987850f120d940ab827d856601020abc627086e393c3889039130e0b5427287211bea19f437086808187030c44f842f1152189c14a87d302ae353c8058721114e37d433e86511be1055e06182d1113d030e45481570fe6030c45188970f0e353444c827d08a6) (ReplayFast.packedGroup 6 0x149c2b2867680d30094024803500d218e409c4069875a0ec420c84c301ee03bc08840499dca00d401281b5154601247be803d064a0c2202cc3e7044e09ba024c0591eb6012202cc069224209bc01a8025036a083c551866300b20de40d1808f067e11145f0841680b301a4890826f006a009410781b51546093c1f38a91019201640398f1308d241840d7864d0cc617540b6859b079a1e4426b808b057601ea039c0c90cc609bc0208be1179d01a6890826f006a0094107866f0092028402f824f044e0f9a02fc035004a0dba024d121006a00940da8081041e2a8c02480db0126093a024c26f1546005c09d88cb23020c2a01ac02515463d1424e84991ed6017c1378035215e0f9c0648e8d00b2012405088cb002e036a024caa31e8a017c13790af07ce00d401280c91d1a11a4830849d031a362402485d500de258c2cd84d7115a232446686f11195012602480251e8a126402f826f006a42bc03483a3093a0a1c28283e7019201642349061031a17442a280df09ae077c0454069809242bc0ca4049a15e0f9c01a8073004a033c33081c2806b3d142348049075e0cb401a4049809200d601a805f215e01a202fc07315463d1424c8f6b08d2009419284431e423e0c1a885d100bd01ce5518f4509323dac23480731e422a0c8904073a15e3d14551803b08d21b0c04f820500e60ec41d7859b0832109c7a2846920c212742358467031a009425685df09f6113c03781610a2101ae20e8d930a92004413783ab10b2255412c893a80cb1c2c794405fa026070a012cf45004a173423490610d4213d402f82b30a89017e7a2849d00dd00966c48aa3004a43641378ee5062e017c2e7851700d60534032820280d7132472c841906e5017e01285dd00d6035c23480a700be41bc15281b2814f035c24e846b004a029c03585dd0b3e15445518ee51b121404474844f0b1a0bb4174806f083a098c0cd811507ce02fc06740d780d6362417680d71cb201ac0128aa3083a05bc1f380cf0d86082a06bc02500d6017c6c482a505d1029e0c7818d00bd01ae551802521b23b9418b826f04063624032cab10361017e12e80c8809703b407c88de808f1b3418840338c4617b42478653172a3cfa012c14b22f1001e0238007059a001c012820f0a46176a012c00707ca176a003c6ed000e00f402381310049001e023800708e611e42368032808f0e342b786ed039e413a019c0a70399001e01986ed000e011c31c8b0f06260e241c180d70701011e003904e80671bb4003904f000e1b34349400787160e340038033102a1bb402380fd0c664422023c633041d00ce376838d007a179c1c6803d004b0d3408d4007871a001c1b783df00021a9a003c38507162c3c240400380060c441048007089a0744019804707fa0ac40128da50fc50096064808b062219bc2328267004a0d6c153814904e900ce188820901aa001c064866f03a2022c42981b5006614f418682b100be019412f8b15029605d417490810372313a019c3110cde08244298032808f09bc188820903a20ff41588007008e36943df82e90405011e18882b1036a1c7418882b107fa08240e880c9000e00963df82e901c1000e188866f0c06082406a84650005001e188866f0c06082406a846500d6000e109824f021204441d181a510a6000c003804b2142040433780250c960ff40a080470bad01ae7ad82091036032422683110cde022c23281e1027a09bc02c803300d60ff4158826704ea01445cd8b8b04e22de2035c1e1062204f401980c90412206c13780590cde18142fb808b0b6e0ff4158814504d206ac5cd8b7c80670c443378605041201ac01983110412022c33782b102961c7c0cc413d8412206c06483110cde022c06a8b9f0a7a0c34158813d162a0f6c0df814b0f3a06e460d413d81aa0c3440d80c9056218140458243051216dc1f081ab173604f40a281710f3a306a121c44d037e060c0a782a303310786104881b062219bc30183a3034a214c1fe81e11b4a3ea40df81830f910786188866f074608244298603034a001c158871f0192206c04581e104dd085610a82b30115085629e844901aa18b410a857d0ada15e42dd83270d920d6210ac26d042614f42ea8735072d084e188850e837f0ac4017830d049202bc06682a103f2165c27382df01920bec81586510d8e37c434b8189037e3ffa0ffc7a520cd07e645d801314d90756033826e832b09440fc416385822272065c61f088e032c39d411f80120652071c1930035022608f84610111028e6a680a2816b054424580b502c6100c2078fc309710226058811f22b2167422e86b7081a0222031c43d00c63cc2065c443064a018c1a9830f1bce11a43a68f82815b0ef41374029803623d406590af07ce2a8c44b84eb04de054410981ff14a208544f28637015a0ab401440cb9b12225c00d826f215e07544fd83e71546208c0658a0b044e038a065c3e71546032c4fc41d59b122a8c27581d4842736244fd41d58f42243c48285ab120e242413586d31221032e04180cb05fe1bdc382415581aa147209cc24f0bb5006e1098017027209bc453801b126e3a2c00e8243002e0f5c2d9872d0dce3b1475c888e803705ec109801b04de04e400b88a704fe00743c38155113a09944518ec30a3a226c44f81d501910996294824504ca1ec20aaceb9111e)))) (q (q (ReplayFast.packedGroup 6 0xf40468378810f2ff40f68c0a8023017c0af826f030e001c17a872113061bf40088087004a22ec05883bd06460e9c0b38225045a08cc6108ceb05323342043c187045201040b185b101620c0463289d30092225a008c18704de017c17a87211306225c4c580110082021c5e48142810f09bc17a87211306262c15889f08023017c5038011000e026c88e80ef0556021a04dc5a1112e061c13782f50e42260c0af847b013602a40c2816681370d842d08897030e09bc17a8723000e0ecc20c835d08d21be40c3848904de27e44f682c907923c7c38d82b90f0201ba02fc99f030d011e02f80408073060449b4003807202cc1fe85d7008e031400186071ff21e5201cc0c50006011c303808b0c0a001c0fd82050136005401c81dc818b02cc0238607019e001c06281cd033e0c4a062c50b018a046a067c1050a160b32059c0470c0e0c4406780b3020a069c32140b381660c42067c3111cc6219c059c00704a1011e33783110afa011c36180470cde0c44128866f0622041432182b3034d011e3378311000e04147318643008e19ba052c44b04dd021e00385a1202e35d42ed84f5036d014e156806e8047210c00b88f080430cfc19c8bc503c62e92003c023000e00840e882b48043001c043801700a642bc0118021016602943c9878305361dfa052d0af010e005c029800702aa02cc0528fc904760dac2a385eb0bfe0b3c2cc8ea10c42362a052c4370866235a003c087049e42bc01182b70116001c00b823b014a224c46d913b04f9029600b823b0566010414d81271129001e01080872102008c1758017049e014c00390af0192214442183ab10b2351c0d4884d00da337a043c02111ea093c011805301920294161808b010e274c7ae80b3808203540cb8bcc810f021c16e80b2810f008c01082eb049e0294029800713ca27c404382e3190603f460440b38256093c05282c30116054406481650d6a38841598e75008102961278053000e42bc01180c9004222cc3c68331112222b416e80a505d622ec6b380b3008202c43168215115e22c4137911100da0bfc66c40b39ace3e5c0208983042a1c8409b826e814b008c44882dd0f1a014c064865906d602943dc804102ba39d2052c0a9016222bc2d0916d076501ee4aa82c9108d014e085824e8047008412785b1004609ec02080530216198c4898faf1f92017c16c8598800f15f4003829f0995008e011824f058601ae156808a8047032412780230ba601ac03d86ed0c92081c1aa826f056202ca03dc06b0046174c01085710192093c03d80ff1a6a41ec052407b849e008c2e9806b209e1d5c06481030562019c020826f0a5e0dfa035c0230ba6173c12780fd034203c473181d301ad008e12780230262093c04080c903fa3b641c9806b055e01ea011c24f0626034c1274021849e008c07e8021019e034e34d81cc819f008401180fd0626093a010c24f0d9a0082052c0a50cd900862e9824f004603fc07e80210dda0d5413783ef008a0cfc2fe40b3808214bc1f74021849e0084011c24f004602cc2e785d3019e034c0d080f101af032419480d7038a0dc206bcc1b18ae08bc62440d3819e008c2bd824e80f701ec13740cf8166008c127875703a6033a059c24f004607d4098824e8047093c37680b301a6398c76c8db10726008c13740d3849e07f4069824f01ae03d437685d320da0d5413780c905660104297837081af034c103810281a7093c34d81e4819f040c07d8315049d02fe2428f08815b343419e8d14814f0d2449f807e8147296400b88ce81433a64137409f83a6002a04ac1051b620472049c46b0aa613641f9408f894618cc33a407b8a5e0102039c6850c2d01ae03582510dda305407d80fd06aa09bc039807b0676321a03dc06b04a2305407e8c8c80e701ac1288c1501f603f45c0406b840a3052034c0cd04ae1b3a032c907002e213202fca050032017c31b8ea902c5017e00c8a0500be391c014405f940a3ae447a8019140a3b0c0aa8eb90cb20d1410880650c6e01a402f801c80d30e7442e870680cb18dc48288ad149a208c02f80ad069d012600c804913f20b242104049809227e202fc89713f200640328151091610dc02f816280cb16847c1832508ea451202fd0ff009f1c84391804b8dfa0edc05891991dde0d0c1cf4049803218f42588ec300921e3445c916b0e461c9403380a31af21c643a788b10ae60bf472e8354809312c431e84b500320ab406a808b014626d420240358f76381427e8e3f04363ba2018ca990062034c06e8c2280631e6c613402591aa005c52f4005954636240128035000a00c41f38049012a017c127811101da012c07c858f1de23bcc020804f075e11a4035404f8082364c20e832504de195400883ab10b224ec3bd80650919012610780fb036900c6018826f019a001401a802515460124221832502f20bda018c333019a001401a8025154600c4024c04f0369001603980691dca012401a8025154601ec25f85d1000a093c027400584de075c3cc87a7000a0cfc19c8319171e07c45b7407b80d2009401a859b040101ce0348ee5006a0094551832508864484865821f007a0442034c049009e009403484690762267403484691f0609bc24e8483083a3b940248095004a36245518ef10082004432a83ab10b20724323877b094a188c38686450ece) (q (ReplayFast.packedGroup 6 0x2ac4c581691b221acc35a81590669009e02e803d003e251c00b84eb05d63f940138151009a09bc0348937048e0f6463480ab007e262c0bb8d910e1a1adc5348a550102056c0ac87030862126c2ba83ed126a297a034c01f030239644a3803d003e13ac7f282eb088a03240d48181095a119c0a9404d803e0134031d0af126d01364a3801f007a017427582eb004e3f942d8801718d2262c0bb8a550d6e126c38186a30e86039c52f8d71019201340d48068804f13ac7f288591c3a1dc438186a30e86009c13780630756126c834893701ce01946b880d10191018e85784eb10b238743b887430b2616c400b89370faa3bec7238186804f009c0c0906907560f2c63f4027866613ac42c85930b62005c49b87d507b21a2c2e380650ac2018c01385a71a5d018e3948647222234aa02ecee5003d00fe35a876f1316387442c403d803e00f47458186807b00f42d8801f007e13ac87881c0807f00f400f89470b6205f465780a9007e258201ec03d0082007c2758947195e02a401fc03f0472032201fc663002e0acc05c403d807a24dc00f89470c4a17b401f826f00360f64387852906ea2574508403f928e261401e8937048e007c2d8805d025e05f44ae803f0116058c1428f9304ae2ffa02ec03d126e007c5f8803f802e25744fc403d803e3d6400f9137083a05fc4a3826f003600f40208ddd007e14b4064403f830e005c15e805d004a00fc31382df0796158c10c405d802e017439f86fd1bea3de470e8a5480bb0efc27680c8807b007c20e913704de006c00b8947007a14a421c86250ea500f615e86fd1bea38745088f7914bd00ee00b80a9015e35c4124401f805a251c00b803b0962043c16e803d003a122c4a6810d00623d7c49b826f1316260c390824b0e5612f463d8a4914161e440208071085a0c941ef80630c5610ac89e801e807b251c08782dd007600f42028f5f003900f60228187092e035400e894d021a00f202ac5eb0bda203c0c340438002010a022c0010f51010e00b807a8077251c01d885110b238743b98e0b0086092c1d54043802e214470e87731c1624b449b848b096e09bc3d08d4d1a9e101201dc94700763efc16e8151002e29b43f5848b1dbe25340868405007b24dc6a6826e8077005c7df8a6d14aa262c6fe824a80630f0c2ca8030806f005c4c18013132d00c605880b48043187400c400f8086141c7b58c991d5a11ba005c03700161d2c2818dab00023ab406a8e2b023e0ad2005c66f1fb6051c1fc4001800202cc010813480030004005885501660482005c0b30c86398c02a400180ba00c4000880704de011407c80b303a60faa000c031007a000429b85351cc6027c35f4001806200f427a8001001600ec0078fd88077000404f8030800302cc018803d09ea000403f8b0f0075000600083c0807702cc01d807c80ff00c401e84f5016613640c6810480fb00843c5403d8062011402e80f900fa201c1c6831f007a13fc2d2821708460c9c34a843d0042024c3c5407d808a017407c80b300fa07641aa826f006201fc043808d0676074c67d408d83a633da043c0f903b2104203fc0f903b20d54137807f06720cfc0e98ba480ff03e40e98ba680fb0d54137807d00fe02b45d8407f86720cfc5d7407d86aa01f4137405d80ba00c203ecd1517660cec687403181660b34018805581660472018c02100aa0244018405581660252022c0b3008a01542da4071811a3c340534055808a01c402a80b31b62079a02ac07f01660114038807d00aa0244146808e80ff01144c8407d80e202cc04b8045012201fc03e808e80ff01140598021041e0a2c3978f4e80fb1bbc0f3403b80760412022c071008a01c4731834080e302cc03881ee80ef000c020407181661b34883405d816601c2022c0770ebd00fe03e8a48806318cc339400b831a06440054021807e026c01884a1094603047b5804500fe0174010826f016e0ce404340b787ee07ac30440218946011406084a11ed600c403f8021007e11a424e805d03de03cc79080a70bbe006202ec0310946011406084a11ed601fc010803f1b6203e42da402186aa09bc02e8db1004217ea02ec087067601740ab82d4810f021c0f581f71a2101fe0608031016d00fe01884a30d86094416640318942128c0608045093a11a433580c5126e1b0c03f826f04a224dc7b5864320a200c42ee8f830d7200fc06c83d08063190c344803080ff0f5c1e6807e818b127425180c1018a11a40228501019e192432140cf800e162c00c80a71f060232062ce630183011424e84a308d2031406080cf01a603f443340d3a09e31e483680070032029c790808c819f1b0c19540c1808a1274251846901820152062c105008a12742518469018a033c0038019014e02347c18f210b161e7c07a8b9906a9033e49b86c3209e41b40e540c5808a12742518469018303040038019014e02347c18f211e1a03c40eb408d84de04b41e5807e808b023404084a3018a07ac0de80451a3214041cd906d0b1613c2062c08d01021f2c059c2510137001c129408d89463044250808d04de3df469d809b01660ea41f48ed9040e08745e540b383a6026e6a18f1103e636c4660408d9822023425181051b620fa2046c4a30d86128400380fb011a0c7c1aa8ed909ea42b41d4408d8d8603ec07e808d06aa3b641bd408d9ed6) (ReplayFast.packedGroup 6 0x1eec75c80270ac216541dc82410a56171439f86fd14c63de4050879c802b00043808495073a005c01180211c8e0c4437581b1068a0bb41378651002a0c8c49b879d018e2b241b140218046032424e802500821c041ce8017003200841dc82410a56172471a873f0f3a1bf47bc80a0804703243808e47098e24dc0578083047e008a013c49d00021b6400c402585620032011c9370776016413780e51d3a0c0200fc0270755006e8818040802b001c2ed86c1002e11ac2ab8e99005216ba006c017001a0e7400d8aa3215e24dc057801509d6010455880c7027e27941d581511ea2032200ac00d073a006c85789371546111c00b801f02fa32bc75d8d5f0cae00544f289f1004a00d200ac01b001a005485789371546005c0118a55007a0bec0644023802a006c5518447003e05f475d8657001a0e748578caf1abe04bc49b80170106008c6c98a69005e009601286fe805f0eec75d8187015e12b47b8912d04de0c847258ab5008210ac2f68615181d00961dd808306be1be4382837d05fa15840c54023807a00d47218682803f00341ce801b215e24dc55180c7003e00341ce8015003642bc06382eb126e2a8c00b802305ba009452a8597007a01e2012c0af1539008e0068015003642bc49b8151015e2a8c00b89e513e212541af8597007a0e3c8d9401f85d602bc01183ab1fca2a7200dc0c9003a004c006839d002e007c3ce801a803f007c0348017003a004c3d0848b002a001c0128041086e00bc02a84bb01161c9438c8f73130e3ac413785eb0a4e112c033809d06ee36bc021835b0d7a09743bd819d0502134c30085670a761762017c01f00d200742458013001a3f9442c8df70075009600a801f002e007400987a1091601a400680030452061c7f288591dfa189c7e390c90ee60eac1378e0b1a9a353c49d401f804a007c49b802f003900ee2cb8456805f0b740a8800d016204ac0b58015002e42d477c8edf07fe009c137804110c6019c11487c314a9009600a801f126e054400680170f82224c245802713e208a4020872b0e421c8c02589e51d86061c0088d4d059227a417c8736803f0034058815f073a033400dc18322e9005600f8018801b007c00c801b04de005c01f804d002a028c00689e7004a019485e87d9086e01dc0c34015802e00540af815105d600bc44989f109161f641718187000601041779039126e1c84003806d21a60e6411a8966805f057c0648f5103520b740178040802b0324257844b002e01a40d4801512160bac42c8fe5005e010401d89c308b100ee0c18c5f15da0142017c3250a7a202464e8183162a317a00ac0c903520c9400b802f03f2017431382df126e08fc01d818900be020c020853d193a02f458a801517e900ee18e803b0b1e143202fc63d002e00bc02e893703f204bc0098367095e112c0c4805f00020c44038853509e60f8c74f863b0cdd01c66df800b1bcd017e04180c90c7a08fc16f81a9002e061c48682c71d9a02143b7808b14c21c6471083df024a0a5c3a8805104b63cf45fa8cd50bd60814149404d807e006c137804d060a386c234805f005a01a4020801712161e8421b872b09de0154392818701161c648c28987187624ea034c01709ce008a02fc0c91c360da423a819301520c1402083670896005c0af81511ea21f044498ef902523a7c31884f308b243f2026c03f002e028c00689e700ca08a44c58de5008100fe00281628037007c01f801b009a00640028024809b006c199801f002e00a4500401b807e007c026801b087210d402082291449006e00e801713a6122c01f8333003612ec39089831316043a02ac041002e0cbc0b9893b02aa061a026c3330036005c53689f110b210d471d401b802e006c0fc403f807e0134016805480bb001c2904055803e19e400c82eb00aa008c428862705be122c21a805d0002000c188804100be0eac1e48fdd0b1e320c0c186770a4e10fa02fc0010ef224dc0c183d718fd017601188511cf6061a02ac67905d600741718151003e006400b848b086a237402f8c7b217a24dc00087790e42279400383991459013600b80a3001a279c21a90bd00c900fe00f8019002e2a8c0028a49007e24dc31a81811dca01047798a57020e061a01fc017003e19e400c8aa3000a29241e68083019a0ccc01f817d195e357c6c98a5703d22f8a01fc017003e006455180051492020c06689e705be189c01e879d00ca05444c5812b00f2364435a82211c420a7201ec6510ca6061c00086ea806b0eec88040278b2e022200fc027008201742d881c1128e007c01e8035007e061c2f680170302440c83487290756461c1378549019601942ca83b90e82032201fc0410302440c791804c806b009c02e8947007a007c01f826f05ce01042d881c10c4a00d44c586b50e32391c7e08186806b010401a804d90b20d1c0644035802e1e8449b80410b6207042488035030e1dec76d83ab0b561ca41e987630eaa461201fc01f088e24dc4a3802700ba00f402682f1007d013601380410a5201742d881c10866251c312803d003e0bac02a806913161ad438c80e9009a18fa034cd6b075501568c3870f009b061c2f58e04807f01044c083d90a520ccc2d881c10866189400b803f0f42216401a8187009a461c1d5404d808201546988d5d1a5900fe1ec824709220f7425581510256))) (q (q (ReplayFast.packedGroup 6 0x36348a380190dbe00f43b440038002001c00a84b50012004400682ef112e000c02040078012004400380008007000c0054009896a003444b8003003e003c75c8001001a225c25a8003003e003c03a80091a9e1cb437391510029003e0c384b5001a225c001801f055a453a003c013112e00b415884b5000e007a004c2b9113d001e00180268003003403188970006007c156806f00c60074045800d112e000c00f82b10082032411e8001113e002400a80071d720042004c437001a225c16b8122800f018c00688970006007c15880410116000444f90ab00390006006889700c6000c00f80c9047a0ac4020808b0056007406a83df0882005c007801509660a9c15d8187094200242378001023e15040118b990c1e1422000c0c90002001c0dd400f8e66076c0074017801a225c0318003003e032411e808b003a00dc00a81db0576003e0088075030d002e158801e8003002c00080391fe5000601380170016003c04580c9009200ec01a8057003a000c00f81330296051c15880410a5e00040b183bd0b860fd437a889f0eb6396c2f59168800303541b0802f002a1ccc0c38001008e00a2017c04300e5002e00580630039002e0078049005e005c010808b00de04640a3800b224a227a017c021001e022c024889701d627f42208435090e0f2425c87250e32032401780310bd6051c1fd4031a2d2280c831806e805f002c037400f801e009e0068896801f003c558800f0072111c1598041002a1ccc75d8186801f000c156801e80070074007804b002e000c1148041086e1894017889f1a9e1c9438c89871f8217ac0138186805f012c114804102aa09540c34003803a003c0258011009a061c001802d8df60102007c01d005a061c026802d030e007400b800f113e12140178041053618942f680151f9e3f048ad8037025e045c3ae80331c160aa482d81630086038a017c02d056601ba016c01d002e003c44f8485085e0a540288017001e227c00e802f052a00dc0978033006217ac13c8021008a00b2018c017001e227c018801d1a9e1cb4373802701923a5c00c4033814a01240a7402d805a116a017c01d002e003c44f802b022e013c0238745006617ac17e802e80a3005414d8f2f00822e0c008404f802e003c44f801d00421214018804f003a0acc14780410192009c00c85430e79013e08b801d085e022c2f8804100060064064902f0e421c8c3688d79149609cc39c400f809e128414a8ead0116003c1a58e2b0c0a0d5c704805105d611bc13b4051806e11bc62c400f809e3ab4045844109420a5400e8041053610dc3128015006e01440aa801900623b8412280490dc6044c2f5880f001d014601b8041003a0d5c008845b141a0832027c01d030e0134037804f002a0b4c8bf80410452209c00c802104961844064404f824a110401b812f0566053c0208049019245ac6e88f72809b004485d8775002e0aec0614031852a00c2025c01704c1003e706800f18b101260ea8936808f026449b4043817624da01dc05b126d00de0bd8936806b018449b4007800e24da019c42f017d00c60d682f0805f000437940298052071a013c0270cdd00b600082ca80570004085402980021622013c0010621008e0008584804324844fc401f91f6274a00ac92b11e900464948a06801b005c006801511e90036008801d00421f64171818700020034020872b05de1c8449b87cd12ce00642c78311000e176a006c0210fb2061c0068133003e18bc001801909d21f34137872121e6353c43140218916008c137843509761c9438c8021030e003415682b10082032429786410bde022a011c00d005618dc0108133003e005c2258e9f21e60ab415886190be62daa010c02b001a0ac400f800d0c6e3aa403a8041038226d4045872b006e1c8200dc52b0191004600a8011002e0084000803f003613ac32c87a9008223d450089f9042231a488189368037005c5038023004200440b1800d000a006400d8937074a188c012c2b10081006e662801a804342bc0104023802a043a010c015002e23d449b801f000a061c24b8017140229e450384eb154627e404183d30ac63fd434f87631dca17e200ac015055a003200fc011058100560168e8b00dd004600a8011003e00b40c1401f803e0054016401f8022161c49b4011804e004c00b8011003200c447a4011802a007400680110042007c00b801311e900862d880170cc6000c023401f8162054400885b1001a005c0c3827b0082012477c872b076e101c39083431bb5004600b801f004e004c010802300222162010c0270916007c137905b0e4237d437e83bd000e0e742cb8d0b0742117401281fe803f009c0108187000601040118623000e007c2458597073a0edc357894f004b088c11582311a2e33ac83a8cd0803f004c00f80010ef9008e00a80030082000400b81f914da2164245843702a231ec390872300961df452a4021802a005c24b8021004a008c0fc8a6d0fd621640a88d4d14aa0edc02784bc8047005401080250046009e00a801c8047194c2cb8015002e004c3ec867b0f4235340114025802e298453480130fb224ea010c00d00560ac40104023802e06241d540218b2e001c02084330bda188c17080330ede158438c8f610bbd005600a8187001a0b1c0354015804a0104380839d001a005c24e80c9002a) (ReplayFast.packedGroup 2 0x8dc3a4400d800600742238ebf00a5002e0018aa300390026001801d00020f4c1dd803f0031001e003801f0002002c00a80090006007400a8007003e0004002803d0fbe058a005c0070cf2000c205801c801305dc00c4007804a009c001801d000e00540be84471d76014a003c003003a000416b80c90c46)) (q (ReplayFast.packedGroup 1 0x640028163000202bc551802100122ac483f8c26800f009c001801d000e00442758041001a007c00d800b0042111c75f81870ac60024000824d0b96) (ReplayFast.packedGroup 0 0x1801d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23449 : (runProg 6 (evenMask 217) (s23449,get4 s23449 0) p23449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h76 h78 h84 h87 h92 h93 h96 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23449 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4766 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R (R Z5713 u29 29) u93 93) u96 96),Z1128,Z1128⟩,⟨(R u43 Z2213 43),Z6977,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2982⟩,⟨⟨Z247,(R Z5119 u78 78),Z247,Z247⟩,⟨(R u92 Z1335 92),Z5818,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2328 109),(R Z7373 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z400,(R (R Z5267 u29 29) u93 93),Z400,Z400⟩,⟨Z1754,Z6322,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z7623,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩,⟨⟨(R u76 Z821 76),Z5477,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1969,(R Z6774 u16 16),Z1969,Z1969⟩,Z2776,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4856 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1155 23),(R (R Z5741 u29 29) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2233 107),(R Z7112 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨Z296,(R (R (R Z5143 u29 29) u78 78) u93 93),Z296,Z296⟩,⟨(R u92 Z1388 92),Z6014,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2361 109),Z7408,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3394⟩,⟨⟨(R u76 Z499 76),(R Z5344 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1784,(R (R Z6448 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨(R Z931 u84 84),(R (R Z5603 u29 29) u93 93),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2017,Z6803,Z2017,Z2017⟩,Z2821,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4894,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1208 23),(R Z5757 u96 96),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7271 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z347 u87 87),(R Z5163 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1535 30),(R (R Z6100 u64 64) u128 128),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3496⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R (R Z5368 u29 29) u84 84) u93 93),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1858,Z6610,Z1858,Z1858⟩,⟨(R Z2676 u84 84),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3828⟩,⟨⟨Z1001,Z5623,Z1001,Z1001⟩,⟨Z2056,(R (R Z6862 u64 64) u128 128),Z2056,Z2056⟩,(R Z2861 u64 64),(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1279 u29 29),(R Z5774 u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2311 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z374 u16 16),(R Z5192 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1591,Z6214,Z1591,Z1591⟩,⟨(R u113 Z2521 113),(R Z7552 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨Z736,(R Z5408 u84 84),Z736,Z736⟩,⟨(R u109 Z1918 109),Z6690,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734,Z3868⟩,⟨⟨(R u30 Z1103 30),(R (R Z5662 u29 29) u93 93),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49),(R Z4558 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4791 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R (R Z5720 u29 29) u93 93),Z1137,Z1137⟩,⟨(R u43 Z2219 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2986⟩,⟨⟨Z268,(R Z5124 u78 78),Z268,Z268⟩,⟨Z1343,Z5843,Z1343,Z1343⟩,⟨(R u45 Z2332 45),(R Z7379 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z404 u104 104),(R Z5271 u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1770,Z6338,Z1770,Z1770⟩,⟨Z2574,(R Z7661 u104 104),Z2574,Z2574⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5489,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1986,Z6781,Z1986,Z1986⟩,Z2780,(R (R (R Z4147 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4860 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1161 23),(R (R Z5745 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2240 107),(R Z7174 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z300,(R (R (R Z5147 u29 29) u78 78) u93 93),Z300,Z300⟩,⟨(R u92 Z1395 92),Z6034,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7418,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3451⟩,⟨⟨Z512,(R Z5350 u84 84),Z512,Z512⟩,⟨(R u107 Z1819 107),Z6466,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z7798,Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u23 Z941 23),(R (R Z5607 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z2022,Z6813,Z2022,Z2022⟩,(R Z2836 u87 87),(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5064 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1218,(R Z5761 u96 96),Z1218,Z1218⟩,⟨(R u107 Z2276 107),(R Z7294 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z351 u87 87),(R Z5169 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1539 30),Z6137,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3553⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z5372 u29 29) u84 84) u93 93),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1863,Z6638,Z1863,Z1863⟩,⟨(R Z2680 u84 84),(R (R Z7850 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3832⟩,⟨⟨Z1042,Z5641,Z1042,Z1042⟩,⟨Z2060,(R Z6869 u104 104),Z2060,Z2060⟩,(R Z2865 u64 64),(R (R Z4520 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5089 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1304,(R Z5778 u96 96),Z1304,Z1304⟩,⟨(R u109 Z2315 109),(R Z7325 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3189⟩,⟨⟨(R Z378 u16 16),(R (R Z5211 u29 29) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z6230 u64 64) u128 128),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2527 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5454 u29 29) u93 93) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1931 109),(R (R Z6708 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2757,Z3880⟩,⟨⟨Z1107,(R Z5666 u96 96),Z1107,Z1107⟩,⟨Z2175,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2942,(R Z4578 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4827 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u94 94),(R (R Z5731 u29 29) u93 93),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2224 43),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2990⟩,⟨⟨Z277,(R (R Z5128 u78 78) u96 96),Z277,Z277⟩,⟨Z1353,Z5970,Z1353,Z1353⟩,⟨(R u45 Z2336 45),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3321⟩,⟨⟨(R u65 Z440 65),(R Z5275 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1774,Z6370,Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z7669,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5587 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1990 u104 104),Z6788,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2795,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4865 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1165 23),(R (R Z5749 u29 29) u93 93),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2244 43),Z7191,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u23 Z320 23),(R (R Z5151 u78 78) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z6056,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7430,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3460⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5357 u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1833,(R (R Z6492 u64 64) u128 128),Z1833,Z1833⟩,⟨Z2651,(R Z7806 u104 104),Z2651,Z2651⟩,Z3774⟩,⟨⟨(R Z986 u84 84),(R Z5611 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2046 u104 104),(R Z6823 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2840,(R (R Z4426 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5068 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5765 u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2299 45),(R (R Z7301 u16 16) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨Z356,(R Z5175 u78 78),Z356,Z356⟩,⟨(R u23 Z1577 23),Z6162,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2508 113),(R Z7506 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3572⟩,⟨⟨(R u45 Z622 45),(R (R Z5376 u84 84) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1884 u104 104),(R (R Z6652 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨(R Z1091 u87 87),Z5652,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2064,(R (R Z6880 u64 64) u128 128),Z2064,Z2064⟩,Z2873,(R (R Z4534 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5096 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1313 30),(R Z5787 u96 96),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2320 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z382,(R Z5248 u96 96),Z382,Z382⟩,⟨(R u30 Z1627 30),Z6294,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2531 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3652⟩,⟨⟨Z772,(R (R Z5459 u29 29) u93 93),Z772,Z772⟩,⟨Z1955,Z6727,Z1955,Z1955⟩,Z2764,Z3884⟩,⟨⟨(R u30 Z1112 30),(R Z5671 u96 96),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2195,Z6942,Z2195,Z2195⟩,Z2962,(R (R Z4752 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4839 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1151 23),(R (R Z5737 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2228 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2995⟩,⟨⟨Z289,(R (R (R Z5139 u29 29) u78 78) u93 93),Z289,Z289⟩,⟨(R Z1382 u28 28),Z5986,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2356 109),Z7399,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨Z478,(R Z5324 u84 84),Z478,Z478⟩,⟨Z1779,Z6394,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3733⟩,⟨⟨Z908,(R (R (R Z5598 u29 29) u93 93) u96 96),Z908,Z908⟩,⟨Z1994,Z6794,Z1994,Z1994⟩,Z2815,(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4871,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1173 23),(R Z5753 u96 96),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2250 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z333,(R (R Z5155 u78 78) u96 96),Z333,Z333⟩,⟨(R u30 Z1531 30),Z6086,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R Z2457 u16 16),Z7463,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3465⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z5363 u29 29) u84 84) u93 93) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1849,Z6522,Z1849,Z1849⟩,⟨Z2665,(R (R Z7817 u64 64) u128 128),Z2665,Z2665⟩,Z3816⟩,⟨⟨Z993,(R Z5615 u96 96),Z993,Z993⟩,⟨Z2052,Z6834,Z2052,Z2052⟩,Z2850,Z4462⟩⟩,⟨⟨⟨Z160,(R Z5072 u78 78),Z160,Z160⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5769 u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u45 Z2307 45),(R Z7305 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z365,(R Z5181 u78 78),Z365,Z365⟩,⟨(R u23 Z1581 23),Z6178,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2512 113),Z7539,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3598⟩,⟨⟨(R u30 Z688 30),(R (R Z5380 u84 84) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1888 u104 104),(R (R (R Z6672 u64 64) u104 104) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2720 113),Z3861⟩,⟨⟨(R u30 Z1097 30),(R (R Z5658 u29 29) u93 93),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2068,(R Z6895 u104 104),Z2068,Z2068⟩,(R Z2889 u104 104),(R (R Z4546 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5101 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5792,Z1317,Z1317⟩,⟨(R u109 Z2324 109),(R Z7348 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z390,(R (R Z5263 u29 29) u93 93),Z390,Z390⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩,⟨⟨Z776,(R (R Z5463 u29 29) u93 93),Z776,Z776⟩,⟨Z1965,Z6749,Z1965,Z1965⟩,Z2771,(R (R Z4007 u29 29) u93 93)⟩,⟨⟨Z1122,(R (R (R Z5709 u29 29) u93 93) u96 96),Z1122,Z1122⟩,⟨Z2204,Z6967,Z2204,Z2204⟩,Z2975,(R Z4760 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4767 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R (R (R Z5714 u29 29) u93 93) u96 96),Z1131,Z1131⟩,⟨(R u43 Z2214 43),Z6978,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨Z262,(R Z5121 u78 78),Z262,Z262⟩,⟨(R u92 Z1336 92),Z5819,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2329,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2329,Z2329⟩,Z3237⟩,⟨⟨(R Z401 u104 104),(R Z5268 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1755,Z6330,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z5478,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1975,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1975,Z1975⟩,Z2777,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4857 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1156 23),(R (R Z5742 u29 29) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2235 107),(R (R Z7117 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5144 u29 29) u78 78) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1389 92),Z6018,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2363 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3395⟩,⟨⟨(R u76 Z500 76),(R Z5347 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u43 Z1789 43),Z6450,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R Z932 u84 84),(R (R Z5604 u29 29) u93 93),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2018,(R (R Z6805 u64 64) u128 128),Z2018,Z2018⟩,Z2827,Z4218⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5061 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1209 23),(R Z5758 u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2273 107),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z348,(R Z5164 u78 78),Z348,Z348⟩,⟨(R u30 Z1536 30),Z6102,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R Z2483 u104 104),Z7479,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3517⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5369 u29 29) u84 84) u93 93),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1859,Z6612,Z1859,Z1859⟩,⟨(R Z2677 u84 84),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3829⟩,⟨⟨Z1002,Z5630,Z1002,Z1002⟩,⟨Z2057,(R Z6863 u104 104),Z2057,Z2057⟩,(R Z2862 u64 64),Z4510⟩⟩,⟨⟨⟨Z180,(R (R Z5080 u78 78) u84 84),Z180,Z180⟩,⟨Z1284,(R Z5775 u96 96),Z1284,Z1284⟩,⟨(R u45 Z2312 45),(R Z7320 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5197 u29 29) u84 84) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1592 23),Z6218,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2523 49),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R Z746 u16 16),(R Z5410 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1924 109),(R (R Z6698 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2748,Z3874⟩,⟨⟨(R u30 Z1104 30),(R Z5663 u96 96),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113),(R Z4562 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4794 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z5726 u29 29) u93 93),Z1140,Z1140⟩,⟨(R u43 Z2221 43),Z7018,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2987⟩,⟨⟨Z270,(R Z5125 u78 78),Z270,Z270⟩,⟨(R u92 Z1347 92),Z5856,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2333 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z405 u104 104),(R Z5272 u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1771,(R (R Z6346 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2575,(R (R Z7666 u64 64) u128 128),Z2575,Z2575⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5494,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1987,Z6782,Z1987,Z1987⟩,Z2783,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4861 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1162 23),(R (R Z5746 u29 29) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2241 107),(R Z7175 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z308 23),(R (R Z5148 u78 78) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1412,Z6044,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7419,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3452⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5352 u29 29) u84 84) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1827 107),Z6476,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,(R (R Z7802 u64 64) u128 128),Z2646,Z2646⟩,Z3763⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5608 u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2041,Z6814,Z2041,Z2041⟩,(R Z2837 u87 87),(R Z4307 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5065 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,(R Z5762 u96 96),Z1219,Z1219⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7295 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u92 Z3082 92)⟩,⟨⟨(R Z352 u87 87),(R Z5170 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 (R Z1540 u29 29) 30),Z6138,(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u49 Z2505 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3557⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z5373 u84 84) u96 96),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1866,Z6642,Z1866,Z1866⟩,(R u49 Z2682 49),Z3843⟩,⟨⟨(R Z1067 u29 29),Z5645,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2061,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2061,Z2061⟩,(R Z2866 u64 64),(R (R Z4524 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5091 u29 29) u78 78) u93 93),Z194,Z194⟩,⟨(R Z1305 u93 93),(R Z5779 u96 96),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2316 109),(R Z7327 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3201⟩,⟨⟨(R Z379 u16 16),(R (R Z5236 u29 29) u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z6232 u64 64) u128 128),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2528 49),(R Z7572 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨Z750,(R (R Z5455 u29 29) u93 93),Z750,Z750⟩,⟨Z1939,(R (R Z6710 u64 64) u128 128),Z1939,Z1939⟩,Z2759,Z3881⟩,⟨⟨(R u30 Z1109 30),(R Z5667 u96 96),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2176,Z6933,Z2176,Z2176⟩,Z2946,(R Z4586 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4828 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1146 u94 94),(R (R Z5733 u29 29) u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2225 43),Z7027,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2991⟩,⟨⟨Z283,(R Z5133 u78 78),Z283,Z283⟩,⟨(R Z1358 u94 94),Z5972,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2337 45),(R Z7388 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3326⟩,⟨⟨(R u65 Z446 65),(R Z5276 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1775,Z6382,Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5588 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1991 u104 104),Z6789,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u23 Z2796 23),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4866 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1166 23),(R (R Z5750 u29 29) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2245 43),Z7200,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z328,(R (R Z5152 u78 78) u96 96),Z328,Z328⟩,⟨(R u92 (R u76 Z1455 76) 92),Z6074,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3462⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5358 u84 84),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1837,Z6506,Z1837,Z1837⟩,⟨Z2659,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2659,Z2659⟩,Z3794⟩,⟨⟨(R Z988 u87 87),(R Z5612 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2047 u104 104),Z6824,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2841,(R (R Z4428 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5069 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z5766 u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2300 45),(R Z7302 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z357,(R Z5176 u78 78),Z357,Z357⟩,⟨Z1578,(R (R Z6166 u64 64) u128 128),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z7507,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩,⟨⟨(R u109 Z657 109),(R (R Z5377 u84 84) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1885 u104 104),(R Z6658 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2712 113),Z3858⟩,⟨⟨(R Z1093 u93 93),(R (R (R Z5653 u29 29) u93 93) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2065,(R (R Z6882 u64 64) u128 128),Z2065,Z2065⟩,Z2879,(R (R Z4536 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5097 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1314 30),(R Z5788 u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2321 109),(R Z7338 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z384,Z5252,Z384,Z384⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6296,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3654⟩,⟨⟨Z773,(R (R Z5460 u29 29) u93 93),Z773,Z773⟩,⟨Z1956,(R (R Z6730 u64 64) u128 128),Z1956,Z1956⟩,Z2768,Z3885⟩,⟨⟨(R u30 Z1113 30),Z5697,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2201,(R (R Z6945 u64 64) u128 128),Z2201,Z2201⟩,Z2965,(R (R (R Z4757 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4849 u29 29) u93 93) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1152 23),(R (R Z5738 u29 29) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2229 107),(R Z7053 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2996⟩,⟨⟨Z292,(R (R (R Z5140 u29 29) u78 78) u93 93),Z292,Z292⟩,⟨(R Z1383 u28 28),Z5998,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2357 109),Z7403,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3378⟩,⟨⟨Z484,(R (R (R Z5341 u29 29) u84 84) u93 93),Z484,Z484⟩,⟨Z1780,(R (R Z6398 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2612 113),Z7678,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3735⟩,⟨⟨Z926,(R (R Z5600 u29 29) u93 93),Z926,Z926⟩,⟨(R Z1995 u104 104),Z6795,(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2816,Z4202⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4872,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R Z5754 u96 96),Z1201,Z1201⟩,⟨(R u107 Z2269 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3047⟩,⟨⟨Z335,(R (R Z5156 u78 78) u96 96),Z335,Z335⟩,⟨(R u30 Z1532 30),Z6090,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3467⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5364 u29 29) u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨Z2666,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2666,Z2666⟩,Z3817⟩,⟨⟨Z995,(R Z5616 u96 96),Z995,Z995⟩,⟨Z2053,(R (R Z6838 u64 64) u128 128),Z2053,Z2053⟩,Z2853,Z4466⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5075 u78 78) u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1254,(R Z5770 u96 96),Z1254,Z1254⟩,⟨(R u45 Z2308 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z366,(R Z5186 u78 78),Z366,Z366⟩,⟨Z1582,Z6186,Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z7541,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3603⟩,⟨⟨(R u30 Z691 30),(R (R Z5381 u84 84) u96 96),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1889 u104 104),Z6674,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2725 113),Z3862⟩,⟨⟨Z1098,(R (R Z5659 u29 29) u93 93),Z1098,Z1098⟩,⟨Z2069,(R (R Z6900 u64 64) u128 128),Z2069,Z2069⟩,(R (R Z2890 u104 104) u128 128),(R (R Z4548 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1324 30),Z5797,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 Z2325 109),(R Z7351 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z391,(R (R Z5264 u29 29) u93 93),Z391,Z391⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7618 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨(R u76 Z808 76),Z5473,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1966,(R (R Z6763 u64 64) u128 128),Z1966,Z1966⟩,Z2773,(R (R Z4008 u29 29) u93 93)⟩,⟨⟨Z1124,(R (R (R Z5710 u29 29) u93 93) u96 96),Z1124,Z1124⟩,⟨Z2205,(R (R Z6970 u64 64) u128 128),Z2205,Z2205⟩,Z2976,(R Z4761 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4774 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R (R (R Z5715 u29 29) u93 93) u96 96),Z1133,Z1133⟩,⟨(R u43 Z2216 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2984⟩,⟨⟨Z263,(R Z5122 u78 78),Z263,Z263⟩,⟨(R u92 Z1337 92),Z5828,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2330 45),(R (R Z7377 u16 16) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3255⟩,⟨⟨(R Z402 u104 104),(R Z5269 u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1768,Z6332,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5481,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,Z6779,Z1976,Z1976⟩,Z2778,(R (R (R Z4145 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4858 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1157 23),(R (R Z5743 u29 29) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2238 107),(R Z7146 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5145 u29 29) u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1391 92),Z6022,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7411,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3399⟩,⟨⟨(R u76 Z501 76),(R Z5348 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u107 Z1815 107),Z6462,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R (R Z7732 u64 64) u128 128),Z2626,Z2626⟩,Z3760⟩,⟨⟨(R Z933 u84 84),(R (R Z5605 u29 29) u93 93),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2020,Z6811,Z2020,Z2020⟩,Z2830,(R Z4262 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5062 u29 29) u78 78) u93 93),Z87,Z87⟩,⟨(R u23 Z1210 23),(R Z5759 u96 96),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2274 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z349 u87 87),(R Z5165 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1537 30),Z6110,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R Z2484 u128 128),Z7480,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3540⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R (R Z5370 u29 29) u84 84) u93 93),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1861,(R (R Z6628 u64 64) u128 128),Z1861,Z1861⟩,⟨(R Z2678 u84 84),(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3830⟩,⟨⟨Z1005,Z5636,Z1005,Z1005⟩,⟨Z2058,Z6865,Z2058,Z2058⟩,Z2863,(R (R (R Z4514 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5084 u78 78) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1301 u93 93),(R Z5776 u96 96),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 Z2313 109),(R Z7321 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u30 Z3176 30)⟩,⟨⟨Z376,(R (R Z5198 u84 84) u96 96),Z376,Z376⟩,⟨Z1617,Z6222,Z1617,Z1617⟩,⟨(R u49 Z2524 49),Z7558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R Z747 u16 16),(R (R Z5432 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1925 109),Z6702,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2754,Z3875⟩,⟨⟨Z1105,(R Z5664 u96 96),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6926 u16 16) u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113),(R Z4570 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4795 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u94 94),(R (R Z5729 u29 29) u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2988⟩,⟨⟨Z272,(R Z5126 u78 78),Z272,Z272⟩,⟨(R u92 Z1348 92),Z5958,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2334 45),(R (R Z7383 u16 16) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z5273 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1772,(R (R Z6348 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7667 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5500,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1988,Z6785,Z1988,Z1988⟩,Z2785,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1163 23),(R (R Z5747 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2242,(R Z7183 u16 16),Z2242,Z2242⟩,(R u107 Z3033 107)⟩,⟨⟨Z309,(R (R Z5149 u78 78) u96 96),Z309,Z309⟩,⟨(R u92 (R u76 Z1442 76) 92),Z6046,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3454⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5353 u84 84) u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u107 Z1828 107),Z6478,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z7803 u104 104),Z2647,Z2647⟩,Z3764⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5609 u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z2043 u104 104),(R (R Z6817 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2838 u87 87),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5066 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1221,(R Z5763 u96 96),Z1221,Z1221⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7296 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u92 Z3093 92)⟩,⟨⟨Z353,(R Z5171 u78 78),Z353,Z353⟩,⟨(R u30 Z1545 30),Z6142,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u113 Z2506 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3560⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z5374 u84 84) u96 96),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1877,Z6646,Z1877,Z1877⟩,(R u49 Z2688 49),Z3847⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5647,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2062,Z6875,Z2062,Z2062⟩,Z2867,(R (R Z4528 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5093 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z5782 u96 96),Z1307,Z1307⟩,⟨(R u109 Z2317 109),(R Z7328 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z380,Z5245,Z380,Z380⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z6262 u16 16),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2529 49),Z7573,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩,⟨⟨Z753,(R (R Z5456 u29 29) u93 93),Z753,Z753⟩,⟨Z1943,Z6719,Z1943,Z1943⟩,Z2762,Z3882⟩,⟨⟨(R u30 Z1110 30),(R Z5668 u96 96),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2177,Z6934,Z2177,Z2177⟩,Z2958,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4836,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u94 94),(R (R Z5735 u29 29) u93 93),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2993⟩,⟨⟨Z285,(R Z5137 u78 78),Z285,Z285⟩,⟨Z1360,Z5976,Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z455,Z5302,Z455,Z455⟩,⟨Z1777,Z6384,Z1777,Z1777⟩,⟨(R u113 Z2603 113),(R Z7673 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩,⟨⟨Z883,Z5593,Z883,Z883⟩,⟨(R Z1992 u104 104),Z6790,(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u23 Z2797 23),(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4867 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1167 23),(R (R Z5751 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2247 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z330,(R (R Z5153 u78 78) u96 96),Z330,Z330⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),(R Z6078 u104 104),(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨Z2435,Z7442,Z2435,Z2435⟩,Z3463⟩,⟨⟨(R u107 Z551 107),(R Z5361 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1841,Z6514,Z1841,Z1841⟩,⟨Z2660,(R (R Z7811 u64 64) u128 128),Z2660,Z2660⟩,Z3810⟩,⟨⟨Z990,(R Z5613 u96 96),Z990,Z990⟩,⟨Z2050,Z6825,Z2050,Z2050⟩,Z2844,(R Z4430 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5070 u78 78),Z139,Z139⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5767 u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u45 Z2301 45),(R Z7303 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z359,(R Z5177 u78 78),Z359,Z359⟩,⟨Z1579,(R Z6170 u16 16),Z1579,Z1579⟩,⟨(R u113 Z2510 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩,⟨⟨(R u109 Z659 109),(R (R Z5378 u84 84) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1886 u104 104),(R Z6666 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2714 113),Z3859⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5655 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2066,(R (R Z6883 u64 64) u128 128),Z2066,Z2066⟩,(R (R Z2887 u104 104) u128 128),(R (R Z4542 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5098 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1315,Z5789,Z1315,Z1315⟩,⟨(R u109 Z2322 109),(R Z7339 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z385,(R (R (R Z5258 u29 29) u93 93) u96 96),Z385,Z385⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7612 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3656⟩,⟨⟨Z774,(R (R Z5461 u29 29) u93 93),Z774,Z774⟩,⟨Z1959,Z6741,Z1959,Z1959⟩,Z2769,Z3886⟩,⟨⟨Z1114,Z5700,Z1114,Z1114⟩,⟨Z2202,(R (R Z6958 u64 64) u128 128),Z2202,Z2202⟩,Z2971,(R (R Z4758 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4853 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1153 23),(R (R Z5739 u29 29) u93 93),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2230 107),(R Z7060 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2997⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5141 u29 29) u78 78) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1385 u28 28),Z6002,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2358 109),(R Z7405 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩,⟨⟨(R u76 Z488 76),(R (R Z5342 u84 84) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1781,Z6404,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩,⟨⟨Z927,(R (R Z5601 u29 29) u93 93),Z927,Z927⟩,⟨Z1996,Z6798,Z1996,Z1996⟩,Z2818,(R (R Z4210 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1206 23),(R Z5755 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2270 107),Z7246,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3052⟩,⟨⟨Z341,(R Z5157 u78 78),Z341,Z341⟩,⟨(R u30 Z1533 30),Z6094,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7474 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R (R Z5366 u29 29) u84 84) u93 93),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1853,(R (R Z6530 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2671,(R (R Z7829 u64 64) u128 128),Z2671,Z2671⟩,Z3823⟩,⟨⟨Z996,Z5621,Z996,Z996⟩,⟨Z2054,Z6856,Z2054,Z2054⟩,Z2856,(R (R Z4470 u29 29) u93 93)⟩⟩,⟨⟨⟨Z174,(R (R Z5076 u78 78) u84 84),Z174,Z174⟩,⟨(R Z1275 u29 29),(R Z5772 u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u45 Z2309 45),(R Z7309 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z369,(R Z5188 u78 78),Z369,Z369⟩,⟨(R u23 Z1589 23),Z6190,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2514 113),Z7543,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨(R Z693 u16 16),(R Z5384 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1890,Z6678,Z1890,Z1890⟩,(R u113 Z2726 113),Z3863⟩,⟨⟨(R u30 Z1100 30),(R (R Z5660 u29 29) u93 93),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2891 u104 104) u128 128),(R (R Z4552 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5117 u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1325 30),Z5798,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z393,(R (R Z5265 u29 29) u93 93),Z393,Z393⟩,⟨Z1731,Z6318,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R Z7619 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩,⟨⟨(R u76 Z810 76),Z5474,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1967,(R Z6764 u16 16),Z1967,Z1967⟩,Z2774,(R Z4012 u96 96)⟩,⟨⟨Z1125,(R (R (R Z5711 u29 29) u93 93) u96 96),Z1125,Z1125⟩,⟨Z2206,Z6975,Z2206,Z2206⟩,Z2978,(R Z4763 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4787 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R (R (R Z5716 u29 29) u93 93) u96 96),Z1134,Z1134⟩,⟨(R u43 Z2218 43),(R Z7010 u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2985⟩,⟨⟨Z267,(R Z5123 u78 78),Z267,Z267⟩,⟨Z1342,Z5838,Z1342,Z1342⟩,⟨(R u45 Z2331 45),(R Z7378 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z403 u104 104),(R Z5270 u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1769,Z6334,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5483,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1979,Z6780,Z1979,Z1979⟩,Z2779,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4859 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1158 23),(R (R Z5744 u29 29) u93 93),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2239 107),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z6026 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7417 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩,⟨⟨(R Z510 u78 78),(R Z5349 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u107 Z1818 107),Z6464,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7797 u104 104),Z2628,Z2628⟩,Z3761⟩,⟨⟨Z934,(R (R Z5606 u29 29) u93 93),Z934,Z934⟩,⟨Z2021,(R Z6812 u104 104),Z2021,Z2021⟩,(R Z2835 u87 87),(R (R (R Z4272 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5063 u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1211 23),(R Z5760 u96 96),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7293 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z350 u87 87),(R Z5167 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1538 30),Z6114,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3542⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R (R Z5371 u29 29) u84 84) u93 93),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1862,Z6634,Z1862,Z1862⟩,⟨(R Z2679 u84 84),(R (R Z7847 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3831⟩,⟨⟨Z1008,Z5638,Z1008,Z1008⟩,⟨Z2059,(R (R Z6868 u64 64) u128 128),Z2059,Z2059⟩,(R Z2864 u64 64),(R (R (R Z4516 u29 29) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5086 u78 78) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1302 u93 93),(R Z5777 u96 96),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 Z2314 109),(R Z7324 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z377 u16 16),(R Z5202 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6226,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u49 Z2526 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨(R Z748 u16 16),(R (R Z5443 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1930 109),(R (R Z6706 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2756,Z3876⟩,⟨⟨(R u30 Z1106 30),(R Z5665 u96 96),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2155,(R Z6927 u16 16),Z2155,Z2155⟩,(R u113 Z2928 113),(R Z4574 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4796 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R (R Z5730 u29 29) u93 93),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2223 43),(R Z7025 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨Z276,(R (R (R Z5127 u29 29) u78 78) u93 93),Z276,Z276⟩,⟨(R u92 Z1349 92),Z5962,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2335 45),(R (R Z7384 u16 16) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R u1 Z420 1),(R Z5274 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1773,Z6356,Z1773,Z1773⟩,⟨(R u49 Z2578 49),Z7668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5503,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1989,Z6786,Z1989,Z1989⟩,Z2787,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4864 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1164 23),(R (R Z5748 u29 29) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2243 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u23 Z310 23),(R (R Z5150 u78 78) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u92 Z1443 92),Z6054,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7429,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3458⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5356 u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1830 107),Z6486,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,(R Z7805 u104 104),Z2648,Z2648⟩,Z3765⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5610 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z2044 u104 104),Z6822,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2839 u87 87),Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5067 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1243,(R Z5764 u96 96),Z1243,Z1243⟩,⟨(R u45 Z2298 45),(R Z7299 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z354,(R Z5173 u78 78),Z354,Z354⟩,⟨Z1572,Z6154,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7504,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3561⟩,⟨⟨(R u76 Z613 76),(R (R Z5375 u84 84) u96 96),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1879,(R (R Z6650 u64 64) u128 128),Z1879,Z1879⟩,(R u49 Z2694 49),Z3848⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5649,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2063,(R (R Z6877 u64 64) u128 128),Z2063,Z2063⟩,Z2870,(R (R Z4532 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5094 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1312 30),(R Z5786 u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2319 109),(R Z7330 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z381,(R (R Z5247 u29 29) u93 93),Z381,Z381⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6264 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2530 49),Z7574,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨Z758,(R (R Z5458 u29 29) u93 93),Z758,Z758⟩,⟨Z1949,Z6724,Z1949,Z1949⟩,Z2763,Z3883⟩,⟨⟨Z1111,(R Z5669 u96 96),Z1111,Z1111⟩,⟨Z2178,Z6941,Z2178,Z2178⟩,Z2959,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4838 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1149 23),(R (R Z5736 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2227 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2994⟩,⟨⟨Z286,(R (R (R (R Z5138 u29 29) u78 78) u93 93) u96 96),Z286,Z286⟩,⟨(R Z1381 u28 28),Z5984,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2339 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3337⟩,⟨⟨Z459,(R (R (R Z5316 u29 29) u84 84) u93 93),Z459,Z459⟩,⟨Z1778,Z6386,Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z7675 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩,⟨⟨Z904,Z5596,Z904,Z904⟩,⟨(R Z1993 u104 104),(R (R Z6792 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u23 Z2807 23),(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1172 23),(R (R Z5752 u29 29) u93 93),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2248 43),(R (R Z7214 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z331,(R (R Z5154 u78 78) u96 96),Z331,Z331⟩,⟨(R u30 Z1530 30),Z6082,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R Z2456 u64 64),(R (R Z7443 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3464⟩,⟨⟨(R u107 Z556 107),(R Z5362 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1843,Z6518,Z1843,Z1843⟩,⟨Z2662,(R (R Z7814 u64 64) u128 128),Z2662,Z2662⟩,Z3813⟩,⟨⟨Z992,(R Z5614 u96 96),Z992,Z992⟩,⟨Z2051,(R (R Z6828 u64 64) u128 128),Z2051,Z2051⟩,Z2847,Z4450⟩⟩,⟨⟨⟨Z141,(R Z5071 u78 78),Z141,Z141⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z5768 u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2306 45),(R Z7304 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z363,(R Z5178 u78 78),Z363,Z363⟩,⟨(R u23 Z1580 23),Z6174,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2511 113),Z7517,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5379 u84 84) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1887,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1887,Z1887⟩,(R u113 Z2718 113),Z3860⟩,⟨⟨Z1095,(R (R Z5657 u29 29) u93 93),Z1095,Z1095⟩,⟨Z2067,Z6887,Z2067,Z2067⟩,(R Z2888 u128 128),(R (R Z4544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5099 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5791,Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z387,(R (R Z5262 u29 29) u93 93),Z387,Z387⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z7613,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩,⟨⟨Z775,(R (R Z5462 u29 29) u93 93),Z775,Z775⟩,⟨Z1962,(R (R Z6747 u64 64) u128 128),Z1962,Z1962⟩,Z2770,(R (R Z4005 u29 29) u93 93)⟩,⟨⟨(R u30 Z1115 30),(R (R (R Z5708 u29 29) u93 93) u96 96),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2203,Z6959,Z2203,Z2203⟩,Z2973,(R Z4759 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4854 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1154 23),(R (R Z5740 u29 29) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2232 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2998⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5142 u29 29) u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1387 92),Z6010,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2360 109),Z7406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3393⟩,⟨⟨(R u76 Z489 76),(R Z5343 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1782,(R (R Z6446 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨(R Z930 u84 84),(R (R Z5602 u29 29) u93 93),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2008,Z6801,Z2008,Z2008⟩,Z2819,(R (R Z4212 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1207 23),(R Z5756 u96 96),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2271 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z344,(R Z5158 u78 78),Z344,Z344⟩,⟨(R u30 Z1534 30),(R (R Z6098 u64 64) u128 128),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7475 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5367 u29 29) u84 84) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1856,(R (R Z6532 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2675,(R (R Z7831 u64 64) u128 128),Z2675,Z2675⟩,Z3826⟩,⟨⟨Z999,Z5622,Z999,Z999⟩,⟨Z2055,Z6858,Z2055,Z2055⟩,Z2859,(R (R Z4472 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R (R Z5077 u29 29) u78 78) u84 84) u93 93),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1278,(R Z5773 u96 96),Z1278,Z1278⟩,⟨(R u45 Z2310 45),(R Z7312 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z372,(R Z5191 u78 78),Z372,Z372⟩,⟨(R u23 Z1590 23),Z6206,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2519 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨Z724,(R Z5403 u84 84),Z724,Z724⟩,⟨(R u45 Z1892 45),Z6682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731,Z3866⟩,⟨⟨Z1102,(R (R Z5661 u29 29) u93 93),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2892 u104 104) u128 128),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5118 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1326 30),Z5807,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 Z2327 109),(R (R Z7371 u16 16) u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z396,(R (R Z5266 u29 29) u93 93),Z396,Z396⟩,⟨Z1742,Z6320,Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩,⟨⟨Z812,Z5476,Z812,Z812⟩,⟨Z1968,(R Z6766 u16 16),Z1968,Z1968⟩,Z2775,(R Z4122 u78 78)⟩,⟨⟨Z1127,(R (R (R Z5712 u29 29) u93 93) u96 96),Z1127,Z1127⟩,⟨(R u43 Z2212 43),(R Z6976 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2979,(R Z4764 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23449 ok23449)
