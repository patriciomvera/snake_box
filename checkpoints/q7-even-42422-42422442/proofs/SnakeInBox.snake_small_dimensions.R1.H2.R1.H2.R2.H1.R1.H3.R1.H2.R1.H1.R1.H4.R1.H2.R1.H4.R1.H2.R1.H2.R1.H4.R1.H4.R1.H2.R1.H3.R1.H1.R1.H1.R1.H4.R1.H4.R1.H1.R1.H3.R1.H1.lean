import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s35749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8560027917512914272268) (lf 57349)) (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 434205) (lf 1080962877219045406) (lf 434205) (lf 434205)) (node (lf 1777817) (lf 950349690858405902) (lf 1777817) (lf 1777817))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 6567779561946705330196) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 8264979093723850162192) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 1008916274136809512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 116009482977316) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 107215269134371) (lf 855774093315014692) (lf 87420906365063)) (node (lf 7449485327) (lf 837753102030815256) (lf 7449485327) (lf 7449485327)) (node (lf 130305886871749) (lf 8264979114614571089974) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 130856044576816) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 918841536971112478) (lf 936856480001851440) (lf 99516071190661)) (node (lf 34638441930803) (lf 98964502642716) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 131956428750944) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13724904574675183108148) (lf 87970057420808) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335435) (lf 3473693) (lf 9002947933666353479692) (lf 1335435)) (node (lf 8191210140077751713934) (lf 131955624009812) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 1080969474288910366) (lf 8523341883) (lf 8523341883)) (node (lf 1728715) (lf 1044957718626762766) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3539279) (lf 90170691289124) (lf 1138699)) (node (lf 57728186064937) (lf 774702701744455704) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 7379508371979579588652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1004396186532397094) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 89620398440472) (lf 8560226089090658467876) (lf 44531361898505)) (node (lf 3288670225) (lf 1080987066072563736) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 954863185017077814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 127557509644344) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 864785690750451747) (lf 1071984262045827128) (lf 3691241495)) (node (lf 1107989974220161174) (lf 131953878056988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632852) (lf 950357387037261832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 765686707202113544) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 7231862345302922264590) (lf 9463472261)) (node (lf 1008911880453030032) (lf 837748699420655632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592313) (lf 819754091852234792) (lf 4362592313) (lf 4362592313)) (node (lf 6241755165) (lf 950363984912433172) (lf 6241755165) (lf 6241755165))) (node (node (lf 15944059559947) (lf 3539297) (lf 1044928582776586282) (lf 15944059559947)) (node (lf 26941055131661) (lf 7084261376612771282968) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 1080969475228434476) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1099000915765919782) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817679) (lf 94568939094044) (lf 1044926379994841126) (lf 114909770817679)) (node (lf 133603213631667) (lf 94560953106460) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 131953878614074) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 950373883738456132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 107214464335924) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 1008918473160097820) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 1004384090159480844) (lf 974871) (lf 974871)) (node (lf 958573) (lf 1044909887320424456) (lf 958573) (lf 958573)))) (node (node (node (lf 4764852231) (lf 3178809) (lf 8781505941087655018510) (lf 4764852231)) (node (lf 125906229502117) (lf 927820693310341136) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 918836583665713192) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348696) (lf 14161281080) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552868493) (lf 3359091) (lf 1071961175657136190) (lf 112711552868493)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 7379562419573154644020) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 1071979318270083114) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 116561319460892) (lf 8560172049193664806954) (lf 12013723795)) (node (lf 7852204085) (lf 900814488306286620) (lf 7852204085) (lf 7852204085)) (node (lf 132505178595529) (lf 1080980471687053376) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587536) (lf 5239505895649074839560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972865490711117960) (lf 864793393975787578) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126002723126591642) (lf 864777994169024542) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 1004407179904008204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227907) (lf 7674485122781442850828) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3522833) (lf 765688905688498188) (lf 155659)) (node (lf 10551960982613777367054) (lf 131954483134528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592315) (lf 8264961087021922041886) (lf 4362592315) (lf 4362592315)) (node (lf 1007691) (lf 950352989393338382) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499207) (lf 3293509) (lf 6567806583544469602324) (lf 110510650499207)) (node (lf 26940786663433) (lf 7527136352371890192400) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 112158642372648) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 950363985986175012) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955783) (lf 878288798419763216) (lf 1062939679261065252) (lf 113810124955783)) (node (lf 4228210703) (lf 7822284261949826400280) (lf 4228210703) (lf 4228210703)) (node (lf 130306155323589) (lf 7600923349557583544374) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 116010422566962) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 131952335372318) (lf 1044949469739221040) (lf 810731505810817156)) (node (lf 34638441930775) (lf 918834384642424860) (lf 34638441930775) (lf 34638441930775)) (node (lf 696403) (lf 950337595827666952) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 6125057697579801018376) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 9002677718788222386190) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 16107724926) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 1080973872335487006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 1071979316391034894) (lf 1663131) (lf 1663131))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 1044925284241702948) (lf 80396297311661228071944203)) (node (lf 90068884532266470469812234) (lf 864774695634042904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 810742499382820908) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 116009617260582) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 878300893584719896) (lf 8781695104366632828964) (lf 44533509398541)) (node (lf 11215908654132547092496) (lf 774706000279355420) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028331806735) (lf 7379562422871689527354) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 130856044576824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 819754099167117364) (lf 8781587032269226901566) (lf 10268893319)) (node (lf 31339772813353) (lf 927847081589604380) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 950367282642059272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007273) (lf 74770549178376) (lf 2007273) (lf 2007273)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 8781397854696597929998) (lf 10000375941)) (node (lf 417827) (lf 927820693310242832) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 954862082686615592) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 1044951121959649300) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3309923) (lf 10737877040) (lf 42334217707533)) (node (lf 3288703013) (lf 711652312464211992) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443769540) (lf 1080976072298299436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 116009885696042) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817673) (lf 100066497314844) (lf 8781713119864653971494) (lf 114909770817673)) (node (lf 8929061901273685835922) (lf 105557411561500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1080973874617188416) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436235982) (lf 1098994320709419076) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10330573028832560971784) (lf 864791188510081078) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124557991190806554) (lf 1008919572671741980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777863) (lf 1004392886252634124) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902529118) (lf 7231979435594699227144) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 8560226076996030562318) (lf 13355786375)) (node (lf 1026919682161262724) (lf 79173293244432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 131953878057000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 116012436684880) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918828891648401546) (lf 3449251) (lf 6272640672762163413028) (lf 918828891648401546)) (node (lf 129753983303820) (lf 7822230218754297856024) (lf 129753983303820) (lf 129753983303820)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 122607492284464) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190509587) (lf 16107724828) (lf 936846584397054000) (lf 46731190509587)) (node (lf 7852171301) (lf 1008900880973791260) (lf 7852171301) (lf 7852171301)) (node (lf 123709085556937) (lf 131954281267264) (lf 123709085556937) (lf 123709085556937)) (node (lf 8255332403) (lf 7674476113383164837896) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 918841538850160698) (lf 3959660571) (lf 3959660571)) (node (lf 3959857181) (lf 1008893184392364062) (lf 3959857181) (lf 3959857181)) (node (lf 6510288969) (lf 1004417075508805644) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 765699906978791436) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 882782497342357516) (lf 1204357)) (node (lf 105014166282395) (lf 927851487487967304) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956087) (lf 8264979101420431556638) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 950357387439915022) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3424585) (lf 81367618945044) (lf 110511187370117)) (node (lf 57727112241161) (lf 1080969473349386256) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1008922871206674472) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 1004417077119418404) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764490) (lf 878304191582781456) (lf 936838887815708708) (lf 927828394321764490)) (node (lf 7449600039) (lf 7822320290746845429784) (lf 7449600039) (lf 7449600039)) (node (lf 130306960629957) (lf 864791192469504054) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1062965522482430002) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 107214597963816) (lf 1062977062656868400) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 131953609588764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 122606285029384) (lf 1990867) (lf 1990867)) (node (lf 1103514964915290292) (lf 7674584199774221926408) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 87970460139534) (lf 2483101701)) (node (lf 123705863905425) (lf 7084234350616960499728) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691372703) (lf 1080980469405351966) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 950350790772703252) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3440987) (lf 91270202916902) (lf 13624254603)) (node (lf 837764100167843978) (lf 954846689523630104) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485861384) (lf 1080963977670213676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 950373881725190182) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 878307490654584856) (lf 855775192826642470) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 864777994168942620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929432590) (lf 8265006138411358617658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 950367286265937982) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 900827139937992756) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 105561572507676) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 1044957718224109576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1044909887320358920) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 936826793187737614) (lf 13221666949)) (node (lf 1466531) (lf 79173293146128) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 837769590141796392) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 1098994317488193556) (lf 1040479) (lf 1040479))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 129753110380592) (lf 81000834017453136398098442)) (node (lf 59926672416781) (lf 864774695634141208) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 1080987067414741036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1004410480452206634) (lf 16577847527) (lf 16577847527))) (node (node (lf 936836693155233932) (lf 105557411520540) (lf 1062942977795948586) (lf 936836693155233932)) (node (lf 31339638579221) (lf 116553870016540) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 8265060184905422045248) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 1098994321514725456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954912905) (lf 954870335600754742) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 131955623100444) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 1004396184787566604) (lf 2023635) (lf 2023635)) (node (lf 115457101795695841518534718) (lf 8560226073697495678984) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 8781713106670514438158) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 8264952072126085890064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 927847081589604392) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 129756533358700) (lf 876647) (lf 876647))) (node (node (lf 1140973579) (lf 3416479) (lf 7674593222366639472676) (lf 1140973579)) (node (lf 4228259883) (lf 7084369463003828371480) (lf 4228259883) (lf 4228259883)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 122608297689136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190509573) (lf 810737553727979550) (lf 127550328602672) (lf 46731190509573)) (node (lf 134702322573461) (lf 837768490630152220) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 1080977173957427276) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846348531) (lf 639585917635510280) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579275) (lf 107214866989114) (lf 10671579275) (lf 10671579275)) (node (lf 483357) (lf 6715389548831227346974) (lf 483357) (lf 483357)) (node (lf 14564368585) (lf 1062972117002059788) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 1044923083876270092) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1071933684510490636) (lf 1204359)) (node (lf 8191075032088930599054) (lf 927853686511222860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 7527136360068471586846) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 950363984509779982) (lf 1810587) (lf 1810587))) (node (node (lf 900799099506311300) (lf 3457357) (lf 8781505944386189901844) (lf 900799099506311300)) (node (lf 31338833158153) (lf 1080987065535692816) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 123153758814248) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1062972118612672548) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 1098968476816965668) (lf 9346855575561)) (node (lf 11142328850567259275278) (lf 1080977170467766296) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8707854109071898132676) (lf 8265069186607118663734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 116011630624824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 123158389325864) (lf 1098976173398360114) (lf 2080579607)) (node (lf 105015642841239) (lf 918836583665713180) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995510293) (lf 950352988990685192) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800631) (lf 747672308692598792) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1071944681774759950) (lf 4630618117)) (node (lf 1008894837821472912) (lf 79167521783824) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105565935583390) (lf 131951999565854) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820749) (lf 122605479002132) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 3440993) (lf 1071947981517602854) (lf 11476885643)) (node (lf 1053944578863022218) (lf 711652306692849688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147913) (lf 7527136367765052981292) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1062972118746890278) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992845) (lf 131954482806808) (lf 1071947978161651750) (lf 88520417992845)) (node (lf 133602945179827) (lf 954849988058529820) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 1080980471284400186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 1062972120357503038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 131953475354659) (lf 1253401) (lf 1253401)) (node (lf 94298575369917379513745432) (lf 131954817695772) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974931) (lf 1071979315988381704) (lf 974931) (lf 974931)) (node (lf 16846315707) (lf 7674647250169005228040) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 8781451897892126474254) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 711647914417700880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1008906378532012072) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 116009886548010) (lf 1826975) (lf 1826975))) (node (node (lf 112709673787531) (lf 3309933) (lf 1098976176351641650) (lf 112709673787531)) (node (lf 7315234829) (lf 83571339755544) (lf 7315234829) (lf 7315234829)) (node (lf 5302214667) (lf 819754096684089396) (lf 5302214667) (lf 5302214667)) (node (lf 15503777959) (lf 1044957720505810986) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 109962102112284) (lf 1071950177184972842) (lf 3422740499)) (node (lf 7852171315) (lf 810742494416699420) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573325) (lf 8265069192104676802624) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177961) (lf 1099005866588143720) (lf 16175177961) (lf 16175177961))) (node (node (lf 7969714099905612644488) (lf 131953609695286) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 16107159580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 1004400582834143244) (lf 1826967) (lf 1826967)) (node (lf 16175079617) (lf 720654015100207116) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 801728704534691860) (lf 22541666230281)) (node (lf 126455045701766) (lf 1080963975791165456) (lf 126455045701766) (lf 126455045701766)) (node (lf 125907840311429) (lf 105561572507688) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 950350791846445092) (lf 1892581) (lf 1892581))) (node (node (lf 5301739535) (lf 3441023) (lf 7674611236765148987428) (lf 5301739535)) (node (lf 3288653839) (lf 7084387477402337886232) (lf 3288653839) (lf 3288653839)) (node (lf 100344827885064449117683724) (lf 1008905281033994292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 122609505796144) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371656237060) (lf 878304192522305566) (lf 936853181466918960) (lf 83418980840616371656237060)) (node (lf 134152566751380) (lf 927840484519739420) (lf 134152566751380) (lf 134152566751380)) (node (lf 132505178546321) (lf 1080987069696442446) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 720657313366704136) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 918841539252813888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532525) (lf 774706005782396958) (lf 532525) (lf 532525)) (node (lf 1843417) (lf 1099000914021089292) (lf 1843417) (lf 1843417)) (node (lf 3178765) (lf 738667307924226060) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8707601870102859120652) (lf 90117)) (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 368669) (lf 810734802801426462) (lf 368669) (lf 368669)) (node (lf 761931) (lf 1004392886386851854) (lf 761931) (lf 761931))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 738671706507608084) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1080966174814453776) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 927853678659469352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 122606552743972) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431687) (lf 878285499884830736) (lf 882795691481890852) (lf 113809185431687)) (node (lf 4228210727) (lf 7379562404179991855128) (lf 4228210727) (lf 4228210727)) (node (lf 112713566560397) (lf 1080966177364590646) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 130856849883184) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 954870333990141982) (lf 1044942872669356080) (lf 117108257235077)) (node (lf 31339772796967) (lf 837769590141796380) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 14160748592) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662549) (lf 87970057486344) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8707908114877520871436) (lf 1597579)) (node (lf 88521357598865) (lf 116561319805012) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705567) (lf 864777998329970718) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1062965520066510862) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3375445) (lf 801730904363253796) (lf 1006739467)) (node (lf 57727649128457) (lf 810731499300290584) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 116009617195046) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 107212584484888) (lf 8707800041680603316260) (lf 44533509398543)) (node (lf 4362477585) (lf 1008889887871205400) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 1080987068085829686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 127558314950712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691175943) (lf 864785697394393132) (lf 7674728344649111994430) (lf 3691175943)) (node (lf 1107986125593821334) (lf 102263037575196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510330671253) (lf 116007603994632) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 7674584203072756809742) (lf 10000343173)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 864790088797028392) (lf 4362592305) (lf 4362592305)) (node (lf 761885) (lf 1004407180440879124) (lf 761885) (lf 761885))) (node (node (lf 15944059559941) (lf 3162467) (lf 1062942981286101034) (lf 15944059559941)) (node (lf 3020251173) (lf 7822131139562495524888) (lf 3020251173) (lf 3020251173)) (node (lf 128106595131529) (lf 864785694911365164) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 116009885630506) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520417976457) (lf 107213926793244) (lf 8560145025396877279270) (lf 88520417976457)) (node (lf 133603213598867) (lf 98959536488476) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 7600959383852160712768) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268774) (lf 1062965523690389572) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560988180) (lf 878304194132918326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341811) (lf 131955086163996) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038938879508502) (lf 116009215295500) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 958557) (lf 1062924286098341896) (lf 958557) (lf 958557)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 7674728318260832927758) (lf 9597689991)) (node (lf 810742502000967812) (lf 954842291477217296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734143692805) (lf 927843783054671912) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 14966587448) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835717) (lf 3424627) (lf 1044949473497514064) (lf 112711552835717)) (node (lf 95119165653132) (lf 1080958478769815576) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772278987) (lf 7527136372163099492404) (lf 15772278987) (lf 15772278987)) (node (lf 16175145191) (lf 1098994318964588586) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 123156241842204) (lf 8560226092389193351210) (lf 12013756563)) (node (lf 31339638464533) (lf 918828887084204060) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858284177) (lf 954868682575216704) (lf 114912858284177) (lf 114912858284177)) (node (lf 1990771) (lf 720652915320127496) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 864793387533336634) (lf 1269787) (lf 1269787)) (node (lf 4362559533) (lf 918821190502776862) (lf 4362559533) (lf 4362559533)) (node (lf 6510288981) (lf 950367282910494732) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 8781289767206029213708) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 7674611223571009454092) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 105564056043584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 1080963976730689566) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1004396184921784334) (lf 614427) (lf 614427))) (node (node (lf 110511187370119) (lf 3342661) (lf 765693304271880212) (lf 110511187370119)) (node (lf 57727649128487) (lf 7600923328666862616592) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 1008919572671741992) (lf 6912811079) (lf 6912811079)) (node (lf 1990891) (lf 1004407181514620964) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 107212047712272) (lf 1071946878650023972) (lf 711647915559436422)) (node (lf 7449600043) (lf 8265006119719660945432) (lf 7449600043) (lf 7449600043)) (node (lf 114912724033677) (lf 7822284278442500816950) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 122607492333618) (lf 16846250155) (lf 16846250155))) (node (node (lf 954846693886673028) (lf 131954482855966) (lf 1062963868517138480) (lf 954846693886673028)) (node (lf 34638307680279) (lf 927841584031383580) (lf 34638307680279) (lf 34638307680279)) (node (lf 942163) (lf 1004380791356112904) (lf 942163) (lf 942163)) (node (lf 16443547829) (lf 6272631650169745866760) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3490079) (lf 747685508603494414) (lf 1089541)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 8265060166213724373022) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 1098994317085540366) (lf 2056347) (lf 2056347))) (node (node (lf 9597722763) (lf 3424599) (lf 1062939682751217700) (lf 9597722763)) (node (lf 102815948431499) (lf 900803493189877784) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 7084369473998944649260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 122606687027238) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398537) (lf 878301993096364056) (lf 765703199339659302) (lf 44533509398537)) (node (lf 1466419) (lf 810734797835190300) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 7527136375461634375738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218401956012) (lf 130856849883192) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12282175639) (lf 864790095440904244) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 954868679756480540) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 950373879711924232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007257) (lf 855758700152225800) (lf 2007257) (lf 2007257)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 765690005200125966) (lf 11074117765)) (node (lf 1351843) (lf 954842291477118992) (lf 1351843) (lf 1351843)) (node (lf 12953575585) (lf 1008905279020367912) (lf 12953575585) (lf 12953575585)) (node (lf 123160135106764) (lf 1062965520469164052) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 107762877497392) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 810731499300388888) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 918828890439909420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 950363986388828202) (lf 16577798375) (lf 16577798375))) (node (node (lf 720655664502898824) (lf 107214597963804) (lf 93462246850602) (lf 720655664502898824)) (node (lf 1482805) (lf 109955994943516) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 900825487046672448) (lf 44535523123217) (lf 44535523123217)) (node (lf 131407344877774) (lf 1044951125986181200) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520954929301) (lf 878307492667850806) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 131955220398108) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 950350790235832332) (lf 2023641) (lf 2023641)) (node (lf 14093884496544902398014) (lf 7674701293364533772296) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3178813) (lf 8781587005880947834894) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 7084324422609508073488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 102263037575208) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 122609506451536) (lf 843877) (lf 843877))) (node (node (lf 918828891447050372) (lf 3187075) (lf 747687701318516772) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 1080969475765305396) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 14160429104) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004497941) (lf 13087260700) (lf 1071954575231434800) (lf 29139004497941)) (node (lf 7852171285) (lf 131952938418204) (lf 7852171285) (lf 7852171285)) (node (lf 132505178579145) (lf 1080976074177347656) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395719213236274) (lf 8707493781512778776584) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080595987) (lf 954870335869190202) (lf 2080595987) (lf 2080595987)) (node (lf 483381) (lf 131951998861342) (lf 483381) (lf 483381)) (node (lf 6510288921) (lf 1044951121422778380) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 87970325856268) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 936825693676109836) (lf 1335429)) (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 1080966175753977886) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 1004400582968360974) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3293515) (lf 936830091722620948) (lf 110511187435657)) (node (lf 31339370061861) (lf 864770301748576272) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 131955623100456) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 1044951123033391140) (lf 1990819) (lf 1990819))) (node (node (lf 927828394321764486) (lf 864780748316999696) (lf 1044925280483213348) (lf 927828394321764486)) (node (lf 7449403407) (lf 1080973871932833816) (lf 7449403407) (lf 7449403407)) (node (lf 121509793800333) (lf 1080973873946099766) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1071972721737187378) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087250813060) (lf 105564055535656) (lf 1071984262045827120) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 100064014286876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 1004392885984198664) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 855771899660582926) (lf 4630585349)) (node (lf 123708011454617) (lf 7822104113566684741648) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911309471) (lf 954849990877544478) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 950352989795991572) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403045515) (lf 3318163) (lf 91270202982438) (lf 10403045515)) (node (lf 1053944578930204834) (lf 1008889885857382424) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147973) (lf 7084387488397454164012) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1044951123167608870) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 936839987327270950) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 900806791724777500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 1080969476167958586) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 950373883335802942) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 927840490224205876) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 927851479636181020) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 1062965519663857672) (lf 729159) (lf 729159)) (node (lf 1040507) (lf 1062924286098276360) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 1044913185855242254) (lf 13221798021)) (node (lf 1351717) (lf 711647908646338576) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 864791188308672552) (lf 581699) (lf 581699)) (node (lf 778271) (lf 122606553661476) (lf 778271) (lf 778271))) (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 130852622024752) (lf 81000834017453136196747268)) (node (lf 3020201997) (lf 927825091356852248) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 7084369478396991160372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 950373881993625642) (lf 16040911047) (lf 16040911047))) (node (node (lf 936836693155233928) (lf 105564055535644) (lf 801734195918815274) (lf 936836693155233928)) (node (lf 64325255864371) (lf 123151745089564) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 1080976073640476736) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194345) (lf 1062977069569114216) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307280490633) (lf 1008913531129298998) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610987) (lf 116556688949276) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 116007872364556) (lf 1728663) (lf 1728663)) (node (lf 1974497) (lf 8707800026287440527368) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13356032135) (lf 3309885) (lf 738678309751390228) (lf 13356032135)) (node (lf 127005875298439) (lf 1080962876279521296) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 954868679756480552) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 130856044986478) (lf 942183) (lf 942183))) (node (node (lf 1140973575) (lf 3359103) (lf 8560036937906308562980) (lf 1140973575)) (node (lf 3288686607) (lf 8264961083723387158552) (lf 3288686607) (lf 3288686607)) (node (lf 59928820162573) (lf 1080980470881746996) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 116011630624816) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 878300893987373086) (lf 129749620293680) (lf 46732801187861)) (node (lf 134702322458773) (lf 864790088797028380) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579089) (lf 1080980472492359756) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880243) (lf 7231763262812585050120) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550660251) (lf 900825489529700416) (lf 12550660251) (lf 12550660251)) (node (lf 4362510365) (lf 7084324430306089467934) (lf 4362510365) (lf 4362510365)) (node (lf 1777877) (lf 1071972719187050508) (lf 1777877) (lf 1777877)) (node (lf 3293449) (lf 1062937482385784844) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 8707745985290935238668) (lf 1335431)) (node (lf 8191210140627843104918) (lf 131955087138892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 7600923336363444011038) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1004407180038225934) (lf 1827019) (lf 1827019))) (node (node (lf 900803497552822404) (lf 3359055) (lf 7674728321559367811092) (lf 900803497552822404)) (node (lf 57728185999397) (lf 131951060041744) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 16107159592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 1071972720797663268) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 8560145024297365651492) (lf 26939175854093)) (node (lf 3288703017) (lf 8265096191712208519192) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 1080977172481032246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 122608700391480) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910023) (lf 16107724840) (lf 936853181466918968) (lf 1677910023)) (node (lf 100617327796375) (lf 927843783054671900) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1004396184519131144) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 7674593206973476683784) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 6125057700878335901710) (lf 2483200005)) (node (lf 1008911880453079192) (lf 774698303697944592) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105565935550622) (lf 864785690750451752) (lf 105565935550622) (lf 105565935550622)) (node (lf 761941) (lf 950357387842568212) (lf 761941) (lf 761941))) (node (node (lf 13624500363) (lf 3473761) (lf 93469226172458) (lf 13624500363)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7600923344060025405484) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1071972720931880998) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 107212585287704) (lf 1098969576328527910) (lf 114908697059469)) (node (lf 102816485367955) (lf 1008893184392282140) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 954865384040333370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1071972722542493758) (lf 8523735119) (lf 8523735119))) (node (node (lf 31337759301641) (lf 131953476263988) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616424) (lf 109959619084316) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778263) (lf 1098994316682887176) (lf 778263) (lf 778263)) (node (lf 16846250171) (lf 855758700152291336) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 936826793187803150) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 837748699420753936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 131953609588776) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 122606956314666) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3342701) (lf 127554087092280) (lf 112711552835723)) (node (lf 95119232770189) (lf 6641602569237720039448) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 7084387492795500675124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 1062965521945559082) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 109964249595932) (lf 1098971775351849002) (lf 10134659219)) (node (lf 64324987412501) (lf 819749693805658140) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595533) (lf 1080977173152120896) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 1071986467847127148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972865490711134356) (lf 131954483052598) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078634) (lf 810734797835272222) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 116007872430092) (lf 2023623) (lf 2023623)) (node (lf 16107962560) (lf 6051171644292049518604) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 87970862792724) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 819734305474789392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 918844280247222312) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 1004393987374891044) (lf 1925349) (lf 1925349))) (node (node (lf 5301854223) (lf 3473791) (lf 8560054952304818077732) (lf 5301854223)) (node (lf 7449485351) (lf 7822257240352062128152) (lf 7449485351) (lf 7449485351)) (node (lf 100344827939109294114947084) (lf 131953475960884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 127558314950704) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 1044939574134423600) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 954862082686615580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132506252353681) (lf 1080987070099095636) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679253) (lf 666607514862911496) (lf 7852679253) (lf 7852679253))) (node (node (lf 1946378261) (lf 927847087293972544) (lf 1946378261) (lf 1946378261)) (node (lf 532509) (lf 6715425577628246376478) (lf 532509) (lf 532509)) (node (lf 15101272217) (lf 950340894765252622) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 738667308461096972) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 747674507178983436) (lf 155653)) (node (lf 10551960982613777399830) (lf 1008913531800387648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11658630516849915559964) (lf 7084369466302363254814) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1007709) (lf 950350790370050062) (lf 1007709) (lf 1007709))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 9002749779680795328532) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 837748703984304144) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 1008918473160097832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 116009483042852) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 89619861569552) (lf 936838887815643172) (lf 113810124972175)) (node (lf 2886000655) (lf 7527136356769936703512) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871693) (lf 7379562420672666271798) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 134154579509296) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 1008913529518686238) (lf 1062957271447273520) (lf 117110136316053)) (node (lf 65424767508531) (lf 864791188308672540) (lf 65424767508531) (lf 65424767508531)) (node (lf 8855446076609772716176) (lf 950336496316022792) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16443662517) (lf 936836692550746120) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3408159) (lf 720657313769357326) (lf 1335443)) (node (lf 106113677910169) (lf 131956429316192) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309023) (lf 7822320294045380313118) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1062972117136277518) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3391829) (lf 90170691354660) (lf 2885787659)) (node (lf 57728185999369) (lf 819738698689249304) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 7822230229749414133804) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 122606686961702) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 878288798956634136) (lf 9002947946860493013028) (lf 26939175837705)) (node (lf 26941055115281) (lf 131951596912664) (lf 26941055115281) (lf 26941055115281)) (node (lf 1695823) (lf 1008906380545622070) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 129756532932664) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268893331) (lf 864785690951942188) (lf 8560172060188781084734) (lf 10268893331)) (node (lf 1107989974220062870) (lf 900825483422728220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134705007206549) (lf 122604673761288) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023669) (lf 7674611221371986198536) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 8560027918612425900046) (lf 11074084997)) (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 900818886352863272) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 950367283447365652) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957921293) (lf 3195235) (lf 1071950180540858410) (lf 24740957921293)) (node (lf 3020251149) (lf 8264852997332330070040) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013001) (lf 900814491930394668) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 122606955397162) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 98966985670684) (lf 8781505954281794551846) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 100059182333980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 7822320312737077985344) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 1062972120760156228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84628054252196339615170568) (lf 864791188308672547) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228341803) (lf 112158642372636) (lf 4228341803) (lf 4228341803)) (node (lf 1777875) (lf 122606285062156) (lf 1777875) (lf 1777875)) (node (lf 893021) (lf 1071931485487300616) (lf 893021) (lf 893021)))) (node (node (node (lf 10134560903) (lf 3227961) (lf 8560172033800502018062) (lf 10134560903)) (node (lf 1026919682631049378) (lf 1008885487810969616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 954865381221548072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 122608298491966) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 774698310208405636) (lf 3277173) (lf 1071984265401319528) (lf 774698310208405636)) (node (lf 129753983303844) (lf 6715425574329711493144) (lf 129753983303844) (lf 129753983303844)) (node (lf 13893197963) (lf 7600923348458071916596) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 1099000916034355242) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 123158389325852) (lf 8707800044979138199594) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 927836086473162780) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573265) (lf 1080987068756918336) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 630578717843881992) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080612379) (lf 878307492936286266) (lf 2080612379) (lf 2080612379)) (node (lf 4362559517) (lf 927828389891735582) (lf 4362559517) (lf 4362559517)) (node (lf 5973385289) (lf 1004410478438940684) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 738678309214519308) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 8707628891700623392780) (lf 1106053)) (node (lf 88521357615255) (lf 107215269642304) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823350956091) (lf 819742002056183838) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 116008006582286) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3162439) (lf 9002776801278559600660) (lf 84122371432581)) (node (lf 31338833174537) (lf 7822284257551779889168) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 131955220398120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 950367284521107492) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 878300893047848976) (lf 801730897383931940) (lf 7600770206283894702214)) (node (lf 7449436175) (lf 1080969473886257176) (lf 7449436175) (lf 7449436175)) (node (lf 130306960662733) (lf 8265006136212335362102) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 950367285460631602) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087250813074) (lf 107212987940894) (lf 1071971067906097200) (lf 954862087250813074)) (node (lf 93694038668630720082395158) (lf 954863182198259740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745107) (lf 950340894362599432) (lf 1745107) (lf 1745107)) (node (lf 16443416757) (lf 738665108900970504) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 872488965) (lf 3522847) (lf 765699907113009166) (lf 872488965)) (node (lf 123708011454623) (lf 5829855753602429288464) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 1080977170870419486) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 116009215361044) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10403029131) (lf 3359067) (lf 1098968479770247204) (lf 10403029131)) (node (lf 129205167038635) (lf 918817891967795224) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135164195684672269221896) (lf 7379517379178834346028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1004407181648838694) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035244958226898321416) (lf 878304192119652376) (lf 8781415882289246978086) (lf 10035244958226898321416)) (node (lf 92484965266054652776169490) (lf 819741997224149020) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 7600923351756606799930) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 134154579509304) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 1008911876090232860) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 1004417075240370184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1908953) (lf 882780298319101960) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 8781415869095107444750) (lf 13221601413)) (node (lf 1368227) (lf 1008885487810871312) (lf 1368227) (lf 1368227)) (node (lf 12953567392) (lf 131953475354664) (lf 12953567392) (lf 12953567392)) (node (lf 794719) (lf 1062972117538930708) (lf 794719) (lf 794719))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 114359947362352) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 819738698689347608) (lf 3288702989) (lf 3288702989)) (node (lf 8560226109437932765320) (lf 8265096202707324796972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1004407181917274154) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674566190327676371080) (lf 102265520603164) (lf 936842186350526506) (lf 7674566190327676371080)) (node (lf 3825639475) (lf 112155286634524) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412305) (lf 7600977398250670227520) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 1062965524495695952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 900827140072210486) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 113258154016796) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777815) (lf 1004393985764278284) (lf 1777815) (lf 1777815)) (node (lf 14093884496544365527102) (lf 8560145008904202862600) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3195197) (lf 8707908115977032499214) (lf 11208351879)) (node (lf 1368103) (lf 6862999522521609830416) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 900825483422728232) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 127557510103144) (lf 876645) (lf 876645))) (node (node (lf 918828891648401540) (lf 3219847) (lf 747687701855387684) (lf 918828891648401540)) (node (lf 129753983254668) (lf 1080962876816392216) (lf 129753983254668) (lf 129753983254668)) (node (lf 42336231399437) (lf 864790092957876276) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 14965735472) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 107212987236382) (lf 104457765847088) (lf 46731190542357)) (node (lf 99517816152213) (lf 94566456066076) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 1080977173688991816) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846332147) (lf 720654014831771656) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 131953878056995) (lf 3959676955) (lf 3959676955)) (node (lf 3959791645) (lf 86869874638878) (lf 3959791645) (lf 3959791645)) (node (lf 5973286937) (lf 1044957718492545036) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 87970325921804) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1044912086343614476) (lf 1597573)) (node (lf 105014166282391) (lf 131954818703432) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523358271) (lf 837756400565698590) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 116008006647822) (lf 1810635) (lf 1810635))) (node (node (lf 684626317392527492) (lf 3342667) (lf 801722101290909716) (lf 684626317392527492)) (node (lf 26940786647049) (lf 7822320286348798918672) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 116556688949288) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 1044957720103157796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927828394254614662) (lf 878307490117713936) (lf 1062939679261130788) (lf 927828394254614662)) (node (lf 7449600015) (lf 8265060162915189489688) (lf 7449600015) (lf 7449600015)) (node (lf 130305886822541) (lf 900819989488533558) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 116011227922488) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 107215269134376) (lf 1099005860212703280) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 864793387331960860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 950350789967396872) (lf 1744981) (lf 1744981)) (node (lf 8523800691) (lf 8707601867903835865096) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 936836692953399310) (lf 1409392645)) (node (lf 123708011454609) (lf 1080947483116503056) (lf 123708011454609) (lf 123708011454609)) (node (lf 105565935583414) (lf 1080987066475216926) (lf 105565935583414) (lf 105565935583414)) (node (lf 794717) (lf 1004396185324437524) (lf 794717) (lf 794717))) (node (node (lf 11476787339) (lf 3375457) (lf 855775199403425830) (lf 11476787339)) (node (lf 1053936882281627786) (lf 131951596109848) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 1080966176693501996) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1044957720237375526) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605734408) (lf 954870333587488792) (lf 1044926379994775590) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 918821190502694940) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 864793391492759610) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735147) (lf 1044951124778221630) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159239) (lf 1008905283517022260) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 954873077803057180) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 1062972116733624328) (lf 974937) (lf 974937)) (node (lf 1007675) (lf 1098953083654111240) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7231862348606289805445) (lf 3227955) (lf 1062927584633159694) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 6715326490739862650896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 927841584031383592) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 116009618112550) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136398098436) (lf 3195245) (lf 97867272749106) (lf 81000834017453136398098436)) (node (lf 7315234853) (lf 954846689523728408) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1004417077522071594) (lf 16040911015) (lf 16040911015))) (node (node (lf 936836693155217544) (lf 105557613084700) (lf 8781451913285289263146) (lf 936836693155217544)) (node (lf 3557187621) (lf 16106455068) (lf 3557187621) (lf 3557187621)) (node (lf 53331750363153) (lf 918839885556187200) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074449) (lf 1062977070374420584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394313) (lf 131953609588771) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 131956428505116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 122604942131212) (lf 1827015) (lf 1827015)) (node (lf 1974465) (lf 8781587002582412951560) (lf 1974465) (lf 1974465)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 747685509006147604) (lf 7305658333200028598407)) (node (lf 100066766635142) (lf 6863008529720864587792) (lf 100066766635142) (lf 100066766635142)) (node (lf 125908377247941) (lf 1008911876090232872) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 130856850292846) (lf 942187) (lf 942187))) (node (node (lf 2080514063) (lf 3383707) (lf 765702099828031524) (lf 2080514063)) (node (lf 7449485355) (lf 1080963976328036376) (lf 7449485355) (lf 7449485355)) (node (lf 59928551661581) (lf 954862085505450036) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 122608700391472) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 819744752982736926) (lf 134148203675696) (lf 83417800140907063963435012)) (node (lf 99517749035156) (lf 900818886352863260) (lf 99517749035156) (lf 99517749035156)) (node (lf 132506252353737) (lf 1080987069562224716) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846315699) (lf 7674485120582419595272) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 532533) (lf 7822194193255813709854) (lf 532533) (lf 532533)) (node (lf 14564368537) (lf 1071979316256817164) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 8707800028486463782924) (lf 1597575)) (node (lf 8191210140627843104910) (lf 112163273293900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 7822284265248361283614) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1004417075643023374) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609030) (lf 3440975) (lf 747687708834709540) (lf 900803498022609030)) (node (lf 57727112224777) (lf 711652306021744664) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 6715425585324827770924) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1071979317867429924) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 131954482741264) (lf 8707718976887310499876) (lf 44531361898509)) (node (lf 3288702993) (lf 1080980469002698776) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 8265096208204882935862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 116012436029496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 13087260712) (lf 1071971067906097208) (lf 3691192343)) (node (lf 855784546461073558) (lf 954865381221548060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 116007603929096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 8560036922513145774088) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 738668407435853838) (lf 4630683653)) (node (lf 1008911880453079184) (lf 810727101253779472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015844192414) (lf 954857684640038952) (lf 105015844192414) (lf 105015844192414)) (node (lf 6241820701) (lf 116008409301012) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 93469226237994) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 6641539518842936737816) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7822284272944942678060) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1071979318001647654) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992841) (lf 107212987154460) (lf 8781451911086266007590) (lf 88520417992841)) (node (lf 133603213615283) (lf 131951998779420) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 1080987068354265146) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 1071979319612260414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 131954483036212) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 927853678659469340) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974919) (lf 1004380791624548364) (lf 974919) (lf 974919)) (node (lf 138004951548090) (lf 882780298319167496) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 1044913185855307790) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 900799095143464976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 100064014286888) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 14161281072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3285391) (lf 130852622024760) (lf 95117487743109)) (node (lf 130303739125925) (lf 7084324427007554584600) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 8264979113515059462196) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 1062972119015325738) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 113262784528412) (lf 8781505956480817807402) (lf 10403094675)) (node (lf 3825639461) (lf 837764092583575580) (lf 3825639461) (lf 3825639461)) (node (lf 114912858316945) (lf 927847084810944576) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177937) (lf 1099008065611399276) (lf 16175177937) (lf 16175177937))) (node (node (lf 972861642219094152) (lf 107214598553654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078618) (lf 819741997224230942) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 122604942196748) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 6124958620587021942796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 936836693356052500) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 7084387473004291375120) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 927851479636181032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 950352990869733412) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3506559) (lf 8707628904894762926116) (lf 87420906365067)) (node (lf 4228259855) (lf 8264979098121896673304) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114897932) (lf 7084387493895012302902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 129756532932656) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 1062953972912341040) (lf 117108257235091)) (node (lf 134152566636692) (lf 1008905279020367900) (lf 134152566636692) (lf 134152566636692)) (node (lf 8855446076609906966728) (lf 1008922873220038740) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 7674512142180183867400) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946329101) (lf 927848738507571264) (lf 1946329101) (lf 1946329101)) (node (lf 3557138461) (lf 7084360459103108497438) (lf 3557138461) (lf 3557138461)) (node (lf 1777865) (lf 116009215311886) (lf 1777865) (lf 1777865)) (node (lf 3244301) (lf 7231862344203410636812) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3457297) (lf 8781397853597086302220) (lf 155655)) (node (lf 10551960982613777399822) (lf 131954281570368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 7822239229252087496734) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1004393985898496014) (lf 761883) (lf 761883))) (node (node (lf 84122371432583) (lf 3260741) (lf 747678905762365460) (lf 84122371432583)) (node (lf 31339370061863) (lf 7379562399781945344016) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 131955086164008) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 122606552809508) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955787) (lf 107212047613968) (lf 1044925280483147812) (lf 113810124955787)) (node (lf 7449436199) (lf 7600923333064909127704) (lf 7449436199) (lf 7449436199)) (node (lf 121510062301381) (lf 7527136373262611120182) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 134155384815664) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 131951998820382) (lf 1098986069003108400) (lf 117110136283269)) (node (lf 34638441930791) (lf 900819985864507420) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 1004379691844468744) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 1044923083607834632) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597587) (lf 3440927) (lf 666610813934665742) (lf 1597587)) (node (lf 123705863954585) (lf 123158389571680) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341879) (lf 8265042151815214858270) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 1071972719321268238) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3424597) (lf 936838893184614436) (lf 2885804043)) (node (lf 1400875) (lf 837753097467166744) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1080962878158569516) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 950357389050527782) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 107212584583192) (lf 8707908128071660404772) (lf 44531361882121)) (node (lf 35737416572945) (lf 86864103194652) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523139599) (lf 131953610178614) (lf 44535523139599) (lf 44535523139599)) (node (lf 1080994218402152620) (lf 129757338239032) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671562903) (lf 878307491996762156) (lf 8560226103384309628990) (lf 10671562903)) (node (lf 35737953558581) (lf 918839882200645660) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 950363984107126792) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023657) (lf 8560054936911655288840) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 8707610878401625505806) (lf 13221568645)) (node (lf 352291) (lf 918813493921284112) (lf 352291) (lf 352291)) (node (lf 4362543153) (lf 918833285130780712) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 950373880517230612) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143965709) (lf 3228003) (lf 97867272699952) (lf 42333143965709)) (node (lf 7315234859) (lf 1080950782188306456) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 950357389318963242) (lf 7449927751) (lf 7449927751))) (node (node (lf 114909770817677) (lf 107214463729692) (lf 8560226090190170095654) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 102258474024988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 8265042170506912530496) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436268750) (lf 1071979320014913604) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10330573028832560988168) (lf 864791194952532022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3959840811) (lf 954876376337989660) (lf 3959840811) (lf 3959840811)) (node (lf 1827033) (lf 950349690724188172) (lf 1827033) (lf 1827033)) (node (lf 1711434936395595868) (lf 1098953083654176776) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 8781532962685419290638) (lf 11208302727)) (node (lf 1026915284114751620) (lf 131951059337232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1008908577555300392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 116011631378500) (lf 15101206689) (lf 15101206689))) (node (node (lf 918813498284261508) (lf 3252619) (lf 1071986464424575084) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 7822284277342989189172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 116010422517808) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 16107462684) (lf 97860293378096) (lf 1220629)) (node (lf 3557072917) (lf 954857684640038940) (lf 3557072917) (lf 3557072917)) (node (lf 132505178595473) (lf 1008911878103760960) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 630578718380752904) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946378251) (lf 900827140340645946) (lf 1946378251) (lf 1946378251)) (node (lf 532539) (lf 954849988058611742) (lf 532539) (lf 532539)) (node (lf 5973385241) (lf 950373879980359692) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 747685508469276684) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 76969572433932) (lf 1138821)) (node (lf 88521357615247) (lf 918844288233209928) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592311) (lf 7084387480700872769566) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 122605076348942) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499205) (lf 3408201) (lf 801722100888240148) (lf 110510650499205)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 113258154016808) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 950373881590972452) (lf 1925283) (lf 1925283))) (node (node (lf 927820697673220230) (lf 878301992559493136) (lf 9002812838871671652388) (lf 927820697673220230)) (node (lf 4228177935) (lf 864774699795087384) (lf 4228177935) (lf 4228177935)) (node (lf 130306155323533) (lf 1080969475899523126) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 950373882530496562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 107214463729704) (lf 1098992666072973360) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 1008906378532012060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 116009215262728) (lf 1728707) (lf 1728707)) (node (lf 134705544077493) (lf 738665109437841416) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 87970460073998) (lf 1409359877)) (node (lf 106113677861009) (lf 684626310882066448) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405471) (lf 8265096195010743402526) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 950349691261059092) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3391835) (lf 765703206855852070) (lf 11476770955)) (node (lf 129205167022219) (lf 927825091356753944) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485877768) (lf 7527091331768779194412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 950367284655325222) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 864780748853870616) (lf 91263223595046) (lf 10035389073414974177288)) (node (lf 92487031319406406334308386) (lf 837756396002066460) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465358) (lf 7822284280641524072506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 134155384815672) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12282159251) (lf 900818892459933748) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 131954280759324) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 1044951121154342920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135256306680024) (lf 936823494652854280) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11074183301) (lf 3260721) (lf 855761998687109134) (lf 11074183301)) (node (lf 1400995) (lf 131951059238928) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 98964502642728) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 1071972719723921428) (lf 778319) (lf 778319))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 127554087092272) (lf 81000834017446539126980612)) (node (lf 7315267629) (lf 837753097467265048) (lf 7315267629) (lf 7315267629)) (node (lf 8560262138234951729288) (lf 1080980470344876076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 950367284923760682) (lf 15638257831) (lf 15638257831))) (node (node (lf 936828446616682632) (lf 107214866432028) (lf 1044928579018031146) (lf 936828446616682632)) (node (lf 31339638579237) (lf 113254932480028) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 7822338327135587500096) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194349) (lf 1071972723750453328) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954929289) (lf 918841538581725238) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610995) (lf 1008922871206674460) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 950352989259120652) (lf 1728711) (lf 1728711)) (node (lf 14093884494345342271550) (lf 7674728314962298044424) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 8781695092272004923406) (lf 13355835527)) (node (lf 3691323431) (lf 7084360451406527102992) (lf 3691323431) (lf 3691323431)) (node (lf 112713432342661) (lf 918839882200645672) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 127558315409512) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3391869) (lf 7010510435711887654948) (lf 1171471)) (node (lf 3288686631) (lf 810731504266543128) (lf 3288686631) (lf 3288686631)) (node (lf 59928820162629) (lf 1080977172346814516) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 116011227922480) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 114354578456624) (lf 46732801155093)) (node (lf 134702322573477) (lf 819754091852234780) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 1080987069293789256) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662515) (lf 639585917098639368) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 131954483085370) (lf 10671579283) (lf 10671579283)) (node (lf 483373) (lf 6641602572536254922782) (lf 483373) (lf 483373)) (node (lf 15101272277) (lf 1062965519932293132) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 936836692819181580) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1062926485121531916) (lf 1138823)) (node (lf 105014166282383) (lf 109964250038344) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 122605076414478) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 1098959680723943444) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 1080980468465827856) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 131956428505128) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 1062965521542905892) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1071946878650089508) (lf 1187857)) (node (lf 11142328850567661928462) (lf 1080976070956122136) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306960629901) (lf 1080976072969388086) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 122608297689144) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677910035) (lf 116561319460904) (lf 1071986461069115440) (lf 1677910035)) (node (lf 105015642841255) (lf 900822184887795740) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 1004393985495842824) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 747672308155727880) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1044923084010487822) (lf 2483134469)) (node (lf 864779649745617040) (lf 711647907975233552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 864796144299327646) (lf 1008893186406088734) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321693) (lf 116008409235476) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3408225) (lf 1044926383753330726) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 83571339657240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 7379562415175108132908) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 1062965521677123622) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 1008913529116033048) (lf 1062940778772693030) (lf 79724190736521)) (node (lf 100617462112403) (lf 927828389891653660) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 1080976073237823546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1044957721847988286) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6715326495144419672198) (lf 1008913530995081268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 1008916274136809500) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 1071972718918615048) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 801715504221143048) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 3277107) (lf 1071934784022118414) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 7084261372214724771856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 954863182198259752) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 122606687879206) (lf 1827023) (lf 1827023))) (node (node (lf 95117487743115) (lf 3244397) (lf 1071954578587369522) (lf 95117487743115)) (node (lf 59926403915789) (lf 1008889885857480728) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1080963978207084596) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1044951123436044330) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 107215269134364) (lf 9002812842170206535722) (lf 3422724115)) (node (lf 3557187605) (lf 8456044572) (lf 3557187605) (lf 3557187605)) (node (lf 114912858317001) (lf 7822347334334842257472) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194321) (lf 1071984268823871592) (lf 16175194321) (lf 16175194321))) (node (node (lf 720660063086346376) (lf 131953610481718) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 123153758814236) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 950357387305697292) (lf 2023647) (lf 2023647)) (node (lf 1843393) (lf 9002947931467330224136) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1122313) (lf 3375425) (lf 87970862727188) (lf 1122313)) (node (lf 126456052375714) (lf 7084369458605781860368) (lf 126456052375714) (lf 126456052375714)) (node (lf 117111747289221) (lf 131954280759336) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 134154579869812) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3408255) (lf 765702100364902436) (lf 43432789811215)) (node (lf 4228259879) (lf 819738703521300504) (lf 4228259879) (lf 4228259879)) (node (lf 100344237589254090412032012) (lf 1080987067951611956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 116012436029488) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980840616371454885892) (lf 878301993499017246) (lf 882809985133166640) (lf 83418980840616371454885892)) (node (lf 134152566751396) (lf 918833285130780700) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709085524113) (lf 954876379156611150) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 8781289765007005958152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 918839888039215168) (lf 12550627467) (lf 12550627467)) (node (lf 4362444829) (lf 1080958479172468766) (lf 4362444829) (lf 4362444829)) (node (lf 15101272265) (lf 1098994316951322636) (lf 15101272265) (lf 15101272265)) (node (lf 3358987) (lf 6272631652368769122316) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 8781587004781436207116) (lf 1204363)) (node (lf 8191210140627843072142) (lf 131955221356622) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 8265006123018195828766) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 1044951121556996110) (lf 1826971) (lf 1826971))) (node (node (lf 900803498022609028) (lf 3457359) (lf 765702107344224292) (lf 900803498022609028)) (node (lf 31339370061833) (lf 83565568294936) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 950352991003951142) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854089) (lf 107212048416784) (lf 8707745998485074772004) (lf 26939175854089)) (node (lf 4362477609) (lf 954846692342661144) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132620) (lf 1080980471015964726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 122609505796152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175955) (lf 878304193461829676) (lf 1098992666072973368) (lf 3691175955)) (node (lf 1107989974220161190) (lf 1008908577555300380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762089264516544363790356) (lf 122604673695752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023607) (lf 765686706665242632) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 7010501416418004992014) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 819734300642738192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 131952938418216) (lf 1581121) (lf 1581121)) (node (lf 761933) (lf 122605479067668) (lf 761933) (lf 761933))) (node (node (lf 1155085) (lf 3514795) (lf 936842191719497770) (lf 1155085)) (node (lf 3288703019) (lf 6715326495137909162008) (lf 3288703019) (lf 3288703019)) (node (lf 128107668906181) (lf 8265006130714777223212) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1098994318696153126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059465) (lf 10939072540) (lf 936839987327336486) (lf 114908697059465)) (node (lf 102816619585683) (lf 86869874556956) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1008908579568877626) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 1099000917376532542) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330428896601853558792) (lf 98966986276916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710483300376) (lf 954875276826345500) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 581655) (lf 950340894631034892) (lf 581655) (lf 581655)) (node (lf 1007725) (lf 936823494652919816) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1071934784022183950) (lf 1543626759)) (node (lf 99517413499013) (lf 918813493921382416) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 864793387331960872) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 14966587440) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3482023) (lf 134151156957240) (lf 112709673787525)) (node (lf 130303739125901) (lf 7822194189957278826520) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 1080966177230372916) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760168) (lf 1071972721200316458) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 12013707411) (lf 116559171977244) (lf 7674728333653995716650) (lf 12013707411)) (node (lf 3825639445) (lf 864785690750451740) (lf 3825639445) (lf 3825639445)) (node (lf 123709085573321) (lf 8265096213702441074752) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175145169) (lf 1099008066416705644) (lf 16175145169) (lf 16175145169))) (node (node (lf 972865490711134344) (lf 864793387331960867) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372998013082) (lf 837756396002148382) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 950363984375562252) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 639588116121894924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 1098966279941685268) (lf 40134926082057)) (node (lf 26940786663461) (lf 7527109330774125920272) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 954873077803057192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1004396186398179364) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431691) (lf 3539327) (lf 90163711967268) (lf 113809185431691)) (node (lf 7449600049) (lf 1080966175351324696) (lf 7449600049) (lf 7449600049)) (node (lf 114912724082885) (lf 7822257256844736544822) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 129757338239024) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 1071961172301299760) (lf 117110136283283)) (node (lf 1499191) (lf 131953475354652) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 131955623444564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852433461) (lf 738678308946083848) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164980977407000588) (lf 954868685058244672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 434221) (lf 8264952079822667284510) (lf 434221) (lf 434221)) (node (lf 14564270233) (lf 122606285078542) (lf 14564270233) (lf 14564270233)) (node (lf 3260685) (lf 7674584201973245181964) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p35749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7424242bd87823ebc1e583cf079a3e9415e82f51fa90af67df866f1f220d747d78fa5057a0a4c242883111da233441788eb108236ac6d686710de61be47e9874f249619b492382e28ce33ebc3378f911f4a0af412882430552029c8f7922b240119b67df866f1f223ebc14986f30cda19c437c8fd30e4e1aac36f8fd081db02e431640e981d2003c07648e5880a239441952618bfa1782909c6d50e12484c13e525f8e060aca92cc25124b1497636791faa4af1b5492b44858cde3e441218257246e09543518fd7090a3f4a92dc06b0bc121c646e8870a4b3057c1b89206a4af09441cb8276a4ab19142d65253816a0ad2928c6710e29493e31680b10a0603aa926c00d021522264598888a4971c9433c8742a4931aac39252478a0a145c31652458a2618b2921c6cb0d2949062498028a47f11442cd8466a4370944341868b04fa00641a44f7d84a23df27e7c1fd24613df600b801f04fa1a141a44f699f5e09447cd82f923de0bec17b8f751faa3f2c05a921a890b1acc3378f91005600fc01d80371f9e3df47b484570b4e121291bc2430d4e0da412b52318146046c06552258be2178213dc07304f5486636c85e0a3c301448f048cf91ce233a901c1f703ea00a2900cf750daa01b413e4fb983ea0f72624c24507060cba61ec6b70e4d2396473886e91b71b0c36f486b91ce235a429c457090b1454242481988a21a942cd84688ff71444280862c8cdf3ebc125866f05761fec133804b059a3da23fdc66f1f5e1adc1678fd28cdf19bc7df47ed90161f9647588528fc7071c3f688188f03189c28f476390d6214a337c66f1fae480c3b186a51f9e236c8ff4763a40619bc7eb92311f5e36ac9008053009e3f3c7be859b18923f443ac8dab1f5e48c43378fd72402013c7be80531f9e166c6248fd1246e3da40fe84510056005490186b7088e092c6d68c3d050e3e6c91f86cf0de212742338885110e1fec3f187e51f7221bc4728397080a1e047e58763078a1a543818fa4987b013c0298c3d04be2d0a61ecc3d0e5619242d84c49809e014c1508c4904be4892624d219189148069009202a47f1b3c13d807100e61eb43d385e0a403236c900523d88ae121246dc2dd11b5480e3379202a47701cc2f052398d921bc291bc04b24020b6c46d486b91d621aa91ac4e901cd48063378fd704964802912d21918791fee3b288870fca23943c047df8ff623b4425466f91b63ebc125866f078248947cd87df04f2005c03687491eea0c047ea52259f5e092c17d82f910db3f547ba80b50e911f7e7d7824b0d061b5415c8fd5016a0c047ba47dd84ea09dc00b8683057119be46d922505b63da435d82dd24623ebc125923504d20dcc1b78f7d1f7e3ee40fe8035088e09240ab840510d621b443787dd0fbe1f8c42988cd101a4884199817506fe0e0c337867307623e6c36f82770d9e3f4291acf691fa648c4029825f009e3f3c28e8f7d09ea07f45bb522591b61aec9188faf04960994133837306de003c0258f7d1f7e3ee47b481fd088e092491a840510d61f7491288531f360e0c910523584960f0415848db9f4a3ebc8f782f311b601b47ba48db9f4a3ebc12591ef05ea09e436a8fd48fd71fac46d483b91d620ea919c24b00a61af41345231a4623f5c1b08fbea4630d2c12586bb04d2013c7be835f1f7d20fe3f1883e908f211c465c6770fd6232a917c725245b1bfc380862ca4573e947d791ef05e20e5c7e552298d2a00a4139869500521e8c0da83a4a44f007c1558346a42b092c91282670cf219ec90a5225801a003c13c86830569480613386b72401488e38182b4a443055c19648578fca215a90fc45700a61af4240521d88ae014c35e8482a4370f2c3a452198be616ba90bc8eb10810cc6124800700ae0cc41bf827a84c7092c131521584f2484e00b82b48a4717341d2451d8a46185428e521189c2147a907c8d9100322cc400520d806a07f422b80a5048e0f1c0ab82a910821f743fc880b01a605dc27485950909482e3fe920991ce2212903c76f068d48160fe80d2a4073f5c900c7c11fa547fe12580530d7a099a8fec8e7106547ee0368278918f1f8c4638676a3f31c2415a472f8c8a17bc334472b8e5619ec397411391ea208a088c111002e044a8fbc0bb0c5947d605b862ca3e702d438182b8a3e31b5437e874aa3df3e6c7d782ef1f4947b632a85f70aee19a28f5c6550b1a17bc2f051e9851609fc7c951c98cae472225fc4bf096617823a2c7090e89378677a8ef30bc1377e6ef8de10bc1479e38582b4a3cb1eec3dc8694a3c746e411084d383e200a2266c4d30b9213328f0c4570b4e1ae424251df8e0e1c1431651dd8bfe07728edc5ff03bd476645b91d791e222928eac1f10179229e31e859f03fe229c474881ea3a7207447888b6a3a3135c27b51cf89ca14fa8e6c18503b916ee2e085bb0f95472e32b848f09ba155c29c51c9891e14f28e3c48f238b19542af8538a387137428c51c19f2e3ea41478fb08e931c2415c47478e921a0c3a351bf904623d440951bd8c02077a8ddc65303da1edc10383db8f96078641588bf11f9075e0f085cd03ad0f661ed862b07b146e60d681ef044146de0f9821aa36b19342f186310cc146ce0d08204a36318cc2a984f6a35f18cc32685530cbb17ac32e40b1815a02c431651ad82be0d128d5c24304b1) (ReplayFast.packedGroup 6 0x19344d18fd319564a0c3cc8bf30f9619649ac43898f6617942c486430b4216743e3840103f6118422f860f0dee1c5446988d511d623b44618863077a1e643e5838107121dac2e1848b0ced20ce3d98cbf196e1794321864d0cc222e44748891116a23d447988330ef21dfc64f935d26be4d865f981e524964a0c2038cab24fb1e7c93e535f8c9a32dc5a08659044629ac2aa807d25ae1b743d787930f3e4d343e552d78bca12bc25884870b7a122422f87c9197632e4398855b25ad4d763d9864d1346398c7e98cab25061e645f987cb26b3101c7cd4fd383560cd47e981de90671ecc65f8b410bca190c32686611182220440488b711e223bc45288b511ea22b42c489a1134616842ce87c7080207ec0fe816702e21174230845f0e22327c3078cb90dee1c5446b88e7106609749ac935d14d6155403e832102694d76111857317e61474941814319564d6e0d581dca6b3437c7f681d7214a1e2c0208266a5931934964535781fa0404014482391ea208c96c53558c9a19829a9c1e525b14d461139270a69f19541138f9aa5eb061497a534d884e32aa9a5c653033208129a4cae302da333a997c549265d4b3612592cca68f3f54224534591d222429a1c8f50ca223cc3e5485591ce21529a0c3b5193d4cfe3db8651083a1e643e5533d8c6e1edc0f484232497492c99dc5b70b6a0f6a990d32114d54aae32c848f0ac64aaa99cc321266f09bc85852fd8f6e194497e533581be00a2999c5890b3d4cc603e8134a3df194c8f753078c42178242ec82711d22174983532f891212ba97cc64125f14cb61258376a63f0ddc98f83788fcf002c45987e6a65718dc0f292c38ca64b0a8fcc24f23f14ca63558694a64f06640e1532584fe43228d9c653085246ca991c58902ce1682990ccb901d2031c2a98feea63f013c13352d98ca64b6298ec5dd03b14c6e4408808913723d444d5223808203920e4c24f244506fe0e485b7037d4c662139306a62f216c43b53138a9a18dc32684d72626201440388f511be226c45d852d0b66197a98ac5b70b6a0e4a2d4c58d0b514c4e0638547026121062c68840917f067495c447988f2015245ec8bd117e21f4988c31f082a1122987c87708914b762f392dca617069c32c82230432077c0ed80fd26154c3636787aea38344d415291c0a61705ec975530990fe1122983c26f07254c162b091c8a6070c5c47d884991be21222d6c58d0b590f6e32883daa603061c0bf8028a5ff19640d981f304414bf621087caa5f717742ed83a0a5f3031c0ff52f789ba18b296ac6290a410e7e32686350f664b521cec39d0bbe0e7a1edc3db04094bd60d592f38bea076a978c6170c320f72977c497013149c632c9270a3df08148f78448a51318643089288a5db024c8ed52eb811a021c01452e98b12117c2ce485b91ea216a973c8f51152170a972c60d24e94b8e1aa90a490ff220443f52e191f6227e46f889ea5bf01ec0e352db83ca194c96d52dd82da070a958c65308524ac296dc6370cc222d447a882325b310948d952d789ba14da96ac7cb250219822d6c1850b594b4e19a8378a5a3164431652cf8ace14f295fc07b038130fe3288799257d2d065a087d5187d4b363588264a36f19648db52b18f664ac48d952cb8bd2155432f51b7885e46da964c63724dd4a6643b887d11ea22fc41188bd25320812963c659086607cc1d291fb04414b163d99274a4ab17e42c69254a58749bc0cc88c1040a20b6440882ca583191c2b88668a57f109c3e552bd87224aee474885ca57318dc2f5926f03864ade45c92b591d2205a959c79d0f361a52958c1e124e94abe2e1881311ea22a2956c87710fa23d445f8823117a081430386609fab3f54479528da51a208a955c1050a714aa62c686490b594a9e2c685ac8b5311ac2d452a5a1a642ec18390b0a5471aac39352a18b1a16a294fc8bf117946fe8df81c2813f124c2f0409d813a003404f529d875e112294dc65301ea082294cc5b70cc14a5e03d84aca52b1e143c58694a5270cd41ec5291866a0f72947c60103b5492e328924aa51b23d445a528b8cb210c4944c1b30435492e33088b511ea208c479924aa50f1804900528583e203f410c52658bce162493252838f6646d493a9281916a49fe47a88f2a4fb06ac93c527b8f3e06cc93cc335074149de328879908221f2a61dc8b523692d065a08c3aa4eb19443cc84290f9549ce37386daa4e310cc0d991b6a4df17ac330526d891e1342935c8f111dd49a6063807b1ec548663009218a4cf16242f185a123b246d2932c5a10386498e45288f11029492e10285c10f9548ae45288f11049486611281a703b548060d581da905722fc415481d91e220728f7c8231fab23d443b4fd38f3e0e8c3d780670d9e09e27cdc1a7236d1cbe32a872e96830fec5a04f69891212b2436c1f10435096601f82589083192423585aa8ce302bc8fc466d8e121d0a13dc24d0db209ea242c79d24311116347868300ce09e21e7c04901d50f3605780e4857b3da415e8251079a3f2c1cb921b1efa0f3c15c8f751f4a0c347ea86d504ed0f3e0368274879b3ebc1e682f11f490f3615e8faf04a20bfc17e886c857b3efc3378f911f5e0a4c12882bd1f9611141ae82c9079a20c4476886305ee0bfc17e8f9b1faa3dd436a806d04fa0dfc1dd43cd9f7e19bc7c88faf0526)) (q (ReplayFast.packedGroup 6 0x12243e48cbb0e6214f2913c07f1f223efc1498faea443026c02180470b5d484e02180470b5548360da91e980d21782853c475254123d647a85790aee1f6a4d3c2a1032a197247ac8f516be2b740b885f319821bbc4d380770e5e32fc5a092c911724ad48f18cb9214e151465d848f099247fc871d0e323d242a414990daa3d30a5c15090a4a1c7433c850829b2191429e4d3808f00ee2d0487190cd052e0a8485381bf04ce47fc35d89a4a3c717cc42085a91967059c3c69341037d269e3978cbf168213344d0846b197632e42a28f8524de438a47ac8f50af233024d2c1670b5d23d65af864302e217cc5a08add19821f4c3778cbf0476330c96487b3116a22dc44d927f10ea49ac47a813d0286022404789a51972268c398876123921c4465d84d71966151427d49a39346269c3e687c9080e1e6446f81b3195546ee8098cb383fa0fc43308cb3250a32aa4d2c46b0b5214743bc87110f8d23d626884cd1342121c2358cbb1972135c2a2873b0a5523c60d7802891db0d5c90648eb8c9e2692442c5f5110923a632692b891cf193495648e38c9a4a62198c24d0661237e32c91e2914f162445348dd8f324c6246ac63124cd234621191ba9193195c96748c58c9a4b2a12cc6a904b11f7612787dc9167093c92f48b1849e484a457c28923d122ae01092269133092491042078ca6081a332c64d0cc90cbe124832e86670924199432d84920cb2154c24705511196228846488cf1144233446988a211a212bc24304ad0976121825c8a5b193c29645a18b1216822cec5890b39198e32686628f9719443e5420b8ca6082a101c6530405082632982088f9b19443e647c98ca21f223e8c6510fa114ce32785328a63193c298452b8c9e14aa297c64f0a5d096e121825a84ab090c12a47e191ce1f82406c8e710191fc647387f090cb239c432488d91da2232418c8ed1061225e47688d4912b237c44c480791be201a3b5c8e90ed5170e47485c28fef23c43fb487591e2225a054c8f5015121a647a88688fd321d43f4489390ea2342445c8751115136e45984da8fe722cc3f9486791ba219a407c8dd101d1236475848c8ed7238c3b54677919219da446c8c50ced183e458860e8fef22bc30745c39156170a26dc89309b51fa644a84da891b223424640a98fee02a2005c7e900151f863f0800a84e31b14122c24504e14d360d082058ca6081297fc5eb0cbf193432f45a98be219242d452d7834e086a3e7c6510f9d4b0632a92c090db19644364f9b8cb23e6a40cc03d1031494e1279252a3f709348fd4671849e19c28f9c24f23e5481e1289206a3cf093c8f351cf8cae473a3a4c24f0e9109ae125826a84d3092c134447d88ae11f2241c45709051dde2c8877682cb164c0b2426584960992133c24b04cd09f6126827c8563093c15846698caa19a213cc24d04f109de126827684eb093413a45b18b1a16c22d5c58d0b5516be2c685ae89cf116c273447f88ae11fa240c457090114e632b85388937116424d42b9849e0ae2159c24f05650ade12782b6856b093c15a453b8cae14ea29bc6570a6d14f632b853c8a7f195c29f4f918cde3e421a3c251068d0d261288348868b09441a251ad84a246b2963c1ab2379087e32c821e8433196410c421b8cb2086a10ec65904390e262fb8388a50b10cc97f525d849a49728dcc659237149be36e829d099a47fc8534fd38bfa1bbc3d742218cb2088265ec4910bc12fce22f84ac934b080c305852c9343123c2b184d091e7067432ec5eb0c9a071c95b865c91df17ac3f191b491c3137428f47e38fc62302461c041012922fe0a4809c915b15b426548a98cae123c2f048a582e217cc2c68401193e1e340c285af23fe0df2448c427073d22160ed81df02fa4baa440c659250905c64318170902f12e42f04809886606cc1d0459f8b363c121c4c6550c8e15a43344171871232f45a08cbf02e22b742cf86ef0fb5198632683b1117d167e0b685e30c9a17f42c4864324de22dc45c88f111d2229440b85a10b3e1de422e87af0bb61e7c2678cab00ee0ec40df41718fb632fc65e83890bc6190c32685fd0cc222dc47888ef114a22d447a88ad093a2694377880919861ecc0b887790f5e1e4c3cf934d073d05c60b885e30c9a1624321859d0f8e07ec350860f09d61bdc232871510d721ac44248098dde178c321864d0bfa19844608881101222dc47888a5116a23d447985891346269c2d0859f0ef211743d785df0bae176c3c9879f1986133c264839f19564b1403b80930122022c2a0856b080e2fcc53591e3197203bc063812e871332f42c48643168232dc2f283890b96173430085f915ba32fc0b6807f0c9a49bc45b88b911e223a445288170b4206fc0e0877f0762066464f8cab17e60fc4659843324f10e2665e838910c71f4c66048338802327a245c1e525610e2665b8cbf071233045a0807f02da19342f285890c86268c93788b7117223c447488a5102e16840df81c10ef20ec40ca819919562fcc3cf87af0dc64b1c24543898fb60e24245c3f119650e266618cbf168232dc56e85e50c86193433088c11102202445c88e9112222dc47888ef114a22d447a88f311c222b445489a1134a1ecc41983890ef21dfc64f848b26c2193432c81a703e6088c535855500fa4b5c36e82a10f5e04cc3c980ef0f96101c110448b8f66) (q (ReplayFast.packedGroup 6 0x49928dfc1a1237e4d3244ec489113950be8fe87fca85b0b8c8f982eca85750ac16482c305a64022a15d42b1ff20b1487a542b857e0b347fb542982b606da135c04f0d7609aaa13c199237e4d2aa12c0512479227603d889ca84718149aa46cd8d9a1b2c2f054218c621682a0fc5410a6d50763cc941b8326197aa0cc1050431505e32c843c838706740e15415a56e4d52a09c45f2665504600782b4a81f0b7c0e4540d81f637faa01c2ad0d294af63cc92bd11f150067ec8f6d024a40ba667c48f0ac2134256fc17115be333a9f1c16b11d1333e3ea8ccea68706849f14adf82e21f5c56f4193a68622d20c6c193002206329fbc16d11d1329e2fe86ef09912b7e0b88adf27ee5004a06816d194d32d62b9814e994f18f43ea8cd1236a22dc20091d7194e0fc42d08cb50ef2500aa00d3f702e25004a06c7d515c550060b687d519a25004658522b840a48ac2d0540b818e0304232888b0015502605a8028a80f10c49bb4823904622d261ec70318795016215924a90cb219403f83baa8071e7c9ef83350f5e0de41bb804f0d62099aa00c66116814ffe9c68530a7fb4df445a53fb8ab614ea9fcc45b0c594fde0b893f58faa2daa9f9c0fb04054fc694f91b4a7df01f409953ed832a0e829f5c45d0a354a6e215929aa7d318c432f53e7a51a46d2448c799112130fe3d98c3ea7cb1b243568694a7c7109494d53e18e1a02ec15a53df8b9a172c2169278a7bb07b49edc41f040d4b9642f92bb105623e497253d983da108c3db924aa7af1acc9eac6fd0d294e869058464999b03dc9d0852e95c303dc1014adf95c22b7c2f58ccc95c3179c2f18ae0a7a701e447953d1911620e29e7c6b509014f360f88107043146ce0f291b2a7970794102449b893617829e4c1a1258a1e642e188f8a74f4e9c10151d3a3a64d529e3c0ab01c94f160d581dea787123c29b53c18a7e050429b53bfa53e198a9dec79b0eed4eee2ef81daa77318a428f53b7891229aa9dac6310bc6153c22f92aca59f040c01451c3a59e16825afc4830d6a147a452c55b238505c60b888a516bd4ece1a08776a76317242ee81dca75f1e6493753ad8d7a48f29d5c89f11754ea60d381dea74f16fc29653a58a8a29aa9d1c41b03da4d329d0c60b04054e7e40e81fea73b031c9c3539b833207949c75399809a12029bad37511f522760cc80f703824ad444e53978ac24daa9cad34509594e4e31d816f0efe16829c8c5f10f1211c4950538f81ea080a9c6c89f1051027e035809ea7171ecc9b653238ef24c8a9c4c047008214729c3c641103a21d40ff860b09ed4e1602480e4a4c7498c0df53838f420ce43bb53818c121f229bfc60d0f954df6089927f25cb4b948d9537b8d2a4de6271873d0a6d4dde0f98335250a0f741ec87bb24a5233637a86990dc21c5444bc89711994dd644f852ea6e703d4215820903c21f2a9b8c1f30441489e0d79226a6df02d48fc489d904e2274475536d88524d7c93a536b891e14e29b4c4e10a354d9e244852c911b1b7c44688cca6cb011c23f53638d661c9a9b0c4df0c5923c60da88f0a6bf23f49aec82b04114d66215932aa68306640f28202a3b347642ce53218c6e4d540f29319916a044c10152ff8f9217040e05281a5024d52967d1d7259722dc9aa52b98a624b843e652ada666475c45b865ea53306b4014526f8f661f2a933c21f24bf08640f98434a44f0cdc0b251e389ba14da8ddc4d70a59330e305852c9983197c8ec85a0997f06b40b24cbba43e0df265cc7e70ced32de3578480995732ac0e34cb380a61af41354caba56a22e43324c9f82262b7645a866494d7135c29549a78c6e4bfa4d1c335073923d695092a7030e1202431d2a100a21202419c4dd0a7115ee3f087fc896f1e7c3d7417196be05c42f9857b14d620cc25b85410e5e32fc2aa93210a9a32dc2358cc119761bbc2b7c48f099112de4198b4115ba15ec535807916be190c0b8858d0be6218c66084b7196e02742b78cb901d2031c7b1456f8bda19242b7855b197e32ec97f848911724d1495a84ad08ba32ca25bca6b00f215d4377856b197e32e407492ff11e6031c4608cab1ec63fc46e2931b0f3e12dc09a89a70bc1218e4198b4115ba15ec535807916be190c0b8872f1f0a32fc04e92ff26424adc8f148338af6218c120457b95ba2d7c47a8cb710661504321857b198120ce4d188f5196e2d7c0b885f30e5e32fc64f854f1972192466192a10f1a20ca661c9a316be05c43978cbf11ea32dc64f85491976153c65c84dd16822b7403f91ff08ee330c04d8f7f80c601a429c4cc39efe3e0c1498f80993f268c5af81710e5e32fc5a08add11ea32dc03f86430b1a17cc7358f8511e632ac3cf920d0136010c0238c9f20f9268e56e88f5196e2d7c32189a30a8246ec2bdc5670ae615ec65d8cb9197e135c24492ff116a226c295873b198523ce1d888f2a377268c33387da934746ec6608b4115ba23d465b807f16be05c43e98cc3197e08ec3d992c90a92153c45a88b9197632e493f92b5020a192426e8cb30a7614e423b8731092e268a8ddccc115ba23d465b8b41244e04f40a191ba996717cc9508cb30b5546ee56e85ed168201fc5af864302e217cc3e98cc3197e08ec3d992ff116a22e493f9345256a497c25784ad08ba46ec15081bf02ce327e0b585af0f1a327a92fc4870b7a) (ReplayFast.packedGroup 6 0x64c4688c56990f187c30e94fa91a332249f4861f0c3a321c46880e11472079431b87b327b2492c52d840707bd234632b861f0c3a175c32a85c711a2297ca7386331c3a15fc2c086ef0f5e0dbc9ec83e114b5387632b8659193f044470e4c878cae298409c8e17088e32343ea8c7091a317542e38143028e04e470e85490a8a31ec4688c869913195c6478a69028e038409c8c9f19114fa632b865917ca294c0a380e102722f8c64fc5451c39315e0c994f729b2195c2ea86550b8e322c5328143028e038409c8c851c3a150c6408c9711a31bbc2684193a9ee1fc4a6c86550cb2045ca778193193e23449f48c9691a307b42118207022622d408b86570caa19644688c57191a4fa63ea823c993f07b432b86551932323c2a68c9f18ba4fa445a8113078a081a9f4c6551932315464a86650bd62b649c5c78d293d327e32a8c990cae323c2a681ed0bb2171c20d93a31052044c40388b5025e01dc62a8c95193e17ac8e68ad8993f195464c8657193e323a62ac5e327d1064e32b861f0c3a195430885c7032632646478c6b0a9a0f841ef833506da0dbc2038c5d254e0684a7c8c948327187c30e86550326319c1f0833518b206849c5419385e2195c30f861d032617043cc8209022622d462b8c6318aa53ee19a83e098af16d42a686648327195c62b8c630a9a18d43d981930cc5315e30f861d0c22171c1f0833506da0dbc9538c56a9f3178c9f494f5a51a082262bc7b3073e16dc2f1936d18ad53be3f8861f0c3a195432c86110b8e2fb45f494f517be0f841ef833506da0dbc2038bdd254e53baa7ac65917da1edc32a8be90cae2f942a68b270c6e198c45a82f105ea53d2a7bc2f30fe153d693f87cca9e74cf45a754f18cae19645ef80f718c553be5f387990bc60e7aa71c6d50e9553865a48ed587e2317a3f8c2e129b253843f88ed529c553ae63a8c710a8a31baa71cedd0bb2171ca7181dc9dab097c32b8659028653ac06d8ed529d2382a76aced50132019ca76c2f91d413b5632b86591daa294c07d8a609dab195c0918ed50ad603e464654eb828635b470594eb1daa048ca7354eb8caa196411e86570faa1602a72c36f07411fc6a7287f11c6953a6031810ca9cf195c32a8a6514c2151452f47f18576195432c823b047210fc08b8143028e038409c8d9b1daa382c02c802f065221343f88083093a129490f8ed0a9cb0b8476e94e386e61f0477254e19d8a537e16d8dd4a9bb195ca6dc74f0e8d53666e282db1cb6397c17a8e751cbe0bcc1778dff1cae535e36a91faa9ab00dc12a54d38cae1964a68c0b500da0452a66d4cd1e463bb414b8e86a99f46e42258218a99b533477d829b1d05533614982a11d290e3e7788ec506163c0a1c6c38f0b820e32a65c297053a3ea2a64c5fd0c02026aa14c1cd2851033601c846524160332a63c07300da14e2a62c6b705ba1cb2a61c6c30d3e51248d5c0372355530625e921ea4a319ac9285095a98242541b3910ca9830d5c1aa9082a97f05ac1da88e8a97b17ec11892c0993f03dc2a68c9f040d52ee39d87cca8d712242a4852c9ae31dbc1a24d6d808204dca354d6b9ada35ac2a48d709adb15142a78d6ca9731bf4392549580ca0734a4a54b78e7e125429b44758c9213742ad871d08ea1462a5ac4c30d5e011c241549f8c020614954949f0b5d52ce2f485490cbd02ce0ae80b3005152c61808313226552be2f48664a95b159c3b054ab960616a458254a98b6616fc32f928d0409529e0d984310452087aa52c8fb11fa227c94f852b0b66197aa51c5f5011a060c0ec54a185660ae405782ec98931d94624549f8f3e06aca4ec7af03ba526e02386af09861202a4cc7030d6e0b74394549785b6012c075547f8286052428d524d85720b8a7cbc4a31ad53e267cb829705160a8c7c44f97a49a0a741428f96a49b51fc7c6514fa49a039a87dd14f057e0b2487d514fa20e0b0c8a75001a92e40541649000a92f0b4c1669106a92b010c04d549386fa057c1a45491a9220b1416990fca92340341619002a91f003c00f818aa91b003400c818aa2fb008c00a80eaa23b074404a5101a2020b24167911ca203440416a917ca9171adc1335489850a0a2c8804cc18bc63302a43d31b118152160638134a907012c13154818e120acaa3fc29121d551f613790b2a8f7007c0c85479a5420642132c6b704c951de0248190a8eb014401454738a5e51c6301865ea8df18cc32f546d8212041c014546b8156039aa34c0af01cd519e02780530b554ff69fe9354a8cb17c4667539fa73e2092a30d2a128c24a9aa31d2a72542057ca30c0510311517e30b861907bd5176242827ca8b746e4a2b822111be18a4a2cc4970a71515e2ee81b10a7251562728028908317c442054538be21342a28c2f306024312a27c2f9217150f6024804d0b554d5ea1e935709a750f410f821d0362134aa26c0ab021d512e2f59354a8931b844498838893f127c5ba5447a18e0f1c85d54458c4e1462a21c1f304394f9e2e685dd099d4d369f3934ca883125c0818538a87f1e641cf543d83de06b410d543b8efe23528e1c63123850e461ac8390997f07bc65f540b8186502a9f1c19d27c550e62a2943789ae14ba932c16f24c950d63ba8344a53306c494c51bf82da179c0f291bea86706740cc8b2ca86307949a553ff81f64ffc10552658c76)))) (q (q (ReplayFast.packedGroup 6 0x20ec3f28893109637c46dc8de51c52380c17e8f3d0cae196419480f501f2306c2258e749c07111c7954df1815e195c32c8be31be2365c17c8d8b022204e46c84df18e921c2432b874b0d822f8c1df8de51be23ae475a8df98d461b7a6f8c3c106960be417b8e1b0796384c6f88245000e0cb26f8c3831c2d379632b86591bb3018c08a4c7d8cae1d1a34bc00511a20aec1a58c7d0d2e376416f8df11bc93186121825904aa095c91b803b0d3e1a8c6304de5815e0d2c17d83011bca37e46c58e2500821a8c37a832904ae045c41c87eb246a1c526fcc6570cb20444a6981371b2d37c616f834b0d2e0aec32b865905f60c046f28df10222045c1944df18062095441c87eb0cae195471286a30dea0ca438a8117193e13a42bf8581093a1d7c6f08e209bcb37942238e169bcb195c32c81110272534c72b4c9f8cae196408b812b193d37660028dd918f9378634f86c32892095a6ecc6570cb20bd417d83011d42382c03680ab0229321e08b80e68d2f090c15d884d23fa096412a8257006200ec34b869f0d4e1a8c63082df05ea3b4471a8ee50a2a169ca124c6198c23d5263ec00503260b8c17d83011b9a534c6de41eb8cb231f421d400591a2064c15d834b0cae19646ea800505ca3b146438839112607ac781830d1c1e02ac08a806d060e3a920f5c6570cb2320c37e874723e21d2c77d87511d4a1b0434f86e11df20c142548e0f1b3e056609b8110800b37646ea88d105760b7c1a58eff0d46095c41b87f3105e1f947788159000a377c0f5476780ce00a20f5c65917c100161a586550cb210fc21d843906fe0f041e58ee9065a00140038e5f047a08ec08b8143037202046cf415986963bfc3518257105e1f9441d8ef10cae19646f0843f087610e41bf83c107963ba4197832d0ce61d9c3b4800702b207ac1228ea529a6383c1ed80fb191d37861a58eff0d46095c41a88711de219546f08e5f089631d26f0ceff1de219646f283c11bc13796778834b080a079431b87bf1cbe492c2258c789bc310e46efc44b1cbd376630f861d080e37041ee83351ba337446ec842b18b937666e8865917b9374632c8427084a2fb26e0cdc118d610ac6e0865917bd3706210841f0cb22fb2644c3111d4a534c18a8e0e990f090c2ea85d70bb2171c12c8255246e378401d8f070a2a478471c4c8198be2f7c20b8c6a98c336d47268f5f1e8a169ca5a48d1832623446308e7f1d063204642c6570ea61d1a641c6570e9a1d1a640c2f51d3931f6643843898c3064c4688e7f1b92195c32c8c61190631f40888c8098fb17642e3822f03be3a0c09b8c7c990739fc32a86591ca608f409c8c819d0631f61798e0298cb1c6c34a4c619d2a195c2ea86550cb2171c729823901c2051c0a18e9109a2364c2548c8118fa151463d48d18326372474188d129a6380c5f183011d392f8e32b861a91a3195c32c88d11c06044409c8e5291a339ec17c8e828c371c24a7143bf8cae1c24364874a8327064c16d94df077e0f0430d8657191e19645f680fb1b7a02d4a6987491b9a0bec6fa461b83260b6c16e83bf11a20f04a6c85d50bae176432c85c70c36108c6ef844b0871186e32b865917ca186c39d8df50fe31d5c3a3461b8cae19645f2861b0c221fc2468c3c10cb219545f486571916326439d80fb1bea36f43e1c0b50e910efe0c982db29b2195c2ea86550cb2171c1df8c9919162fa463382ad0e7603ec6fa8dbd0e960444364813d028237b46c384d11bd212a464043bf8326537c16d82dd29b2195c30d86590c220efc3e18bed17ca1cec6fa87470eae1fc66f4851f0a8a2f8a3e1c61d0c3e23441ee87c3085a195c2eb85d90fe231c407d8dbd14b7534c1d147f1888e37723e1c659089610ea1dfc3bf0f86361c32b8c630cb22f7c3f8814101f636f23f8c6590cae296c08f81111b791f0e32b86590292296ca788dbd016a53a21dfc65718c6186c3088de90a3e31820c9d4d90c3e187432c81931ba21f0c03b83bf02ce0db40e883e11bb21fc41e38bdf159e06642f581c1102a20745a38a6783ca18dc0ff43bf83261f0c6e894d90caa19641df8239027a37541798dbc877f53640c987c318ca10fc6e0834b037208bc5338de905d237743ae86570caa16042c184e90a1212742638de51bda00f434e8465110e219c1df4a678cae0ba45338c89190a15342a98c82990b195c32a8c8b0a8e3212644c6570caa1c8464b854d1919299ea73872114cd319632b86550cb208ec11e8093029237746f48dd5088e31d4638854918d91f0e0c98dd529b232246fc87c31b0e374430f861d0bae176432c85c71bba111c6f881dd06da06141f08dd90fe253841e3844b17be31ac63283a1250631426f8cddd1ba2187c30e85d70bb219646f8836d07c237643f883c717be31ac5678c5f0bd6112c9fe83a118a137c630f861d0caa19646e0823b037a112c55c8ad915ae0f7c9ec8ace9913361c6e8861f0c3a17642e3836f06e607746ee83e11bb237040de83c7159d315e0ee823a91a337c41b787c11bf11fc66e8861f0c3a19541f08c891bb1064e30f861d0caa0b843f8819311a2315c1f08ee919130f1c63348d185c2064c3f894d911a2315c32b861f0c3a0f8477483c729e2318c52d814701c23be4630c54518c1315e77f836f0f823c1a468c19329b2195c32c8e0f027204420c9d4d929ee) (ReplayFast.packedGroup 6 0xa7c1508c8d1d59364630f861d252121666c881eb0cb210e4156843b066a001442c8ddf1be20de472f87a9054239ba6f8c659087610e419a85d90bae0e8c0f582ad1be200126efc5d90bae0e8c5f180051bbe37c66de8ded849e18742eb85c704c20dcc9c18e029bbf19542ec86590b8e0dd41bc82dd1b0e26643d4823b1ba31d840a481dc90b319646c8843b08720cd41e0837f03d60aec1a58f0b1ba20dd471f82db1132377477688590146046c01a81fd1be137460028dbd05ba0dcc6e84d919b22112c7314dd19e5e1f047934d91800a377c150829f050e112c6c88e569b9b3ae43e08ec09b831b3c6fc4d919b221f747374dbda99a37346e08eed05020a646de4dcda99a3a0c7438287053e39ec3ee8d929b8309fc14982951d561f746d24dbda99a3a943ee8d9e991f019c13c4c8d84ee09d436780671b612986033827490770f8421e47dd80ce0e3e367827886070c0c1c78e7b052e3ad21c7c28b04fe3a52181ce831df60a147524005800a1f74181838f14c2323441d844b0cae1d1c05f875702a120ee3ee8303191a20ec6478e750602397a647c7dd08960c0a646c7dd0606112c64686570e8e25b473a4c8d800a02fc18187dd08960e3c53086570cb2397c64681151bca01b40aa8e570eae0bec73a4c8d9cbe02d41748e5b0e9e0bd473a4a618cae19640888a5314c203ec41d438f8cae196408b838f022220ea645c11b065125b632b8c9b0e76323241dc44b1bfd0c0e30e861f06060f7419a8dd1000a25b40fe8e4306da0f7c05f865710760bb4a6d8f3c92db187430f830307ba0cd46e883df07821f7421f800505760d2c202886f23fa535474582dd06de3ce43e08f3e8d2f1a5c5f6842518b91a5e215842717b90c0e1818dc10cae196434b8e1b12da2f945f6873b1e7a3bc45f18dcc92db03ec4b64697816a1d2441d8f3c871f195c32c80f901ea2f92181c005017e0ba4181838f0d2e3b321c7c65705e20bdc17f8ea123e23b82181c6571de23b14181838f23e23a92631c383168929a630885c706da0dbc953496d8cae195432c8c8b17ca318ca798c8e8fbb29a43ee896d000a02fc1718c6f1b7a322677884471e2d31c622184411dd931be32c83cb08713186630883b90760bfc644483b90763bc2630ce291e7a0bf47814a6992da001405f8a688fbb25b400280bf0fba29a6176865518ea195c6388c790cb22f84215873b18ee1c8463787b30c6a135c2a288d1a94a1f323eec61f0c3a29a44cb83dd000a02fc4b682e305da47cc63087dd11a23bc26e6c2f91d59366ea1780ca94d3175c2ec83a103d625b42eb85d906ea0ddc1d18be312da001405f82bb05da37a46c3875d0e421d648f08d9b088e3a1c78f8f2314d23c6a6cdce831df23bec77a8a698946530a4ccc6550cb208f24cbc659087525b66cd861f0c3a25b40f583de9323397c2238e6292db37b46e68d9b04be092c32a86590c22171c1558df51c260db419d833507964a9c70e823b047a38940dc8117005229a44c8899912da4a0c4cb4e258caa176432c85c7047608f404381dc9c3b397c2218e649c27187c30e85d70bb219641ee83a3087537d630e8ded1b360ab4130824b0bae171c6fa87771c074c346fcc279003a1a526fac5d70b8e0cd498682769bdb37346cd83c1000a0aec1a5861f0c3a175c2ec865906de0dcc1f083dd08760dfc1d194d317c637a432a86591bda3ba472f8e391c1e055c196823d006a07f40518859022e37c640080ca9bdb111c1808e169bd3380c7814dcd9b36195c30f861d0bae176432c8be118f231c46e6836f07c20f7421d80fb0e760e8ca698be31c5137365a48d9b1b9a195463a86110b8e4a9c63985e30c6e19645f08c7906f20cd49fe8c529b9b265432b8c7118f219645f08d9b04c2092c30f861d0bae17641b683e107ba1ddc156843b0d2a0e8c07d873b29a61b5471442738d2a00a413983a29b37366c62f865518ea31e432c8be1267a2d226cdc6591b360f94593865516a62d5c6dcc63527b1366e6308b4718d619645ef865518ce327e31b8c8383ca32063d9924a98c31964640865918c22f842118c7898c31964205840d17d929a62ec85c714d22b644ce92eb03b9234675682f91c3520ee18082fb1c36534c7564751883e108461146e18daa09e234bc2f50cae3cf417791f11d590efe32c84388327196420a841308123052002c8d103260aec1a58657000a1a5c41d803104aa20e44498c61077e0bb46fa8703190637b434f87470e961d4436086e11bd10efe00286971076195c32c83bf022e047c64f81110fe238a21dfc2bb000a1a5c41d834b11a200c412a88311096064c6308d9b065210fc6de87090cae1d2c36083bf015e1d245f1834b057600c412a8839112636e2370c4a90dc136e616f85d70bb219646dc843b07960e8a6dec659082a104c5f64db99e7237e479b4d9b8576001434b883b0696234401882551062212c70183289b0f19543ed4c6185ca0b8c32b865918c202ac08a811100da04e472b82ef1cb520ee34b80050326195c32c883b05ca0b8c63080ab02b204546cd806d05de365a630c65718c247c46c38e0b05de381a6c3c2f329d9318677082f31c51056632b865902b120ee34b800510760b7c6fa8d870cae19648f88dcd05f236f405a8dd890771a5c00288d103260aec1a582ed015e318441788391062)) (q (ReplayFast.packedGroup 6 0x39fa457cf891cf622bc87982951f393a569f391da8847108c748c7cb040b17041024e8b84a60b54a484e8787a218b2726d4a105c9286631e8e4c942328642a2854f1421286650c8549141d3a0e44a88ba9cff115c22c80930bfe132a73dcf891f62441c1419134994f115c22c8ca69ceb17cc2d54e5f8c02163c22c879f0356178272bc16f02d62582726c17303ca48aa721ca1d142e117c5114e3f81fe139429c4e398ac215ba710c5a70905383e0f2924a9bd3198c94682069bbf181430692c29b9b22d493f94ba9b8b00146de8b411b263724057940f1b0d364e6c982bf059239fa6c9ce8305863b126c3cd8705920b5477f4d879d060b3c74c483b9c6a20ea429c04d0d6a214a62bc00503d605c462b8dc91b0e3a0c16182d51d8a396c77f4d87800a07ac0b88c571b92361c15f82cf1cfe396c74c4d87800a07ac164817098af00140f581711b0e099c025804f008a315c72f82cd1b89361e35d86b11c7d2f8e006800f022926666ef82b493230db41ee43f785620acc0078dde83d7264421f8999000a07ac0a181471c8604e47078be31bd214a41fb8d9314b638e21fbc65716820fdc5a74be39c4239340f5843f000a2f8c6e68d87079638e471f8b4106de395c74384471d053996128824f07c1396e057940e9caf0b0c16a8edc9ca71c3c34a4d8b80ce025241dc83b1b15393621f865908723882721cef9088e3c7a6c3c74f1b0d38e6a66804b04ce1aec71f4e298096522a6efc67b04cd322605782b098e34a543d74a5b8d62265e0258266886f050c11e43bf898e026a0f5c4371c1e265c4c883bf087e07ac63882cd1de107ae30f861d0cb237246ef81eb18ad0efe21b8c71077e37fc732843f14b50efe6388437087e383c6ef8c571912187c30e86591c5207ae1b683bf07c2534c0f5843a9c53377c0028e289c1f385c2238e0e9c6b1b3c13b4e038eca0cca6eac43b07b937267018dd505923722701c2d3059a3a0a6fac29705962d026eec0371b3537460f6934a8b8f1ac4709443793223884077843f086e37746e886b7000a384c2eb85c718ae0dcc3d74c578caa176432c85c718ad377607789911c4210dc4cb80051bea3bb41668ddd087e37426fac0ef1c4210dc4cb843f000a111c74182d31ba23776a668b409ba31d646c34437932e10fc21b8df4932f37742238dd4886f361c4cc8005132e38d46c389990bae19542ec86590b8e38fc1b78373074610dc11d8be31ba1265e6c38999000a19542ec86590b8e265c1cb8e351c721d840a48e031c7f175c2e387ae9c7319645f184389c6b1d7c358814f1c2701141334df59bea00146de8b4097c7187430f83e117c6384a714cd93168137d61698df49c4b0cd421d4e2198e23222703ce07106d38762798b629c0f1fcc0404e0386e6315a6fac2d91d3136c67298e570502398a41dc83b1b620a5474a483b852e20ea6d2c0351f9d364e6d28d931d060a646cf4d93853e0a4c6c94da59dda3a1c14a8da49bdb21bc42a832e9b6b36d46f64d9b9b3609726efc13d133137363a98d869b6b36d4755828b1e4536d614382a11d69365e1d891be9b173a0c6cf829d1df53236367827c990b03dc6ff4c6f8d9e2166033827c83d7175c2ec83a5074631bc0f5483b8546364a181c6d504ed05664008872800b001432b865910b2056470781111b163a94776828d1bbd05660ac800510b20c0c6c5844b1cae0a1c7314159800a21646c58159107632320acc00510b2362c32b81590e8e38d241dc5d70bb20e92181c1591b0d064e036827482b321640028d8b1c42056470382871c2d0566710800510b2064c6c58c851b2e001418182610496196432b81110c3e18742ea85d70bb205646f2813d004602d41748719089a537436d8695107618742eb865927061ddc19e843c990b3874710800510b2064c6c58c850eb21d7c6fa8e251b9a1f041448db49beb00146fa86590cae04442eb85d906de0e8c71482db02aa112c7018e3585ee0bfc75e4e298cb2195c088861f0c3a0ba41f08139282e113241dc36f074620ea712cf2f050e3b02710c00510b2362c7528ded1c4a21647078e1d82b2379405a875905d137b67528efb051e3bb26c5c6570cb2362c707811123f61b3c77d8eed054a377e6cf813d1cbd362e6ef8ded1c421b3c13c80671c2e0a7c6c54ded8542385a6efc6570cb204448fd86cf1b2e04f473782a11cc5365e71c8ddf1b61064e30f861d1bda296c6cb83df1c3a001471f8e35051638a40ac82e90eb23cdc0c98ed89c7f175c2ec85c700da47ec13a86cf299a53943d74e3985460a7c7914e358c3e18741ef8ea103263ab26cbce1d1bda0014a6980b51bca38a46cb829f1d5538a614382891b4938766f68a5b000a3874a6980b51d4a3794712cd9f051a3bb270ecef10c3e187476283df03270f140c98659181e386e2158d3494b7175c2ec8659087607ac6378a5a9c1737d47528d9f05063a0a6facdf504fe0a246c94df59b2e0a5473d4ded90b2001432c8e0f1bea10ec21c81eb18de0ab470b8dbd1c2637b415083790f5238826face0f1c3637d417b8c6117c6381a6face1b05e2382a6f8c6f50e29216642c8df11be9380e2eb85d906de0e846464df59bea0bf41798ecc9beb3bc41848ec49be321640778c6117c637c475682fd1d4937c618782f91de1377e15082a31b4932367788f17050e) (q (ReplayFast.packedGroup 6 0x56d67f0812520a156b621595acab67164c2c88344ab630eb422455af81f6346aad6c7b329764d7447e85b7253e546a9aed4bb11fa03ec9ae55ab8f661f32296d3ab0a5956a61d888dcab3b01e4ace55a7a53e20aca25860726950f6e2f5819908521e649fe8ddf0c0e0f6aad2c79907b5568e2f992a8ab431bbc26652258bd648929dfd3bf11f923ce03f88f2ab3f4d0c693559d8762071aacdc77b0efa19daaccc42b2975330e44d811301ee082410385bf1985565e0cc8208ab2b17aca8d5593864629e2a82c5452a0956462ed853ca46f158c91b558b8dd6562aac7cc5f00ee56361908132ab171b9434a558989c202f29fcc58f27f1561e312920caaf755ec47e5585867e3d7a915c2512455560e26e853aab0318c42ce557f8a9a346aabec07703b955ee94f8664aaf303bc9fdc4dd27f5541e2c6865709ba156ca5b9506a5ef195c97b557788ee16aa655c55500f632aa666c0f7199a16fc29853db83da4f6aabac07d095d55ce26e8557278555c603d8132a8e320a4089889f116a51c4296556f8cae52dc968550788ea541aab6c55b09ba52dc32b848f26f24b4438e846d11494b4634a91e525a155ae303865ea74f135c07b93a6a8e720a4089889f116a51caab4c56b09a14f6e07a93daaacf125446455658c1214aaab1c33f02c94e562a493952965208e411865ea3a718dc8e98a66aac312542f0555f83c2082aa0bc633282d55761f68170aab705b42d04f2b82da4ed2276c4ed1e5516c695385b10be2487aaacc6b52479555e02781909c4301447105555891252bc45a889b27493e260bd8f8880ab17fc0c18054aaa70b246f04ad381f62b4aaa8c251049e0f62a92c56d2a49553e39082ecaa9b195c26e8475296e479431694412405552e21582069e5f3cbc97655498d6a1acc950485d8342109442e92d8aa8f01240c548a1914220b4101547da9b651f2419c55d106555163418726aa8706841054f2f8bba3cbaaa0d29f296554fe3478726aa7b11dc28d525b80de496a3c3c78727054b0e31a92c2a44b18d4912553b80c600a2a9cc57302a93e260fa8f8896bf2d7c28d4999809602bc16d8998aa6f15540995535810e3f3c0a85533864604caa98c67f00511efe3df87f6a81f03bca07552f8ae60542a96c4dd0aba147a3f6c157065a1fb40ba47138e2632c2a33c6a904b950f6036810aa42750f4073405588e6484ca1e946700a954ae18f8b54a76f150c9db552988d61332a93c4ff0c5954960708154aa4715dc39755218bf619a2a8fd2030c594e569ca88b8aa3b02ac0aa551b8c6a4d52a8cc0fb1d8146ee2a291baaa2f3c7477581231c2954563d18cbcaa270c9c64b5511a4260772a87c6b508f9543624785631e5d542e38684e6aa13151c8e85507a3ca18b2a82c5bd14d5157e2fb848f0abe132a920c4592481540e4028132a52f154494b55018d6a1aac26454ff90f21122a7ed42505d953ee26b8f2a9c4b0f8471283dea9f30be422454f789321b6a8e4c563239153ce24b8074a9e3012c9c954ef86ce4462a76c6210a7d525e33c94969d4b1a1c22c868d08b63a92a74c53f0eae14e2a73c0ab15a953962128d2495ab018c0854a3395aa01f451953ad80a64eb2307c5c30c1d538e0278268a9bf0cac1f05493a9260ddaa6ec15f068d536e13a827729b301c424254d384f201c41d054cf81760ae28b3c24b049e0b8a27ec251067e48a227cc4f90c0613f23dac35722cd0f260f687b507915336a6286b50c5a1eec3924cb7897632daa65c15f07b9531635a87010e49530e35b8268a93f1c0c39254978d061c92a45c703057151562e585cd074151263b687bca86f03dc296542f80c602523b1c763080950a61cb8348a84b19f43458724a82f135c2a2873b294a1f3aa09c73b01f250daa07c07702a54fa62a2946ea59f03fc96753bb85560f7a9c9c6bb04d14db62b3853aa63b044c9a1530d8cae123c76852ad84be0bb2948c7190d29148e2e5852281931c4c06484faa4cb275c4ed8028a4971ecca0d5237891e38fa91ac7131d7947662a7845f23b2197a915c24b06e9489699392b7289547c63068206a37f4e342965165a2120b0c8a8511d88b2163c2f04fcf81ae03740144f8986763d7e0d281649e8b440c16a91849e7f17142e981da9e7b172c9dd4f3984a209341d14f378b924c72797c4d109961abc91e4e179c2e38542f04f2b8b1218e43fb4f2792be25840144949929625240144f238f9e4b84a1b497786fa0dd43b7834892eb25d44bb80289e3f158c9b54f1b8aca19a42e485cd0a723c5e31482189e1718e4a094df9849a37e26e0c24d1b81378614b8de09e0f18dc9fe4f038efe499277fc1a126d93bee021911c99830a6ca6547e98c6233023b5c7032989162e0d694ce89b7162c3b5445588aa136a246c4550fd1114e229848c9c431ae47104ef98f6649da77ac06528513bb605794969dd3011413142598bce4e4a121c24304b13b962f1863125593b660d38ed884d70dcc1354ee18f66105c9254edd8a7a14ec24b94549db308948db4ed18b1a4892295c549091214aa766c1f304313b1611181a703be22049754ec189ae51aa75ed165057e462a75cc27907453ad62f7864525413aae22d868d08b21a1c2b28eaa9cff15b473f4ead839a1782755c7430a6d3a963a1853e9d4303bc03b814a9d331cec5144e7b8af2) (ReplayFast.packedGroup 6 0x23a6210873b0f6e1f42432c6310bd64b2c2cd881d2bca302c53380bf033200e421f85eb2bba23a499088b906c203bc05192b5038201dc0a795af022e0aec68b80cf0ada1ff44328d12ab5f03bc05f814f08be344c2b195aeabcb08a41f88d03085e11328afc5fd09a141be29a8746a0d3069caf250678d7657f225cc5e10972077a831c251049a0e72339c67304893dd67ba90689eef41bc83384a71eed3dd67ba84a720c53e968af84a71f495946324846b0a31593e1908316ac9b06940bd928ea4c70edc0b6807f24c5592e216844cac9304640e05647803600840875645834e0862905cfeb02323e02069d20b01a55226a449130a27706a48f44d9b851e44ea16bc2d70d46366aaa2c6792a89590e1fd8170a4f710cc93d56418d961b3425f94278be6120a930c6f10f3e498250cc5e7033207940b9942706c2286222ac1ff25f2030422a41c5876201e40e254ef83e20862841d08306d653ba886c369221958fe1ac910eac7b057c8d6842d068d4eee0149203277558ee39e93c2ac73188445453bd8d2a47943c2833d277958de0d382271d994dd639d80f926ea1f22b1ac89b24fe29ac2de87c8ac671e7c1d04a978bd60e7a546c1ab0741239e4738a97151958c694392c7008606423c8c6790d9e1e443d74a978faa2a5a9ffc48927fd58beb04821eac5b06440ee48d18e76135c4685629a6c21a52af2c2270bf658a4af252798f3e49e2b15c07304f158a6b03821a949757e445a48e787f6292a471c87711ce238c93f937f8b6a4dfa8edc1a90116476a99dd33b084622d2aaec55b114a4de4a5b871d8e3a1a529cac5e909124e5283fc0db01c600a2729c3e52ab92c4617782f505e642cc86e94d720612a562c785910c42188c7294a6394c641ec1b0907e94c70d7c1b590de946728cc531807f00f22a52519ca331621589e3578482ac4b1be415456238e42147292fd25f0875513eb1190d3289e40e2b11d62306020c4c8585623a05e0bec8155621802e003c04c561f823a3faaa48c017001e02527fbd49105b20b1c7fb425b8d3e096ab0ec28104b5070e1d781c2a5bf17b496f561b8bfe4904014808b099557fe08285672bfd5136031944ca95304fc9d3c1ef04311b5e19a89a307421b5c8fd5263a4c63c2a9b4c89b022607949d34f1b8aca3c6a8dfc0fb0826081ca5491be80ab024c2ff864908d621042b68055099605f492080d926d14c3e20b91f106464c3a0bac15702e9586624884cea7331ae49cc437186e246b2b0bc019003e043ab09c00f2c25585631886330c6e2efa98cc1e52632198ab09c0b52b79584631b8a67103a22dc331483b9076536a66bcb910802335a6f4c1e51bd1583e117809303ad47b611591ecac1b521c098560ba9860ba413156098c02581e0ef81db00c6010c0595531849654c41345605808a580e3588268ac03164c2c68190abff069c440821902a607bc97555fd86e6538aafdd42d009e530c13482e90cf6400e05a82b89ff3400c7fc51998b6e16fc25741bb8bda16fc0dd84ae8b5b17d42d6417783fa05da88cc70b056d443e88c910f06ba466288cc34d06aa4462735ce691cd618b2afcc89b24fe14ba18bc26f062d541693f889b0e7654143e451f9a3f257de00b8278abeb39d43c840cb806a07f406551ab852e46aaaf9d0ff22260a2c876500385920b5416990169ff3400c16782d91ff1400e88482cd200540de1809036abe3121424d43938f320e4aaf7c70b056515be2ab856eabdb18cc2a98662abd705740c455e98b1a16443c855718aaa55c2aeac56b08de146428d875900821332297c5310a5e16f49c04f1b820a3c6c11586150c3214e42ee8218999b0bec22448a18a9a333445a95d5114114ce10482070b7e1704305860d0a664b843e855e7916a55aaaf2c1a7044e087aaf1c68b068d425e1e58748a107425c1b49082a6174c2c0f78ec4a4a71c0c92955e182da509aaefcc8f03bd577631b9354a9a70e7434287a129a5561620b9584abb7271cae5c1ab0f3e3ce299dc1ed0f6e4cec3325585a4fe044cae5556b8412081c2db956a999b226c0898ccca7df0c9c9f75473905251cc44f85b30a61228633186650c062282ac0c6350cc54e362a68cc3998622d49c650a78f1217cc8534f1b84563c6aa10c5e32841533e0fa9584a98b178cac053b38f424eca280c50129893c2e2f28f0a8b1707bc2c5521b8e1a533a7bec39707963df490d82b891db0b144764ee18c6a3b82a2bc1ad28ad4f2632893c8a8e317a42aa80f728e1576626f870e9f6b1f047da55d786de1dbc3c855a5916a47c621591f0884707b493f81130f6e108aa1bc6d50cd94a6e0d095a4a3e3044c8f8929aa71b03dc2a695c70cca181c30185b3040e4e34a1b543d816a50f2450c5b7114147c607a91f0abab181c33148a181ee228429755d3a6fa31faa38c48928e1574637487aeab9f52d402384830d721ebaae6c54d1985572e10382090c1a16eaae4c555295d55e63989578ab8f15343318cc3116957163af87590a39570e390856b0a3d570637395bf89221322475c54d01ee17a44628489116a51c444d88eaa847044c93f87cd0f9e183410248e7882e21dc43e88e724fe4a7ca1185baab7b0ba4a6182e2a53749fc089842b0b764a6a63fc8b50cc5298e531807b18fd56ee95b81c0ab731acc3c855b786c21f1a27ec34109f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1eccb2b8d0f09f24d6460544f9a4fe030c11495051a36041410c821d0bba101cb38853e88832e44ac9966915ea2e44691844118164cac2158d268883030c4eb89db0882335c2f9878d254e061c9ab82290fb511065c8842f03ff0fec68741318c7a556a061c441018629e4b348af517224b2c69186370bd64b2445b91d72ab6347c0ff8130888359643eb80c999ae030cb348af51722348c31b85eb134e22dc8eb955b1a3e032468b84fb088213e227dc0c32cd22bd45c88d230c6e17ac4d388b723ae556c3c68d1e89f3030cb348af51722348c31b85eb134e22dc8eb955b1a3e032468b864911724ad49a28a790b52344c03d81c10b7e12b422e84f78be64a82220c16707cb1e34ad140c98192030cb348af51722348c31b85eb134e22dc8eb955b1a3e07fe3c68cd6819329e45c880c709d2348c061966915ea07fc60580c91a26161403d90211fae010404b801701cd0326061966915ea2e4431b85eb134e22dc8eb955b1a3e17c453c80c709d221d440e83f11a0607cc1f2860b2362032427d845d19621c442d792a10c2e0fec66b8d0f030e10bca2f89910556039c17643e59722031c1f88d0303e617c44eb89db25f2100c0b383fb19ae32c495385af1a1e185c22e8473085e0f7c1ee91d105560cec68d929924ca04249b841ff94f22e44b348af51a46269c45a81132735030e5c8966915ea29e43bc80c3181606640f283e5088201ec68984f71a4618dc4d388b5116e044c40e887515c2080c68d80ef0232472c0dd81ff1a2e347c0b385f10b5e11743e084f889ef29e4b348af5088201ec689807707ca030c605877909ee345c34d838889ef2e440f2966915ea031c27b8d1f02da179c45381bb08ba206c2af93691a3513de5c880c70c820794b348af503323ad492a845d02ce4e7497c88251042207c10188951a3603bc27b84d5238d11061f28b910186302c0f2966915ea06643bc8a7913aa347c4ec8d170c82031c2208eb524aa11740b3939d25f2209444788151042207c10181c1112a346c07785ed09ee3da468984d5238911065c889d91a2e19041f280c318160794b348af50332348c11c89a70cba22d4089934b080e11042268d0e93b329e40618c0b07ca275468f966915ea06643bc85a91a2617b44ec81c102ce46da4ecca790186302c5c881e52cd22bd40cc881302264e3a4eacb9103ca59a457a81990c7a05b42f381c11026205495a8113103a475c45c8ae103764be499989a71a3602fc68b845d1a46137432385590a350f965c880c318160794b348af503321de453c83e513aa347c0b685e70382204c40a8113103a080c08e81ba93ab29e43bc80c30a8259a40988d230bde1914334869b8fae08da1f2cb9103ca59a457a819900f6049c0908d130406209440e81bb1a3e04c42d48d231a2e597c92a41bb8c7a05b40ff40c394f259a457a8a670376030c68f8a792cae343cb348af50bce2e440b687d71a46349c3d985412cd22bd42aa85532afe546c6898d1709ba22d445c93c324fe4ad439892fe837706ec9658d228377030c68f83e501de29e45c8966915ea3154460931b11724ad445a927f02da179c31e8d270f6606ec0e081330b82506c17f87c8837759a45338af481870f94077877914f2439c69180c3026315542a9966e818759a457a85eb1722269c45c88c1268a4ad498d80c31a2e031c098832118b5030e2ca8779172259a457a89d913aa13a42d491b71a26059c03d812f037e070406180c10b7e065c0cd81bb001612b434d888b08d146de3bc95a2a1cf16341f286590ef22e444eb89db0c8a3ad492a80512cae343c116872f1a4e0fc43e08d0303e646dc94c906f020e346c39d90e70a1253327b4d66915ea121c2478d130bda4a5a40fc821112a207c9a2966915ea2e4496e8d170b52344c2f6807b0a963da296ec641018e54221f2c3e525971f5cb2c43e594f2348c1f28d1f259629e469196652cc6340c5c8966915ea18dc2f5865f11724ad468782411d9a0654b3c92dca597599468f96631a062e44b348af502da18dc2f5865f11724ad42179371032a4b2a1f2cb9107ca564e1f88d0287cb349c1f28d0f085e4dc40f99592acf71ecca82566f9a2e16a468955afa6024a9aac9c5df0bba06542e6858d0ef2275c4ed87af2cde59ec36495930a7256bc32492f7214e4792ad7d66915ea1614ad784bb0b5d564eb34959315e959be6918a792cca2e44b348af50c6e17ac32f88b52cde346ab3dd66915ea14fcac9c61509ba56bc95343e59a4629e4b328b912cd22bd431b85eb0cbe230443f843f04820f9468181f3043a564c203966915ea1124b3cc3b718b559de30081dcaceb069c1118eccace7196c3ed5665acca155468956718e621f32b37c73b01f257e2b36c601261559ae0f28ee0acd32e441fd8d0f280a1f5c691533182ce02fc8e94325864a4cc2aa5c0f52a95599e3c685acaccb154cabf91cb1a2d59863008ec4a80b343c5c886372cc2349c3d996631a063b64a028c0aacc70fc45c85661972207940f48c0b1db2340ab2fc16725f1597636686f0acb7152486654a9834e088c44094a925d55836b06866287cb0f945c856599a1e595e1fd8b90acab1054a0b56538bf219a2a7fd2b529fd57f60f692c2abcb17f445455af9a46345c53c91af11724ad42f5816725970704533c07918b52346319854511a1) (ReplayFast.packedGroup 6 0x17f4b19809707e2256c03d82bd0faa160a348c3e72cf1149e2f191d885730ae4b40441d88ae059c0b689fd14450c662a48a172cc628a2182c54912b6598c4b442b987ce59e420d967d12ba1a3434384210e761d2c20e8527126e246c32c82b901de0c140d995f1143e17f449a89330a922052182c73b08420f0434880270d0e00741a4892b04fa1e6447488fb10920c6418283c722790c6618c830584de249a15cc68d0782008c15c8691004e1a1c00e94a7069224ac13e8ff7060a4554896838322b10c1618282f32271246e343868d0e960f0401182b90836257400e8925022a03ec8248c848a4f1a1c346874b0782008c15c895d0e761084b3e801d0a4e0454642891b1cf64126830904d20ae0f1c1779059072e412273dc68d0782008c15c8e7b0896457273dc30505e645fc89c8397078e45aa642c68d00460ae4343801d04fa10f48309145060a457248dc73b0d1a0f0401182b92072514486945278e761084114852708624382293c2290e760f0434880270d0e00741a4827d0a4e437486b83832171149e21087b7002a009c011801d13a652ec47e929f2592252220ec527083a2422293d67d1236106c48184212bf9107620d86870d1a1d2c4ae873b0842107432c8903002a009c0d98431143e241c473818b02da426220ed67d1236106c48184212a0e243a20dd67d0782257432784570d1a1a4401380230d0e00743008e7b190a0dfc1a49683083619640d3911d0f26417c48d8907123e07a43db841d221e1f441f488f7121a595c47385890bc61fdc13e810f0e963fdc293941aa21f247c39d895ca0bf501420d82250782009c3488c8506fe0d2473d895d0d1a008c343801d057209f4087874b01f23fdc816830720553fde82c905f0706412220dd67d2d06321473d895d1fee321420d967d1cf65a0c4ae910f1236241c99e891ea21f4e8c41688ff267e571c5134ff7930a24244c6854d277d208e2f4854910453a2e7458ff6a21b443c8868361221d106e20d841d131950161f3895d2cfa321473d8915141a28142a69683277f4efc99f4c859cf61804b3e83e712ba008c00e9405122a272c72f95f112fa043411e8c84a80b1f54b3e8a2507ce0f04a0694050d1a1a44343867f03561e7c6fc83a4a81b112ca028691004e1a1c00e81ab1cbe1e7c943827907460d1c1b68dc49cf718041f3895d00460074b3c822f1cf61f540618e5f2be2262c08a940c9cf70f9cb3c822f089a0f9cb3c9685080e5964b3e895d2d060fc44b48e7b2d0e17a44ad56878f321edc4ad854928355a163ea8a28acb359f4b2c56838c6a190c4b2568187e225aab3fc7d3141159f61f387d72cf30fc44ab567184564b02b37c7d312d15996a5996650cc559a61f88922accb24cc49cc541194e24e2b31c579194d597e1f8893cacb30fc44b2539d8f1a062250fc5f30f3e44724fec5f3273925764ae8a1f07f627f2b2bc78d273717d49cd56438d0e007413c4a1f8faa287aaf8c79f0cb206cc88e4c838856320aaf3c6230c3a1782af0c6110c261b32997c5e9265d577e06f808f02a9575e2048d3eab53521cab840e9828e03a2948c71f2521564e3598694aaff1aecaeb555b82363d8a979c18525e51dfe3bf9420aa47546c2da926eaa130eac0b5907aaa0f17aca1f54ffa57623e49d754cd8d9a1ebaa3ac5eb2835505e3cc8427282d4fc69f888fca76f23ec44f93b6a8e3067403d85ed075e4f4ea7f81c6a7a30a048b853c38c5214629cec78d0b5d4e6e0c285aea71f06acb18833f2c654e063cc96549877275461d5369866a268c1d087a32bbd4bfe07a9320a5cb06141f252e383424b941c952e18f1a4952965c7d72c864ada95fc3e716b94ae63cc87cea56f1f4c5b552978bda4afa932c1111c19493e2ed879b26f548fe91d95f0a3a3156c28e4f978c763e5a1b8c76f06e1471e85b829b2139471607b94712b9a579a8dbd1b722de44fc13f9110a36f46dc882828721e146de1408293226546c60ce95a8a1df3ea47cc827f1f1d439e97190d4a04308bc51d4fe981264bb48ed81d7034a51d2689c59502da344a411c63703ca208a7ebd141052e44ba7cbc5e50b413da614b90ee9c0707942f395e09a27344c5ac4d278bd6348e0ce959c9a3f1924a8344d384ee064c13a8687001a134a68dc5612785345e2a993d29a2705bc0b58b669a1f4adc0e14d0389e23e5a66bc5390e9532c6026924e98b717d49504b91858e2e42605c03d247d2f1615d91fe97230b3c85d4af582ae380a53cc2bf1fd1299e15d80e894970fec5e249db864e56c24ecd1ff0b5d275e2478e39261a4de423892b293ab105ca114243a7a2090a4d3d0b121420a0c7c048a78b6a071a44ac241047a069c9b8488fa5321782432c4890a9614c2410c73b2571207e3db87cc902b292c62a469b8f32157a32eceeb1dce0e0c75146418f823c122afd4b30e7622d444d927f270214aa220c16d266507fe2fe84ca81872e440ff8b912cd22bd42208d1f02da190c2f392cb1a46546c45b91d72666157c061840310ca32c22afc4411a3e2e44b348af502da179c96591c31a45110622080c30abe08d4b2c455f888217bc061872f0fae548c96085410aca343c6938d131a2e346c3d98489082a1ceca5d84f9a5c229aa220cd2309f2110227dc229089913e63248d171a4e59a457a8b910bd6546c45a86190c2a)) (q (ReplayFast.packedGroup 6 0x196c2c0801d004604344ae819f0d1a1a1c3a083f301ee262a1f9c54d1d3241aa18cc0c906310e2e34e888c8633196c18c858112ba067c00a868d00461a1c3a080e7143615344b48a29018e1cec80f43198faa25740cf86350a9a198c45a831913f259ec506431992ba0ae40cf87d5063218d42a68663116a288c93f83f30716412423089dd1a2e2672230c54d089f18d4331967b11690e2e0f9865912ba18040d3911d0f2603e41c543f3943a3be44e7438b834e2574011801d021e0884203926f12d60c8c989431993ca0fec4a74305864607ae207929c833f246448e87d5033d070e07d873b085651cc299419f92ba24540cf89090a8a18cc26b890703ca46fa0cfc2b91222257448f89150cb6067c9c0890e833f19649388e5f04810326064863503d6067c484895d123e1ecc0e188b524fe56620e1c1eb12ba52cc48b83f3124e198a0cfc30503d6067c48185eb2a3622d445b927f23ae070c486825920c2239a0e1c91f24f630fc487419f8cb2115c76c8e5f123e2454487879908220fd41cf890d0bc6595c47340c983d6196c064819f038608f4b42831912ba1cec4504319833e25744c6898b07e625fc2f480f90e76219444d88b52a35070e4ae819f01f200740f58023021a1a1c6ff8e5f04fa40ac346874b2072153439d8311131a28a48e283f3142d067e18281eb12ba008c00e81a7033e043c766419f9db2067c0d1c96b07f628320cfced90a9a196cb418663116a49fc32c8601034e44743c995f108ae1ecc3e58407112a23ac07783f3033e068c93b8957140241340c284011359068e00a8027004600740d1419f8a9a00540138023003a067c0d1c94907f6272a0cfc5e30b121ecc32d96830cc622d493f87c90e6e1ccc3e5889b11721804327844f24ee24044fa848928d64b9c26c838b033e068c0e18ee5272a059cabe41c388c2118c3f38cb92b36136a064c3050192418449189350bc6070c49d8401125249ec448892a838725742a69061126a315445a8113002a009c0c58923060a07ac32d8023003a0434492823901ee57340f29025080e2b840b98195034224a493c892a819324b40f5801d060a0c640118a1f12ba41840f58015004e062c00e80970a9a196c01181c3019227344a489d100f605b47bc87d50481070e2f5854d0cb65a0c32f88b9256a22d43278015004e008c00e819d03863c9c4ad858909124b9c3cc896a838706742f581c302da284c51092df075e1f5450041c3833a4a5c0e18a150faa27d2496c3190bd625742a6865b0bfa0fccaf896830cbe22e495a80c3033a56744cd48eb818628a493b8a08863307ac32d895d2d06418418c83f3131617ac2a6865b2d06197c45a811303322b840f28968863317ac2a6865f116a044c00a80270316196c11c801d012e0c640cc8ae111d607944ad431992fe24f44c1807b06310c1615c89ef03d60ae41f989e7060a253a1f9c56b194d0c16488865b002a009c00e849d0faa2794182892d20c2025c120807b031627ac18cc16d1ef10c1631b88c5116a49fc30089f12cd63be44bc95f1138507ae15c845703d60c14474899f0806253a182c1eb057227ba0f5c65b12ba0c64b4181eb060a39fc1f9896b12b652cc45a893312ae1cec4ea493383561e7c216964307490fce18c8305035618043cf868707e610b411793c5191e0e921f9c3190f3e0c1472f81ab002a1a1c33f801d04f20e8c19a8269126626541f9898e9267184422b845b1b6251fc705430592ba196cb4181eb060a415c45a811312de24ca182c65b03d65a0c4ae830512d6198c45a896f8e7610aca114933990a24ea0f5c9330632257400a8027127a07ac4b78973124a41844c1818b02da262cb31857312fe152483e497388ae116c72f86110a3615cc4c5496f926624f4070840312dd07ae499831903d624cc49e8319002a009c117892520c217ac4c1818b080205b48e189730ef24b4a0f5c93d0cb625f411d8e5f03d60fcc4b943198cb6257400a802700460074b41897506320c144b5894908521e643d9941b0bd2417a18cc9750cb65a0c4ae95ad063227740d080fb263125d64998015004e008c00e898d12ea42644be87d5131542663cc8411213239fc4bf90d78bd20e7a84cc93d124a41840ce83af27ee260a830c457002a009c2f9864925424e74826c6491ce924ce4ae868d0d0e41343a5927120c224cc4e589398faa030a499d27120c242644998a0d1db224ec20e8661133924ce3d987990cb65a0c213873b0abe52ec47e929f259224cc73f8ed913e924ce4988933085e24e42b691a8a133196cb418015004e008c00e8957060a25ac4a48ed90f321ecc213947512454186938865b2d0600540138023003a0fec182896b129210443cc87b30abe507482fc95b0bd639fc491504da09a08a4b39504d88ae23a4114904d12ae41662018170a09b115c47483fb2099415e9649664a09b0fe44a15049acca24ac49d88b51fef49fc77c441d82d610744e04e7b884e541a642c19903ca4fca511c023003a287e087928493fb453416490f8924f153448e491b8446069c97648e98ae60384b1146918ad61c84b28441b81f2563215cd6592d0218d49ec965f083659a4b2c863512ba0ae4b40854d002a009c011801d277e1a441f88948902b1de41bc4691acb2257415c854d2cfa106c3488117002a0074af884310366) (q (ReplayFast.packedGroup 6 0x94c76780811b9e0b8c6fa408180023a7c1268ca70082050c63f8e3304e212742518ed30a1e0202138cec305260d74164869f04ae20dc44480011d3e09342c8858f2aa6269c76f8ee30daa4f5a018ced71d860a4c16482530b1a2d0401882e3094e214c767403180620d741498255106e1fcc0008e9f1bc209c476f94d71c1109c602c811f01050216023858d26ca120c27486b51db6494436f40818c42173c333857f29d2161202dced7296a3b3c2cd87a91dc500ee2e885c50f5d00061ae82810b1a00ec41b87f300021aa435186a70d3e3b3c76d8ee31dae214ca5a8dcf1b3200dc02d82710106020424e81bd1c4238ca000c281007620dc3f980851d9e00fc1418dcf07720e0c76382510ce6329c6cc805b0cd602ac00082531d860b243628b411cb20b9410b850f229d1b166cc8ecf0b9e171476984cb094a04ac52e466b822e04ec04184a51da50ee61418dcf007620d443382810cd60ee40dc8c0b1c6630f40de8d99194e19ce70482f91d8519ae2238ec288ff062c1a7c1d11cb10a0e14080bf04a60b4c136c2e31681096e310858d0c2609b2042c8370fe602146e7834f1072224c140858d05063664a5a825b1dad0a0e01b82810b1a164c02d82710506020471981b903150d3e02380511b3238cc02d828304e30494761426d96be11fa042c839112620dc3f982810b1a013412d8ed7296a589c6cc849d0062016c042893b0372302c719425b8d8a1b7a01dc25b00750006000825b8d4e1a7c77187a91dad0006000883d106217442e9826d074a0d3c01dd61d005600c401d8d991c66001e63f8e58800317442e9826d074a0d3c76583870502163400387e5105e000413882451dae19acb0e803f00623b3ca5a8d9880030a042c6800100b6587412d8d990d523b5ca5a8ece869f0d2c1a795b31d8d001e76583870ba2174c13683a50502189431185910b260d741ef83491d8e0f0c196832f000e19ca653c0410b1e164c055953a98ff16342c981d1031530f62e885d304a209349158f391d8e3a7c1c189a8981716342c9954695eb39040de8da686c738dc0de8d9c85070a0c0188363037a381cb0e4ae195c20b64163900895c3405c162915085a30b2c1688e969453082459e4a238cf219ec3a14a2189e63d0a085c01d0046042a50fc5e525d12876ac288b4943756948da4a17a51a4f6a50ac4491faa1f32509d63f22192846841835f06ba0d848424a0f87a63a1a4fcc7a1248527c619191f101ea540a471c41711c50b5e01b82d682ef00d40bb49ef8156584a205c40b267527ae2f68caa883b178c20e49e98ada577a3a0c5ed0e8111062f3844093bb0b2c8d545278c66149a234c6a908d1274616e8c3c939f0d6c57a49c3826e539a098c5e702612706271963a934f1a94605499f9d4a03224ceceab0191266e1708e28932b02eca85498f8c92429a4c6c323063a05c24c0d063245125fe228940a92f30384aa74469807e11a24bac1a729464d5a4b9c041278d25be3dc93b292bb0104057814501c924ee0de8084926b0134429851528a64f3a495c9a7126a24ac84e493585120a1c87749338c9255da496c92d12664414145912092670a1413f9188925b451c899829721e124ae14990b2925324a449591c105420a7c7ce492b92523e6489782a3228124a6494892b05120a2c7e0492b92523ea4148917092530a1c147828d1f61249e3d4891f924e247caf98287051e441a493c9271fae0a4c14d9134924f43b487582a121e5247e13f828527a124762ff809103b1246648c91490602411a48cc2fb05f241c2488c2d112220bec17c8fe29223401c1808fdc921b401480c83131fbd240e89b9197062641521dfc151077e052a480c90121720bd4857490185f60bbc86248eb8c6e37a244ec0e10e4215cc4748761296a053a44ac601044a4ea23f3c42b26b91d062a5889c8cbf005400e80970046039c49889f912ae245493489f48b0346dc7fc8b40883b05b48e143198e7610543e74207912a510a0cfc1e5040d0326064841d0632067a26dcb9121a10c6618c841c889f0fec4b5441d883a032450287d50192289220ec7d30fae282218cc7d307f625a215cc3fb1245067e1fd896481ef17e4b3840c992ba115c00a868d004e1a1c06480f7033e196418c8545089e0ae426d8a292cc61d2c20e92712be249ec9428e5f0be627040c481411276390c72b909a883b18cc2a29663142e17a4343801d13ba09f42c082230cbe24ec20e896a8b0318cc2a29663142e17a432f88b511363b04077944e883b107468744db945213663ea8a0c85730ae44f8444f819203dc0cf831912ba15142274463abf231fa230c5450c6616d42de865f275629aa18cc3191422598c50d4319943a0ae44f4895d0d1a1a1c50d9663141e11844fc874b0e760c62230d4af116a226c93f873b082a5594a5d4319845210bc93890e1084e273a0cfc0c9033e286c0cf895d0a8a262c0e18a28833f03dc064895d2cc628440cf83190e76263218cc95d019203dcb318a1106310fce150829b1f190c66b3183190bd211849f488b5113654620cfc19f07e65554230c1c314390fceb3183198386285a0cfd663130255544bf40f7819225740cf831901ee0fcc4c687d50a9a28342098cc287e715340e187b30a9a260439d812f8c66135ca5296350f9222d42da865e821b230498d812e81ef) (ReplayFast.packedGroup 6 0x2daa3b1cf0f017e18843098f1105d21a9e28f8e1c8ce702040ac82f31c2214d43f843c38d2a1b541778ea685e3112c720415982b20bd41e142838d4e09720acc08105060bc40ac83c10ce5056615386250c4605641f0833505ea0bcc0c98e268ce716442c982f51e2650a479d447f8daa11fa335c26127aa0ba2040c3c70c4a188c153832b07c202040acc2c1014a0d2c0fe8b4706420c7c06581590809020617a8e4f010211fe1778e308103535c04043c385de3aea198c5910b1e4f5a183c2170475094e36a869481030bcc6fd405b806e0a4c12a403180b6117405f86b1000218842c686130582020429082531b6613d40188267198e013c2cd8d8c84a702fc00082c105d202fc309845d0c4214842c682671682013c14f8e3d04a63c920c7cf29060e3aa2040c24b04ae0004069805b0002092c12b8081031e0db4141c2f51c9d063e02d824b04ae0004160818f0d4a114405286250c460f84358824b0b22163c2e885d305ea3c4c1e3876505061bcc34a86cf07463aec1c18c5085070bd412382a905e6210c1778e27118e0a0c75d418f8496095c14f82f51b6d02063bc859b0b8a174c0b381dd0b1a0de40fe82f116a22ac404080d385ea3ca2040c58d053e2bd414383b11b2a0e5c5c6405b800202941a5824b008a171c15d805b04ae0204069818f09e2166c01c8001014a16340fe83311116269c24e83c301961ff4406817905ea06e47a788bf1ce50f0e1908b508663200c408923102f20bd47398e2704e306e4339418f8072029440c888b10064812069c03903fa063c0698818831f13a4278818f1ded0206125805b04ae171c15d86a508a200040528247010213a427883311e0238dc77b86fb06da131c7738271078e1d94360884705510cc600082f506610e0617a80008663092c12b8f4f031f131c3ad949704e10206125805b04ae171c15d80450072117400080a5017e0d2c3108613031e0db4040851b098e09c436783310ffa21541c082f51e523c4c75d83c718910e0678083071d450cc60678117013a02640e880631cba046c6fe418f9c9e0bd471b4085822e046c04c80631bf50206125805b04ae0004312862306da0f8404083c71dce0bd478940818eb234da02dc5c7006302fc17440078ba21eba000c0011cfa063c003803106e6016a018cec30cd600c40008e7d000e063c76186250c46266c76d87c11dc60dbc76483e10f523b5c15094e08063000473e818f01020dbc7718007000200c473e4081831e0d2c719843f1d923b1c04080011cfa0de435d80070096099c15d808507020f0c3b188988103063c1bc86230c4a0f847638ec91d8617442e98e5907e2112c3d48ecb07423b5c1c082a118a1016e7718031933600c2003c3311d863b2402d8007050e1f7474f40078662163402d94b51d9e3b246e7818f000239f42e885d3000e38cc0fe8b510b363b8c1b780811d8d001e0008e7d0662011400340818fba3a7c1d18c6280b7000473e8331008a16342c9847f1d863b2476b82a100b6373c0c780011cfa18943118e3303fa396401d836f1d8e0f845a383c301010eee1b787ae8663373c6cc802d1d86049402d843f059a063c0008e7d0ba2171441782e91d9222241b9836d1dc63b1c3d780011cfa09841a5824b04ae3b7c4338e9f0d9e000473e824b1d860a7c3b285910b1e4a44378849d06621fbc43080830776015c1bf8c8c86631f9419880830fe6214419448899b323b0c764829f1b9e174c2e28e3303ba07f40de8a9e90cf0bec761482f9d862d0414f8ec880b73b0c6e782cd031e000473e805b04be05c4335c4471d91016e2c6859300b6062c33546c5850e0e0c6294673827a50ba335c05b1d86373c0008e7d04961894310858f0b2638cc0fe8ec9088e2aa40de8b491b3239641438e9f00ce00a404a813d01790d3e1f38ba080b7373c1a78e3303fa3b0c2c685d30b8a3b240ee844717562d24150805a869f0d3c0008e7d031e3b0c76484470c4618941b683e11b320a7ca70418f800239f42c685932aae164c2c886230c4a19ac1f0834507be10b41cb8e9f031e373c7618ec9088e38cc1af81fd16e5063e76180011cfa092c0c78ca705f238220c7c0011cfa012c7618ec9088e16342c98d990ce6063c71981bd06be2b9a339c58d0b26174c2e2962c8cd716442c983471d8e19ac3628dcf105e36640008e7d00963b0cb018ed7054619ca41ec58d0b9e171426784d10a164eb2417c0011cfa012cb0280011cfa4e4c01d46c5800239f405f86c51b320114b0546c58b22164c1a38ec70cd601dc0008e7d0ba6171476486a31c6607740fe81bd15451a8e2c685932aad19ce76b8077000239f42e785c524663b3c26784a7188919ae0008e7d06ae0d6471990671dc515fe35d87ae87731d7439242838d8247ea138c6ab0eb61bc212bc6c904e1094e2cd84f5198d00c63e08eda80033b2412980011d3e09347618447059200c4367925d1c120c0417e8edf1d9609c417282571cb109c62c8858f0d564f5212bc44b02e100c676182930592094c01882e51681021672c808188963b2a018c08100623962040c58d007e00dc76788531b9d00c60008e9f006236640338ec305260d741648ed70d3e095c41c88930fd620dc400824d0b1e16342c98081008e021425e955910a600a476984e91b9e028409480ce810300c46cc8ec31dae)))) (q (q (ReplayFast.packedGroup 6 0x16402b80310002323c0ac80811efa0dd20acc15905fe3a6a0acc29505fe36da040ce89052a369a02cc03100020564040805700b2093cafb82c11b6e47ec1808d888583163c2c980450ecd09263e08f5880b3094c14f82a3058207f41668035017e0dbc7848f210492055c92e825d1c2a016478c42c185823cb202cc0a300b248c4228857a85831f04792425d8c42163430993ad243a12ec28f4253849e16442c787030d6e1a520acc6cf02b20a7c1518f2082b31b3c0ac8daf0542368a122c3011c4505660188001008a163c2c9824f00ce00a405a86cf02b2387c1508e1482b31b3c02b815906023d5a0acc05705420c04794408180ae00c4000824f0696163c2c98e4f010209143678e49054636340228067005202d40ac424580ae393c6478d8d0546392492e8159860237ea040c24f0b22163c2c6847f1c5e0b2c14b82951c92363492e86cf296a37ec72280a302361aa412e88371002033c1e1805b8e064ca202bc05b00ae38f202dc08129ae015c0fe8ea905ee056402b805b08fe00c4000936f05761f0c1e080bf05da535c754834b1d0a09fc12a88e504aa0914274874f292d091641b8801064603520acc0310002093c9b7805b017e0bb412b80b50e1216442c785cf0b8a1a5494883310e461ad43a2837b0a6a425ca808f331e6a340c798408180b607f412281590102380470282950daa323c6c4408180b600c400080bf0696028c08d825305da020473c82d71d6d094e127825706fa0cc436a8e79052e3aca0acc245059a016c23f803100021c2412780bf069616442c7825324621ff43ff91fd10e2535473c86d50102056434a82ed07821acc202837b08863df474442538e12093c1a585910b1e380470282550daa02040ac88350d2a0bb41e088710d6610141bd84431efa3862122c05705f238520acc6d52bee1d22040c6d523f1016e02b805b1e2a38f401880010b1a0b340fe844301024dbc0b88e15089a046c8108ade8103093c38485910b1e098434a86d505ee3aa202dc0310002093c384805b00ae3c8471e86250c4616442c785930ba2174c0fe808104c2097c34a86d51d520a2c17c8e15016a1f0c014909700c60e8c6d1812514720404730844b1ba90206384824f0b22163c9b794811c2a0f2c17c83791d521aec1294057859a015a02dc5910b1e1b24358869480af016c01880010e12093c2c8858f00ae1b5434a82610d760c0c969948080af016c01880010e12093c2c8858f00ae1a5413086b102b22d0202bc05b00620004127834b0b1e164c364815905820f0402b8e310df2111c0fe803510e621c4400884f2462381405a936f04be00a40318329024a365202bc2c10d920564360805b168205640188001049e0d2c2c7859305ba097c155802900ae0204031824503fa39247258d8d088e1a640928329109a233c36f42458b8a174c0ee85d1153e0bdc57a83cb07462d141c18e3b037a3682040c3c10ec619ac0fe886f10e620fc40082f7048a02041bf83cb070d0b06364815900b600c400085d10ba61f0c160876303fa00ec1b783a3070d1d8e17c8dfa870f2d141c182f91c210b060ac8e311c0a111c01a81fd24621f7c6454159850e0a8475940819c82369470c405b80620004384824f017e056415d837d05da020419886d5123e0b041ba803100020d2c1e0833507961d8c02d8e2f1cf23a240fe838716891d8e41a88710df20bdc3358e408df338c4335c44703fa1012160c0310002093c384837d0102056405f82ed06621b5448f82bb08fe0d2c2c985d10ba61f0c4bb83a50582016c41b88010cd60be491881fd1c6119ae6fd844703fa2d242258dfc8787392c27a8e448583380417c8e7882b300c40008709049e0dd41be9481066a22c404082cd0fe502062c8858f27c900c60ac80310eae020405f82a705c60b045b581fd0df102060ac83c30daa00c40408251054e02fc2c8858f06de19ac3b143c3817e00c4040825102b20a9c2e885c5105e0dbc3b183c305d11d8e12885d10b8a0f0c3b185c50ba20b043d7858d0ba617143aa85c716d607749a4482f817e0b04153837d05c61ea43f9c91f16811d8e72887c11c951be6018815905e641bc6fd447f806e00d471743c384ae1eba178c58d0b9e171437c4031810209440ac80bf0c4216442c7861300620bc437e83c30a361ad423f869487870204128815900620bc412b8e4705820a9c05f858d0b9e17141e184f11c8a1be6aac950f008e13421e1ce4704a2095c724858d0b9e17141e182e3275a38f472284c90542128c63d43c38e9e3322178ce47017e184c16080a5054e18841748e4b0a3e1be42798b6319921d4c7168e490d321c5446992172c4a0f141788e52806307f416080bf0c260a9c1e182e90c42147c5b18081069616343b187f306de4eb44088f4b1ea200c47a0481189e228823f9c035058202942c687f3025213c427980cb1d2e3d0c7a987fd296a47f46d9829504a91fce2c68f4b1e9a3a3c16b84f5024a3d04a5a8daa8ec70b0405f8613054e0f0c17486210a3e2d8c3b18f2509e63c723b1c2c105422d02339c5c507750f0e040815903fa0b0405f87f304a2095c37e82a70b22163c17182610d2a1b541e182ef1d650f0e1e1828b05423aa21e1c74f16a902060ac808105820a9c05f85910b1e38ec0fe86730ec61bf43f982e304c2092c1e147f38e9e) (q (ReplayFast.packedGroup 6 0x87c31492ab0faa497c50b81528767041443985670446069c10c821f0c52219c1d989fd0faa572c92f43b3811a528c0a694771e6d0eae0a9804102a10e9e1d583b3074e2b321d5cc5307562b4252fc105029e03747e7945729e5297652e83b507522bc252eccd307622b9a510c30304f6232250fcc4307f62d0a472d44109ba239250bc0130036572c04d49fd820a00a4a2b8f1728812686064865727f125de6258c450a9e311a46cc9fd0586236249dce8b0fe523be0c98a6102952396006801701d5236e1618f9e90e7116c43948d993fa0afc88248d791ae0b0c16490ba91af428415f909e91a7116422d85370191233e46788d3057e0b3c87e48d3a2120b1c87a48cf85920b548b248cd86763ee245fc45908b603242b388be918f1c243a5486f815e21ba45fc53726de4f8429c48b1a822099a31cc639143d225e44b914b059243da44bc2c3057e43fa449d0e9057e43aa444c2c9058644aa439c45910ce0322327c64f29f51ed63da887321211ed63da887386be0d34847487195c20afc16782cd201921be02080ea90cf159c29c4851802600940c841d383a6580475643659722430a1adc10526d90d4e26e94b683f307e4845915b06b6454a0fcc1f9211a0d448ab41f986ca0d4c844416382c607e2427c0b30c59213614f9114908f1214366891e907f0664a5f4839801e51ea41ac1d1008606221d0c5d30ba20e82417c12b023e56d2410c6cf1033323c9634285850a471c8594285850a436c14090a8850b0a1414790a4901b4f7c0d593688ffb1214647435986b21ff44068a63002235c23fec3592c7a0dc433e94e30ff920463cc87df8f6606849b9436786b21f7c3fe925906cd1f7e3ef835986b20d34408835d06c2428c83390d886b34354873835706b241ec83390de902343541af9078901b298c9c983668fff0f64a1a83de86cf1ffc852836720f51ffe1ae835f20e51ff63fe836906c242923fed0df06ba42b23efc7d114c6481c008847e8fa3013ca6e87778cfa09a23b3c22f011a075a3b1c33d0eed13de32484f68e8b1d1414c829f220d1d168b8829522251be607c88208dbf08940d3962f25ad1b0e3618bdf07e22c9a361c6c3168a3164628933d18b91b0e36181e50dbe4ac463546df87e21b0e5a381ed25622d5a360c3f118cd1aa62ff89a0864b14dc29c873101de557c3e840c5818a0c92086c10d18a91a9e0eb81a7047919ae43b887d24fe4a7ca91458fa47e0e8a159c2b527c20acc0fb862c8af702c41e745358ba2477c959447f86de4e4a1e1c6a1007211921c3c0b5021d0dee1bd812302563db21bdcf81024240ba198c5f30bc10bc632488e085af480c478956285a31c84070851e8103419c040416b82e605ac58442cbac821bc2160c07f11dd05be0b78baa84e71abc35692a084e3044c45a95dc84ab03849b14253ab520212102ca170109056611781ab25d9021631b88c4810348cc35d95f480b70fec1f38b7080b30814937405786c20d7c46a4031810a015c0188001049e16442c785cf0ba2094c381827100b20dd47be86db2b260df202cc27106960164042847f0102016c12a88391126015c0ac8f3b1e6a1a7c46d415984a60d2c02c808508fe020402d8255106a21c402b803100020bf417f8e4f1c4e07f4221815884e302143d4837c84a701640428081017e0bb45a04159880a0f048f9405b810a016c7178059017e094c17681fd16aa1d743908e8f05e22d342788e8c80b70214040805b1d2e38bc05f86210c260bb40fe8b6b0ebe1a9c747405b810a015c74d80310002016c36782fb1cf1020616580850062000416882bb00ae3a6c9298080810b021402c803100020b345a0826104be056472481fd04e5056602b8059006200041668b4105ba097c130827303fa393c72582710d861a640ac88970dbd09ce12785910b1e16342c985d10ba62d445aa87d50fa62d5c5a48b5308860f9c2f1943f168e2d1415582ad066a09ca138c58d1c9e392c72286c3275a4874274849d1199033e17d8f128147392c7ae859b1e85021605f827104ba01640518085078607f45aa408580b209c405f86130c4209742908b4d010a07f41608d8c81470b5c05f827104ba016404283c3102207f4198858d16a213d422f8f4d098e2d2a042c5c70576011405f861304e2188412e852100b2015c5a681fd1c9e392c7228e2d0d42056401c88d711b248244008465093a021452f80cf027a028c6fd42d7817e184c138862104ba148402c82d71b1a36a46d981fd09ea2d3216bc0bf04e20974160881105ae0cc63af8f4085af02fc12e881109ea1d7c7a642c1859a02fc30982710c420974290805900ae2d340fe8e4f1c960b0472286a102b10b06016812511b2200417d80cf1c62028c36791fb1bf509c6018800105ba094e02c82cd1681016602c828700ae0bec7944059859a0b0402c80bf0c421634309825304e24eb490e825d0a3e3acc25e82a31b2909c602c82531d6e0b04718803500ae3aec05f834b0c42184c75785210d4213d40ac88d711b24824406880110323afc0fe836f246203545b18ea71c0a049412f81751b2a09c472a42538582016402b80310002173c2e882530db61d644e842c180b239e41498ea882b31bd427a871481030c04700405b849e16442c7805a80b3016404086cf02b23a4c1508e8482b30a4c14b8f208103) (ReplayFast.packedGroup 6 0x17ac4c187b5018622442694a2193062c6c68e8d7d084e1e6493788f9257646c46484983987a1ed493d840118491ed63da8a2118891ed64c18c45259222d40898ac31cf61ed2561cc3326a634824c1c7d513050f76313862907b9260e6228ac3188a30f421693df2526268caa89279130635fa622c7d51af530f657a8a3387e228ca612c7d519e5302e1148be6980f34742458d7c901b10b44064bf5880233c25f3c43108992f7e049952495f71964ae58e5f2cd92ba630b86270a3525868db826c92bf57ec2c5486781261bc2419c25f11e11d361f886a910661d345ce8bd10faa2eac4338ae912be2bec59c495f9756239c32d820108264e3411e8bc709ba156ca5b8413271a2f1c32b895f12c218043cf92c7250e2f4c03b804313e215545da86ef091e27043d7929503a52ba64338ae916722c7e111927095d32f4c3ea8bab0ae6219c0d5879f2b5a2f1c26e94b728820fd45bd83351d71219e3ea8bab171a2f4c433863510fa2d42433c8e70f32103c4338b392cea03bc0828b51178e09bc18f83190e764c0a433d37d116a546c3d995ad0bd23bfc5e38bb501de137424788668e9b1d3449cca3315d11d3641986a912722c7c3a6471d8e2e1c7256dc0e325591d363a683fb183a49ec56d474d95c259cc1fd874c90fb103c13783ad10fa276a3a6c6010c6e27fc5008d0b183a07ccb368d6311ce109c3cc93af073e23f42f4929f1a8a198c2b586ef0a9a355cab689c11c7211b43a6487d90ee21f442d929f262a4d5258fc939163d0b9e070872305cd15fe358857e977f419c3d74b9193fa35fa58fc3fb13fa358a58ec8e9246625e24bbc53f019124e641989390faa35fa49cc7d51db227f461848338d5224e44198b9d15ea2eac4bb8afba4f60fd45bd4af58faa2f424bbcbd315622ce42f5951b116a044c21595ad2846565c5e3957917a120ce419897715d30fec6974977906624e44bb927b15c30fec56d497792ee20cc57083fb1ac52b861fd935918392b6e2008ce6906720cc519c7d51a7120ce4bb89390d5220cc93d927104524a140d985eb0faa546c460931b085a1e7c1d28adb00da239c07794d704f255cc36c8a3323c61504099832119252b6e036843f021e27bc2018ade906724e44bb86a915c210b4831833525f60e741ec93df259222d40899279130630cc9a08c8501de03d46bb883311cd260e0ca8335259222e495a85eb26b2260c2018bf5055a0aac478825f06ee0dd494a816700a2010c36781c12c322b6c03f8c2495c325dc561cac3080233d2561c7d515852b6e4fe8be695874d64618497792722bec510927b12ed28865618b1f13fb18dc6414939944224e44fe8b8d07f6342a4fec9fd175617aca8d88c110fe0ebc2078449063e2d4252ec0d9266927f61fd85eb1122358a49cca21127233fc2f588911a7524e649c8a2113fa288452e8e7b259222e495a84d3885e554464a83b11a4e09bc473822909a642ca52fc50b05d9297651092c9116a044c73d93531865288650f8ab107f62c2250fc7d5163927f62f5889117a525de2008ae88f6b4d64603474da566185430b94b7252a1d8c34a40c591824c6c06246a9977e0fec6a787d51ae516c668d85fd2c7111a637780930d510ece93b83af268d0eaeaa088fc874f0bb41719549293d0e5e4ca8a0e87231ecc3cc81a1085249d447b88f924d64aec3e395b707210c4e32392f68487090c234426580b62b820b5c10502d60eac11483b310e6159c3da85b113fa0c4c3a68303072e09941d38a1e8627159c08289fd045221cc78d93fb260a232413d82650eb20e5c1d38c4112ee2b2c1d7905b227e0c4c8ce43a794220e9c6b8909493fb062441a8049029d16c62d8816a84db50ac136426584960994a6148e58e7e559a132c265008a297a2d8c10503661d643a788c90b92176c24b84950b621eba3dac3b3075605ac11481051e361d643a788c9092e12543da928504f20e5c6218b4907d2317a3dac27d072e314c6218ad1169231d41d393e28b634a149038eb8872f247c4948045298505be6768ae719d239ec669416b87560ecc0b5816f0452041443985671e36053c0fc875327f614ec98288c90c2a172424b87a928c206345088af5072e093c7e793e0872f233c1728ca516822b6c5ac8ca124c6328a0fcc04b2c0505be1148143106a58147fc82ed02e258143d48a1113f905ae1d582290766041443985671e3605bca56873d11ca092c91988e914ba1d24174814301ba53c47e78a5f099a516c0c49441144218541cb85b117221ed40fc83f502d60bcc813836120512e4602d8af596e62b9c6718ce919c23cac6734a5d87660eac0b794ad0e7a239491988e9049608a408288730ace3c6c9428a2114be050c41a804505d2516ca989393080e425ca2086150b622bd452e8cd315ce33a4a838cec94bb1ed40b58b9114ba0e9a5c8d08705f2409a57ac3f515ea0fec5be8b6f2a0e2e0257ac3fb1545239608288730ace0bb41728e4d0286093c9428a2114bd05be114816f02863ba47fc817107ea27f20b7c56702de23943b0873f0ce209e4a4188af119e2d020b7c1050ace053a0b5c16b02de2aa2570ccdb07e22dca531c54f295d27f61fd8b58875704142b383ab13f9285e0d9821893fb159c0828a170bba219c313887313fa18a473281b3043a1f5421a4a178ace041443989fd0432))) (q (ReplayFast.packedGroup 6 0x1b3c1c7807300e13db615d82b48b0b12742c24f5d949e0fec5484f5980ca47a27abc04527253d4615d80e49e9f18649e147818c2e1e027a6c3fb15693d2e30c93b89e87069c1104f4198ee0fec5aa4d659aca0fec5ea421d8482087279ec50324892b0e2fe915f24da2b0a038c07124c102762fe809c8e0f1b243a3874314461c1c9b592389e771374a634f3784ee09d433c800d04cd0cc62c683309e6b07540e785e09e6754ac5d74f31802e003c04d4f2f84964a54a78488f8cb2223a795c6d10e95335e3e187092436335a6c5c3d70eea0d2206ac0451b15034647883a28007034400180d49e53026404e860122753c8e1908a4e9913283c6444f21893a120278bc24f23ca446278ac1bd02e93c4e7698a4e9daf018c76b4ee396c615145b24edf80da0e1a76eca390aa62d3276dc039025213c49d080d49daf04fc04c40cd894613c434e80cc9da70c8c5d74ecf949e2ee403d8ab49d9734341378c749d932a64a898d649d8f1e2c91e4ec581f22ea220ccec5172a10645c24ec39d86102420a8ba29d8b10242078b829d872e542108bb08e171c2c3de4ec18462024c2bb8f2e9d770624af594ca84c73ba4131804f03ad3ae66de8afa957b100455e4eb3ac0e087a756d46328c206bcb194eab845e592a754c0e12a5d3a96214929a9d471cec6ad4e9f89ba594273ed1e51cf9237647c92bb11b93a6e3928e4c9bfb4e24080809a90130e94404858d1bf937a62108de890131e841a088089c8b1584722930c9d331cec2a380f91e451b7e21890630cb21b7a749c8f1261921ce064810510e6267a747c17b066e32fa746d3cf05d93a160078e849d130384a9c4e87aa6a054a742c4e116bd39fe38e85189cfb500c1ef412f8a8a04ba73cc42925c539ce4698edc9c5f03647174e5987ea016a67cc139278d1f461b687d0878713d41e147638f721d8a4b9c13712e5110631e844093bb1a7c4ee4bab89a62eaa4e0c5f519f1182e2b089c08b030bb42c044558c16115225cc5ff09711e4634287909caf19e4b204e5389ba5572727c79d249d392e22b8fe88daf10b436b4e49882a575a723d4012416047caad47878f721e1a722c5db0f424dea721c33b197d39060c389329c770a943a24e3382fa533a718c33510112bd639d8af49c5f15cc9084c078e7a0ab460347a38cae1e8cab044638a9a1cec2314da98e7636a2714c4e1108211ac2b5817d2c35386626b8e189c4f17a4a8d497788b2116c4bb4e238bba38fa700c6010f1a0614972965703ae3cf470048638f3e38742f9896f0f5e3f4c37187530eb2479434a82ad0e1e576430a8863254d38762f987892ba10b462b982d09a433484ac24e198a864d9a66ac40119a938562c6920d244135fe04986ef276235fa705c6ef1afd33e60c1893299ab33542458cf8876710441d94e098bf215a423585a90f061ea4adf8dfa9c0f17cc3c695ae9c0b01e41db81c699231cec6484dff8be61e340c28dff2cad3806a4d87ae9bff4b94a4e4dfd890a37ee2c6898f0c9237e68f2962893af15844eb4da38ad6368a6fac79d256647949b04da98a8a36a4a1c447388e616ba47ac78d11ea09cc25b4975844610d44ba4de98e764edca5d44618e761184b2a4dcf8b1a55249174db7a62e4c526d8c54f11e536beae58e5f110936a69d586629b4f14e406449a588ba26926d2c4710b5d368e37795289b4315b4ae04d9981c203f427082ab23a9332666483769b1b0cd4949839d28aa0e8415684851bf136263bc8526990b572c3cf860112de1ebc37486e30eb21a541568c849aff024c2bc915e9afb060412f83749af71c842b9897911d21d84377921c9aef1e743cd92909ae72bec1d24d4f87e2304267fc40724f131760d38659279a317467f80288a43184c31085209a8b34941378c989a77154403e94849a731bbc71c48cb876e4c4239bc6ef0bfa38e2399c7330e6e232a69bc41d0ef21eba690c30113a9347608296749a2f0aacade458f834e196430082231d8a163c0f79418951b1e7c5464d0f95f60e8a615c1a9010e077a613cc2b1e16309a681c1b3043533fe63d913a99eb53bc0144cf38a8204ca678c55909ba531c13c84950daa478a664d32306e92bee2f084852c55163e0d386010f3e2bec94396311236164c0af858e998f52ec32788f699871bc448f4caba40606ac19a8f89074600a464782ab0db2579c1f04059822649fc02c4ca581de067a651ceef04de536c8984c658e463192650c40f063e56c2470c6470ab2238264ac0412c42039a648c0f92c9d322e72a8e5d05f237f2642c2e503f20ba224dc019034a126a641c5e7158931fe03b967698f7189410c417382e650ea635c3f11a79318e2008c0097ff10045ff4aeb88022baa3dfc6430f7d31769e6810900513146082928498931044a384c478e421d82618c6670ec12bd607c886489a7134c57a4c0789c61c3a5fac42d101a4e3a269c7d509a52e462ff80932a1928ce0d5842d24f1134e2698a3317ea3b645c88c3097eb28cc2698bf50fae3b646034bf589a628cc0d5842d24f24e3c1198bf4988b51a41724c2faa3a054a603cc07185d30f647e929f2bd930ce0c087668dbf397c36f4c25ab4a57b258dc42b28612b0e248874a94430ab46e04a1f808a0b8a269c7d70faa134c5e84983abda22d43dad27f187d134e50f87d5187a288496488b9256a) (q (ReplayFast.packedGroup 6 0x1f243c98da30dde17f469b8ce696071004573812d04c928c6573812d07f628c2573c7d5125d2b0e2fe930694631004573492fa14e59ca452c40115dd0af61fd83f11a5d086e1fd8ed4838f0fec1f88cfc825b0af432d812d038e0904938892f259222e495a83fb043634445498d2718f1086e70482bd0cb604b40e38241125e39ec93881f307f629dc10d8d0b1bf6314c03c83211b41086e96488b9256a22d493f85eb07f610740b68779114a086c203926f0f26170494b8fd31a0922960ca81c100f2314a0e3cdc51c120af493d892f259222e495a88b5113617ac096865907f621cc452858d0be6536c518819d1cf6282c63c8d99076235540e38db100ee352c2bc86ef199e13446ae84870a8a46eca5893a4946317cc3c6887324f649fc4e38d111bf61ecca828d09020a159c4728a310e620d6c464861509ca125cad74a318f1a07cc3e487cd0f26101c3b18c8d1cfa4a4412f86e908f61afa452c5eb146222444524a31a59222dc8eb88b507f6344468587b302da110422e88e91a0e54149da8d090e6e3412452c3fb114a358a497c12d07f60af493d8af1125e28c4587879915862c243c68891084e17a49378c3d29552b0e09683fb0bc60af493d9084925f04b41fd8dc5057a24bc4988f391b322c1493d8af1161a2c3c498892f1122505c2f48b07160604142b393050c161bbc56180891c0d36662f9878d0b1a07cc32c8d992b46263c3248e411bf24c0457f8499111d3ce609683fb057a49ec5788b090bc622445874e8da43e3a32452c16d0cc231e215ec12d07f6407c15e83f119fa17ac4488d34857b382409683fb203e0fc44f281b30f3e3ce496488b9268a19644528d2f0b1a1e342f9906b1c3a3f4c36e86e30ea61d7c6948c5f1c2a343c03f8339057a4cbc34a85551a5a138c1ad9046914b407c70483f1025a0fec69a879f259222e495a88b723ae22d493f889b0bd6371431b865b083a05b4999877908ba3f4c69493b51a5623a4390824114fa2bd494b8d2d0b82229493784072511407e09683fb07e22be2726c873122937e63c6858d0c92263c57f87631bf138a621993769bf71e3493d89cb138e37ec683431786360c5a704c65b025a1f6a6fac3f11a6537161fd812d20b136be33d82610e3e39326d4c26f084e44c26d0d1af290e154ca42412d8faa04b2541c45b150532466d39456991b369ca2d4c078b8e32323ddc7bb180d2ce62fe8da09633089c80f4b1389a62ce2534ca691b892bfe2e88df495371954704435986960d6222ac60308a92a0e4e08e28946b18cc6d449ed835636ba2c7d5cb0b1d126e2c9849a83a7010c0e94821904238d229ac5d70a6925fe11195fe8f231e743c848f5884e3242449c5f311e92226444889286cf0d2c1b342538a8a2c62096c12d04a617ac853897f0186224454d8321193525fe93d83f115060c846344253964a427c51a412da14e2bfc2f592c911724ad40968a9b04a6030c6918c9a84a749ec854412d8bd6428c32c8431036649ec3cf83a507e22a0c4f687b32592230498d88b9256a22dc8eb88b524fe17ac634906f00f2134c220816d083a1df40e085c10336065c54b87c9062a094c4bf812c95ff2c9451aca3515fe030c84d8891275e178c2f488fd09a62c4c94f878d0b5257b458b4affa4f62bfa853d09f0bd6429c27d842f21530fc46a050a79816428e44880c2a13f13ec2178aff87e22bfa36bc1b30dae4a120d8c19304ea06c49b8509b884e2c92558c5e30bd62ac2250c58902da110497384a10381426626e855d2a5a510452e48e3882e238a84bd281267d33d60d3964d19e93ace0d38eb325ad424631094b6a11f25941fd8a04a11b34341fd8b8e9bf717cc2c681f30cb219244c78df50ec61ebc3718dfaa117122c6804dfd8e423a2475485731bf9308e59f83fb184532c62898cb0a1130fec5d15087970a39ec554508591222bc2841c54d1a9941f63a58760a0f7307c1fd8b3a95e73024a188af29d23186496a48e390ee238c089927f0c0e18147484f4d9e9a2c3283cc88110e64baa839c5e3112141c6127940911bd41be2c685f315f5381e95592370c2a381a835c78d0be612da4d2c785270512c625889a50381417e0c285f527364aa422e92dd1a55416e2c4863b0fed415e1508287216d11ce0c385f108e536962f88da49ba32ad46e88ba09e2b0c7c5a34d859b0a00c46ce402f805e3c52662c79f03560e8a0f6c1ed172932b6662848b19593d7e0bd8f5ea093179c0b681c0983b1914b334b39983a0fec59c4b2f87f62cba823ca7d07f62902814ca5707f628da60bcc1707f62cca522ca8707f6291229bc5cf0a6d409e52e851c840707940cf8203080e4fb2812d3eb088136ae6d582bd1a1d11e60718478a0430794607501f8bf64ea26f4c7b71bd1405e0778efea01b10a4061500987123522749d2371d25401e3eb8c2086270c4c08a4e4588e239127b0c12302523d82093c1271fbd401629e853b0b9218543344fe998361cec6114fe385ba47fa7eec1990bd64c826d8c6331b613f5e16e92529f7319e4341872c92c73ee44b14fd5826e51326bacd6b1ade35d42a18d789f730fec5014f9f835a4e9a6d3c45908b6369a12dc4c3008e1bc412d94951cad3e763778098868f0f041a34f798ba60772038c6b100e238d2646c6b104ce0034027935b191901ce2108d6680e3) (ReplayFast.packedGroup 6 0x2b0a078c3f102de00ac1fd80851a3a100453740c587f605bc726800b05ce00ac30083f1034e196431b80c501e2041c1118a8b11ce1ecc39d858d025e2a240848a770f320432084c65903e619244c78aff0c02069c2198808820f0314015860102de069c32c863707f63e6c9388407020e16340848a8b14ee1ecc4688799151204362af8a8703ce1c2a084c1a711022212083c3fb1a161d34a0b8d5681e30fec72690471a5e09d44ba40c582de00ac1fd80c5044605cc53740c582de0fc4042802b034e3b340778f9b080e49c40b783fb0f6610045378ce519a61ceca5d9417188623ec6718849163a0c5c0b8408587f6100466d400b918a00ac40b82e7001600ac1f8816f07f634d47c48a0d01e203cc34d8d4b1ac60214a4380c481e718043778ccf0122022c014810709ca4e5a062c16f07f603146a540f182de0fec01586010c6e3574078854d1ac6198c3c6869b11824c6c07940c58aaa0fec63c807d018a19dc19081711aaa04d42ad87210ffd03c68da88c1263605bc1fd8d5d0a9a04240788d4a821315348da88c1263622dc8eb816f07f600ac30081a701e61de4a1081672cee31e403b841a81e71bbc1fd854d0c6e3f4c2ed8c790e72106c06380772ad23552078cc7900fa106a005c02b0c0205bc0d386590c6e0fec005858d030a37fc3c696572cce4b9434d81e72cee36943c9879b06fa115c8ff86150c2e186494884bd2566393c0788e7d055a101c38787310f9e23f494f95ed2106198a078c3f102de00ac1fd8d2b1a5a57b4741905e8017002c93d816f07f603c468589830e9903c631b84630f6649ec0b7802b034e196432d83fb0bc646d444888b5117223044e289c91a1249fc9a2931b01e2081c203926f0f9a1e4c2de87950f2e1cc439a8a3127f6341468385550a4e117c33b877d111a12aa078d27b13963e240d380ef0212041c01481812cee314c03b8091064254dc682400b87e205bc1fd8d2f00560fc40b783fb13ca178c4488cfd0c6e118c696858f0f3e3a3c8da88c1263622dc93591d70b121ecc4ef89e30c02069c32c864d025a24045188d29021a03cc078891b096e1de4a6287c71f2e149c0fd803d0f7e05a400586f70919246e1fd875f0ea6317cac186771a5504361f8816f07f6196431b84631a5a00ac0d385e3112233f43cf8a311a5246d445b91d70c02246c25b87791f2e07f40b38c7f0219246e3af8c5f06424142480c9e5034e03bc084810700520604ac79676825b1e7c4f28541025a15542a986130b9e16443108d291a56575472994e926f23f4c35c8217020e2602231c0f908c523161fd802b02de0fc440b82e70c6e2a4c53e927b14ee30fc48a81a711fa4a7c9f888e7030a37fc3c6965725ca1a6cb3b8da5151212f433185451c9e2a2a40bc60110e64c2a3ffc0bf03fa147422e8ee48e73153419080f92c191c2e2b5864908d616a454187831cfd1a6e0c2878d2cae4b9465d4677864234ea2c7ce8f034e180494792c70f3e060462e449b84a24cb222ac7a7102d0fa662282ec85cf05bcb394275834e088c440865913da397c2c740c58c6e155406288c482df1f540b7425592024a920cdc0452a6105be01581a7044a05bc3008193026e3b640cd80c3267231341f48c688337069c112860103264bcc26985e301864ce44488c9a832719640c98c7b29b5065e8339233009e51e209bc02b032e3b6409b840107e229b20cbc137005605bc76c8225034e4bcc26985e307e229d44488a84826f00ac0b78225034e18dc200813725e6066c2694137912a08940d38137043207bc4dd9078826f19640d38601044a30ac90c889500865804a2e88731102246c0828137110a26fc4d789a90d3626ca09bc895026e04fc0828873034e089448d92190086180476c86590cb621440c8960905ce09d432581970a3a120c90e96270cf6247c801826c832f1804adc94c323e6065c3ce95e10f5d065e12a867b10ce065a173c6010d0a1e6c24d427590a204dc09f80432c0209d41738d6b08aa1c2c90d862c88ab010cade8ee912c10b9e5af851d2436120c90e962705ce24ea13ad5b9298647cc91682550f3a533212ac6950d56065a0f3c79d1979066e2f18225034e4bccb269219112a010c3008ed90cb6246c83c8c2b04ea094434086890496093c34786930906219c66494930e86475c45b8c550a82065c10c86190c5214ec6ba851b04aa14620cbc137123e09b20b7c6df005504b62aa854d1a525794696402b880204b401583fb0cb605bc015812d125e196c120927104c900ae20087d5025a00ac67d40c185561ffa015ca73160610043ea8ae70bd600ac44880c3085e2bb2054c79f158500ae57385eb1122030c57392c9116e475c269844108a210743bd877d02da04b43d9842f11724ad440e88b524fe17ac31b81b3250a58cc3cf80ef20c60cfc1d2846300da26f44dc8cef020e00a40158b090b82065c0cd839f0f920c2c39c87350cee32e422a81e7018202a2584c1c100f23132539c401125e04b43ea8a7296071f54200812d07e2337a576c1b30f3e19645614ae788021f540968aec958741bc1d2425384a62c5a497c401025a2b9c497865b07f605ba518c48f15864e5a497cae7125e04b45188b03250a49c40778105027a100496488b524fe226c1fd8ced19ca1cec2978a350a92338c670873b259222d493f83fb0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc33188b9256a4d142f586610c9a27f468a409f8932094c3c6849b0be61634005833d067629a46c583d529b607fc3bd93e106fa18b4324872b09021b743d3809f055e19ec37682b51e62005c05781b71ff2053c1988b410e7232b42a084870bd2298c45c9345095e01fc571409f8f1a0df40c3849b0be6163409c80b5259e05049808581013e35aa240c91f0fe61a5c88042af8c9217cc2c694db00161e9c15782b50d2a005c0db95e0855f061c0b386370d060abc3789301079e49040448ed11ff2053c0ca8b410e72150433188b9256a2b8c2f592250cc20704146829f0e2644da0ffc5f30b1a29a4a6d825307aa0cec6c5833d09321e3424d800b05560ab4136837d02ce061c9808481131e288c2d192a10c2a14fc077813900de040c031814105da07fc3558d6b123e1a5c475453f94460794005877d0f5e247c2ef85db0d2e01d429f92c3011235ac56988ea8efb1bb435582ed017e051cb08853b1ad5168e4c785f30b1a168c35784711d1a18b43d78147027256444ca4499933e050408644818be616340148e7d256612643d783310d921b9c035848109ee4a84392861505da14fc05f8d6b2c21120624080e10a031fec176426d855a0f5419e878d093617cc1b6825f04c20b6cad185af1d1a115c73e92b30dce1eba129c78d093617cc2c6945f07b24a84953833d067629a40b3836d29b6094c13686af2a92233c3f9426d8be61634a6d945f254e059c950805103ca002c136879d2a8a1ebc46786dd1cae1b9c5a08195036e01ac77a8cad0bd2546c8e988b5117202fc0899345256a053c2a0864d010727f4041426d88ae517c8f2869507be18a4136870f0e8e4b3c280426d8e5614542d48cc304d9140622b87470dfa3c7c84c848084a70b8c17280bf028e038409c86b529721404b0891d30a7617ac129477b86da276239cccaf0916332a37bc7d50ded0e7619a839d2c864a4c15682ab066a1e1c399837506ee061c0bf878f13011cce94982ab1b22554412f826111e23632385c5191cb6146a37bc12d08f21b1e2168335073a36442c6878d20d601c41bb464d80fe12c22c7c5eb03324bfa293c5f31d5912866de8eb9108e330a1d0c63726aa0e8445a447989a605cc3ea84d30bc618dc20d847926aa128445a91f119f5128623c800b180111e63ea858f094211e4293863709a6178c20d9355146622d4089959e8a4f163c26985270835163e25084790016134c2f18a33091911e63ea84788a4f178c31b95a526a911e623c84d308360fc42f1863726aa22d48f88d40895750fc06144a18942149c26985e30cb6002c20d8117047246d4b2588b50956079408991f10105149e26985e3083612848da84ab116a044c4fe93db160112ae45c92b5116e207445a811303ca05b40cc93412c9206ea250c4790faa196c005841b022e08e4b2584d30bc6002c246d0a3187111e63ea800b07e2304a20dc7d508350e8608981e507410b5e06e80d705ae3f3a20dc4d302e6106a1d0c3a125b2336220dc41b006627f467d441b8faa106a229c4011805106e2698033001605cc6004083a5b22bda02ec22f101900ce3ea863709a6178c0968083006646d402e88b50226079420d92d914f5106e4fe8033801629642f180331466002c4488a548067002c52c87b30cb628b411c841d0efa1decb25803314a90e8678380c28107134c04191b5116a044c0f2812d0bc618dc02e92d90185017645b91d700ba22d40898335085a4f7c4d1879f07b2080c664927901de15fc0da899f04f21a0c20d88b0810704b426983a108f208bc300964d0016030c61c822f185630cc2f1800b0c6e1ecc3cc8989131600a4213941b0a82020c7438c2f01fe024c616855f1851020e005840317ed0176128824b199100ce2f1863726aa22dc8eb844111724ad40b6819d038200cc3308451116a49fc2c4800b0c9a1e6425087c925ce1b1c02e80830fde1fd422989870e6511e626985e3025a0e84005847902da1234330907317d9123609683a1018511e65648891157d0e8626985e3001618dc19a842d20c60f6493c927d26aa22dc8eb8cc908f210b419a83a11b221e7c4d193df00e234da23cc92508062aec20dc2ab106504b63ea812c85cf419c7ab81d6850b01dc0ff41698c0208bc61595cb2c621e7c943801f0022009c0af80d10f2209e2096c3f11a8227f40058c12818b55cc59c8742805722ec331400b805605bc1fd8a0b00150216391938908f100ae042811705ce04b401580c502de0fec0058021002605a4073840322ce05c20b4c24b049a21046d186ef03a20a144c9408585ce04b4062808502de00ac1fd800b12262c7c68e8093138e27eca0b8da313ed04b60b783fb001627fc8da88b723ae178c0b7863707f6002c128824b080233244d540c5805605bc1fd800b13e617a4062410d8d0e1a34078c74311a5031644895da810b0fc40b783fb13c2002e005816f07f603c400582e7010a0314086812d07f600ac0b781070c02069c0b4841b0dde275a20dc3fb0802334c67082078bd222420b4c457139622442f48d3913e904b60b78ae0821b05bc2ca85e3005618040d383fb02e6224466992850f3e10cc1d281098f2247ea062c0c5001618dc231816f07f61004672408580160fc40b78084818b002c0b783fb018a03c62008cec818b002c07880c4820f069c32c879f0866) (ReplayFast.packedGroup 6 0x8944464271a2ea366c8ca42598fae09c40998663073a1f545ea8239086219640d98a4f0152134c3cf83a5236a22dc8eb82591e462ad45d0807908420fa404e8faa84b349ec55a825916fd198e3ea813304e20e747918225167a1e7c30081ab0856112c25cc3a507d33bc47778afa873b1f545ec4359885a0cfc1ce83350e663324269427184e204cc116823306b21f6406143598fe60d643cc86f707d10d6655b8b3f10120ec42129343104e4ad495d93151a4509c613887df0faa030c1ac86f715690d6652886350ffd09c609982250faa2292099c2710266592c226843109721f5c1ac44b98fae12e20c9c1990cc6209a099c7d704e22f9c3ea8133116204b40c987f507e2304459080790ec5198e95a9048843f2c8c0ff8ac882671f5c3ea88b10cc609c44558a4f086206cc3cf83a5043e4a2c314886d17aa01e42f5863526aa230498d806d29ae03bc79191fb021e04cc24a941e915723ac4558bd4901b20345b848eb948228dc5268db914a122c6b258270915717aca8d88b50d832f648f88b3c8cc7064c33142718fae09c44558b530d82113421784fc915709c40c988ab00161a5c45885eb26562fb4a1f8bdc9163002c1a08ab8915709c40c98a9f168a39ec5ab42718faa09c4061488d87e22bf2138c27103261f54590877707624322440c42729ca30da138c19304e21f540968ab5076204b479190c884e3064c3ea827108f216342f9888d07622202446c00b0efb0d04563427184e210bc0d88ab5076242cc37b880884e309c437b8bd884e328ac54e888d156d064e0c987d704e21b7cb25835909732d4c5a38b571b722c9a138c1930faa09c45aa8359825a1b02138c193089a1f5476c84fd06b22d5423c8e010ef9064e3eb827103261f54b25812d0f9e1ddc25c42718faa2f540c987d50dbe592c79182710973001472e9287258e010c3cf81ab0c022bec6878f2909720db448f4271916218d413883eb165509c69ec83671701064e13888ab11d6064c489c3f11a01064e455827111d61f543bb860111ba353c0d38193266d24061f88d3e91d71f5476c80c30faa30d446ec1e525623602462c7d50753100467b4271915611e470087d504e211340b784070752327c1ac8bfa87530d6466c427182de09c42458c6284e305bc2008c0304e20ea467d445588aa5972458c36716e122ae3ea88a50186069c30081931e464cda452cbd9149e2cf4446c7b3110b03d477f80c29103398ca3e485f851e42c242ed2ef108f1374a744841986e11e459f483b9822422c69f4833825a1f3a3efc7df16a520365c093d9165520261378b928fff2adc2f594151a4d1fd61f88a808fe7294437b8a2a8fdf2e7c1f58b7c8fbf2f5c5c786f715651f3e20083f119b91f262a98bc28f8f023c0a581550ac62f8a3dfc52716a51e3e6258acb16862f6c9ac8c4e8f0f216c8d880c28ec70c8407a8f810ec640ba0fbc50914bd03060fb801f01811df66208bdb0916313a3bdca1f2b791dde1908a988ec7524456a46638faa2ad21c6c1a108524af4962435786ae1ce459f435786ae198c5b786350cc62a9424094331e0656b403b807f09a62e2c5c380c30dde51921abcb93156e2e041378425244a569c1ab885f07191ce654e8713965a1bde8d8842729fd09c60f2885d26a616d4138466383422374962466199aa2ffa2d5c4011895149e5ab8a9f164e0f6c5a244fd99322fa462c848b16a511ee530883a874f100453843a18bea13f41d040e7874e039c23d43e98fbe2a721d3d213074d039e32492f128be35c4155801101ce0fa4359825289fb48cc83393930b5600446b892f088f717d432492f108f616bc0c191ad284a0fa223dc4fd08f6013412944fd81ce0fa435a8252874317d49198c5b0b5e4bc40c1877723590e6e09684790682002c75581ab0152187430f865718fa0f7c0888c6084e70cfc054879f0c22187430f87af074a0f7c1398a2086831f540ff433f8682534a16bc7570c36531c37042af8d6237020ffc2af0cb6002c0ff82392c9604b20ffc1ff055f100413681e5074217ac57292b115dd07fe23c812d04da0abc0b382d70f52419c4fe86370802229462781ff1c76489216bc79f0be610b429387af0c2e1924a2f8ebb055a013c024924905d90abe096842d08f209b4b2584990cc21e243d489fd055e0b5c2f9842d2aa2038449995bd05560ab447884fd2c650b5e3c4878305ae02a43088e7501024e6412942d7aaa206d416b825301023d5c978839b1252326a157c42d0f521e243c185f32aa2592c331963301520cfc3088081055d198e0d782af24663d5c9f346618f3e17cc216896f0a4e16bc95487af25e2517c91986af067e22ac156825301ba2602136c479010609b4326c1850bea1e342d1c37d0ef60de2136c479025a020c04fc1850f1a3804b33837d06f2112c136945e81071f5404f865b0016020c11c81e5089a101c9614581aaa24eea29fc9c3028a369c7e744818bd606643f1944a855f210412980dd028e035c920814309a1094e17182ed055a1c920ffc5eb033256eca2540838106101c0f292c3013f27f4592408388f21e3424d812d0be61bdc0f2858d001618dc22682530932027c978837906ee4a840b3818723fe1af400282ab055a0b6c98092b30ec61ebc34a86dd1cae1b9c0ca806b1dea053c2a08663116a044c9e586970106)) (q (ReplayFast.packedGroup 6 0x2cec1d8838c86ab2ad41aa950707410d062c6879f20d60e6425f409f810a020c22687d70fde101c31a809c810b0214041c033089a101c3eb842d013e020c3ef821f964236041e888fd10562bcca18841e810700cc04f844d085a101c3eb83e9043e020c173cc3905ce2b1a10fc1ff043e2af4173c5eb0955087e0ff821f181a542460140e783fe039c56384010bd650fc1a040e783fe114a04fc0810be6027c3b381d703b630ac0738093034a079c29f8e8d0b5e1e24173825287d3113421683e917b22ad4239cb3d088b0f6c06143e98102113421680330be6027c3b381d703b630ac073809314c206940f3853f2b7a3a345aa82ab0b5e54c449340c5889a101c3eb80c518d61f5c22683c9880e2f54062c4d3025a0f2204ec09d074100ce01987d7018a0f4e6358bd4818b031401984d3089a04b420383c9874218c404e41658b2606bc19b8d0e818b00cc042c44d250e10f2019c4d3089a101c3eb842d010a03140b280330fbe111423983d111fa20ac8d98af28067020408b80332c2a1efc5ec873907922a94a25878711690f261ed8ab482cb031404087d7010a192c0f3844d085a134c20386012c9a583c619928f03ae3cfc61581950bba14fc0b28bd51b02194420387b307a230d40f283c887a34ebc06143c9800a101c47b88fd20b620ac26a820b141e03bc17182e9133e0984901922e82cb045c019961517b205941cac4d30bc61ecca0d8799018505962a08d6b021a38fc97540c58fae021432581e7089a031421683c902ca11e41abcab506ae0ed41d88b6e818b020422686010ece075c0ed8c2b034a14fcade82ab07a60f444d092ea810b11342168407010a031404080e111de134c3eb83950fbe11141f48b211c0605b427e828d20e911ce5918d251b2e3262222c841158a302420fc6f717d10fa63ef8b210327064ca18439589a618ec04087d7022e00cc3df8ab5289622d4089819b072a3a84acb439589020ec406140c5810a031404080e122ce113421684070fae045c300964d18664a3c0eb8c2b032a06dc077813f021a4bac90192cf05563a1430b83e106560e540cd8c34872b0e545ea81e5041620b447f8d810f664ebc3e6873b1a310e560198bd9018608b63cc92c511f24aec1ca826f16a906de070899f25d6480c1559588833711e459e408581ce0204070844d085a101c3eb88ef03360fa4042814b02aa24a42ae8be32c0624aa042c0810fae1134203842d01ce03140cd83e901c223bc798822d027e018c6f28dd9013613740088045008e146c0db8085123e184c3d6965c87d3134c3df878f08f2286457543c98f7e11e42d5422d81021134070842d11de0544a27855d0fe1066e0cd86611675066e23c8527156a0d5c1da8b2a82cb19843ef40e7810203848b3844d0c021d9c0eb81db185656f40d282ab07a60f440cd92eb13420bb4286810c818b02040709167089a10b426984070fae17f43e395250ada23bc0448093021a054490180ef018a039c9679573067605943988379032a1de43d4856f08ba08b410488410c761ecc3e688f723ae5314641859c845b18ec412882d23ae23fca62859d0b6a179c9378b2281cf08b40029167022a1d1c00f82ab09c206dc174871b2566039c30985cf24e64b42073d2b30bfa11540738c70818b15b408680e122ce022490195bd13de0ab41e980291bca04542c980c5246614021d3c0c90ac6234a1d0cba3156e57f459f439d81aa0ddc7e7832b05c60a9c1e4439b967a2e8420f8dd0871711cc7494355954a2cb4afe8b8286830d045fd433fa12a0d741af834d21010b2e7db83551f1d09ce4b58479144d09663028ea48467155c74f422d8f16098423687230dda1afa112c2ab0179079e340824b049e1a3c39282e4839712bc1c584ac838b06740e241b19436134a0c6c3dd0e160f620b7c3f11075042e22c845b0192042ca744133a05e40b4177902a81ab0df40af837681832f6404ecb3d27b22e82040c7d50fae0304040809d01aa05bc20083f1189649ec63340d5813a03040408133047206ac06a842d0319035606a8c970c8611e41cd80a917da195c2318be4831b04b464b40d594ca0e6c52940c18faa1f5c04080c1037204cc11c809d02de325a060c08102660304119822d159a2a7c55c848b15b103060408133013a035404080c117d50356112816f15ad030632180810402079427e86971902326a04ecb5501031f5c04080c1086206cc3ea825902de04cc32c80a90eee134c04e87f5073a05b403c843103661e7c1d29633044a196406a8d9d1f523dec57d87d10f5a3e3414d8fb0813b196421881b30152134c3cf83a502de089436b928515d606348fd83a702da1e4403c809d1ef5039e2fe81e681830964040813301ce1f540b7877702de08943fa839d00f2244c1d88fa914c21bdc06040e78266020412c87d5018608940b7842f03621f543bb8da901832c8c6a283e91a490206099823904b2020406080e70faa31aa073c42d24fa2312060c081026608e430082590cc200143ea87770186112c4408ca2810304cc11c860104b204b423c809f018206ac216833f04e602a430880811b79030609982390faa096409684790266112c04f858d0c0204cc1d080c11b7a039c23d891f131e270432487a9254e316c2d481cb05950356033844501aa5244461924c87d30ec4897439d82de) (q (ReplayFast.packedGroup 6 0x4ba0c1d0c905463e0a0bec58d0c92037ca8f41699ff20f3446740c5825a2d740628b28821b1f5408641598bd617a4555411587d62d72086c115021a05640b48403000a27f42008ca882d304340ac8005080605a20b7c1832a2105a62008bee82b304340028b6b026f0ffc5bf410d821a045632c8431036602a2086c6c7025a4e2c04140c5a7b22db2002c7d5000902ce2b98c46810b438c62740818c92316a002c7d70102001427d842f0862021408680c50166045409b815907e2340437b8c6682b3020400284fb086202cc2178085021a03143ef413795fa0fc455941158166020400284fb085e24045eb40b38102001427d842f0862021408680c5022e04dc08a8ab50186020408b8137016504560408005022e04dc5ec40c5810221cc44a80c52cc235b42c5410d8d02092c3478e9a810b020400284fb085e10c407080c5010a101c3ef888d12020f4447c83f1257634048d88c66818b02048b384fb10e610bc90c96612cda257a042c081000a13ec08b813701c2459c218808517b22ad405bc0c301671bdc5aa40858102001427d8117026e21cc217966d010902768eb881d037613b4220403383ca4e7ca184005816602740408005046a31ac01940b3813a02040028235186a00cc05b8005010208bc11a809d164206646c087b30fce02cc6bc8081085a0cd494989a325f60f74a1b93c0816f00140408235006602741d4409f8f0625ba04ec03308f204b40408005045e07fc04f80b70d8e027205bc0330102001411781ff18c5027e0198081000a08bc3be40338102001411a8bd5010200141178083000a00cc31a809f010100ce0408005046a08bc019842d156a2f6459e85eb2a3622d4089842b2846565c5bf8b5506020ed48b640b383ca3a94061409f845e126455a85eb2a3622dc8eb85eb06b211cc5ec409d8bd61232041c635010617ac9aa88b502260e6a041caa7153a4f6455b4033813e1f7a002c081089a043421e80b7010600cc20387d7022a03143c6849b000a04b4635400597aa41ac0c3817f0be600140b48159002e008c06b83bf016602d41748dcf0c5e02720b4c8930c5e03020acc79f24821b9c76888f10d1a1d0c1d3411581021134086843d016e001404180330fae03848b3815907a604b408a41598f3e16342f981870f1a4184324898f20d613dc2d486f11c2a1a0c34286cd02aa052c3de81b509fe213a08ac7d707910436086844d085a020c20387d7043e0434226842d0106101c0ff82e6821b113421680830fae1f7c226842d01061f5c3df8bd9156a111438940b78fae02dc073c8330fde18d45d083eb101902de226842d0fae02dc33080b7089a10b4041840701cd02de226842d01061f5c3ef8083089a10b43eb809f86ae1efa041c033013e05f40c2858d0b2a020c300808118561f5c22682bb087a1e7cae581ab278a056429f95fb02a202dc2748649131e15740cb8747094207dc27b92591a1e25b47a382431d3902de2be86571a1e58f43e894fc813f020c04f812d0fae31aa04fc7d717aa027c041803317b21ecc0408c332c9a001426986011856113420387d7087a1e7cae581ab278a397c0ac80770a7e00a408685411d0e50b496787d11a1e02dc6ba861316bd04360028e5f0356572c3cf86010bc618c4615816718aa506c45a88b7117216f443491d7268a50843bc87af0dba208425783a3172e2ccc1b6839c813f020c040844d02d210f2042cba107d62dfa041c601010230ac01987d7010606140be8183010a043408a81e7144a027a08ac601185603848b3822502de15744f78114821b060c0be81850102113421686011856101c0e981e7013e0324086899f0276158c0db41d381c22f7c8b3816f036f074c0db4225a2ce04340aa802905561dea0e9d1670c6e1ecc0e980c3131630a43cc92cf0abe30b20e9c6371c1d06de2008cfa810b00cc04180810c0230ac042808103ce25a404fc18302fa06140148fcf1a2d02160198083030605f4040844d085a180461580e122ce05bc5ec8b3d01861ecc80b408381021f5c3008c2b089a10b40418479010a59346c08c3309a600cc0b3840707a223dc8eb81b703ce192c04f8c2707a223f441588f70f66194431e858903ca1fdc26a8ca5133e00a47e79203044906de47e882b01c2459c0b780ef018630d40cdc1e52a8505be07081b7029502160418479089a10b43eb866081071f5c5ea80810c0230ac22680832c9a30cc269863117b210b420387d7010a079c325809f072a15046b5810d259e3a1a04fc00525da2e442e980c9072e3f3c90182e305d20984917408581021804615844d0106593461984d30c622f64216840701c22f7c8b3819b072a1504061810d034200a490182ab1d0a08b430b94de81071f5c5ea84d30bc618c42c48081089a10b40198167080e1f5c5ec80830c9602140cd839501864ebc9e488f723ae4ccc3bf849e810b214441c86010126392c9768e95034a1bb40cb947704a5020e040803309a62f642f1863110a220e42c4844d085a1804615840701c20e542a0815502a21dec6f28115055a020c24380c32792066a041c10d03a6478c51192b2806711343eb80330be6020c042812d0f9e00141f2878d0b5e0de41be921f068205ba042c085010600cc2f9844d080e1f5c04f800507ca1e342d7837906fa487c19583410d860d545c78bd71566) (ReplayFast.packedGroup 6 0x1445f827320c2025a072c01d09b21164064801510e6159c32b845b01ca24dc4c28e5f0856274c1a0896503421ecc0f2832481cb007400a88730faa009a04bc0050d1a19fc8be872d06a9009e4be89fd12ad007600a966307f6256c1fd896b003a0fec21f80c9002a21cc32b908f0bd2248c72f8635127a4ff44a5401d887e113c847801507f621cc1b2893c802b039400a908f0fa60baa00ac2eb072a0ae407285eb03461ecc00a8915122e0d94a8d8909116a49fc77c8415121e16ecaf885f311ce070c485401581ca042c1c982eb072a039408589f50aaa0ae403d865b004e005400e8097019208fc7c2855b0cbd042e15c85eb0346546c45a927f1df2230498d82eb072a032422d845929d203bc08583232ae20f9c1fa89cd13ce49ec4d841a381ca068a1cac0c908ae1cda1c9c00b12ad0d962f584172b4e377c47e87cd0e62234c4bb854101de287433242b981ca009c15c893086b7128c7e642eb92d203941fd8a0881cb039433f8005002a099a072c7d50d1a001433f8727000a005401180e505d50be615a8354804f009c3eb802705f20d6600283578806041a17cc027000a041c1ff83ef128e253c76c8356804f009c1fa80270802255a013c0c90cae397c22b80271396255c4d69657140259fc847800b12fa4a0c506402787f6241c4a3966f004e0fec00e80150046115cb2b8f270192195c72f8949211e46d417c88b5263a24f217cc0150046007406486571cbe009c005894912d6104422b943f07ea178c17c96571e4d0d5eb4180c90cae397c22b8015004e008c00e965709a609cc1ab84790bc625249fe893c86af26144e9848b12c90bae3468023056a0baa1aac87105d30ba4083434193a61e6451342f9936e002c4a342eb85d63a2c08342c189be48b428c426d84da104c70d426d982a105460742538f1615fc1be42438af256820f1c54f17e5070e1db82c082e31ecc1d78e7905f23bfa083c24302e2070c0834171820e0fec0b8847900ba002c0f14243a596041c1fd81710faa33420f1c64d04da2aec5fc8e7b17e1070e1fd817100ba10040058bef1952122c64e4107a7ea05c4083841516d9041e5b587d506ae05c495f81c316da041c5b281e30bc617ac12182531541078e3d98dcd2a35041e5b681710386041cb398355287e2d6c0f18c511651078e3d983552a3622d493f87cd0e62044ca1f8b5b073e17042a0894312823b84104834107ea078c077824316b2347c982853b0c2a224a1aac1070bd617a4550846916c10d062a081071876561439880ef2392560c5b0854f16c5070e5b68171020e250c4a0834103862ca41aa966d15410d560838943128217ac33288b51182216c93f887f2b561cc41aa8b5b1c521cec5ae8b6516d64bf408288c911ca0d6c3c985c90c4e138c4d28695252a57421aac19d075e33341c941c38cb605c41008355154208ec2f595a71bbe199447e88b50f9a56140778731020e2dac0e1830d16ca159c29d93e1217d0d560b8840b16ba0d0408386352b02574c45a88b716b649fca11958523ae1e7c300938b066a06ac937873101de0e8c12185b5038633245b28b6b180e47249fd87af16c236245b1434186aa05c20f5c6352495041e0838b5b16da109c9658b6903d62d842f4943e820f2db49658b6900ba05c495f92cb16d201740b881eb16c228ecae488c110fe263420a844906822ca4714927116b2090402b810704850d060f58b6114764b2c5b495c9068222d20f5ca3b0bfa0d6445a81eb16520d068f88b6c83d717f41a0848f06ca195c4a1894103d6069c2f0859301e62daa0f5c5fd25964fd40b88359118221fc51d898d0682123c1b28657154209040f58b5b036639742f0436596da1e7c5ad84270f264b2c5b4836521ae2d821b2cb6d0f3e2d6c21385cb06b222d493f93ae86b34b2c5b48341147657b48da8b63048611ac69c8b6a86ab0fd45ac434196da2d9451d873b06aa2a849658b6911420d020f0d59903c214ca1a0c34116510d5607c873b06aa0d5e95b8b6886ab15342f595f915b90d0651d834102e23b6436f8b5d16da2d6c99f88fb109223d45a0434194764b2c5b48b6d05cf153420a84630c0a180c37c85bd26e9094e5b289410a9a15247718a3b00aa2d82121c4d302e20fec5b34239896a13042f0423587f60fd45bf422d9aa20fec5e0422587f62ef210fca030016254a0ffca0707f6259a0f3c9ab07f625120e9c99307f624fa0cbc24f280505be5f083fb164d04de34187a309cd04565d8842b1661043626d82bf06c9031606282c905aa4342062d0a1059e42aa060cfeb05923f92041c5f502dd01760608083021a045460580c5000a10fc02e8ade822b0014086847901062d6408a8083000a043423c8b5909a604dc5508d132875020e0418c0b0181020e3ea819703a6043404141978faa10b408684d30bc618d400291b5116e475c0cb83352526268c90a8cc883a71f540868479026e06da0ddd5450d56219a0d8c1ab251e18043cf8a8d074a496441084b6826f0304117810d17e903060868479000a4fd43ea810d08f206dc060810d08f20014a0381368183043423c8005018228ec5948b6d021a06c2060c7d50cb6030411c810d2c96020e23c808281831f5406041b787de2e82060c10d036e11e431a8a33018106de3ea8197821a11e409b40c5800a18d4062412f8f66)))) (q (q (ReplayFast.packedGroup 6 0xcc06186f71e8100ce3d981ff0caa1e7c0198d610b1a1914835878d1d6a01c444991ed071612fc6108d5b032a1f9a038c0331ac24b840c3878d20d616343cf87b3175e07fc32a80f70ae230841f881991a660cd41bb80710fce0e8c0688e231ab500ce5d785f9033608ac610809d1aa6191c2b8819902da190c3d9842b0fce50c40198d5b104a02fc26e91d72049066e3d98baf2582354c04e8c211e3649c46ad8d3303d21084663409d975e1ecc32881e5013a209458d414d846617e40be823103fe0cac5d780e5183a593440b8d61185630840a680c30f3e4b1c0468403020e116c21c81b0829b07946b487b30ca252f46a9823108521e640d092c511ee23f4327905b1056100c6ad84d50336041c2b2832501de0ec4b29814d092a401430c839d0cda02f2195c3fb17b2039ca5e83fb17861ecc0ff82310bf2307440b8bd118562cf420b832b02ce06047608bb91e16228c93f8ef90f960fe40618793020e4b1c22d834e86570fec0ff8817167a18fc94381d701863d040498ef9075a2ee447b838d08be17948eb832b102a16720b8c7b302e20eca070c0e1020d0d766b483fb17b108fe61f80c284672f541ac8d6481cf039c0728235175d039e04b8201000a041c0dd87d701ce11e407884d300ba030c1ae83fd149e2f6411f938d0c6a50fc5e583912ba617a438887c904662ee2073c0050402039c326835d018601741e944d387fa2f5223cc00514661934061835d89a60d7423c85e30c624ff45ec435d91ba2f5204bc4d90aae16041ae8c21000a30d423c858b0c9a025a2c5c55709b216041ae8c21000a0ff4083435d8016359400281071db20d722c0c55709b216042c58227034e1f5c6b48a071a664d449a78ecd0186101c3cc926f11f6227c0728f89251e205c58c80431eba13b46ad8e9915ea40246a940e5880203922c5c4d9200d16061f8855789b22ebc00e8b3c89b30fec5ec83e98aae0fec59e83fb010a293c4b388170469021621f87db0c021ecc11a83fb082a045c0d38967087e4a3cb2681df07d20604042809909b20e242768bc3179615f62a38e990b7a1be2042c1a70cb2018cb1b821924be0214ac34563a9de00a22abc3fb087e2cf411387da8a7f10f43d742c380020afc1618e808a6b0b3c8114533866a0dda293cfeb059e3fca286c4950a7914062e485dd0bb6343a27fc709072d13f63cf83a9074905f61ac87d717a9005600a817c871700541c54197802a065a27dc01520fd13b600a946c81e7005407944e7802a160226dc01520e1136600a8cf4895b005475944ab802a3912250c0151e5d127e00a8f1681a300540684499802a223a246c0151d0d120600a8e7e88f700544314473802a317222dc0151955116600a8d7688af00546324453802a3212227c0151535113600a8afe8897005452e4445802a1c7221ec015256510c600a8534885f00544fc442d802a4a4220fc01512fd106e00a8e4e8817005496743e9802a41a21eec01525310f4600a93bc879b0054ac543c9802a4b421dfc0152add0ec600a8fce8753005447843a7802a480a1d0c01525290e7600a92ea873700548f24399802a237a1cbc0150d2900a600a8028872700542b986490b1a55320ddc3590faa06ec5aa43658d0254fa15ac2b505920b548c842b5a24e0b3c8834277857e3e2a131d17307264642117d19105b240520ddc0150376001411782631866099c35882771252024c8ff86bb27361adc33d824b089a101c3ea83650fae288c1cb85412952051476b8355056a18042bf85db0f26473c26980c3073211e42f181eb17b10e665ea8c351b0235bc6bc81e503421cec9ff4397802a1f54117844d000a06ec1318c3304ce1f5c1b286b104ee24a404980871b6a47fc35d939b0d6e092c08386012c9a59b42bf843d25d617442ed8e3f073235d4325839707290e6600a9026872b3af416382cf22990e4e147913686cb0014117844d0faa041c216805d0fae2f541aec3ed1a7909de0dd8005045e098c61982670cf2323c9638f36837708bc3ea8005020e06ec0968ff9015e0ad433d8683015e093c3008c2b04f2247c378886725da392c0eb835d079d06ee3ea822f000a55140dd891f103209da0ddc0150e56551495181bb0d561bc4300868f03be15b48ed89e9034a30bc014435d8bba1734456434186ba0d8489242f998320fec59a42eb893a1bc2172c0150bb2174c035920323ea00a215cc485074509ce30087ae847f2f645ea8b3d00ba40320f3cef30b3e38da0e1c5a50c95042e002872a810b1e7c21a4025810a042c4d5840112a5006e01280130042006c49095cb1291042e1fa810a836f0fec4a641a3849e092c8b3942b020d04b617288cf020d042e0f38085800a041c1ff80f1000a041c127824b119e1f644a289b5025a002caa889710eb2112c4fe808481e32dfc072c3fb06b233aa064c879256a21dc93f811326964dfc993409796fe002c600809719d62dfc02e80c3091633ea04bc3fb16fd009e30b9444804700541279408803b3b6400281b7020d0056013800500460074346867f002a1ca48be82f8802b007400a80c90d1a1a1c2ae80f0804f009c00e87da804f00744ce8014803b1f4c00a8873022e007407281b90216009c0028107117e025c83081a3080625920d1c05d0836252c1ed893c804f009c502410b81ca06e400e8015141a) (ReplayFast.packedGroup 6 0x34602e9675250a08ac1fc80c7975a421c5d8409d809601140a7405d81fa031c0e281c900ba034411486190c2e085c04e40d180ba031c28b81c50d6e15cc1f48154818f031c5e28573018e041428e858b064a19e433d907c818f03f4080824b07ee014c014805d0c92487435e80e1246601c41aa80c39fa6155c384843c80bb092c32c805d0022164c0f781ad016e030c16883f701c2189c26f92330d7a0d5480188cd1f12085c2d78565089a08e2061c05d002202dc0f78593020a15cc32c8bc504ce0b0433c86b120f902de35b8267038901762b9824b0202112c07e802900a601141fb851d039201743148155045204e410b851b0c4e02761ef8097880602161fc83ef172901c61b9957f197d017612580290896014c28d40158c9211d42b384dd288252dc32b839b07260054a9e40338afe1e2c1bb401d806605f4038805d003a2cf202ec03302fa0174061807117b21e642148085156a06ec52787b30c6a0e7cae9938d1dfe17a43e48bcb01de472c5dc408580e200cc0be805d01860f6c5ec401d97b2007455a85eb00ba428a038c359006501462f9878d0b4500ce038803319d610045d7403380e22ebc0428c2103ca0d7402888fd105659ccaa5803280a30d740388baf010a308402889fd006501461ae80710f6602146108baf022e01444fe8d6480a301c40428c2106ba49d4061865b012e1e3492a8eb5271641ac02882370e5e32dc2ac95991ab502160388baf06ba002c1198033012e4b8460e8167161a0fc4699927b018606740428d49252e1ed44094085975e07fc1f88d3303e61e3475a845d25c205fc02881670c8a113c9c88d53018e021447b8875270e4b742a08d5b091e13b429e8c91086247aa042d27b047d01c60389673006501c6b3983fb06ba08cc04286450f6601c404e80c307ea104477c8b7f11f223f447f83e72cce4b8495a882b10fe2e8455a8167037e11240a6819d023e28a204ec07107f60d7404287b3022e08d49c58ab507ce2e840a6809d046e4322038c235010a08cc32280b7018601c42f781172716034493d878d20d608dc44992a1097619a205bc3fb07ea0ebc5bf96671569021611980b70109065e15d8364820f065c08340b38166041a0b4c2bb02d1180eae181068bf750b408345f98576193227dc4fb020d176656d810685a30b4408345a38576168a0fbc1f7020d139e2738106800b001408345cb857638a22e4c2bb1f71171e15d8cb08b8736bc08345af9bfa041a2d5c2bb244516a615d8c068b3f0aec437458b8576265a2c4c2bb2709127e15d849e8b030aec644457b8f76041a2b8cea9020d15967448106891b1234083447b88f6041a22dc45b020d116622c810688af115c083445388a6041a2abcd7b020d072615d81c889b30aec2bd42b385760aca269c2bb12e512fe15d8cf8892b0aec4ae4479913a041a216c42d020d102e348810681d30aec07443fd8576494a1fbc8e9020d0fa615d8e1287a70aec65943cf85764c7a1d9c2bb25990ec615d95ee87230aec9f0438d92f2041a1c5c2bb26c50d5e15d88b2869f0ec4083432b8576171a192c2bb14b50bb615d83f685c70aec9b7426b857609aa170c2bb079d0b7e15d867085bb0aec8f342db8e36041a15bc2e1020d097e12f810685630b6c08342ad85be041a071c0e3020d0aae16e8106850b0ab408340db81b6041a133c2bb04cd098615d82b084631c6408341c58e42041a0e0c2bb0e5506c615d872c81d70aec075419b85760ada0c3c2ed020d05c6391810682cb1c7c08340f784c2041a073c2e3020d035e06b810681bb037408340e58556041a05bc3fb06ba1ecc05b8f4d07ea03c41f38ba101a2030c0b8814d1679034604e83fb0c8e045c93d8b3d046e1b0407a83892ca620147678cf2816f0d743d983fb07d2039c1f38ba1110a08042fd81170caa06ac3cf8335013a0e8c07a8cf124ca343a04bc233010a05f405b8033175e0394068835d0f662ebc04b81e51d4a030c0d5879f07e234cc93e8335080e0e8caa5882d11fe1f346788ea281a32ebc6fa81170c8e0d747a680d12ca608dc5d7865124f6030c3cc819d187e179c0b6858911ee23e48eb92b50b86110494b81c1090e11741428d4881a3179c5d7816d0b1215642b48d5b1a921d042448c2101a2030c1f8927b1a6502761fd8ed2810b05f405b823300660d7404e80f707f62cf40b28f4d044e02120b2c3fb0f660fd4078834f029b0fec08b927b01863c4c1d940f782fa00cc1ae8baf01ca308407b8097161903de5d7816d0bce0fc4699927b018603dc40981c51e8103de5d783f11a6649ec3da80c2813b05f405b823300660d740ff85f901ee2ebc6a981e501ca0d5c95883f1018634cc3cf809d066a2c340d58d7d23e20e8c40d92f902ce0774033845a81ef08d41ae881101861e7c1fd85f90402045c32a8f41064e0f9c5d0833501ea4c3c1db8f4d03560e8c68786230c4a3834a1e83e081a319443cc819d255e4a5a064c1b32a2902de5e883fb1ac100ce119817d1eba0534019823507f62f647ae8f4d00e2032459e822b24e202da064c199082e1ecc1fd85f90caa3d041db83f9020e05c406183350fce4c445e580c902ce15941ba825f1e820edc0cc84170f660fec0ff8f330dee1f9c50a80c317961cc43cf8165081639ca038c3fb069d00ce0a6817d1e9a08cc6b48baf01ca)) (q (ReplayFast.packedGroup 6 0xaf61af857f0a36042c31286230b1a0fec1b0840d08060aac63982bd07c20cd42cd8dd303fa38da2cdc0311bb60a841438deb18de372a206c1e7006210322bfc35f0a3616342bf86a90b3637bc0188efc8b37166c27a87c11e91166e3e08df68aff0d7c05187c11bee00c40f3440d9b7e166c6f1436b8c4a18842c98089027e02f605e802886bf17141af80450ba215fc13443619ca207f46fb435f86d600142e285cf099e1ea435183610b1a0d7c02d840d19cd0d861b5800506c10dae2e285cf0766133a1b0c5c50b9e133c3d486a30cc60c641afc3611ca20d7c796436186c20dac71e46638d4617142e784cb0ba6477433186670b7d198e11d8577046d19863aa86e5152919561798e2a8a37146c31dc56b003918be16282bf1ba5183615085b28b7f0fec005840119d116de764800b1e2516c677e8f251b660a7c2d9451b8c42173c30985c50a32146c26584c906560ada2d1cdd30592371a296c52d05a60b3487f452da01e0b247fd452385a6441206ac37d01aa057c50981f089af0b247fe410b8faa042a13bc63b059209dc7c643f3854a0fca1bec37d142207c2255c7d5003910367338e2d0b3639da1d8c523096d09861c88a0f01db0e441d880ed04c10c6602d8b72862f045c7a841f180b61f54676805b0faa07c43e98ce883e3016c3ea8b73001627f45fe416b89ae151420980fb05a20824ab585bf0a59016e07883fb03e20fec5c0816b1546016c595831701ea03ec51e8b79063222d4a8d85e908d22dd218cc3fb1702016c595831701ea28f407780fb16f223942b389d50e62560c98288c916ee2dd424b854f04f252c218bc05b07f62cac20b958504eb22d4a8d95230b6e4d7a0b5c3fb00b62cac3e98b7d11c6232c5a1405b87f605ac5b780f10fa62df45c087990822016c54b8aa280b7016c1fd816b16de2e04208879901e21f4c5be82751a3a59d45bc80ef0e76595418c8b7711f6168c4248317168509d61fd8a3d02d62dbc13a8b7d0c6a21f45a142758fa603c20b5c0f107f62e041fd816b03e31f4c5be416b87f605ac5bc82e7147a07c45b8928524e203bc09c80fd146a2ddc02e838d0c5e061a0f8c3fb02d62de41738a3d03e215145bb805d07c60e320f8c7b7081a0fec0b58b7903e22a8c2f5860c83e30fec0b58b7904ea19820b5c3fb17021f4c5be83fb036619540b584ab147905ae0828221237207c40b544ab895610fc2d880ef250a09922d8c3fb16ea5724460931b0aaa4fbc5a144ab8cb606cc01283fb087e10542558b7b236a22d493f85b116e24a14938810504821e7caf2859301e512ae305858d0be24c343d187a109560f3471c45b18f6e1f2c3e687930e6216c2330c2e71479197e3e9801c8cab10fc21982648c1b55eca5d45578332105c22491ef10ee21e4306927f256a229c3e545018baa140227ed06309f914fe24d853e826f188409b41158aae0452328d60b01cd0d46a50812c805f0d44017403f807e519a23cc24d08f1102612784088af708c42bd40e7a856039a24dc49b00491936915802484a309443b783968963466425845d79b5a36aa226c5d708990f3e24d83ce83c303ec39d81e0830f3fe40c346459a860fec5d9463b91b63e32317c1c9285518460008605857e0b1c77e45b3888e53822d7cbc5016e14722d1c05d071915c62b88e81059e3a5a2b8c2c905aa3bf2235ceb70f823afa124c6230c4209242354565809a3d42214c40117490dee03180228237046c1bd8fd9025240ba1bdc1232c3d04761bd90cd206a047c7c240d181a219bc214811d1edd155e21f8413082a308a093c5572315034606881268ab3156416782d51f1915667d982c91f29155e16a91048183155c16680c08aaf030416990a089ff407416790128983002c5a4432da42e1f94196832f001219d41544479815601b40144475874e0f82214c429105e19ba235cf551ea618b2227c5c51ef110a64178f6088131b2427f43db866a0dd21c9c79f04e50d96686800b17090d76547800b14850d662e384f684b71abc12d42d1822622d4414889f27d216cc8dd42bba0ce3d5c0ee429d8eea1ef2136c28b1ed1026e24e809a847f532425b423983a2090211ac6db085908a61498fb0825f128c34e8eda82432ec45d38bad025e2ea208ec123023a3d92068c12101a1049eada812b024d07fe13684090ea106ee3a281bb053a43fa0dfcf3b04f906ee1518744823743347f7811b206906b61fd8b9282ff0fec5c1417d87f62ada0a6c6b92b9e57a411c411996e20fec66d40d1905e56d408c9012818734c41fd8b9e813b02745d683e7173d02761fd80c280bb017400e40858d6e099a038ce43244e10d202ec05d0ae60214070814f0ae2088c1fb86bd013a092c32c80711e62487404d83dd0c9201a416884df019310f41984071810a071407083f724660d5402e8573029e15c4111822b0d7a1174002865908d6130425a84c308f21cc403880e51c5e184c317814d0ef2335c06480d108321f7c5589355116a22dc93f91d72b5616745e9414d84961c2429f40d187f6002c061c3f11a6101c602e8573010a03840a783f708d602240e283550d7a0274125802900e2030a042c05d0ae6092c04282291f3e05440a9814d01a10216201808481a315cc02e809d04322f1405b8f4e810b0214125857300ba03447cf815102a63b340a6c0650895) (q (ReplayFast.packedGroup 6 0x16c432080610d9e2a543a985b68077001c2c68039296a2f1401782b100024eb4125859309f603842859233000a014c35e86250c461f4c1c487a90076113c1b683e10b62190402f806185de11aa02fc59308f21b3c3838a94807718942c685930ba6062c11b8379007611e4367822124ae2a5201dc6250c4616442c985cf0ba2174c03a8217074a0f7c1a44039800e2f1401782b10b1a4eb4125859309f6038400286bd107a329c033808b239600e464582410fa61d1a017c0070b1a4eb4310861304ba147c25e802e8073173c2e882bc805f163400393ad0b9e171431d84d080133b9c71b8dd31e021bec476400786be00241b9802f0c820d7c0048373005e00e438886250c26001c150829f050e092423586cf191e1f046dd400786be001c002800906e6174401d8fd318ed00ee1af800906e600bc22380398f823cb2017c35f00120dcc2e88fd3000e00e400082ab06be00242e885d306da00bc1d194371eb6001c01c800105563bf41af800906da00bc2e885d307460dcc2e287af24ba091201cc5d10ba60d7c004836d005e0e8c1bf800701ee0dcc027834b0a36127412582a70072017c79282b70076095c06940399e0a3bcc7738efd0eca1a941e382b7065a0cbc6e9888310ae029401c8465108a13c41548ef70de60ee202fc35f00120db4017800706e60d2c2e8837f009e171402f87af0ba2174c1d186cf23f60d8202fc4470b1a164c1e3832d10c2062c0dc83bc805f0d7c00380f7000a00241b6837304961894311805f00020f8401782b71dfa3c947888447078e079c67e8f530dce0e0c54a830308d5017e1af8007000a00241b682ab1dfa3c94788844700be1b1475b405f8b9e171471a8a61099d00ee2e785c5099e13241b580671df63982017c24b0a360d7c004837306da001c01782a705d2173c2e28e35099e132442c875d292d00be2e885c50f5e0a9c174800504ae00bc263803b01a63baa01dc05f05de00ec6e5405f8c46189415383e1007b3b9c32e83c7038e2e0a01dc6230c4a0a9c1f0844705de3a9c7578eb1078e13c4695402f831e001401786230c4a0a9c1f083c700760fec223865d170500ee62f8cfd0cba0e0c14f8d94805f3b9c0678ea6800f17141af800906e60db400386b1079d00b60168def059e374a016c2cd05b23bf2004c0090d7600bc2c5802f0b8a173c01e84cb099e00b428d8dd30c5e0b6400080a31df900be1af80050012174c01e91dd005a0dbc1a586250c46017c01d800107c23bac71b8ee71b3a0d8c1e38af9159e0fec1d6810b005d017e2e9803d23ba00b428d805f05563bac71b8ef31dfa374c1b184f503fa2ab202fc62506be00242e9803d23ba00b41b7862300020f847758e371dce374c1b183c703fa2a9a01ec02d06be00241b7834b0c4a188c02f8eeb1c6e3bcc773803d00c20aac15b800107c2374c1e381fd0245018600486bb07d1017e00486bb07d200b41af800906de0d2c28d849d000a017c000803b1dd638dc7798ee71dfa374c0fe803509ea0f0c5a68ba7110e0edc407817480bf12741af8009005a0dbc1a5824b0c4a188c2c38247054e0f840b68ca71dd638dc6c18ef31dce3bf47068157007a11441e386a1014e5894421885524121f8444c833308ce1194030805f070a1da42cc859709d6183c0fd812282db0a9c1aa4123800a2e545a383b7075a05d4085c32d101500b61af800906de092c31286230b2600b40bb800107c2042c653816d0c0a05e41a784c706be0004302800506de146c1c083c71e1a3c447088f0f1e1213bc091844715110e061af80010c0a0014311862506de0f8428d8381088e3c6478e95171e4a13bc53f438198be0c8453e434f82da18141258ca7069e0bcc70f434f869e0d861798e10869f00142e785d10ba617141e381e705e6385a0f3c4470542317a0b6c2bf056d042e311862506be00241b7817707c2000401680310a3616342e885d31bae376c6df8355078e111c0858d2f172a317c0b6859b05422be41d18deb01160e3a0bbc02d06be00c400486bb0076376c6df81771bde0fa415541779bc600f424e85910b9e171416786a102ee13246f3840909de37cc232886b1be105de1678005088e131c6f582a11e822d242bc857518ea370c005823c81471d6ca4c402d801217142e787a9099d002601680090076000478282bf000a39442e980a31b764774796829f037a111c56840a3805a002401d80011e0a092c6538654805b002401d802d0146266c30840a3856e1f0477e402d801200ec00082bf056e00b43e080a28077146c776402d80120d7c125858d0b26001415b82b101ee05dc0bc88e7005a079c263803a857b1b6c54a41e78c4618842c885cf0b8a13241e687530e1d05e6044834e82ef00142c685cf0b8a133c2658661005a239c0a387c11ce100b664983271ac100261af851b093a092c2e785c5057a133c26581e71b0a15fc0048dd3081a095c3ad9499070237ca004c57f06961634018802d1c6e3bcc4d381fd110e222c5d58361101e200c5ce817702f20f8c00480cb00f22d422bfcdf700623c12206c7c11bdd079e0f3835e857b0d7c24e82bd0afe079e0f3840d006237da2bfc58d175615fc1f38b9c8aff16345d583610062111c6ed4361878216345d5834b1ba63c1471b8ef3134e00d444188870fca203c4e781791dce0cd477583af1719) (ReplayFast.packedGroup 6 0x1ecc0b6404982160124028426b93360432133c2591f65099613282d909fd09968c582cd2039094682a82c7209508e66a3800b174908de1fd800b1ab1071e073850f0259070e62f83fb168d0706aec8396837b52d41f2949a832f37b42024009801229320c8c3fb176d05d624e8e2081630c9415840a78d5a0942024c26b0092039c381838b0faa09ac02480e70e061acc0d8838b00ea37243ae80b1093a3884574819704d6012407387031eda09ac02480e70e061acc0d8838b016a20e40ba8cb5014d02c6135804901ce1c0c1c5875d0d6606c403a8dc9016238845748191032f169415941918162012413580e70e060e2c3ac90010a5a05d41f98b4b07f631b20bac26b0092039c381838b0eba06441fe81c902a20744a4740b1832e05d40c8804904d6039c381838b0eb2400429683f30161065e135804901ce1c0c1c5875d0d6606c403a8dc90b4e169457482b2816309ac02480e70e060e2c3e9877902ce05d40588179001623545a8419184d60124073870307161f4c11c80c082eb09ac02480e70e0605d4049948f1ed905d6135804901ce1c0c1c586b303620ff465a415782ae0b241668ffe816308f40604049832201241358e5b0382065c1c581751b260b0c28a85170dfe0b04058815d00520b0c6c984ab0f4a1eac3d488971eb243ec1f98f408323396c1358d930586070c0c882370d121acc0d887d30faa1e943d59449038e06f422580a707fe07c20dec26b0586364c0ad815f057212141ec843b11120fe40de41c78d121a140e342378d121a1435981c30362145c02492470162057401487a50f56071ea6c823683871bfc38b84d90fa6070a0c8ce5b04d61acc0d885050586145c6c9875900921f54132839707421db43c181c703210996126891f03a500ee1328e59007507f60d48f5903b9029e3e987d5014e1e3420183f902562eb45988bb114362eaa053c4030faa025c93d87d30f1a0fe45d68365176241cc5d540519426029a00cc187025a02bc2c4837c8023126c008832506fa035402487d51b0e04b42b880192a8e06440b48817012e0ddc09683cb05da440200cc6e30dd202bc24f832506fa012424d80d5005201440f88a1300320f541ac82e080a302bc1bb82e109ee19242e383d501d9004602887d500210146374818704ce0ecc0278379066a07f2008c6e9030e099c1d98011009e0de2008c6e909361b8c13383b30022013c62b805106aa07f46c5802d07aa0cf41cb870d0c5a1d7c5e2851d0fa6192a176c403022907f61768354837706ec0fe42e99f863ef427a8f6683131fecaac4081831202040c84039808202ac01c42c58476017412042bd87420ce41bb42a9934a0e5a12fc349068a039412f80288443088488d42a7854e3f2c8d184a7234d0a9e1538fc909524692153c4a506b50a6619d8028852b0a5448882d912190a5648c890284ff09fc14a884c84ff45cc14c910884bb0b347b54259859e0b647b24257858e4532129d14d058a404a124c6190b01091e12382cd058a42ea123ca791fd5091612290d1059a3fca122c2d90a4d08de3ac874f29ee1112110d14304fe45ea0fecfc119823e3a039ce4900e634c20f6c1fd173207b45ca8ba30f320dfc20c83191df22a5c1cf88fd154e178c2f4929f173a2e5caf68185148235fc00e41fd83fa2e742f181ed17460dfc20c943e83fb07b45ca8ba117461e641bf841907ea2a5c0f892e5154d07b63ea8ba083d3574c303825883cf2aa40058b0a837b028c765800b037907860f081e9204107860f68b3083371a8427a8715241e000a00cc0170032578c0cd41c782ba18b20dec26f1709063e20183ff063103c61ba833f01e102e605c91f682f331d41fd8b5282ef092c127812c82eb143c0e04127824e0b3c164912282af148c809412b82562a3c5218a9302ae27f452b416d885607820abc35d02571f4c54841238aaa154c2a68ba5174e15bc5d4410b867e0dd40f840d38d4e59da004c00914a1033eb3b85df04e5029e1bb81f08147130463a40758b460b341698e8080c30d4402fc7090dfa04b201dc3eb08022e5201cc0630051002631a83fb087e196c0048a2b047a40a49ec9047007228fc01d803d87ea016a01dd287258e010c0b392f5066a239c66288d500ce1de400e8f9d072500e61fa928300b6380447340318c021e7c12981ab2cee572c19a83db198a01141f4806708b50026004803107f610fc32d8905147e28ac20883f51df250fc02d88fd0bd2178c7c4929f148a239cac092e50fb6291c0798545149100c61fa8009005f49ec02d400987f60f9c520400787f6305c5dd8c3b176d00160f880f08003001c2e885c50072130c5df80070072130c2c693ad04962f142c8802f08ae014c7f188532466001435e85d10b8a00ec36a83bb0002189431183e1001200c46ed860d1bd500ee00392330b1a00bc4298bc50c4a00e47f18001000a188c2e885d300760f841d1803d0b3600c42d98dda807717440038039098619cc9194039800e00bc2c693ad04962f142c884570a12173c2e286e709a100be0038bc5000a014c2c693ad0c4a188c31085930c2600bc28580e1007252d401d805f031609047358e2d1b1e3974730812b037a0a7c517405f8076001c2c68039296a2f1401782b100024eb412580e12466001435e86250c46174c2e2844f03be419c1b6823d07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d60968187015e299c17080eb01d204ec2bb891d1d9a01d2296c07705920ad40c386ef099a15e42b58a66856b001c25387a90569149e00384a7094a0ad43af81268a47050c06242c99e8a0b3c7a282c9223d146e26680071eea12a42518f72854f0a9c10e451780922ba2285c403069d141620183768a0315242a2800706fa012426644ff80920e3227bc2f305ea3dda27ad181094e46221e3c3c707f62f22159c1e7056513ae2b580068237054408d800889b31d74151414b8296391c004426b84d6235a267c579000d132e7cf856285070da414144c1830e527c07344bf891e001a095c0490389002632f812b07f6293452880092b2a230443f8190895717dc00340b38c3602cc76f43cf879e0fec59b449f830a4d6a23cc545246911ae200800488d3011464787fd0cf2106413443bb955a0fec1dd4467979a0fec1ea446587820d42113c2272a410b8e3b082e306a908de255823683ff12ac0ff42c589560b12039c4ab00e5078625581e083cf12ac0f340d38956034a091c4ab024504ae255812a88a312ac2df444f89563b121b2c4ab06c904862558120818f12ac0634071895601c2061c4ab01850be625582f8889312ac83d41198956046204ec4ab013911162558962845b12ac11641158956045221fc4ab211910ee2558c22887312ac7f4430789560c1a21bc4ab29d510d62558ec2807712ac01d442989563752211c4ab1c4910662558c56847b12ac11e440d895631d2204c4ab12a51016255897a87ff12ac501423b895608ea1f5c4ab1a210f962558d5487c712ac6a643db8956341a1ecc4ab1aa10f5e2558ba887ab12ac6ae43d389562c1a1e7c4ab18350f362558d08878f12ac6ac43c38956358a1dec4ab1abd0eee2558b04877312ac58543b389562bc21d5c4ab161d0e762558b94871f12ac67e438b895634aa1c4c4ab15f10e1625589e0870712ac5d6438189562e121bec4ab174d0dde2558aa886d712ac5d8436389562eba1b0c4ab12a90d7e255895086bb12ac674435b8956282a1acc4ab08710d3e2558b30869312ac60f43158956301216ec4ab181d0b562558bfc856712ac560427f895610ea126c4ab19d909262558d6682bb12ac69a40ed849a092c056c8af005d003e3818f6d07fa003c00f8e72801312ac09583fb0011012602486190c4a187c31580ad0a2a1c5c5e282b301cd02b602487d3015a3d2c0c3856b07a61af402984830956061c2fc82c5048902b6024861f0c4a18643e98bc5025a02b41a78075895601d2056cbc501da2f1402680ad097e0312076c2df025902b65e2804906920b741249101005e02b4076815d073a156413f82d5059e40f418a910a81db04b407683d5021503b6096861f0c4a18640764249825a18a430f862504910d3e0f980ec86930124056856485bb05dc28a81a280eb08ec062404985ba2f140248509030d012616e8bc5009237240c380750ff50d162fe942680930b743c08bc501ce0d5c1eb804885bb144c28a8345069238bc5e282dd02590d265e28515009a05a21a2c515068a15c4000c58d000248721a2c4ab0a2a140c289862d18ae0f4c6c3433f8dba55d4017432f875652ea10fc4ab043d0c662558bb10016359a177c4ab24cd0bb6049800684ef24a401742758eda1dd41bc4241874212da11cc277043b1334003421b89562e6c1fd8d2c83a71e9421e86bd01a9070e650802e83030e240034179923e00ba0b7c4ab1e860872051c8f3005d016e1d6802e800f001c02d83fb1771001e051805b0fa6001a051c05b07f6028a0b6c4ab086905661db80790aad016e255805b0fa6352202dc4ab02de2e9411c8c1713fa352a003c3fb02de2eec0bc8007170e1e64208839f0bc6056434d8bb4800f12ac0b7817907f62eec3d989590f3e49ec60b81c30d363e240188bb502ce060400391b511aa05b439888b50ef2016cac2827301de1d7c73941c389560fec5dd817924f6305c0b788e315560646465802e82f312ac1fd832f063105be25581911a8d028e1f38b9681073b7c4d1405b8956191202bc4ab048100be10d84ab02f2028c1fd8b57082a00bc0b78057147247c407a827480af12ac10d817901460fec5ab802f02de10540e98b5500ae2d440418a9f0f7e57f41fa8b4700b60fe43c6847a80af12ac05183fb16aa00bc0b7821b16ae05e431885e3187646d49ec93fd0e621cec45a8b4705da2d3cac28d2101de0bbc46480570b9e140419a805a810712ac05183fb16aa00bc0b7821b16ae05e40e981c3169a18cc0b593d9169e2d1c2b38083116a298c2348b4a810756144ea937d01de1cc4176853b035638cc30a80831ce5070e25580a307f62d54017816f16ae074c0e188b5084656145a380fb002a2d3a0e1c4ab043605e405183fb03a601547138b4a805f12ac05183fb16ae00bc1768799082a086c0bc81d3112230fc54b83f50bc623f454f805b16a24a7c40b92e51dba5602017c0a303860fd401740a38956086c0518be1169205e44fe8c7884371f4c2558f40838712ac0e1821b07ce2d2219ec041008a061a11cc4ab047109de46c90fb095209da199c4ab086d0cbe25583f508510bbe20b88e308910bb62558b4507f6314a163c4ab174e002c11642c3835248ea0c7c4ab031d0b060d2817b03b90a8e25587da812f12ac04b429185220a2415191468523462414891328573) (ReplayFast.packedGroup 6 0x444b0b964700160c64938873b297615f406188f711f60b1c8eb889f07da21940e280070ad6180c205802700720ef422e8441077217fc9e241318082285c079c055001203e432f852507f640e439d80f3087103ee02a80090a4a0104681811101f240e481982ff205d020e22880832525034e1f882dc80ab015400e405d86920ae4124405587f6015402e800b01a6005421d40d380ba18dc02a80070cbe52cc45a927f1136152424485250e7614bc2958a6b01f61824098832f0ae6065202ec65f07f60924069865f07f6065c1ec805d08060e320cbc65f07f6092402a8007008237a4061840124f607c20cac2fd06120c3c8c6914d0c3644ca02ac65f00820154049840103e21bbc83540d385720d22049c3fb077a0f0c00589fd1625015632f804107f6015437780d30bce178c1dc84010356024c8ee839303e20dcc09d40d38dde17f43d9873b0cbe010420081f1096e1de406987cd2b32101c2108195001649ec061419587f60d2416e841d24fa0aca098c3fb058e0be2069c7b30c8623dc47e91d7253e04c42d0859d02ce117420181fb1afe4d541fb864f1629015632f804107f60c64124843b236a178c07d8401116a4c840f88113032a4f740cf8cff02b9010600e87d300aa065c0d0800b0c6e01040048463087501560cb83fb0342002c202863701a601040f3846b08764ebc3cc94170abe23f417c8007253e01548da8b128343065c069804103ce0fec1ff84490492109c10088fb109200bc47a8009102e11420cbc04107f6079407d8197001206fc0d08425041620b447f81d30492080639d92b883a710940f2804101f60684105801d03ce0fec411934d05a20ae4003874d0126368c1f241bf80820fec15c83ea832f01041fd82b907d6010415c83fb084a03ce9c682488083007402080070fa603cc1e3823708ce27f41e740f383ce0fec079820104fe0e54100802f04de10940cb40f383ce00bc069826f01e609fc2358197891e15843778e0b22be08f453090b481e7079c24785610c1617fc1fd821f0dde1cdc8af80f3008e007c2c981d30931034e1fd836501d1010632f8041091a0fec12483eb087617a496d4041893a079c1fd865f094a065c00580410bca0ef434d8450808306fc0b6801d032e0fec1b281e7043e107c2018427034e002c24e93af080223dc47d81f123ae201c7c4804104321a6c06991bd077a059c10b8f0b058e156c26e945909f5086600e840103e2190c0f383fb043e107c005849d0d36034c1de81671e164ccc163845d038a4742020c16d03e6079c00e83fb043e107c00481a700161274020840d0c021a6c24582e10431122e24e83fb042e19dc163855b09ba07148e885390bb6573a020c16d1f1200e4020885d192906fe1fd819706ca109c9d788fb100e079c00e821f083e0024005840d064219dc163855b09ba52dc0df8da8832f065c22485e901d222442244197832e122c21f4197893a0fec0cb44a587f60f1c11b83cd0bd23c1c1e744818a8e504a0f3c65f03ce1204246c3fb0631079e1fd84810cbe0d9422581e68903197c1fd848107660acc24583aa89030fec240843f0692122c124448187f64b2445a8113090227f49a983ea890317ac0748891087511ae21384250875112e37b802e87c715a40034395887e27f41f540d181a2053e0a7800884a7094c16682bf20150d8e31080010a3108e672d82388313014c1d38188866f1d6400e43119f4a128c2548fa285b3458c8b084a51f4d09b6266800704da0b6427a8fae85b3128c2548fac84db133416c8006842309b426b9010841b083410842d9a3123ec4252918284cf1adc1f44211841e08441cc4225844a0f8a12ec37d0aa60e0a117c22f059a14d212cc26704b20972130c261059a0b648c2430d8aaa1544116430b824e3bb41ca4261a0220b3c80d425784ae3af2104c33706762e0a0f0c20904fd05ce03f802e802b065c10080071c4e22d4089889b002a119c1b580fb0a92122470c8531033e0f9417f830b062215cc828914d29a244ca00ac19703c2159c0038e2711724ad400a86010be609841e14015800e389c45a811326a60fac3cf835b0ace22e495a82010bd200541e18173049a098418680ef033e080c19a81fe861b159c10088e5061a0d349ad9331029d0d360d5879f03a2323c018835907490c369638c2b2c9a0544246844b0b3e09aa130c2010cb608ec1d58fdd0332503c8244015800e389c45a811326a60fac1ad81e5040209841d592c30802101c0ff824d002a0cd4978889284c31a6c2354209866a0d620f0c36b032f001c4fe86350f6610ac19783d70cae08042f48c81073e4d549fe93d903c217043ca88b506c6044c8f894230412002439880ef061a0c042b388c927f614ec2e7837d0c2a153c8bc914d079609848b4916f069a065a1f9c83f005d0c562b5848085c3069cb2691bd251e010c27642d38cb60a8a164c8b524fe207a15ac87d005d09b616682d32205090e07b8186845317fc0034221844209b4a44416984961ac40b441bb8d5605a637183d0827700bc075c1bb07e61d141148f9281d32cb41fd831480eb0acc1fd8a9c8033061c09680190ab202bc29185aa8033061c00c812d015e0134075816909fe007200cc019003a01dc16482430a4d006603a8019003901d603b82c9056a14b43d4809727ce133403a85690545)) (q (ReplayFast.packedGroup 6 0x1fb207fc05d03da03e4159824d011a03fc09e81490286007415e80c307f2007c07a85c308260b1c168854f0a92044c10d851d05e207ea168c35922f10b1e02e81c5022605ac10d874f1ce50af61fd8f1481ff00bc18f824d005e030c0f680f901fe0fec97a8b9d236a22e49a281ab049a17a420c8087011a01dc72e809701ae0544300879f251e15042f081670fd2121c3bc84af0dba08fa07fc13f01fe086c18f965a856706ac043808d04463a3c26580fd81fa00a2157c1730bc10aa62438bf3097d07b606183fb07ea07b203cc3b7081e0c141378db700f109ae0f384bf03e10566193815884bf05bc0f8419d82ba12fc0034079875e067403c832727a5045e25f85388133045c04c423d822e1612100c1170401025608b8094821f045c0874155822e08f202bc11700ad00260aa800882a30544004415382a600220dbc1b70011023e0478008849f133c004408981120022126c2ed00110386070800881bf037c00442498ae6002211bc55d001108ce2b38008828305040044147828e002209cc139001104fe09f8008829305240044145828a0022115c22b0011040608080088207040c0044105820a002207ec0fd0011035e06b800881bb037400440d981b200220a1c1430011021e04380088447088c004408d811a002207fc0ff001104f609e8008843f093c12f421986160992107cf750439003e127800e83df1a4c15e407183de01c2105c26b048d081636e851a8407184c1b140f1821603c204cc49d0131080624e858283ff127423e41fb893a120a003c4d1000d07c6264800683cf158400341e58976001a0e9c4bd000d06fe2378006836f15b4003408f811e001a0dac4b5000d06be2598006835b1bbc00341a18dca001a0cfc471000d065e3758006832b1b9c00341938986001a0c6c4c7000d05fe262800681130224003408b8116001a048c091000d05f62f8800682e7124c003416f8922001a0aec5fd000d0096012839682670f6c1fd8b8882630ecc1fd8aa482270e2c1fd8b9882230e241fd8aa681f305fc1c740f5965e0b72079c3d307f62aba069c3cd07f62e2a049ca4b07c9020e0be83aa80eb06b41f5406da112057202ec1b7070901662f684b0809f0b5ca1b4041a5e20632018d5950bd606741d787e2802b06bcab1400d87f6017400a800d08020b52006c3fb00ba00540698041002a01740188b1320d61e3432f800d079e14cc15184030af605a2018c65f07f6017400a8349006201d496488b9256a17ac202800d079e01042ca841d0ef20fc43cf82dd066a14cc1bc948d291e013c01483a90876164c93c95e5080e001c1cf85c102e64122018c60107f6197c02e80150692016458985e30c6e00341e78041236a22dc8eb80d300620cd46628cc906e625bc1c982a3055e16a42bd4059a716010202ac2c10051005632f801507f6092432f83fb002a0ffc02080f9035603cc02c806d27160ef42f2800700aa0072036c0150cbe0fec0364059802a197c1fd805900db10041ae4059808203e4300879f0856197c1fd801507fe06ac079865703ca017400e80591146024c3bc83930ebe1b8c3748753010601b429b4093808203cc32f83fb002a0ffc07c81ab003a0154003938b077a18f402e86390b420f640b384dd0ab64a3cb3b94b7069900564fe804101f206ac079865f07f60d6c200824d002a015415140158cbe03e402083fb080209349c58093236a22d4089879f000e005400480f5040a080c19a815c802b0fec00a82d281f3197c07981e50ca601041fd80f907fe0ee4124819908564f2c412882d11fe190c20095ab0f6649bc1ae87310b7208cc1f887f70186135468d800702220ef43c6906b08f61d64008411182e6064a07cc3fb01f204449ac83f3049904461fd89fd075503e600e804101e601741fd89fd07564cac7ee858f080e07fc077800924f2268c47281b504f103ce00683fb0cbe0f1c4fe83d4810735cc0f08d0e80e7173ca76406d8c4e138c154405d8cbe1144020927b0016027202ac5610c161e7c2fe86ef04824244454400d8082149432f8055001a0174036811080bb003432f804100ba01b600580fa80bb00342038055001203e432f852507f608f407987f1206a153402e400d80aa002407c865f001a01b411e8039205d01b60068055001203e432f804100164a14039904f00730c84017400d8072015432f85250222002c041820f001a0e1c1ef809c801b0104006801700da13f2041c65f07f60154292811106321cec00580410366007400480f91a0649c44368629018601cc08787b7103e15f447b88fb058e475c44f83ed10ca0714003856b08163d3c1de845d0882476c1dc403980aa002407c865f0a4a010431580390e0a1d2c79586d5010604c408881b3074904c60b7823d205640cc17b902e810700e429287050e961b54313861d0c46185c02a800901f2197c041823d02220d645078132810700e429287050e961a1402084330f7900e631580550cbe1494020803900ae08f400581311e8606540418072832b197c02a8039047a015c1fd83190e76087c00580410356189c3d8861d0c46185c00e800901f252ec2be88fb058e227c43280070bfe545404e87b9073611b418a41318cbe015401c823d0016010407dc433013900e631586270f62185c00e8055001203e432f852500820fec07d84070262) (q (ReplayFast.packedGroup 6 0x3f0c7e086991be23f143ab828385fa034201fc2f51f420b3401b82ab1f860ab47b384e909e60ba47df86bd00a63c841274037855a3d9c1668187038a0a0c01b80f100a200fc8f088371f7a200400184f11f7e1d6c09d4283855a061c7d48f990e9e029e17d8fc4806f0bd47d082ad030e1c0c7b38f8f006e3ea41668f7d1f76110c05388371062200442582e706523dc492e80ea814f0ab47b38037059a27741418fc11f8e1b3c053403f9f1e0b2c028803f23c23ef2156c2f51f420b34158813b055a3f0c3e087a91f8d0b3616682cf1ecd0b361668fa8859f0bd47d08fa9059e396c7e142f585ea0c147d4802f1252535c1798f7085eb3f1417a8fa8860b1d4c00e42d986220b6217ed4d71fae4974088425d8eb2462c3d487c1231d04ae3e9825c801b003409542f7801a3772178c00d0a010976006825c8247003409142ed801a113a097c00d025d04860068120818f0034063401b801a006a066c00d01990bae006843485cf003491842e1801a1022001c00d00050b7e0068b8c85ab00341eb42c7801a2f1a159c00d179d0abe0068ab2855300341c042a5801a2eaa14fc00d06ed0a3e006836a851b00345eb4289801a0d82143c00d06bd0a06006834e846b1d3c3ac84590469057e0d681e7033902060af808084b712ac2f781fa83b7152c0ed4255845217d40fd423f80ae044a010c0910041073e2ee81cf000d08ce3a38110843f02540034021811600a2009c0210026321c0d141ed849a07b210dd1b5116e475c46a863902ce08a4900935b02aa0932105c1a9055d07b60db82b283b715541e341bd82de001a0cdc3c10bf506362848f2083071d7400e417f8b9a17740f84161801a0e0a0adc26f087d051620183f9070504ae1be854307ad04a6096851501cd04960b98f59000d047612d81bc823700341be4113805e02c600e81130162019c3a982548163044c033811b125602c408e81151ec63e0400481291f09047608d8067022624ac058811d21623f9c09281150011047614682892191046e08d812b023a4c94852413f815e321a095c11b023a044c859411d8226047485882932139047614382812141046e089811d0236395472e82871cc104763d680668237019cb028419008a044c08e812b023648041b68cc48237019c02296050d62106408e812b02320cac08d82eb0d0a1b2c3668f59039a087c09f411b80ce02c4022960508320474095811906f61d7c08d412b80ce026c3d38f58823b019cb02841901620114358818d02360dec095815b023904ae0339605008a02c40c6811b06f604ac0b0813f8f520de2095c0672c0a1064358811d80ce06b422a411982f606940ed411380ce1f7403386cf23f6019c08981158ebe0072089c11d02a5032e0068114814b08cc00e4067a1c604fc08990cf21920a947c080450256019c08c899b0d6e530c7f583e906960aac53090bb014a01141bf823f08fe419c863944720ee0cb43fc80ca822704fc871811313360514150829f1fe23e1c16680670556430437082f521c90516871811313363fb416682ab162242f209fc13f20ae436c14590b2827f433c42f90c882570c84871804500ce025404c82291cba29840d584688233044c86790c9054a3e0408c824504160b7c0a281108233044c86790c9054a3e0414790b100ce438c3708111028a3fac86890d30dea007412494c1219600340cd411382320a8414581832166019c08986e10222437409f83012061044e87181190542060c022828b2166019c7308e63012a0264114811302320a8414590b3191e060a08cd0e321b60a7c1438f87216e019c13c80450daa04448728119027e40da08cc6d50222019c7368e6f012a02640bf8113890a06ac53041118ec2007207fc0e1049208ec00440f98a9e03d60d6801c8187065412f407389d61d84095821c80db1e0428b81c480b317cc835878d0dba0162005c00b0cbe030c07f802f00da17aca8d88c110fe232a02ec08f01120e62021c4dd022d00d603380988017002c32f80c28017044401a80730016196c1ce81ed01f200d40d38043057a059c07a877911aa0b54163805c81eb1e7c3008393005e00740d6875f0aaa01f42eb4073801a0e7432d81ed01f2010c0aa92c6808703d432d803500860b549c5811900e605541b3407381ea010c16a938b00bb002c1ce83f50231010e00e82e10cb200d407a80ff0bc6546c460931b11724d1445a927f07f61e7c02e806d07ea1ecc08c8e8f008610d403982e70f9a15542a9821b0e62024408984ed27f501ce036803507f6178c03b843505ce54cc3e6821b01de1cc403993fb1e6a0aa408940438f3e180402e9287095a010c20384730f9a1cec10d42e1806a03d43cf86010cb605549438167008650ec46a81190ef210641c9801d035a1d7c2aa80991cd23d6207ac65b01ea03e216ecf590bc202640da42d7803a06b413542d592722e7207ac1ed01fd00d6006839d005e0c7c32f81ed01f206ac01a8601258e1e7c11180f508260d6425c42d3849e0872168c24f00390b1e2fa849e857b18049ad42b381c20022104c1c5003900d601d803501ff00341ce40358cbe021c046805d01fe00a4b26805d011a021c07f802902f607b407c83fb04120dd41bc86bb07d2489c061834b005e09340dc814902860c7c00e80350a9e044c0e28f4a806b404c8499169006a) (ReplayFast.packedGroup 6 0x50c089410f82ae084425190008187057406140e581ca002a047c08f037e087204ac001030d019603281a7012904060aa8112817b0e9c05e40cf8d6a1abc08840b9a4e2002a039c12d07960d42026c02f000201340e981e501d501360008113009a051c0fb80730002044c02681470201013600081f7009a197c11e81ff02ca02e2026c65f0002033c0268477020208f2067c0cf017104063ae818680e7061c35a8072817300040fb80b8819f1ad40c640b9830e04b4026813e816b02d4053c063021d01ce790804d0981010e0b0854905a9000600092328047079c00e400180464eb403981850d7a014c790817d083200041258e01183a1e349c5802f29b6029c0aa81a7008607742ed879b0f4e53041518235083604443988121064e098c3e08270814f008c9d686bd00a63c8403981850f1a093407a80ce80e7008c017865f00e60a7c03693ad0f1a1af40298f2102fa106400080a70f3e06cc02140a7805e0d9437b828e80e7197c011802f014e01a403940a78d7a014c79093ad076e0eb4098906b035a0a8a039c0230d7a014c9d68f210cbe01cc151802f02fa06b4127906b014e0a340418075006201dc0af800708ce09ec2a28290814f00bc05382af026210443359310814f00bc37b843f117a5652039c3bb045a565445a927f003a06b483581331df2024a036c23b0161008e32f8023058a044a021c7af035e1782011c41900a61af4000824b04aa010c03980b903a60934045802303a205ec0e6806d09f60b7427081250a3d008e1258053008601cc05c808b032609340e980230d7a095420c800102020adc27d8111034a0b7494780a70861040603980b90326074c02186bd00a60954125801d016e147c7a584df09c200847af836f0a7d026e423801c80471af4029809b004503fe1f382d4804701cc02186bd00461064000824b03a606040da8193044e3cd40e8879d01fe09d422b83970e0a044207fc41904961e941bc877308ae0e5c26f862d0a3e036c0b140bb8f824652039c65f00e60a8a05cc6bd00a6026e97281fa80e7010c35e805304aa1064000824b016e026c03981fb01760b0427d802901720d52039c09b00a602dc35e825500461064000824b09d601cc3a9806f000e0d542ee817301c23cf40ef80a7841a055204dc0530d7a095405380ff03f6026c03940ff830a075c0ee81a702a9026e3158053016e010c35e825500461064000824b0e0a0a74a2487bd1ebe16b43b881fb09d6082c27d878080df0ac43e180d08087008c28385130a22191c324806f01fe1af402981fb0c32002c20c800106aa026ca5a81b502221cc43e18709008602741f382d511420a04b228f2b1e69026e1aa86bd00a607ec04d40ff8d7a014c0fd824d06aa026e06887c300e706b4039406f8c8e0a8a036c6bd00a6095408c806c804700740378f8900a602dc011806d01b603941aa406d8d7a014c12a824b005206a40ef802125e607ea011c7d300a602dc0378f890d7a0954011806d08320004125815503e63cf41aa828501ca00a404d85072a4d026e20c824b013610f47ac409b8136085c068409b834e07cc4c881dc80df008c035c02f003a1f4c034c0570161008e0348023027a044a011c02301c2014c034806b016e0d5407282490fa601b4125800900de00a418388cc80df008c034806b0fa6040407f402380da0384034806b0fa6092402980b706aa026c1428f4b08321af4000824b049a09547c481ed0046088c037925b000e068421783970ee610a204dc0530d7a092c0fd8649013609547c4818506f60b940ee409b81360024183823b119a084c08084da8137018c04d406980d203f6124801c8177014c35e825503524732034c0e100a605440a78069016e1f4c7a580bb058901ae03480e100da106402986bd0002092c07e8255023a01ac1d38f4b24b6049616d843c80d701b4034811d1f12014c070841900021fec1aa806b004504767c486bd00a6095412581b70a0e05040fd82e5030a076207ec02f01fa050405840fd80d20384036841900a61af4000824b01fa18640f981f5074e3d2c172806f05b6002411d825b087a178207ec06900da1064029800104961fec035811d07be11d419d80fd03c1047607080e50046002446682c5042e0c4a035c41900a61af4000824b020201ac0818423050a08cc72b83d081770384036841900a61af4000824b049a3e2404381fb09ce00a408e86490176283a08ec4752b120a62034c02f00d205240584069824a106402986bd049604741d3806500d2062208ec0e108320474125800100a601b4092864902de1fec119418981c2092c7a582db019105be11b92f709ba3dfc1d3412581c201b420c80530d7a000412581fb296a06dc044818904662384151406d80da029c00e406d8d7a092c1cd82ad02de10640298001059e065405b87d3034201b406d81110da20d140928499000e025427d81552c99065616786bd04960e6c156816f0c56185c20c805300020a8c0c084ab089a065409285e1039e087a167c2ad059b13ac165c3e305450ab630b80530d7a07ec00e87d3014e1e342d6823e85073ed47d940a781c20924036403f815e0c5a01bc2d90439000e0178fa906420074001827700063e647d48305014d000e17a8fa1006e0ab4001875f0505000e16682ad1ece00fc00188030fd60bd47d080370556)))) (q (q (ReplayFast.packedGroup 6 0x9e0158011006a08240218041020200e40138049000219bc136811f041e085c089404980c202b40488302804f004401a8209008600e406d80e302ee010408083dd047e0124048802700be01cc07881d102f2535c1774027807200ac02080350202082411f80db01c605dc1ee8049012203dc00082b1004e02cc025836d06e20202025c035000200e402081010412004411f80db01c605dc1ee804901221804826804b05de3f54031809903a9012e0158041006a04041048011047e036c071817707ba00e402480f70562000401380b32afe180405f821704e6176c04d81f1017a00ba024c601008600d4008802b00c20254000820308d233141c9813f209a55fa01cc041006a0404104803501b6038c0bb83dd0086004401c818501ee012415894d702f1012601a802b016a04b40008026807300ac02081ad007245e2021c02b0022044401a8208807f057c16a4035802200ac020865f009200fc10e804b006a02ac114808b04be09e40bc80b7038a26640a283f90246095a01fc18f0cbe01040a283ef07f2572408088b524fe06dc1b28c3f051d00d618e80408023197c008802b008203d4017803503ba155404e403586420102008c0410cbe040419b8011049600ac01a81d90d62049407b830523c6010c24b8193020e13ec158803f021e02ca008c305006a0cdc0bb81870056478c24b87a90022035427d403581ee00ac07a80350c9a126c0b68175066e009a01ac035018203d432f802b00820cdc08381db024d041e0218325032500d618280c1008600ac104808f004e00d415895d902d207e201ac0f50cbe010406081db041204b401a8089000a015606f8188808703dc32c802b0092000404781290a06144c04480df030100fe08381c0806b00ac01a911106d21ea48cf403580561ea41a0402d895607c2015c041007e00b401782cd00fa0c8428780ab01c6036c08a8055008200fc01680e3005e143c021865f059a045403e8321017e150403380351faa019405e813504c6201c3e2802b013902f603e832102a604d40c28141100e0214203887b1176276cae4843e815701ac020401d81560072005c0bd001501be1e0806e83bb097400e412b825600720afc15f003907661a9801c83af38c400541d584d600720e9c2d3003905a600e8169001506ee00581bb0039073e178801c839b0f04a4541c785c60072024c04900390046008801c80a3014400e40d581aa0072030c3c100c107162d7801c802b005400540978782025a04fc09f001502761e0809c837f00742bd800a816f02dc00e4107820e002a0dbc5cb001506d600e83c10b8506be1e08cd6835b0f0417541a99c3a00720d0c45b0015066600e84530015065e618801c80770f0401d419587821f0a0c9d5c500390636216801c831749ec005418987a2002a0c2d371001506061e4800a82f74de400e4171803a0efc005416f8846002a0b6ce65001505961e0921a82c73e2400541539d9a002a0a8c3a70015052e9a7800a82834a14005413f87824962092c39b001504661e08748821f0d0c005410d84620072085c7570039040e3a7801c81fb1cf400e40f783e6002a070c73f0039037e371801c81b3059400e40c18dd2007205ac3df001502ce1f0800a81630cd400540af87820d6204ac3c102d90246219800a80ab18040bb8d9f1b3a0a0c3d2813b125253c4161805480cf0ccc058403f805a00fc0b8818700ce00b401f80f70082010c04887d3000a0fd404240918082010c16586670401019e01f802f0d62019a01fc03f0225012e048823e807f00fc02582a2810b05540b082d5063218d4231404b805a07141aa875f009a3a442ad8041007e055402b804b0f3e1e743cd810702da3d0c05a80b304ed012e01681c5009a1484016803f0082015c0aa8659034e13ac0e2875f030e012c300802f15f609a419e89288097180402085d904e60dccb3b81fd013100fe0178667016100b6042803f010a012c016865f015d00b6042804b00a600b404a801d015613aa042c02d038e006428783fd0296199c26c403f810a007404a802d008213ac024803f0157096413084a70ebe08ba04ac75d13a10216042835500820c7418b83f90156094417680438cbe156c151402d812a0114020831d0cbe010c01680af0a1e134c151855b04a20fe417640af85461d741aa402d812a099c02080950cbe015c24a82a30ab602d40aa81a703aa00b42348757052902560e384950306061a021c043038e12540604043812a010c3ae8244812b010418b80af0a1e0432021c24513a2091a020c0fd003a010c020809500921474ae2810f04ce03160a783fd023902560e280948013053c10b800880870104021808f84120252036c06d005d0226142800a8087010400e87d300921474021875901ce023c169817f03920d5c1c883fd0e160224126801f0c92062c062823b02a1031626d83cb0215010e00e80410092571404785ae80830464020801d01c2065c2c5875900310106020811901c200743ac8325024d010608c80e1008204e400e83f90fa6010c3a993fa80830464070801d0082054c1958759018901063e980e10092036406f80ef012e063c1fc814505c2010c31a81050206142c0148f890676141402081992896101ca7a4119803a03840248118823b09b415f8036823300bc08c831b04d9025604a851c8233) (q (ReplayFast.packedGroup 6 0x640088007023604f40d1800f0082196c0048223010e0744126808d02a2153c01c801500520394328800b0c4e05ba00cc23b0282031a006c0110019003e00780190292050c09e833d004e061c1aa839106560444117803507d219e408b88c68033003c00c800f000e010400d80310022003c168801d00a600aa018c0110236034401380f9038d006e008800f000e01040a389990236086423c854f007d003e007801b0022003c0038041066e060c08180310d6a06c4381870101ce236409c853b039e0b52018c2390189003e00885c9000e010432d8149028604f41338027066e039c08190010e06072400781b10142033c10880cd191e10dc486828b052e3fd200dc0110ed6060c19b8bc50239001e0208007003600c4098840f010619ac0e140318022006c0208223019609fc01880370126119c05280330a9e45e4223919a806f010400d8223006200dc1e780e9040e00ca01bc0410446032c00d8031006e0fe413f804901a602940198a630a9e22d469091788093010431a93fd0bd2005a01bc0110446010431a813305f2089401b93fc8063004401884612b5a0be2018c011087605ac049401b800e0104018801b0092088c025816b0875012e020803108c2006a024c4610105006e00380090036088c0a0810501e500960d586010f3e16346ff809f03521e8c012401b8082196c018823b000e0dfc00d83f90c021e7c0048049010e02340d0803c809301041fc80170a9e0af40b393b5009200bc1fa831f000a07749c580a5058d012615e839302760dcc01e4017849a03d400b8001027500c6008800706fe006c00480410776024c111860103560be415c8225014a00c447e929f2a3600de2f48033849a057a018c011082a1e7ca9195ab116a1cc4ac280ef07ea0fe429d8005037e139409b8189016200ca003c011008217ac0038093112200dc0994007808200dc01882d102ba03d400340378012010432d81b9006e08ea018c54f2b2a230443f81910c6a028c03a400780620fe400b8007037a00040b9827d015900c6aca88c110fe01dc018802f119601d2020c65f0081011606c8242808702240868354803b052400e82d0808300b401e8011008208ec021843f03561e7c222828d0c0211240168009083202c49c58cc50066192c1fc82b915f60f1c3108625014a06fc0b84043805a016c020828d0f6600b4224937d10ee3bfc20b94f91cf1010611182af051a0104225843e808300240168037831600f2016c65f02c1007e0ae82d6802f03d40e94009812e197c004801704460f9c14f802f0022058408d863f0bd64d5445c93450dba03d407c807f035a0c6425785bd03d5005e008865f07ce046c0b082810c7e4f64147400d8236151416a4009801a007c0048143002e05e200fc009001a050c0c380e7039a007c0d18043068e20d40784017830e039c0e68017021a1a1413e81ef007500360208009005a1a2c2c8867d08ca003409c80dd020600442328e5b015a00dc42989351e4205f42ee85db0baa2bea01bc1d304da13dc01b40098082197c000804503a60024088873100de00dc1e2809d07ce18d42f4935505920a3a004c001008a0024345867d04960aac15b803b087a00dc0a78785078a09cc18382a6801301140208008808b00040a481430092013c0258111021a057402281490496050c09e817f00960444a61865f049a01b402e82410129012e081804b06a9013e022824b0cf21a14021826880971c243a584bf035d012601d824b036a010c3428c8f04960044345868507ce046c147863f0cbe027421e85e927b2425c1d0828105520ec410a8339074501060a48147030601041aa402d8012051c02080e680130f9c00880ed023600240c6811100c20004037826d006e0d541798139041e081483684ef20c90026008811b0d060024088846501c2000414782d51bd2074a004c009007500360cd814e801303b400681ad005a000415b82a7001202ba016c28f015a039c36a86d9027224d429e802d0e760b52021c00d0292050c09e835501ce06341f380110236000414780c3020637a428682d4801b06d4020800d0e120e5c36a86d301c21cc40a4804300020f9c016c01102360b5414781211bd200b2021c011035a05241f3811b05aa00bc49682210a8a02bc1158160801b0044020813d0286052408881cd0ed60284024801102ca14ec1a5804b009e1a7c17b8043060237840068fe08087404c0218fde809f013c88280432079013e008830105f60bfc821903f1fb640ec7be812f01e201448f0904080970d2c017804f0096442a027c2970d3e0bdc80c404b85420a5c88b404982ca14ec017804b0092464c89482932341012e822905305264172024c3012312010e29480fe80830104008813b07ce0aac0cb8111014a0b54147873b0241010608c819501ae042c0a7400d87ce003201cc28f050205840f482a8806b00440c384a304c200ae35e8f20804f004412981570ed60992008c011006a00ac04740118cbe00d401380410022076c01c80db041205dc071823f014e022c010802f034a019c265839903a20214038803c802300e4013802b002200d410480430082076407e802f191e0c84034817904c6180400084a101761f040ea84a3230d00e60088035008600e400085030252013c0564039804e0044015804104da08742aa832302c1) (ReplayFast.packedGroup 5 0xaa2005c4bf0002197c0b0865705c2178c152801f033e0322001c06b000d0006000802f0022197c003800b061a003c191800700fa0cdc1828faf231a1f7419e94b10132018c82840018022197c003800b061a003c000802f00fa3e447e8829b0005000632f8007020200040178013075a10fc1f3800c80270044007865f000e002c186810100020a3420a8013087e03ec8cd4013802200bc32f800700160c34007837f04de298489f400b8002197c1468415000e0c8c005843f1df200bc47f83ad2611002e008865f001e000411680070016151c1e3815d0026005600881ab097e195c07a801f033a1e7c25b804706623b1c0a640138cbe0004003828d055e004c2248159005d004e32f8001055e005421f800700ae004a00ac00700f200ba005c65f0002002c1e384bf001e057407a801f033a011c00383230002197c00781011dee196401780650bc21ff43cf843f02b60eb489f400b8022000432f828d082a08b40058006801f0044000865f051a105411680070a82003c01183c700171cec74c85bd0015003e2a080010cbe0a340038323001e015c1578c4900f610fc4f884490027027405c400f8022197c000822d051a105400383f9009a0c8c1fa80052cae0acc22f809d0306432c8bb91850f8218e40aa809111463fdc21f40018002001c31a82b4800300440098007001e0fe4000813300ea57b43d988b5117249fc9a292b507ea001401780170f9616ec2da85bd1c0a04c4b2b82df002a007c03e81e2802f003c20a807480270f9c1fa8012802b00440078635000e21f4099807508c2034a009c011000a001c32d800f07f2004c00a80e50112005c00c813b0182015200cc01102c6001c0098021005e29841868179022a46da00bc0070cb608fa00ac011000e004c00283f9025a04340dd800f02f2298409d400f807a196c1f3800703160402006c79f0cb206cc05c81d7028202440548057074a1804084400b89f256aa003c007022500260a580ca800f004400480410cb6001c007800b028604e408d800d028208ec14782bd002e059c3d980cb276a234415282d5037e0092006c011000e002c08d81430082196c00a8039001a153c0af4015800e010432d80188017010432d80150016001c14782a90f66006c14080391dfe1504077814e8037010432d8015000e006611180c6802b00240078015008a010c0d180070082062c0c480df20d60064008879f0cb6046c11d821b0ef209ca00cc007054900560088009000e046c005800f0082196c017828f002a08ec0a0810501de006200ac1ab0c02066415d8015030d006651a82d4802b0cdc075400b827a002400380410cb6))) (q (ReplayFast.packedGroup 3 0xa3c0038c250502003400880010012000c011811b0cbe058453188b9268a22dc8eb88b524fe17a41478007267e4bf415485bd067e0e4c3bc83ef0c72013401d96570549002600880010256001a001c01100020a3c001800b05aa1cec09080110002046c14780070902227c47d87b32976101c2108008801700440008003051e046c003865f02c204040058a630bd222d445b88b924fe475c9a28c3f0552003497e85bd067e0e4c3bc863900761e34152400d8022000432f81610236298c45a927f051e30fc154800d000d002e00880010cbe058408d8003000e04040d384bf02f6002ca3788b524fe08a41478015187e) (q (ReplayFast.packedGroup 2 0x3400480030046001c005829f00f6197c08d816114c622e495a9345116a49fc2f48289050e003c0d692fd0f9a17042de87950f2e1cd44f581e303960ed415280590009003e0088001051e0034003800b0cbe015c0b0811b01723094140400d8cbe002c00080c68017004400480030046000408d865f02c2) (ReplayFast.packedGroup 0 0x880010236000c16a828f000e0bb451a802c80070044000828f0f66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35749 : (runProg 6 (evenMask 217) (s35749,get4 s35749 0) p35749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z6941,(R u1 Z3 1)⟩,⟨Z724,Z4568,Z724,Z724⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5243 u56 56),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6110,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z162,Z3620,Z7191,Z162⟩,⟨Z991,Z4854,Z991,Z991⟩,⟨Z1780,(R Z5385 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6302 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3934,(R Z7426 u88 88),Z331⟩,⟨(R u23 Z1158 23),(R Z5011 u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6482 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,Z4224,(R Z7667 u88 88),Z499⟩,⟨Z1361,(R (R Z5126 u78 78) u127 127),Z1361,Z1361⟩,⟨Z2099,(R (R Z5865 u56 56) u127 127),Z2099,Z2099⟩,⟨(R Z2970 u60 60),(R (R Z6767 u16 16) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,Z7025,(R u65 Z29 65)⟩,⟨Z776,(R Z4680 u56 56),Z776,Z776⟩,⟨(R u23 Z1587 23),(R Z5273 u56 56),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3688,(R (R Z7295 u16 16) u88 88),Z194⟩,⟨Z1007,(R Z4906 u78 78),Z1007,Z1007⟩,⟨Z1841,Z5434,Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6352,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,(R Z4050 u78 78),Z7474,Z360⟩,⟨(R u23 Z1207 23),(R Z5047 u56 56),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1994,(R Z5697 u127 127),Z1994,Z1994⟩,⟨Z2776,(R Z6550 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u43 Z531 43),Z4329,(R Z7760 u92 92),(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R (R Z5144 u56 56) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2178,Z5986,Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R Z6808 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7075,(R u65 Z62 65)⟩,⟨(R Z829 u78 78),(R Z4757 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1626 30),(R Z5340 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2338 45),Z6202,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z249,Z3764,(R Z7327 u16 16),Z249⟩,⟨Z1098,Z4927,Z1098,Z1098⟩,⟨Z1878,(R Z5469 u56 56),Z1878,Z1878⟩,⟨Z2575,Z6396,Z2575,Z2575⟩⟩,⟨⟨Z388,(R Z4130 u78 78),(R Z7526 u92 92),Z388⟩,⟨Z1293,(R (R Z5073 u78 78) u84 84),Z1293,Z1293⟩,⟨Z2049,(R (R Z5749 u56 56) u127 127),Z2049,Z2049⟩,⟨(R Z2834 u127 127),Z6630,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4468 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R Z5167 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6036,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z6843 u92 92),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3581,Z7149,(R u1 Z101 1)⟩,⟨Z927,(R Z4792 u84 84),Z927,Z927⟩,⟨Z1745,(R Z5365 u84 84),Z1745,Z1745⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6254 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3833,(R Z7374 u16 16),Z289⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨(R u109 Z1925 109),Z5608,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2651 u56 56),Z6440,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),Z7613,(R u65 Z446 65)⟩,⟨(R u30 Z1320 30),(R Z5093 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2081,(R Z5775 u56 56),Z2081,Z2081⟩,⟨(R Z2889 u88 88),Z6713,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z617 u92 92),Z4514,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1517 u94 94),(R Z5198 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),Z6072,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3399,(R Z6959 u88 88),(R u1 Z12 1)⟩,⟨(R Z749 u16 16),(R Z4576 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1574 23),Z5253,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2309 45),Z6118,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z174,Z3639,Z7216,Z174⟩,⟨Z995,Z4860,Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5396 u84 84) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),Z6318,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z344,Z3984,(R Z7430 u88 88),Z344⟩,⟨(R u23 Z1162 23),Z5015,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1981,Z5665,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6494 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4238 u56 56),(R Z7673 u88 88),(R Z506 u78 78)⟩,⟨Z1366,(R Z5130 u78 78),Z1366,Z1366⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5958,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2986 124),Z6779,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7051,(R u65 Z34 65)⟩,⟨Z811,(R (R Z4720 u56 56) u127 127),Z811,Z811⟩,⟨Z1591,(R Z5281 u56 56),Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z6160,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z218,Z3716,(R Z7302 u16 16),Z218⟩,⟨Z1067,(R Z4911 u78 78),Z1067,Z1067⟩,⟨Z1856,(R Z5442 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z6362 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z4072,Z7480,Z369⟩,⟨(R Z1227 u56 56),(R Z5058 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2006,Z5708,Z2006,Z2006⟩,⟨Z2783,(R Z6558 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z547 107),Z4422,Z7805,(R u107 Z547 107)⟩,⟨Z1415,(R Z5150 u78 78),Z1415,Z1415⟩,⟨Z2202,Z6002,Z2202,Z2202⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z6819 u88 88) u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z7092,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5346 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6214,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3773,(R (R (R Z7333 u16 16) u88 88) u92 92),Z263⟩,⟨(R u30 Z1106 30),(R Z4936 u127 127),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1884,(R Z5484 u56 56),Z1884,Z1884⟩,⟨(R u113 Z2602 113),(R Z6410 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z397,(R Z4142 u78 78),Z7561,Z397⟩,⟨Z1306,(R (R Z5078 u78 78) u84 84),Z1306,Z1306⟩,⟨Z2054,(R Z5757 u56 56),Z2054,Z2054⟩,⟨(R (R Z2838 u87 87) u127 127),Z6646,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),Z4475,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1492,(R Z5173 u78 78),Z1492,Z1492⟩,⟨(R u107 Z2228 107),Z6044,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3232 u64 64),Z6856,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7158,(R u65 Z118 65)⟩,⟨(R Z933 u84 84),(R (R Z4798 u84 84) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R Z5369 u56 56) u84 84),Z1756,Z1756⟩,⟨Z2483,(R Z6270 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R Z297 u78 78),Z3861,Z7398,(R Z297 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4985,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1943,Z5612,Z1943,Z1943⟩,⟨(R u124 Z2665 124),(R Z6452 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z466,(R (R Z4176 u56 56) u78 78),(R Z7637 u88 88),Z466⟩,⟨(R u30 Z1325 30),(R Z5097 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2086,(R (R Z5785 u56 56) u127 127),Z2086,Z2086⟩,⟨(R u49 Z2911 49),Z6725,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u45 Z628 45),Z4524,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1525 30),(R Z5203 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2247 43),Z6080,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3327,(R Z6919 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z6975 u88 88),(R u65 Z21 65)⟩,⟨Z753,Z4596,Z753,Z753⟩,⟨Z1579,Z5263,Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z6126,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3654,(R (R Z7228 u88 88) u92 92),Z182⟩,⟨Z999,(R Z4864 u56 56),Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z5403 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6328,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4008,(R Z7447 u92 92),(R Z350 u87 87)⟩,⟨(R u23 Z1166 23),Z5023,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1986,(R Z5671 u127 127),Z1986,Z1986⟩,⟨Z2734,Z6518,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u78 78),(R Z4268 u84 84),(R Z7678 u88 88),(R Z510 u78 78)⟩,⟨Z1383,(R (R Z5134 u56 56) u78 78),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5968 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2997 u126 126),Z6787,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7058 u16 16) u92 92),(R u1 Z38 1)⟩,⟨Z821,Z4741,Z821,Z821⟩,⟨Z1604,(R Z5299 u56 56),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R (R Z7308 u16 16) u88 88),(R u65 Z227 65)⟩,⟨(R Z1089 u87 87),(R Z4915 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1863,(R Z5450 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6378,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4084,(R Z7504 u88 88),(R Z377 u16 16)⟩,⟨Z1278,(R Z5063 u78 78),Z1278,Z1278⟩,⟨Z2021,Z5712,Z2021,Z2021⟩,⟨Z2787,Z6602,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z4436,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R (R Z5156 u78 78) u127 127),Z1421,Z1421⟩,⟨Z2206,Z6012,Z2206,Z2206⟩,⟨Z3105,(R Z6824 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R Z7112 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4767 u78 78) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6226,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z271,Z3800,(R (R Z7339 u16 16) u88 88),Z271⟩,⟨Z1111,(R Z4942 u84 84),Z1111,Z1111⟩,⟨Z1888,(R Z5499 u56 56),Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6424,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4149 u78 78),(R Z7574 u88 88),(R Z403 u88 88)⟩,⟨Z1310,(R (R Z5082 u78 78) u84 84),Z1310,Z1310⟩,⟨Z2062,Z5763,Z2062,Z2062⟩,⟨Z2869,Z6666,Z2869,Z2869⟩⟩,⟨⟨Z602,Z4492,Z602,Z602⟩,⟨Z1506,(R (R Z5179 u56 56) u78 78),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z6052,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3237,Z6869,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,Z7167,(R u65 Z128 65)⟩,⟨Z960,Z4833,Z960,Z960⟩,⟨Z1771,(R Z5375 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z6278 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u23 Z303 23),Z3875,Z7405,(R u23 Z303 23)⟩,⟨(R u23 Z1150 23),Z4992,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨(R Z2677 u84 84),(R Z6464 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z477,Z4202,(R (R Z7647 u88 88) u92 92),Z477⟩,⟨Z1343,(R Z5116 u78 78),Z1343,Z1343⟩,⟨Z2090,(R Z5819 u56 56),Z2090,Z2090⟩,⟨(R u113 Z2930 113),(R Z6738 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4552 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 (R u30 Z1529 30) 62),Z5210,(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u107 Z2270 107),Z6088,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,(R Z6927 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R Z6979 u88 88),(R u65 Z25 65)⟩,⟨Z772,Z4624,Z772,Z772⟩,⟨(R u23 Z1583 23),Z5269,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2317 109),Z6138,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3675,Z7269,(R Z190 u84 84)⟩,⟨Z1003,(R Z4894 u56 56),Z1003,Z1003⟩,⟨(R u107 Z1830 107),(R (R Z5411 u84 84) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z6336,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z4020,(R Z7451 u92 92),Z354⟩,⟨(R u23 Z1174 23),(R Z5038 u56 56),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1990,Z5688,Z1990,Z1990⟩,⟨Z2764,(R Z6542 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u43 Z519 43),(R Z4296 u84 84),(R Z7695 u92 92),(R u43 Z519 43)⟩,⟨Z1398,(R Z5140 u78 78),Z1398,Z1398⟩,⟨Z2173,Z5978,Z2173,Z2173⟩,⟨(R u43 Z3018 43),(R Z6796 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7065 u16 16),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),(R (R Z4752 u78 78) u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5309 u56 56) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6188 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R Z7317 u16 16),(R u65 Z237 65)⟩,⟨(R Z1094 u87 87),(R Z4921 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1873,Z5465,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z381,(R Z4108 u56 56),(R Z7509 u88 88),Z381⟩,⟨Z1284,(R Z5067 u78 78),Z1284,Z1284⟩,⟨Z2044,(R Z5739 u56 56),Z2044,Z2044⟩,⟨(R u23 Z2805 23),Z6616,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z565,(R Z4453 u56 56),Z565,Z565⟩,⟨Z1434,(R (R Z5161 u56 56) u78 78),Z1434,Z1434⟩,⟨(R u43 Z2217 43),Z6020,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3150 109),Z6833,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z7125,(R u1 Z89 1)⟩,⟨Z906,(R Z4783 u127 127),Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z277,Z3816,(R Z7351 u16 16),Z277⟩,⟨(R u30 Z1115 30),(R (R Z4951 u84 84) u127 127),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u45 Z1905 45),(R Z5597 u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4154 u78 78),(R Z7594 u92 92),(R u1 Z420 1)⟩,⟨(R u30 Z1314 30),(R Z5089 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2077,Z5769,Z2077,Z2077⟩,⟨(R u128 Z2877 128),Z6682,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z613,(R Z4499 u56 56),Z613,Z613⟩,⟨(R Z1513 u94 94),(R (R (R Z5189 u56 56) u78 78) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z6060,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3310 128),(R Z6885 u16 16),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨Z158,Z3616,(R Z7177 u16 16),Z158⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4845 u56 56),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1776,(R (R Z5381 u84 84) u127 127),Z1776,Z1776⟩,⟨(R u113 Z2506 113),Z6294,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3883,Z7417,(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),Z5002,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1966,(R Z5646 u127 127),Z1966,Z1966⟩,⟨(R u49 Z2688 49),(R Z6472 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z485,Z4212,(R Z7661 u88 88),Z485⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5120 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2094,(R Z5843 u56 56),Z2094,Z2094⟩,⟨Z2946,(R Z6748 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z665 u78 78),Z4560,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5221 u127 127),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6096,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3372,(R Z6934 u88 88),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6942,(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4570,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R Z5246 u127 127),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u45 Z2299 45),Z6112,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z164,Z3632,(R Z7192 u92 92),Z164⟩,⟨Z992,(R Z4855 u56 56),Z992,Z992⟩,⟨Z1781,(R Z5390 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R Z6304 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z333,Z3976,(R Z7427 u88 88),Z333⟩,⟨(R u23 Z1159 23),Z5012,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1976,(R Z5659 u56 56),Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z6484 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,Z4232,(R Z7668 u88 88),Z500⟩,⟨Z1362,(R Z5127 u78 78),Z1362,Z1362⟩,⟨Z2100,(R Z5907 u88 88),Z2100,Z2100⟩,⟨(R u124 Z2975 124),(R (R Z6769 u16 16) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7027,(R u65 Z30 65)⟩,⟨Z808,(R Z4692 u127 127),Z808,Z808⟩,⟨Z1588,(R Z5276 u127 127),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R Z7296 u16 16),(R u1 Z195 1)⟩,⟨Z1008,(R Z4908 u78 78),Z1008,Z1008⟩,⟨Z1849,Z5435,Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z6354 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,(R Z4052 u78 78),Z7475,Z363⟩,⟨(R u23 Z1209 23),(R Z5050 u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1995,(R Z5698 u56 56),Z1995,Z1995⟩,⟨Z2779,(R Z6552 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z532 43),Z4330,Z7797,(R u43 Z532 43)⟩,⟨(R Z1410 u92 92),(R (R Z5147 u78 78) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2199,(R Z5990 u92 92),Z2199,Z2199⟩,⟨(R u107 Z3045 107),Z6811,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7076,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1627 30),(R Z5342 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6204,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z258,Z3765,(R Z7328 u16 16),Z258⟩,⟨(R u30 Z1100 30),Z4931,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1879,(R Z5472 u127 127),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R Z6402 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z390,(R Z4132 u78 78),Z7541,Z390⟩,⟨Z1299,(R (R Z5075 u78 78) u84 84),Z1299,Z1299⟩,⟨Z2050,Z5754,Z2050,Z2050⟩,⟨(R (R Z2835 u87 87) u127 127),Z6638,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4472,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1467 30),(R (R Z5168 u56 56) u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2225 43),(R Z6038 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u30 Z3177 30) 62),(R Z6844 u92 92),(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z7152,(R u65 Z115 65)⟩,⟨(R Z930 u84 84),(R Z4793 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1746,(R Z5366 u84 84),Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6256 u16 16) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3837,(R Z7383 u16 16),Z292⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4962 u56 56),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1930 109),Z5609,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2659 124),Z6442,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4170 u78 78),Z7618,(R u65 Z449 65)⟩,⟨Z1321,(R Z5094 u78 78),Z1321,Z1321⟩,⟨Z2082,(R Z5778 u127 127),Z2082,Z2082⟩,⟨Z2893,(R Z6715 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z618,Z4515,Z618,Z618⟩,⟨(R u30 Z1521 30),(R Z5200 u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2243 43),Z6074,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,Z6898,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z6965,(R u1 Z18 1)⟩,⟨Z750,(R Z4586 u127 127),Z750,Z750⟩,⟨Z1575,(R Z5254 u56 56),Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z6120,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z176,Z3641,(R Z7217 u92 92),Z176⟩,⟨Z996,Z4861,Z996,Z996⟩,⟨(R u43 Z1792 43),(R Z5398 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2515 113),Z6320,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z3988 u84 84),(R Z7431 u88 88),(R Z347 u87 87)⟩,⟨(R u23 Z1163 23),Z5016,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1982,Z5666,Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z6496 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4240 u56 56),(R Z7674 u88 88),(R Z507 u78 78)⟩,⟨Z1372,(R Z5131 u78 78),Z1372,Z1372⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5960,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z2987 124),Z6780,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7054 u16 16),Z35⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨(R u23 Z1592 23),Z5287,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2327 109),Z6162,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7303 u16 16),(R u65 Z221 65)⟩,⟨Z1076,(R Z4912 u78 78),Z1076,Z1076⟩,⟨Z1858,Z5444,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z6364 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z372,Z4076,(R Z7489 u88 88),Z372⟩,⟨Z1254,(R Z5060 u78 78),Z1254,Z1254⟩,⟨Z2017,Z5709,Z2017,Z2017⟩,⟨(R Z2784 u126 126),(R Z6560 u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4430,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1416,(R Z5151 u78 78),Z1416,Z1416⟩,⟨Z2203,Z6006,Z2203,Z2203⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6821 u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R Z7095 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1661 128),(R Z5347 u84 84),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6218,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z268,Z3774,(R (R Z7336 u16 16) u88 88),Z268⟩,⟨Z1107,(R Z4939 u84 84),Z1107,Z1107⟩,⟨Z1885,(R Z5487 u127 127),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4144 u78 78),(R (R Z7568 u88 88) u92 92),(R Z400 u88 88)⟩,⟨Z1307,(R (R Z5079 u78 78) u84 84),Z1307,Z1307⟩,⟨Z2056,(R Z5760 u127 127),Z2056,Z2056⟩,⟨(R (R Z2839 u87 87) u127 127),Z6654,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z592,Z4476,Z592,Z592⟩,⟨Z1503,(R (R Z5174 u56 56) u78 78),Z1503,Z1503⟩,⟨(R u107 Z2229 107),Z6046,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3234 u64 64),Z6857,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,Z7160,(R u65 Z125 65)⟩,⟨Z934,Z4803,Z934,Z934⟩,⟨Z1768,(R (R Z5372 u84 84) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z6272 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z7399 u88 88),(R Z298 u78 78)⟩,⟨(R Z1146 u94 94),Z4986,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1949,(R Z5613 u56 56),Z1949,Z1949⟩,⟨Z2666,(R (R Z6454 u88 88) u92 92),Z2666,Z2666⟩⟩,⟨⟨Z471,(R (R Z4188 u78 78) u127 127),(R Z7640 u88 88),Z471⟩,⟨(R u30 Z1326 30),(R (R Z5098 u56 56) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2087,(R Z5792 u56 56),Z2087,Z2087⟩,⟨Z2916,Z6727,Z2916,Z2916⟩⟩,⟨⟨(R u45 Z631 45),Z4532,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R (R Z5204 u56 56) u84 84),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u43 Z2249 43),Z6082,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,(R (R Z6920 u16 16) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z6976 u88 88),(R u65 Z22 65)⟩,⟨Z755,Z4600,Z755,Z755⟩,⟨(R u23 Z1580 23),(R Z5264 u56 56),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3668,(R Z7232 u88 88),Z185⟩,⟨Z1000,(R Z4867 u127 127),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R Z5404 u56 56) u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z6330,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4010,(R Z7448 u92 92),(R Z351 u87 87)⟩,⟨(R u23 Z1167 23),(R Z5025 u56 56),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1987,(R Z5676 u56 56),Z1987,Z1987⟩,⟨(R u62 Z2754 62),Z6522,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4274 u84 84),(R Z7679 u88 88),(R Z511 u78 78)⟩,⟨Z1385,(R (R Z5137 u78 78) u127 127),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5972,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z6788,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R Z7060 u16 16),(R u1 Z39 1)⟩,⟨Z822,Z4745,Z822,Z822⟩,⟨Z1610,(R Z5302 u127 127),Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z6182,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,(R (R Z7310 u16 16) u92 92),(R u65 Z231 65)⟩,⟨(R Z1090 u87 87),(R Z4916 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1866,Z5454,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z7506 u88 88),(R Z378 u16 16)⟩,⟨Z1279,(R Z5064 u78 78),Z1279,Z1279⟩,⟨Z2022,(R Z5713 u56 56),Z2022,Z2022⟩,⟨Z2801,Z6606,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z557 107),Z4442,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,(R Z5158 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2212 43),Z6014,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6825 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,(R Z7113 u88 88),(R u65 Z71 65)⟩,⟨Z883,(R Z4768 u84 84),Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z272,Z3810,(R (R Z7340 u16 16) u88 88),Z272⟩,⟨(R u30 Z1112 30),(R Z4945 u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1889,Z5588,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4150 u78 78),(R Z7578 u92 92),(R Z404 u88 88)⟩,⟨Z1311,(R (R Z5083 u78 78) u84 84),Z1311,Z1311⟩,⟨Z2064,(R Z5764 u56 56),Z2064,Z2064⟩,⟨(R u128 Z2871 128),Z6674,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z606,Z4496,Z606,Z606⟩,⟨Z1507,(R (R Z5182 u78 78) u127 127),Z1507,Z1507⟩,⟨(R u107 Z2234 107),(R Z6054 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6870,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R Z7173 u16 16),(R u65 Z130 65)⟩,⟨Z982,(R Z4834 u56 56),Z982,Z982⟩,⟨Z1772,(R Z5376 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z6282 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u23 Z306 23),Z3880,Z7406,(R u23 Z306 23)⟩,⟨(R u23 Z1151 23),Z4997,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1959,(R Z5639 u56 56),Z1959,Z1959⟩,⟨Z2681,(R Z6466 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z478,Z4204,(R (R Z7648 u88 88) u92 92),Z478⟩,⟨Z1353,(R Z5117 u78 78),Z1353,Z1353⟩,⟨Z2091,(R Z5824 u56 56),Z2091,Z2091⟩,⟨(R u113 Z2934 113),Z6741,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4554,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1531 30),Z5212,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6090,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3357,(R Z6928 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z7018,(R u65 Z26 65)⟩,⟨Z773,(R Z4636 u56 56),Z773,Z773⟩,⟨Z1584,Z5270,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3680,Z7272,(R Z191 u84 84)⟩,⟨Z1004,(R (R Z4900 u56 56) u127 127),Z1004,Z1004⟩,⟨Z1833,(R (R (R Z5414 u56 56) u84 84) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6338,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z4032,Z7463,Z356⟩,⟨(R u23 Z1202 23),Z5042,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1991,(R Z5689 u56 56),Z1991,Z1991⟩,⟨Z2770,(R Z6544 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4300 u56 56) u84 84),(R Z7742 u92 92),(R u43 Z521 43)⟩,⟨Z1400,(R Z5141 u78 78),Z1400,Z1400⟩,⟨Z2175,Z5980,Z2175,Z2175⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6800,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7068,(R u1 Z43 1)⟩,⟨(R Z826 u78 78),(R Z4753 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5317 u84 84),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6190,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R Z7320 u16 16) u88 88),(R u65 Z239 65)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1875,Z5466,Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,(R Z4120 u127 127),(R Z7510 u88 88),Z383⟩,⟨Z1286,(R Z5068 u78 78),Z1286,Z1286⟩,⟨Z2046,(R Z5742 u127 127),Z2046,Z2046⟩,⟨(R u23 Z2807 23),Z6618,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z573,(R Z4454 u56 56),Z573,Z573⟩,⟨(R Z1435 u60 60),(R (R Z5164 u78 78) u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2221 43),Z6022,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3151 109),(R Z6840 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7131 u92 92),(R u1 Z91 1)⟩,⟨Z907,(R Z4788 u84 84),Z907,Z907⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5359 u56 56) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z6244 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z283,Z3817,(R (R Z7357 u16 16) u92 92),Z283⟩,⟨Z1127,Z4953,Z1127,Z1127⟩,⟨Z1913,Z5598,Z1913,Z1913⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u78 78),(R Z7595 u92 92),(R u65 Z434 65)⟩,⟨Z1317,(R Z5090 u78 78),Z1317,Z1317⟩,⟨Z2078,(R Z5770 u56 56),Z2078,Z2078⟩,⟨Z2878,Z6690,Z2878,Z2878⟩⟩,⟨⟨(R Z614 u92 92),(R Z4500 u56 56),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1514 u94 94),(R Z5195 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6062 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R (R Z3314 u126 126) u127 127) 128),Z6886,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R (R Z7178 u16 16) u92 92),Z159⟩,⟨(R Z986 u84 84),(R Z4848 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1777,(R Z5382 u84 84),Z1777,Z1777⟩,⟨(R u113 Z2507 113),Z6296,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3884,Z7418,(R u23 Z320 23)⟩,⟨(R u23 Z1155 23),Z5006,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1967,(R (R Z5649 u56 56) u127 127),Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R Z6476 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z488,Z4214,(R Z7662 u88 88),Z488⟩,⟨(R Z1358 u94 94),(R Z5121 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2095,(R Z5853 u56 56),Z2095,Z2095⟩,⟨(R u62 Z2952 62),(R Z6752 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u30 Z677 30),Z4562,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5235,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u107 Z2275 107),Z6102,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z6936 u92 92),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z6947 u88 88),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4572,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1540 30),Z5248,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z165,Z3635,Z7200,Z165⟩,⟨Z993,(R Z4858 u127 127),Z993,Z993⟩,⟨Z1782,(R Z5392 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6310 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,(R Z3978 u78 78),(R Z7428 u88 88),Z335⟩,⟨(R u23 Z1160 23),Z5013,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1979,Z5663,Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R Z6486 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z501,Z4236,(R Z7669 u88 88),Z501⟩,⟨Z1364,(R Z5128 u78 78),Z1364,Z1364⟩,⟨Z2101,Z5954,Z2101,Z2101⟩,⟨(R u124 Z2976 124),(R Z6773 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R Z7037 u16 16),(R u65 Z31 65)⟩,⟨Z809,(R Z4696 u56 56),Z809,Z809⟩,⟨(R u23 Z1589 23),Z5279,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R (R Z7297 u16 16) u92 92),(R u1 Z200 1)⟩,⟨Z1009,(R Z4909 u78 78),Z1009,Z1009⟩,⟨Z1850,Z5437,Z1850,Z1850⟩,⟨(R u49 Z2530 49),(R Z6356 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z4056,Z7477,Z365⟩,⟨Z1213,(R (R Z5053 u56 56) u127 127),Z1213,Z1213⟩,⟨Z1996,(R Z5701 u127 127),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z6554 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4331,Z7798,(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),(R Z5148 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2200,(R Z5992 u92 92),Z2200,Z2200⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6812,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,Z7077,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z5343 u84 84),Z1630,Z1630⟩,⟨(R u109 Z2356 109),Z6206,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z261,Z3767,(R Z7329 u16 16),Z261⟩,⟨(R u30 Z1103 30),Z4932,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1881,(R Z5480 u127 127),Z1881,Z1881⟩,⟨(R u49 Z2579 49),(R Z6404 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,(R Z4138 u78 78),Z7543,Z392⟩,⟨Z1304,(R (R Z5076 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2051,Z5755,Z2051,Z2051⟩,⟨(R Z2836 u87 87),Z6640,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z589,Z4473,Z589,Z589⟩,⟨(R u30 Z1468 30),(R (R Z5171 u78 78) u127 127),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2226 107),(R Z6040 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u30 Z3178 30) 62),(R Z6845 u92 92),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3583,Z7153,(R u65 Z116 65)⟩,⟨(R Z931 u84 84),(R Z4794 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,(R Z5367 u84 84),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3847,(R Z7389 u16 16),(R Z294 u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4979,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z1931 109),Z5610,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z6444,Z2660,Z2660⟩⟩,⟨⟨Z455,(R Z4172 u78 78),Z7619,Z455⟩,⟨Z1323,(R Z5095 u78 78),Z1323,Z1323⟩,⟨Z2084,(R Z5779 u56 56),Z2084,Z2084⟩,⟨(R u49 Z2902 49),(R Z6719 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z622 45),Z4516,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1522 30),(R Z5201 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2244 43),Z6076,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3324,(R Z6917 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z6967,(R u65 Z19 65)⟩,⟨Z751,(R Z4588 u127 127),Z751,Z751⟩,⟨Z1576,(R Z5257 u127 127),Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R Z6122 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3642,Z7225,Z178⟩,⟨Z997,Z4862,Z997,Z997⟩,⟨Z1807,(R (R Z5399 u56 56) u84 84),Z1807,Z1807⟩,⟨(R u113 Z2516 113),Z6322,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z4000,(R Z7434 u92 92),Z348⟩,⟨(R u23 Z1164 23),(R Z5017 u56 56),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1983,Z5667,Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z6506,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4252 u127 127),(R Z7675 u88 88),(R Z508 u78 78)⟩,⟨Z1381,(R Z5132 u78 78),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5962,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2988 124),(R Z6781 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7055 u16 16),(R u1 Z36 1)⟩,⟨Z813,Z4734,Z813,Z813⟩,⟨Z1599,(R Z5294 u56 56),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6170 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7305 u16 16),(R u65 Z225 65)⟩,⟨Z1077,(R Z4913 u78 78),Z1077,Z1077⟩,⟨Z1859,Z5445,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6372,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4080,Z7498,(R Z374 u16 16)⟩,⟨Z1275,(R Z5061 u78 78),Z1275,Z1275⟩,⟨Z2018,Z5710,Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R Z6562 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4432,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,(R Z5152 u78 78),Z1418,Z1418⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6822 u88 88),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,Z7104,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5348 u56 56) u84 84),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6220,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z269,Z3794,(R (R Z7337 u16 16) u88 88),Z269⟩,⟨(R u30 Z1109 30),(R Z4940 u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1886,Z5494,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6420,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z401,(R Z4146 u78 78),(R Z7572 u88 88),Z401⟩,⟨(R u30 Z1308 30),(R (R Z5080 u78 78) u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2058,Z5761,Z2058,Z2058⟩,⟨Z2867,Z6658,Z2867,Z2867⟩⟩,⟨⟨Z593,Z4480,Z593,Z593⟩,⟨Z1504,(R (R Z5177 u78 78) u127 127),Z1504,Z1504⟩,⟨(R u107 Z2230 107),Z6048,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3235 u64 64),Z6858,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,Z7163,(R u65 Z126 65)⟩,⟨Z936,Z4827,Z936,Z936⟩,⟨Z1769,(R Z5373 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2491 49),(R Z6274 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z7401 u92 92),(R Z299 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4987 u56 56),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1950,(R Z5616 u127 127),Z1950,Z1950⟩,⟨(R u124 Z2668 124),(R (R Z6456 u88 88) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z472,(R Z4192 u84 84),(R (R Z7644 u88 88) u92 92),Z472⟩,⟨Z1341,(R (R Z5101 u78 78) u127 127),Z1341,Z1341⟩,⟨Z2088,(R Z5798 u56 56),Z2088,Z2088⟩,⟨(R u113 Z2924 113),(R Z6732 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4537 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1527 30),(R (R Z5207 u84 84) u127 127),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2251 43),Z6084,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R (R Z6922 u16 16) u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z6977 u88 88),(R u65 Z23 65)⟩,⟨Z756,(R Z4608 u56 56),Z756,Z756⟩,⟨(R u23 Z1581 23),(R Z5267 u127 127),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2315 109),(R Z6130 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3670,(R Z7238 u92 92),(R Z188 u84 84)⟩,⟨Z1001,Z4870,Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R (R Z5407 u84 84) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6332,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4012,(R Z7449 u92 92),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),Z5031,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1988,(R Z5679 u127 127),Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R Z6538 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,(R Z4276 u84 84),(R Z7680 u88 88),Z512⟩,⟨Z1386,(R Z5138 u78 78),Z1386,Z1386⟩,⟨Z2155,Z5974,Z2155,Z2155⟩,⟨(R u43 Z3011 43),Z6789,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7062 u16 16),(R u1 Z40 1)⟩,⟨Z823,(R Z4747 u56 56),Z823,Z823⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5303 u56 56),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6184,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R Z7312 u16 16),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),(R (R Z4917 u56 56) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1867,(R Z5460 u56 56),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6384,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4100,(R Z7507 u88 88),(R Z379 u16 16)⟩,⟨Z1281,(R Z5065 u78 78),Z1281,Z1281⟩,⟨Z2032,(R Z5716 u127 127),Z2032,Z2032⟩,⟨(R u23 Z2802 23),Z6610,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z558 107),Z4450,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R Z5159 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z6016,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6827 u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3557,(R Z7114 u88 88),Z87⟩,⟨Z904,Z4772,Z904,Z904⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5356 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z273,Z3811,(R (R Z7343 u16 16) u92 92),Z273⟩,⟨(R u30 Z1113 30),(R Z4946 u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1890,Z5593,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4151 u78 78),Z7585,(R Z405 u88 88)⟩,⟨(R u30 Z1312 30),(R (R (R Z5084 u56 56) u78 78) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2067,(R Z5767 u127 127),Z2067,Z2067⟩,⟨Z2872,Z6676,Z2872,Z2872⟩⟩,⟨⟨Z609,(R Z4497 u56 56),Z609,Z609⟩,⟨Z1509,(R (R Z5183 u56 56) u78 78),Z1509,Z1509⟩,⟨(R u107 Z2235 107),(R Z6056 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6871,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R Z7174 u16 16),Z139⟩,⟨(R (R Z983 u84 84) u87 87),Z4838,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1774,(R Z5377 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z6284 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3881,(R Z7411 u88 88),(R u23 Z308 23)⟩,⟨(R u23 Z1152 23),(R Z4998 u56 56),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1962,(R Z5642 u127 127),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6468 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z480,Z4206,(R (R Z7650 u88 88) u92 92),Z480⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5118 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2092,(R Z5828 u56 56),Z2092,Z2092⟩,⟨(R u113 Z2937 113),Z6742,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5216,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u107 Z2272 107),Z6092,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,Z6932,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7023,(R u65 Z27 65)⟩,⟨Z774,(R Z4648 u127 127),Z774,Z774⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3683,(R Z7293 u16 16),(R Z192 u84 84)⟩,⟨Z1005,(R Z4904 u78 78),Z1005,Z1005⟩,⟨Z1837,Z5431,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6340,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,(R Z4036 u56 56),Z7464,Z357⟩,⟨(R u23 Z1204 23),(R Z5043 u56 56),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1992,Z5693,Z1992,Z1992⟩,⟨Z2772,(R Z6546 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4312 u84 84) u127 127),(R Z7756 u92 92),(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),(R Z5142 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2176,(R Z5982 u88 88),Z2176,Z2176⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6801,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7070 u88 88),(R u1 Z44 1)⟩,⟨(R Z827 u78 78),(R Z4755 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5321 u84 84),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2336 45),(R Z6194 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3762,(R (R Z7322 u16 16) u92 92),Z244⟩,⟨Z1096,Z4924,Z1096,Z1096⟩,⟨Z1876,Z5467,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z384,(R Z4124 u78 78),Z7519,Z384⟩,⟨Z1287,(R (R Z5069 u56 56) u78 78),Z1287,Z1287⟩,⟨Z2047,(R Z5743 u56 56),Z2047,Z2047⟩,⟨Z2816,Z6620,Z2816,Z2816⟩⟩,⟨⟨Z579,(R Z4456 u56 56),Z579,Z579⟩,⟨(R Z1436 u60 60),(R Z5165 u78 78),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2222 43),Z6032,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6841 u92 92),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R Z7132 u92 92),(R u1 Z92 1)⟩,⟨Z908,(R Z4790 u84 84),Z908,Z908⟩,⟨Z1731,(R (R Z5362 u84 84) u127 127),Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R Z6246 u16 16) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z285,Z3823,(R (R Z7359 u16 16) u92 92),Z285⟩,⟨Z1128,Z4956,Z1128,Z1128⟩,⟨(R u109 Z1918 109),Z5603,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u78 78),Z7609,(R u65 Z437 65)⟩,⟨(R u30 Z1318 30),(R Z5091 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2079,(R Z5773 u127 127),Z2079,Z2079⟩,⟨(R u128 Z2880 128),Z6694,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4512 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1515 u94 94),(R Z5196 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6064 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R Z7182 u16 16),Z160⟩,⟨(R Z988 u87 87),Z4849,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,(R Z5383 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6298,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3885,Z7419,Z328⟩,⟨(R u23 Z1156 23),Z5007,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1969,Z5653,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z6478 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z4216,(R Z7663 u88 88),Z489⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5122 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2096,(R Z5856 u127 127),Z2096,Z2096⟩,⟨(R u62 Z2963 62),Z6758,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u30 Z688 30),Z4564,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1536 30),Z5237,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6106 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3395,Z6956,(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R Z4574 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,Z5252,Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z6116,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z172,Z3637,(R Z7205 u92 92),Z172⟩,⟨Z994,Z4859,Z994,Z994⟩,⟨Z1784,(R (R Z5393 u56 56) u84 84),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6312 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z341,(R Z3980 u78 78),(R Z7429 u88 88),Z341⟩,⟨(R u23 Z1161 23),Z5014,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1980,Z5664,Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R Z6488 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,(R Z4237 u56 56),(R Z7671 u88 88),Z505⟩,⟨Z1365,(R Z5129 u78 78),Z1365,Z1365⟩,⟨Z2102,Z5956,Z2102,Z2102⟩,⟨Z2982,(R Z6774 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7043 u92 92),(R u65 Z32 65)⟩,⟨Z810,(R Z4708 u127 127),Z810,Z810⟩,⟨(R u23 Z1590 23),Z5280,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2325 109),Z6158,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R Z7301 u16 16),(R u1 Z206 1)⟩,⟨Z1042,(R Z4910 u78 78),Z1042,Z1042⟩,⟨Z1853,(R Z5439 u56 56),Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6358,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,(R Z4060 u84 84),Z7479,Z366⟩,⟨Z1218,(R (R Z5057 u78 78) u84 84),Z1218,Z1218⟩,⟨Z2000,(R (R Z5704 u56 56) u127 127),Z2000,Z2000⟩,⟨(R Z2782 u126 126),(R Z6556 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4332,Z7803,(R u107 Z545 107)⟩,⟨Z1414,(R Z5149 u78 78),Z1414,Z1414⟩,⟨Z2201,Z5998,Z2201,Z2201⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6813,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7091,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1636 30),(R Z5344 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2357 109),Z6210,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z262,Z3769,(R (R Z7332 u16 16) u88 88),Z262⟩,⟨(R u30 Z1104 30),(R Z4933 u56 56),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1882,Z5482,Z1882,Z1882⟩,⟨(R u49 Z2587 49),Z6406,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z394,(R Z4140 u78 78),Z7552,Z394⟩,⟨Z1305,(R (R Z5077 u78 78) u84 84),Z1305,Z1305⟩,⟨Z2053,Z5756,Z2053,Z2053⟩,⟨(R (R Z2837 u87 87) u127 127),Z6644,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4474,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1471 30),(R Z5172 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2227 107),Z6042,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z6846 u92 92),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,Z7155,(R u65 Z117 65)⟩,⟨(R Z932 u84 84),(R (R Z4795 u56 56) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R Z5368 u84 84),Z1755,Z1755⟩,⟨(R u128 Z2481 128),(R Z6266 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z7392 u16 16),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),Z4981,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1939,Z5611,Z1939,Z1939⟩,⟨(R u124 Z2662 124),(R Z6450 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,(R (R Z4174 u56 56) u78 78),(R (R Z7633 u88 88) u92 92),Z459⟩,⟨(R u30 Z1324 30),(R Z5096 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2085,(R Z5782 u127 127),Z2085,Z2085⟩,⟨(R u49 Z2908 49),(R Z6721 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 Z627 45),Z4520,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z5202 u84 84),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u43 Z2246 43),Z6078,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R Z6918 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z6972 u88 88) u92 92),(R u65 Z20 65)⟩,⟨Z752,Z4592,Z752,Z752⟩,⟨(R u23 Z1577 23),Z5258,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2312 45),(R Z6124 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z180,Z3653,(R Z7227 u88 88),Z180⟩,⟨Z998,Z4863,Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R Z5402 u84 84) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z6326,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4004,Z7442,(R Z349 u87 87)⟩,⟨(R u23 Z1165 23),(R Z5020 u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1985,(R Z5668 u56 56),Z1985,Z1985⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨Z509,(R Z4264 u84 84),(R Z7676 u88 88),Z509⟩,⟨Z1382,(R Z5133 u78 78),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5966 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2992,(R Z6783 u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R (R Z7056 u16 16) u88 88),(R u1 Z37 1)⟩,⟨Z820,(R Z4735 u84 84),Z820,Z820⟩,⟨Z1601,Z5298,Z1601,Z1601⟩,⟨Z2329,Z6174,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7307 u16 16),(R u65 Z226 65)⟩,⟨Z1088,(R Z4914 u78 78),Z1088,Z1088⟩,⟨Z1862,Z5446,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6374,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4082,(R (R Z7502 u88 88) u92 92),(R Z375 u16 16)⟩,⟨Z1276,(R Z5062 u78 78),Z1276,Z1276⟩,⟨Z2020,Z5711,Z2020,Z2020⟩,⟨(R Z2786 u126 126),(R Z6564 u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4434,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,(R (R Z5153 u56 56) u78 78),Z1419,Z1419⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6823 u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,(R Z7110 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4764 u56 56) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R (R Z5351 u84 84) u127 127),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6222,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z270,Z3795,(R (R Z7338 u16 16) u88 88),Z270⟩,⟨(R u30 Z1110 30),(R Z4941 u84 84),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1887,(R Z5495 u56 56),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6422,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4148 u78 78),(R Z7573 u88 88),(R Z402 u88 88)⟩,⟨Z1309,(R (R Z5081 u78 78) u84 84),Z1309,Z1309⟩,⟨Z2060,Z5762,Z2060,Z2060⟩,⟨(R u128 Z2868 128),Z6662,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z596,Z4484,Z596,Z596⟩,⟨Z1505,(R Z5178 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z6050,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3236 u64 64),Z6863,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,Z7164,(R u65 Z127 65)⟩,⟨(R u23 Z941 23),Z4828,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1770,(R Z5374 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z6276 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3874,Z7403,Z300⟩,⟨(R u23 Z1149 23),(R Z4990 u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1955,(R Z5634 u56 56),Z1955,Z1955⟩,⟨(R u124 Z2671 124),(R Z6462 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z475,Z4196,(R (R Z7646 u88 88) u92 92),Z475⟩,⟨Z1342,(R Z5115 u78 78),Z1342,Z1342⟩,⟨Z2089,(R Z5807 u56 56),Z2089,Z2089⟩,⟨(R u113 Z2928 113),(R Z6736 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4540 u56 56),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z5209,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u107 Z2269 107),Z6086,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3351,(R Z6926 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z6978 u88 88),(R u65 Z24 65)⟩,⟨Z758,(R Z4620 u127 127),Z758,Z758⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R Z6132 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3672,(R Z7255 u92 92),Z189⟩,⟨Z1002,(R Z4890 u56 56),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R (R Z5408 u56 56) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6334,Z2522,Z2522⟩⟩,⟨⟨Z353,Z4016,(R Z7450 u92 92),Z353⟩,⟨(R u23 Z1173 23),(R Z5032 u56 56),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1989,(R Z5683 u56 56),Z1989,Z1989⟩,⟨Z2763,(R Z6540 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u43 Z516 43),(R Z4292 u84 84),(R Z7682 u88 88),(R u43 Z516 43)⟩,⟨Z1397,(R Z5139 u78 78),Z1397,Z1397⟩,⟨Z2170,Z5976,Z2170,Z2170⟩,⟨(R u43 Z3016 43),(R Z6794 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7063 u16 16),(R u1 Z41 1)⟩,⟨(R Z824 u78 78),(R Z4751 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1621 u127 127),(R Z5306 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2333 45),(R Z6186 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R Z7315 u16 16),(R u65 Z233 65)⟩,⟨Z1093,(R (R Z4920 u78 78) u127 127),Z1093,Z1093⟩,⟨Z1870,Z5464,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z4104,(R Z7508 u88 88),Z380⟩,⟨Z1283,(R Z5066 u78 78),Z1283,Z1283⟩,⟨Z2043,(R Z5728 u56 56),Z2043,Z2043⟩,⟨Z2804,Z6612,Z2804,Z2804⟩⟩,⟨⟨Z559,Z4452,Z559,Z559⟩,⟨Z1430,(R Z5160 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2214 43),Z6018,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),(R Z6829 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z88,Z3559,(R Z7115 u88 88),Z88⟩,⟨Z905,Z4774,Z905,Z905⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z276,Z3813,(R Z7350 u16 16),Z276⟩,⟨Z1114,(R Z4947 u84 84),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z5594 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u78 78),Z7586,(R u1 Z414 1)⟩,⟨(R u30 Z1313 30),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2076,Z5768,Z2076,Z2076⟩,⟨(R u128 Z2874 128),Z6678,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4498 u56 56),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1510,(R (R Z5186 u78 78) u127 127),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z6058,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6872,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R (R Z7176 u16 16) u88 88),Z141⟩,⟨(R (R Z984 u84 84) u87 87),Z4839,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1775,(R (R Z5378 u56 56) u84 84),Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R Z6286 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3882,(R Z7413 u92 92),Z309⟩,⟨(R u23 Z1153 23),(R Z5001 u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1965,(R Z5643 u56 56),Z1965,Z1965⟩,⟨(R u49 Z2687 49),(R Z6470 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z484,Z4208,(R Z7660 u88 88),Z484⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5119 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2093,(R Z5842 u127 127),Z2093,Z2093⟩,⟨Z2942,Z6745,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),Z4558,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1533 30),(R Z5218 u56 56),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2273 107),Z6094,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3361,Z6933,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,Z7024,(R u65 Z28 65)⟩,⟨Z775,(R Z4660 u56 56),Z775,Z775⟩,⟨(R u23 Z1586 23),Z5272,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2321 109),Z6150,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3684,(R Z7294 u16 16),(R Z193 u84 84)⟩,⟨Z1006,(R (R Z4905 u78 78) u84 84),Z1006,Z1006⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z359,(R Z4048 u127 127),Z7470,Z359⟩,⟨(R u23 Z1206 23),(R Z5046 u127 127),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1993,(R Z5694 u56 56),Z1993,Z1993⟩,⟨Z2773,(R Z6548 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z528 43),Z4328,(R Z7757 u92 92),(R u43 Z528 43)⟩,⟨(R Z1408 u92 92),(R Z5143 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2177,(R Z5984 u88 88),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6806 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7074,(R u1 Z45 1)⟩,⟨Z828,(R Z4756 u78 78),Z828,Z828⟩,⟨Z1625,(R (R Z5323 u56 56) u84 84),Z1625,Z1625⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6196 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z247,Z3763,(R Z7326 u16 16),Z247⟩,⟨(R u30 Z1097 30),Z4925,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1877,Z5468,Z1877,Z1877⟩,⟨Z2574,Z6394,Z2574,Z2574⟩⟩,⟨⟨Z386,(R (R Z4126 u78 78) u84 84),(R Z7525 u92 92),Z386⟩,⟨Z1292,(R (R Z5072 u78 78) u127 127),Z1292,Z1292⟩,⟨Z2048,(R Z5746 u127 127),Z2048,Z2048⟩,⟨Z2819,Z6624,Z2819,Z2819⟩⟩,⟨⟨(R Z586 u16 16),(R Z4466 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1439 u60 60),(R Z5166 u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2223 43),Z6034,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z6842 u92 92),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R Z7134 u92 92),(R u1 Z99 1)⟩,⟨Z926,(R Z4791 u84 84),Z926,Z926⟩,⟨Z1742,(R Z5363 u84 84),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R (R Z6248 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3830,(R (R Z7360 u16 16) u92 92),Z286⟩,⟨Z1131,Z4960,Z1131,Z1131⟩,⟨(R u109 Z1924 109),(R Z5604 u56 56),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6438,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4166 u78 78),Z7612,(R u65 Z440 65)⟩,⟨(R u30 Z1319 30),(R Z5092 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2080,Z5774,Z2080,Z2080⟩,⟨(R u128 Z2883 128),Z6696,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4513,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1516 u94 94),(R Z5197 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z6070,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,(R Z6889 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3619,(R Z7186 u16 16),Z161⟩,⟨Z990,Z4851,Z990,Z990⟩,⟨Z1779,(R Z5384 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z6300,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z330,Z3886,(R (R Z7424 u88 88) u92 92),Z330⟩,⟨(R u23 Z1157 23),(R Z5008 u56 56),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1970,Z5657,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z6480 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z495,Z4220,(R Z7664 u88 88),Z495⟩,⟨Z1360,(R (R Z5123 u56 56) u78 78),Z1360,Z1360⟩,⟨Z2097,(R (R Z5859 u56 56) u127 127),Z2097,Z2097⟩,⟨(R u62 Z2965 62),(R Z6764 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z693 u16 16),Z4566,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5242,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u107 Z2277 107),(R Z6108 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3376,Z6940,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35749 ok35749)
