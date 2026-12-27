import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s29862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 864783491727163420) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1004403883113906214) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 11007164452) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001325703) (lf 89620398440472) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468623) (lf 8265006123018195828766) (lf 16040468623) (lf 16040468623)) (node (lf 16174948559) (lf 765699906710355976) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695761) (lf 16375873652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936845490254889100) (lf 1135014319756378152) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 134702859460773) (lf 9371846808334429126708) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564270233) (lf 6493992581253686394892) (lf 14564270233) (lf 14564270233)) (node (lf 15638143161) (lf 1044938478783889446) (lf 15638143161) (lf 15638143161))) (node (node (lf 2080612379) (lf 1143997876691763224) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 1004400582565707784) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 103364831641620) (lf 942183) (lf 942183)) (node (lf 3293455) (lf 8707746006181656166450) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 900825483422728220) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 950363986925699122) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 936842191719497770) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 92369915805724) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 8855392005370522796062) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 90169080578056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 9002776810074652622884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544570687510) (lf 7822320312737077985344) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810587) (lf 8707628891700623392780) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 936852087995236394) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 122608164110348) (lf 175926223028272) (lf 175926223028272)) (node (lf 1597603) (lf 846770198366470164) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 8781695115361749106744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 1135020364117164060) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094292082700) (lf 127557510332520) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1135039063399416036) (lf 882803394237464626) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171595) (lf 131952334995484) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 7379562412976084877352) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 936852085713534984) (lf 974871) (lf 974871)) (node (lf 13724936101521842143284) (lf 7010591500505180471332) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 954862087250813060) (lf 954876383787122766) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973658265) (lf 9371954901322555981888) (lf 101716973658265) (lf 101716973658265)) (node (lf 761941) (lf 855787292689154060) (lf 761941) (lf 761941)) (node (lf 1139548161054703836) (lf 9002812845468741419056) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123708011454623) (lf 8855301930079440338968) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194036617376) (lf 950367283447365652) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413)) (node (lf 3309873) (lf 1071984267280367720) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 7315218469) (lf 7822176178857304195102) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 16376389748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 129754989854828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587983) (lf 1008895937332641822) (lf 11879587983) (lf 11879587983)) (node (lf 11363446580124630417428) (lf 8855446054063609479208) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002143725928598) (lf 738678309214519308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 1144037461594194016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16845889707) (lf 9372081009808703979598) (lf 16845889707) (lf 16845889707)) (node (lf 2089183) (lf 738678309348737038) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 12617908272) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 9298167903037351002136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 1004403882979688484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8781713109969049321492) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 134156257230956) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1008898681950502940) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135164195684672269221896) (lf 14966636582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 828753601639153702) (lf 15638241481) (lf 15638241481))) (node (node (lf 92919001325701) (lf 864780748853870616) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819193999) (lf 7600959365160463040542) (lf 12819193999) (lf 12819193999)) (node (lf 16175079633) (lf 103364831543304) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 846768000416923684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 82814444134824463330082835) (lf 864790088998453300) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 9298086853637220974644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 7010501415318493364236) (lf 1007709) (lf 1007709)) (node (lf 1108019664322756792) (lf 129753513033766) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2080595979) (lf 7379409281792660979736) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 1044951121154342920) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1098966279941685268) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 8781713126461723738162) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 1080969471201902620) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 14161428530) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 11409817642) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263563) (lf 98960543219740) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446953) (lf 9298167906335885885470) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 846773497975144484) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 1080971125838446656) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 6789194529629104635916) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 12617859114) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777367054) (lf 7084360455804573614104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691421873) (lf 14966423564) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852597349) (lf 6789194534027151147028) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 134152767569976) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 1135023662652096540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028331806735) (lf 1728700) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554573168868) (lf 1098976176351641650) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1302671) (lf 138546787147804) (lf 1302671) (lf 1302671)) (node (lf 1089970077883973778) (lf 8855301938875533361192) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777863) (lf 129751499767816) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 101166076067876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253975) (lf 1144027568137027662) (lf 253975) (lf 253975)) (node (lf 12953526441) (lf 8265069196502723313736) (lf 12953526441) (lf 12953526441)) (node (lf 761885) (lf 1062952875548573708) (lf 761885) (lf 761885)) (node (lf 9335178535360133824700) (lf 7674674293757002055728) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075617) (lf 8265042148516679974936) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 14966489108) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 15839232108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 7315267597) (lf 9371702681051725103134) (lf 7315267597) (lf 7315267597)) (node (lf 7583965263) (lf 6272523563778688778248) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 12751994942) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879424137) (lf 1080950779504255006) (lf 11879424137) (lf 11879424137)) (node (lf 134702591025331) (lf 9372080988917983051816) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 801728703997820940) (lf 5973385241) (lf 5973385241)) (node (lf 1040503) (lf 129753378816036) (lf 1040503) (lf 1040503))) (node (node (lf 101715094462613) (lf 1144046259834699888) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004373065187482) (lf 9298239993616737894484) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163))) (node (node (lf 1026913085091496068) (lf 9372080980121890029592) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 950367284521107492) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 134150351650836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 864790088797028380) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 14161362986) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 1062940782262845478) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261243017) (lf 1008895936929988632) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583335) (lf 9298059819944828796958) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 1098966279136378888) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 91270471270436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1135006070465789987) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9371900851529957670964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007691) (lf 90169349013516) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 8707655929791062081578) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269907) (lf 8855148807692109463576) (lf 1269907) (lf 1269907)) (node (lf 2089151) (lf 950340894631034892) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 1098981675520393272) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 954873077803057180) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 950367285863284792) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 882802294725836848) (lf 8389533805) (lf 8389533805))) (node (node (lf 237581) (lf 109962102112284) (lf 237581) (lf 237581)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 6567833598545164107784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 9002803831672416895012) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 9298086860234290741312) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 96766418878476) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 9003074050948594499626) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104910) (lf 8264952076524132401176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171377) (lf 1004399483456716814) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 8781442893991406600212) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1062957276816310340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1098994320709419076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1044936279357980728) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892837519) (lf 756694358199435294) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864371) (lf 8265042157312772997160) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635)) (node (lf 16980549813) (lf 1062952877159186468) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546515) (lf 1080980471888609364) (lf 10671546515) (lf 10671546515)) (node (lf 12819341491) (lf 9298113886230101524552) (lf 12819341491) (lf 12819341491)) (node (lf 16980353237) (lf 8707718963693170966540) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 9002839867066505691184) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352291) (lf 7822347312344609701912) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 14966816928) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8707718968091217477652) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 114362363281476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098481635332) (lf 3359103) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243179) (lf 7822230222052832739358) (lf 12819243179) (lf 12819243179)) (node (lf 6510223433) (lf 76974940848136) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 13959954512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027202701) (lf 1144003926154002462) (lf 14027202701) (lf 14027202701)) (node (lf 134702322573461) (lf 8265006135112823734324) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 882793497290637324) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 846773498109362214) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 810731499300290584) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559221) (lf 9372026976508780085344) (lf 12953559221) (lf 12953559221)) (node (lf 123709890896033) (lf 1044938477173276686) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 134152230699056) (lf 3547567) (lf 3547567))) (node (node (lf 10847144904496058220550) (lf 900806791724777500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 1062972118612672548) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 801730904363253796) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 1008905279020367900) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 122608164405296) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 801734202898137130) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 1144003925751349272) (lf 2885804043) (lf 2885804043)) (node (lf 1071953479747289230) (lf 8855364983772758523934) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 846770199440212004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074131) (lf 900825489529700416) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228325399) (lf 9298239976024551850036) (lf 4228325399) (lf 4228325399)) (node (lf 1827037) (lf 6789167508031340363788) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 97867943788586) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654468628) (lf 7084306412609045069848) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356228145) (lf 1004399483322499084) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 9002749779680795328532) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 7674728341350577111096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1144024264971190300) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436383245) (lf 14966784056) (lf 5436383245) (lf 5436383245)) (node (lf 1024109) (lf 1098975076840013872) (lf 1024109) (lf 1024109))) (node (node (lf 1215988393071165446) (lf 116559171977244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460905) (lf 8264952085320225423400) (lf 12953460905) (lf 12953460905)) (node (lf 729111) (lf 96766150443016) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 8707664933691781955620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954846693886673028) (lf 1080973874818842696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638497305) (lf 9298113881832055013440) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 97865930522636) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527069) (lf 7674647272159237783600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677910169) (lf 7379562404179991855128) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 950349691261059092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906709733) (lf 846774596413046804) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 1071971073140834384) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 3288686629) (lf 6641584558137745408030) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297862) (lf 1099008065611399276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 104466222415934) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026924173) (lf 900827138461597726) (lf 14026924173) (lf 14026924173)) (node (lf 31339638464533) (lf 9298086847040151207976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826967) (lf 846758103201513484) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 8707718976887310499876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845873331) (lf 9372081006510169096264) (lf 16845873331) (lf 16845873331)) (node (lf 1040479) (lf 127552744914956) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678942) (lf 936852088397889584) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 8855392002071987912728) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1004396186398179364) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 9002947938064399990804) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 130855843250256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879637135) (lf 9371756724247253647390) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573321) (lf 8707529810309797806088) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 1071986464424575084) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14027202721) (lf 864783498371137576) (lf 14027202721) (lf 14027202721)) (node (lf 101716973625493) (lf 7822320306140008218676) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 1098966279404814348) (lf 15101272265) (lf 15101272265)) (node (lf 16577896633) (lf 8560118003799113007142) (lf 16577896633) (lf 16577896633))) (node (node (lf 7969822186296669536392) (lf 954846689523630104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551351550132) (lf 1004384089891045384) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714698912) (lf 765699907515662356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 101167015591986) (lf 3293449) (lf 3293449))) (node (node (lf 1035920284480454790) (lf 1080950779503951900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 11006631972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960214593576) (lf 882795697656070180) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 900812289282998300) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 116011094556710) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 765703206855852070) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268778629) (lf 107212584484888) (lf 10268778629) (lf 10268778629)) (node (lf 12819194023) (lf 8855301933377975222302) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353737) (lf 792721504474628104) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 6272640672762163413028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845490254889096) (lf 1144006675268616232) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 134702859460757) (lf 7822347327737772490804) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777817) (lf 6567779557548658819084) (lf 1777817) (lf 1777817)) (node (lf 135256306680024) (lf 12617826342) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1946378259) (lf 6198817661073102192664) (lf 1946378259) (lf 1946378259)) (node (lf 8523341855) (lf 950360685572194312) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 882793497827508244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 9002947954557074407474) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 927847081589604380) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 950367285460631602) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1044928582776586282) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 107213658325020) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 9298113863140357341214) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726246480931749908) (lf 6494001586253917896712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919390896) (lf 93469494558756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512781245633052694) (lf 8265042170506912530496) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827019) (lf 9002776796880513089548) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1044938479052324906) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 8855193843688383250456) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 1062972117002059788) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 8707628896098669903892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 8781713129760258621496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 1144027563506122780) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124504285802479628) (lf 129756533588076) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 131957302051044) (lf 936846589766008882) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892706443) (lf 131954482479132) (lf 13892706443) (lf 13892706443)) (node (lf 11289920812058490978322) (lf 7600923341861002149928) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038938879508502) (lf 1044938476770623496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549875) (lf 8560118002699601379364) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 9298239982621621616704) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 882808890453426188) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 97868346441776) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12953329817) (lf 9298023787849274884120) (lf 12953329817) (lf 12953329817)) (node (lf 869298094524989600) (lf 1062965520469164052) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676933) (lf 846777894947979284) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 15570796648) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 7315218445) (lf 8264898036627138740254) (lf 7315218445) (lf 7315218445)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 134153036365940) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071631) (lf 1008913529518686238) (lf 14027071631) (lf 14027071631)) (node (lf 103916265447603) (lf 9371954888128416448552) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 747685508469276684) (lf 1777753) (lf 1777753)) (node (lf 8523800691) (lf 8707908128071660404772) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560971784) (lf 1144037463741677664) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12013887643) (lf 8855446078252865290324) (lf 12013887643) (lf 12013887643)) (node (lf 1826975) (lf 747685508603494414) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 107763951239216) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 9371954879332323426328) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 116011094540324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 9003074038853966594068) (lf 16040911015) (lf 16040911015)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1080956277062172700) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 1004399485335765034) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241449) (lf 103365234393126) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342651529) (lf 878307490654584856) (lf 11342651529) (lf 11342651529)) (node (lf 16040583339) (lf 7822320294045380313118) (lf 16040583339) (lf 16040583339)) (node (lf 1080987069898670280) (lf 936836692550746120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 7674593222366639472676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 878307492533633076) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 8560027917512914272268) (lf 761883) (lf 761883)) (node (lf 135255501242552) (lf 6567833617236861780010) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10671579283) (lf 7600770210677578252312) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 1062965519663857672) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 10738630676) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 9003074055346641010738) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 1135012667535654940) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 14966734898) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 801737501433020464) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 107214463729692) (lf 106507) (lf 106507)) (node (lf 1369155863667154984) (lf 9371954882630858309662) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9003002018649834406084) (lf 6567806576947399835656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 7674638258362913259556) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1135012670153392192) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639465) (lf 7822347334334842257472) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 846773496364531724) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756268) (lf 8707718980185845383210) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282395) (lf 7379508360984463310872) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421857) (lf 122606285078542) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 846773496901402644) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 12752224318) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1144030862041055260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197523471) (lf 1827004) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 11946688562) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 138551552344092) (lf 13892837519) (lf 13892837519)) (node (lf 1482805) (lf 9298023796645367906344) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 134149546344456) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 882808892064038948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893331) (lf 1008922875703066708) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 8855365006862502707272) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 1071960074803331084) (lf 8389369885) (lf 8389369885)) (node (lf 1139544861982818492) (lf 8560118009296671146032) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1008911880453079192) (lf 8855337958876459368472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 122606553661476) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1062952876085444628) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 15973449838) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209159) (lf 3441021) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315169293) (lf 7084360459103108497438) (lf 7315169293) (lf 7315169293)) (node (lf 53331750412361) (lf 6567671468958578475016) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 1062957274937262148) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026907785) (lf 1080971123556745246) (lf 14026907785) (lf 14026907785)) (node (lf 103915996995749) (lf 7379562419573154644020) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288969) (lf 828750301762093068) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 130852890460196) (lf 974951) (lf 974951))) (node (node (lf 88520954912905) (lf 1144052856904466556) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065121946) (lf 9372026969911710318676) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1585320401457348696) (lf 846767998940528654) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326211) (lf 127555160834096) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 756691601501437980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181895) (lf 950373881590972452) (lf 5302181895) (lf 5302181895)) (node (lf 1908841) (lf 747687708834709540) (lf 1908841) (lf 1908841)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 900818886352863260) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 14966669354) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 1098969579281874982) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793297612932) (lf 1008913529116033048) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040386703) (lf 9371846796239801221150) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 10738532360) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 6494019616045590200356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 1135006070465912884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228325427) (lf 8855446060660679245876) (lf 4228325427) (lf 4228325427)) (node (lf 614427) (lf 91268860657676) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 9002803834970951778346) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269899) (lf 9297870665461944008728) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 122606285062156) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 6789140490831622602772) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 12617973816) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 1008916274136809500) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772246155) (lf 1044951124375568440) (lf 15772246155) (lf 15772246155)) (node (lf 8389533805) (lf 936845490254381104) (lf 8389533805) (lf 8389533805))) (node (node (lf 9463480452) (lf 109964249595932) (lf 9463480452) (lf 9463480452)) (node (lf 1581233) (lf 7084360464600666636328) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 846773496096096264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 96768029491236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 927851487487967304) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 9371873836529263165504) (lf 3825541145) (lf 3825541145)) (node (lf 2056347) (lf 6789203536828359393292) (lf 2056347) (lf 2056347)) (node (lf 1711436585663037532) (lf 129753781469226) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191210140627843072142) (lf 8855247886883911794712) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171361) (lf 116011094360078) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 9002803822876323872788) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 13154877508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 1342130965958639626) (lf 1135039055815114780) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 14161576004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 1062950677867495480) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9597722761) (lf 878300893987373086) (lf 9597722761) (lf 9597722761)) (node (lf 29140480991253) (lf 9298059825442386935848) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 6493920523659648335884) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 1071960076413943844) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 1135023665269669972) (lf 10671546503) (lf 10671546503)) (node (lf 12819341483) (lf 9371900862525073948744) (lf 12819341483) (lf 12819341483)) (node (lf 138553499295956) (lf 104463000387596) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544365527102) (lf 101166881374256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 116012436684880) (lf 5704851525) (lf 5704851525)) (node (lf 7449927751) (lf 104463537258516) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 129755526299716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879669903) (lf 8264952079822667284510) (lf 11879669903) (lf 11879669903)) (node (lf 7583965257) (lf 720654014831771656) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1062977066146562152) (lf 1974385) (lf 1974385))) (node (node (lf 11879587977) (lf 1144021518340046878) (lf 11879587977) (lf 11879587977)) (node (lf 103916265447589) (lf 8855301945472603127860) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564368585) (lf 936836692819181580) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 7674638259462424887334) (lf 17114783987) (lf 17114783987))) (node (node (lf 6789122479188201341064) (lf 864774695634042904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123837) (lf 9372081019704308629600) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764496) (lf 12617629710) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178761) (lf 846777896961245234) (lf 3178761) (lf 3178761))) (node (node (lf 11342766215) (lf 927828389891653660) (lf 11342766215) (lf 11342766215)) (node (lf 13490512007) (lf 1098994318561935396) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 828752502127525924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1080962874132037660) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 14966718512) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 828755800662409258) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 1144021517937393688) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731369614) (lf 9298086841542593069086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135043605) (lf 846766899026231304) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 7010528450110397169700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 7986470969) (lf 9372026952319524274228) (lf 7986470969) (lf 7986470969)) (node (lf 1810643) (lf 846770197829599244) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 8707691958588081111082) (lf 2072827) (lf 2072827))) (node (node (lf 1279072873654468620) (lf 7379454317788934766616) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 950357387305697292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9002947957855609290808) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 954876376337989660) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315529741) (lf 116011228954686) (lf 7315529741) (lf 7315529741)) (node (lf 139104396091627) (lf 11812470832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1216014781350232070) (lf 116561319460892) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 132504104607913) (lf 8855247895680004816936) (lf 132504104607913) (lf 132504104607913)) (node (lf 778263) (lf 8707664918298619166728) (lf 778263) (lf 778263)) (node (lf 13724936101522781798452) (lf 9002812838871671652388) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 954862087250813074) (lf 1135017070347386952) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953443865) (lf 9371900858127027437632) (lf 35737953443865) (lf 35737953443865)) (node (lf 794717) (lf 8707691942095406694412) (lf 794717) (lf 794717)) (node (lf 139104664527037) (lf 8560090987698906873904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863954585) (lf 7600923333064909127704) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305118384) (lf 950350790772703252) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 7674647256766074994708) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1098992670905106512) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 3288686605) (lf 7084306415907579953182) (lf 3288686605) (lf 3288686605)) (node (lf 8191291231262545068174) (lf 15839420524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 107764757299268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805698697) (lf 927848736225869854) (lf 10805698697) (lf 10805698697)) (node (lf 64325255864357) (lf 8265096200508301541416) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 8707529812508821061644) (lf 2023623) (lf 2023623)) (node (lf 139104664461493) (lf 104464611000356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428896601853558792) (lf 1080987066810892384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12684976283) (lf 8265096221399022469198) (lf 12684976283) (lf 12684976283)) (node (lf 778271) (lf 129751768203276) (lf 778271) (lf 778271)) (node (lf 1148555360443547838) (lf 1044938479454978096) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1466531) (lf 9298113859841822457880) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 1004399484933111844) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 114359142055956) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 134154378182736) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10268778631) (lf 3506559) (lf 10268778631) (lf 10268778631)) (node (lf 16040468647) (lf 7379562407478526738462) (lf 16040468647) (lf 16040468647)) (node (lf 14027448521) (lf 81372987424776) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 1099008062188847212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 792721504878035080) (lf 878307491728326696) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 134702591025317) (lf 8265042163909842763828) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843417) (lf 10738565132) (lf 1843417) (lf 1843417)) (node (lf 16577798329) (lf 101166210285606) (lf 16577798329) (lf 16577798329))) (node (node (lf 7969822190145161576584) (lf 1008889885857382424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 950349690455752712) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 792721505279934484) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 1098981675117740082) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1134993975837704220) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 14966620196) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 936838893184614436) (lf 16175145191) (lf 16175145191)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 927833887449874460) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874249) (lf 1062965521677123622) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 792724804620124198) (lf 16175145189) (lf 16175145189))) (node (node (lf 11342520453) (lf 734173610880778264) (lf 11342520453) (lf 11342520453)) (node (lf 11476983951) (lf 9298023791147809767454) (lf 11476983951) (lf 11476983951)) (node (lf 15101206729) (lf 801728703729385480) (lf 15101206729) (lf 15101206729)) (node (lf 62129722499121) (lf 6494001601647080685604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936845490254872712) (lf 864790088797028387) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 6789140486433576091660) (lf 761939) (lf 761939)) (node (lf 135256306679992) (lf 8560226090190170095654) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1946378251) (lf 6641539518842936737816) (lf 1946378251) (lf 1946378251)) (node (lf 1581247) (lf 1004403881100640264) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1044923084413141012) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 8707908135768241799218) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 954868679756480540) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 1062965522482430002) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 98959536447516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 9371900839435329765406) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771141) (lf 846767998537875464) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367650955440) (lf 6567833613938326896676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980732527781374738436) (lf 1008913531800387648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544570589206) (lf 8855337980866691924032) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1062952877561839658) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 9297915701458217795608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926222979120) (lf 1098994316951322636) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 93468420816916) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 9003074058645175894072) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 1008922871206674460) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285399777292) (lf 130856045215854) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 138554573168874) (lf 1044932980823097394) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10671480967) (lf 138546786885660) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 7822284270745919422504) (lf 12148170899) (lf 12148170899)) (node (lf 1777875) (lf 12617580552) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 1080977173353726030) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 9372026958916594040896) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 936852085981970444) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 846777896827027504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15100813465) (lf 9371810764144247308312) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 1062972117538930708) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 8707691946493453205524) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 1071986466303623276) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 3288637453) (lf 8855193846986918133790) (lf 3288637453) (lf 3288637453)) (node (lf 5436465225) (lf 720652915320127496) (lf 5436465225) (lf 5436465225)) (node (lf 16175194319) (lf 1540256) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202703) (lf 1080950779503992862) (lf 14027202703) (lf 14027202703)) (node (lf 101716973740197) (lf 9298239969427482083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288981) (lf 765699906978791436) (lf 6510288981) (lf 6510288981)) (node (lf 974963) (lf 127554355527716) (lf 974963) (lf 974963))) (node (node (lf 88520954929301) (lf 1135039060579942512) (lf 88520954929301) (lf 88520954929301)) (node (lf 855787295240175770) (lf 9298167936022699835476) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 765699907113009166) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8560226095687728234544) (lf 3285391) (lf 3285391))) (node (node (lf 810740302977712260) (lf 9298239960631389061144) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026937276495052932) (lf 122608164306980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1134999473395925020) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 122608164356138) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145161) (lf 936839992696242214) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490135177) (lf 900827138058944536) (lf 13490135177) (lf 13490135177)) (node (lf 16040419471) (lf 8265042151815214858270) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 1044923083607834632) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 8560036937906308562980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 8855392017465150701620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007699) (lf 8707601870102859120652) (lf 1007699) (lf 1007699)) (node (lf 134155989614776) (lf 6789194546121779052586) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671579275) (lf 7822131139562495524888) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 14966390792) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 6272631656766815633428) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 129754318340146) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 1144019866924613660) (lf 101716705222823) (lf 101716705222823)) (node (lf 647243) (lf 116011094704184) (lf 647243) (lf 647243)) (node (lf 8389501035) (lf 828759099197292592) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946263557) (lf 105564055535644) (lf 1946263557) (lf 1946263557)) (node (lf 12953460905) (lf 9298239963929923944478) (lf 12953460905) (lf 12953460905)) (node (lf 8117540287063797563540) (lf 846770197561163784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 8560081973902582349860) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 1135014321366990912) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 8265069192104676802624) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 8707655913298387664908) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756252) (lf 107763548586026) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191075032088930599054) (lf 7600869289869380583448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691389089) (lf 1004392886386851854) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 8560081965106489327636) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 936856487249707076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123400) (lf 1080987063388209180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465414) (lf 14966833214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574827) (lf 103366442352696) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695887) (lf 139648916504604) (lf 1695887) (lf 1695887)) (node (lf 31339638579237) (lf 9371810772940340330536) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777815) (lf 720657313635139596) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 936852087592583204) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 8265096218100487585864) (lf 12416524441) (lf 12416524441)) (node (lf 15101305045) (lf 1098981672567603212) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 8707691961886615994416) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 9298059816646293913624) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 122607358967856) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1098981673104474132) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 16376103028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134925950983) (lf 3506557) (lf 40134925950983) (lf 40134925950983)) (node (lf 11068532859376584917004) (lf 7379508364282998194206) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 62127843434569) (lf 846753704886501384) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 1098986071956291652) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587981) (lf 1134996726899245086) (lf 11879587981) (lf 11879587981)) (node (lf 99517816152213) (lf 7600923348458071916596) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 103364831576076) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 134151425392676) (lf 2023667) (lf 2023667))) (node (node (lf 101715631349909) (lf 711652306021744664) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003272882405530) (lf 9372081013107238862932) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457348688) (lf 846773496498749454) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 9003074054247129382960) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 810734797835190300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1044951123033391140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 765702107344224292) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 927840484519739420) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 1004403883784994864) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 11141382182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 855780697633505422) (lf 7822347315643144585246) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 6567806592340562624548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 1144013272338382900) (lf 1220629) (lf 1220629)) (node (lf 3825623079) (lf 9298167918430513791028) (lf 3825623079) (lf 3825623079)) (node (lf 1007643) (lf 6494019602851450667020) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 96768432144426) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279038238836817932) (lf 9371657641756916432920) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 1004392886252634124) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 846766899831537684) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 8707718987882426777656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 1080973869248479260) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053955576127045770) (lf 1062965522885083192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 925805) (lf 1044931881311469616) (lf 925805) (lf 925805))) (node (node (lf 1171471) (lf 113254932439068) (lf 1171471) (lf 1171471)) (node (lf 16174817457) (lf 7379508369780556333096) (lf 16174817457) (lf 16174817457)) (node (lf 729159) (lf 7010555456314998652936) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 6789203550022498926628) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 8265096213702441074752) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 8707664920497642422284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105067245757) (lf 134151828045866) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140077751713934) (lf 9297969744653746339864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557105825) (lf 122608164126734) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564517) (lf 96766955749396) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1044949475376562256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 1400971) (lf 1144046255204073500) (lf 1400971) (lf 1400971)) (node (lf 131405666967751) (lf 13959323728) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666995278) (lf 1098979474886524984) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805698701) (lf 864780749256523806) (lf 10805698701) (lf 10805698701)) (node (lf 64324987412517) (lf 9371846801737359360040) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 6567707499954620760076) (lf 1827015) (lf 1827015)) (node (lf 16443547829) (lf 1098981674178215972) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 1135023667417153620) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685041835) (lf 8855446071655795523656) (lf 12685041835) (lf 12685041835)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 855787295105073200) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351843) (lf 9371873814539030609944) (lf 1351843) (lf 1351843)) (node (lf 6778593349) (lf 1826976) (lf 6778593349) (lf 6778593349)) (node (lf 7449927719) (lf 8707745989688981749780) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 127557308317776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468651) (lf 8855247890182446678046) (lf 16040468651) (lf 16040468651)) (node (lf 7584096337) (lf 720657313366704136) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 1099005863165591656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071625) (lf 810740302842593320) (lf 14027071625) (lf 14027071625)) (node (lf 103916265447573) (lf 9298023803242437673012) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777877) (lf 1044923083876270092) (lf 1777877) (lf 1777877)) (node (lf 17114783975) (lf 8560081975002093977638) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969714099905612644488) (lf 900803493189877784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 8302034753247350751392) (lf 738678309751390228) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 8707691962986127622194) (lf 3211529) (lf 3211529))) (node (node (lf 15503532199) (lf 954849988058529820) (lf 15503532199) (lf 15503532199)) (node (lf 15503843527) (lf 11006533668) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 103365100175396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539273)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 1135006070465789980) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 950360688390766642) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 103365502828586) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 89620801110044) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731336846) (lf 9371873817837565493278) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 8560027915313891016712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 8560054952304818077732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46731190542357) (lf 927848738507571264) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228276263) (lf 9372080995515052818484) (lf 4228276263) (lf 4228276263)) (node (lf 1810635) (lf 7010528436916257636364) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 101166478721066) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 7600815246673852039192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 950360685840629772) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 6494019607249497178132) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 114361557975096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1008919572671741980) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315431437) (lf 116011631607876) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091621) (lf 828760198708920370) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1216014782356905990) (lf 123156241842204) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16174686377) (lf 9297969753449839362088) (lf 16174686377) (lf 16174686377)) (node (lf 974919) (lf 101164197019656) (lf 974919) (lf 974919)) (node (lf 13724904574675183108148) (lf 97867541135396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230218758660702340) (lf 1144024267454660680) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703145) (lf 8855446067257749012544) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 9002839847275296391180) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 8707664940288851722288) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953329823) (lf 7822284261949826400280) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305118368) (lf 950360686377500692) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 8707664924895688933396) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 13960183888) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 7379454321087469649950) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125297806) (lf 15839518828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 114361827065936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879440521) (lf 954852741804097566) (lf 11879440521) (lf 11879440521)) (node (lf 64325255864341) (lf 9298113868637915480104) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 9002677717688710758412) (lf 1630359) (lf 1630359)) (node (lf 139104664330421) (lf 107763145932836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573011789929414664) (lf 1080987068958376032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819259563) (lf 8855392031758801862734) (lf 12819259563) (lf 12819259563)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423)) (node (lf 1148555359906676926) (lf 1062952877964492848) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 950357388916310052) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 8707908119275567382548) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520455) (lf 3539327) (lf 11342520455) (lf 11342520455)) (node (lf 12819243151) (lf 7600923336363444011038) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 738678308946083848) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 15839002732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936836692953890952) (lf 1008898686447255592) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 134702591025301) (lf 8855337974269622157364) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272217) (lf 6125057699778824273932) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 882808892198256678) (lf 16443580601) (lf 16443580601))) (node (node (lf 7969822190145161560200) (lf 1080947480969052184) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592287) (lf 1004392885984198664) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 801728704534691860) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 12617924658) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663461) (lf 1144001175226662940) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1004399485067329574) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1062939682751217700) (lf 132506789404873) (lf 132506789404873)) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 954855485616750620) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 14161330214) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 801732003874881574) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490004101) (lf 878288798956634136) (lf 13490004101) (lf 13490004101)) (node (lf 16040419495) (lf 9371810767442782191646) (lf 16040419495) (lf 16040419495)) (node (lf 16174948553) (lf 828750301493657608) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 6789149506826970382372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 8855364995867386429492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 846766899294666764) (lf 761931) (lf 761931)) (node (lf 135256306548920) (lf 114360350015526) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 2080595987) (lf 7084261376612771282968) (lf 2080595987) (lf 2080595987)) (node (lf 12953575583) (lf 116011094310920) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1062937482922655764) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 8781695112063214223410) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 1008911876090232860) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 1062972119552196658) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1098971778305130538) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 98966985670684) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 8855446048566051340318) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 6789194542823244169252) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83418980840614172431630340) (lf 1080969474624847936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 9298059838636526469184) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 6567833600744187363340) (lf 1826971) (lf 1826971)) (node (lf 68727732084845) (lf 1098981674580869162) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613777399822) (lf 9371702677753190219800) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421881) (lf 14161117196) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315726437) (lf 6567833605142233874452) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 129754720993336) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 1080980466318344220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 134154580099188) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1062947379332612146) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171591) (lf 138549404860444) (lf 1171591) (lf 1171591)) (node (lf 16308936883) (lf 8265006128515753967656) (lf 16308936883) (lf 16308936883)) (node (lf 1827033) (lf 114358336749576) (lf 1827033) (lf 1827033)) (node (lf 16443662517) (lf 9002839860469435924516) (lf 16443662517) (lf 16443662517))) (node (node (lf 204823) (lf 1135020368882270286) (lf 204823) (lf 204823)) (node (lf 106115288604825) (lf 9372081002112122585152) (lf 106115288604825) (lf 106115288604825)) (node (lf 1024093) (lf 1044938477039058956) (lf 1024093) (lf 1024093)) (node (lf 1139548160517701820) (lf 7010591507102250238000) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123708011454617) (lf 7822320290746845429784) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 14161182740) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9002839851673342902292) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 1099008064067895404) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267621) (lf 9297915704756752678942) (lf 7315267621) (lf 7315267621)) (node (lf 6510223439) (lf 6051162634893771505672) (lf 6510223439) (lf 6510223439)) (node (lf 17114718443) (lf 1098982773421408318) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805682313) (lf 1080953531370700830) (lf 10805682313) (lf 10805682313)) (node (lf 101716973740181) (lf 9372026945722454507560) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 792721504743063564) (lf 5973385289) (lf 5973385289)) (node (lf 8523800679) (lf 9003074047650059616292) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 1144046257687216240) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004373065187498) (lf 9371954912317672259668) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12986944728738600517712) (lf 792721504877281294) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 9002947953457562779696) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682362613922) (lf 9372026936926361485336) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 950363985986175012) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 130851816718356) (lf 15503777959) (lf 15503777959)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1144006672784883740) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1062972119015325738) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145129) (lf 1044926383753330726) (lf 16175145129) (lf 16175145129))) (node (node (lf 13490266249) (lf 927848735823216664) (lf 13490266249) (lf 13490266249)) (node (lf 12819161231) (lf 8855337962174994251806) (lf 12819161231) (lf 12819161231)) (node (lf 679955) (lf 1062937482117349384) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 8707610890496253411364) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 927848737702264884) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 9298113875234985246772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 679963) (lf 9002749775282748817420) (lf 679963) (lf 679963)) (node (lf 8523849851) (lf 846773498377797674) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302683) (lf 8264852997332330070040) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 1004380791624548364) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 134152364916786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 927851479636181020) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 950363987328352312) (lf 15772278987) (lf 15772278987)) (node (lf 7584194661) (lf 103365905481776) (lf 7584194661) (lf 7584194661))) (node (node (lf 106501) (lf 107215269134364) (lf 106501) (lf 106501)) (node (lf 1450153) (lf 9372026940224896368670) (lf 1450153) (lf 1450153)) (node (lf 9003002018649834406036) (lf 93467615510536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8707655926492527198244) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 1144019869408149568) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 8855365002464456196160) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 9002803818478277361676) (lf 2056395) (lf 2056395)) (node (lf 1711436586065690716) (lf 127554758180906) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140627843104918) (lf 7822230218754297856024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1004396184921784334) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 8707655917696434176020) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 1044942878306795588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 1135030259721961500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100948774286038799349235726) (lf 1062965523690389572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 936849888300892216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480967) (lf 139651063988252) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 7822320299542938452008) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728711) (lf 6051198665889813790732) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 1044938478649671716) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893319) (lf 1080980469741125716) (lf 10268893319) (lf 10268893319)) (node (lf 864792845361676440) (lf 8855392028460266979400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980386013) (lf 12617613324) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 8781478938181588418608) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 9371846792941266337816) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 14161510560) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 12617678868) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 129755123646526) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879669927) (lf 7600869293167915466782) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192783) (lf 8707493781512778776584) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 13154648132) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071629) (lf 1135014319085289502) (lf 14027071629) (lf 14027071629)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 855771899526365196) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 6789194543922755797030) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 756688302966538264) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372394033306) (lf 9298240000213807661152) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457315920) (lf 882808890587643918) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 129754184122416) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 864777994168942620) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 1062965521542905892) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040712) (lf 792723705108496420) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 954862082686615580) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 116011094638640) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 792727003643379754) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 1134996726496591896) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369638) (lf 8265069173412979130398) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 6789167521225479897124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944596496403) (lf 1144021519816441908) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228325415) (lf 9371954894725486215220) (lf 4228325415) (lf 4228325415)) (node (lf 104576584825608356753915930) (lf 6567806579146423091212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 8707664936990316838954) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 6641584554839210524696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1004396184787566604) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 104465953177656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 1135017065582231580) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315529797) (lf 14161477688) (lf 7315529797) (lf 7315529797)) (node (lf 8389501029) (lf 1062946279820984368) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789794823) (lf 113262784528412) (lf 43432789794823) (lf 43432789794823)) (node (lf 1974449) (lf 7822230227550390878248) (lf 1974449) (lf 1974449)) (node (lf 974937) (lf 8560081958509419560968) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 846774597486788644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810731505810817156) (lf 1008916280780783688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 8855392024062220468288) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 9002812825677532119052) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 6789203556619568693296) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805829785) (lf 9371756720948718764056) (lf 10805829785) (lf 10805829785)) (node (lf 106115288670369) (lf 14966439950) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 6789203541226405904404) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 1062963873886077008) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 1925291) (lf 1144052852273938460) (lf 1925291) (lf 1925291)) (node (lf 131405666967695) (lf 15571083368) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 12349341752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879440525) (lf 878307491057238046) (lf 11879440525) (lf 11879440525)) (node (lf 64324987412501) (lf 7822347321140702724136) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 6789068428839538032652) (lf 2023647) (lf 2023647)) (node (lf 16443416757) (lf 12617809956) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1144030864524427348) (lf 1253401) (lf 1253401)) (node (lf 12685041819) (lf 9371954905720602493000) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 114358605185036) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 882808892869345328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1004393987374891044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 129756331606096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083657170950) (lf 3441023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819243175) (lf 9297969747952281223198) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192777) (lf 6272559592575707807752) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 15570567272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202697) (lf 878300894658461736) (lf 14027202697) (lf 14027202697)) (node (lf 134702859493557) (lf 9371810779537410097204) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564368537) (lf 1062937482385784844) (lf 14564368537) (lf 14564368537)) (node (lf 16577896681) (lf 96768163708966) (lf 16577896681) (lf 16577896681))) (node (node (lf 7969822190145161576596) (lf 927825091356753944) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139101174472885) (lf 950340894362599432) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714764448) (lf 747685509006147604) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 9002839868166017318962) (lf 3227913) (lf 3227913))) (node (node (lf 15503515783) (lf 1008893184392282140) (lf 15503515783) (lf 15503515783)) (node (lf 13893165191) (lf 14161313828) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960348811304) (lf 855774099891798052) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 1144013269854748700) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769540) (lf 116011094655026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176328683662) (lf 8265096195010743402526) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762089264516544363790356) (lf 8707601867903835865096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 8707628904894762926116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46730922074117) (lf 954868685058244672) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228177943) (lf 7600959383852160712768) (lf 4228177943) (lf 4228177943)) (node (lf 2056413) (lf 8560054939110678544396) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 882808892466692138) (lf 2089211) (lf 2089211))) (node (node (lf 1279072873654419468) (lf 7822176175558769311768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 116011094343692) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 6789167512429386874900) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 8707908139066776682552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 1080977167783411740) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802479684) (lf 116012436914256) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1135039063399416036) (lf 103366039699506) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671480971) (lf 123158389325852) (lf 10671480971) (lf 10671480971)) (node (lf 16174817457) (lf 9371756729744811786280) (lf 16174817457) (lf 16174817457)) (node (lf 581655) (lf 882808890184990728) (lf 581655) (lf 581655)) (node (lf 112434676543674628493180980) (lf 846777896021721124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087049461892) (lf 1144024269602144328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 101164465455116) (lf 6510321693) (lf 6510321693)) (node (lf 139104127525053) (lf 8781451916583824146480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813471) (lf 8265006119719660945432) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305052832) (lf 116011094409236) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241445) (lf 9002812830075578630164) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 1062977068025610344) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 2885984269) (lf 7600815249972386922526) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125265038) (lf 16376291444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 127555966599272) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026924169) (lf 954870333990141982) (lf 14026924169) (lf 14026924169)) (node (lf 64324987297813) (lf 9371900844932887904296) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 81373255860236) (lf 2023575) (lf 2023575)) (node (lf 9298262528114529304756) (lf 8560226089090658467876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573028832560988180) (lf 1135030264486920288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819194011) (lf 8855446074954330406990) (lf 12819194011) (lf 12819194011)) (node (lf 1827023) (lf 8707529813608332689422) (lf 1827023) (lf 1827023)) (node (lf 1148553160883421374) (lf 1098981674983522352) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3557105701) (lf 8855446045267516456984) (lf 3557105701) (lf 3557105701)) (node (lf 954873085387358340) (lf 950360687451242532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 8781695095570539806740) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 130857722298476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004103) (lf 13086515228) (lf 13490004103) (lf 13490004103)) (node (lf 16040583345) (lf 7822284265248361283614) (lf 16040583345) (lf 16040583345)) (node (lf 15101206735) (lf 747685508200841224) (lf 15101206735) (lf 15101206735)) (node (lf 62129856716849) (lf 15973220462) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936845489046913160) (lf 1134999476013858856) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103915996881045) (lf 9298059832039456702516) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777865) (lf 6272631652368769122316) (lf 1777865) (lf 1777865)) (node (lf 16443449529) (lf 936852087726800934) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269787) (lf 1134990677302804504) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 1004399483054063624) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 828750302298963988) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 104465550524466) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174565) (lf 810740295393411100) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 950360687585460262) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 1071946882005975076) (lf 132506789404841) (lf 132506789404841)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p29862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f43879134a29b1e540cd514b8f3a20b44364ff99ff206928a4c51f0a420da2837c1a520de0e8a8a3d06d07411e5e434879703314516046900880f7020c03d8022a28712341e9849c8f9721cc3e5514187d2204e4398813098544fe28a90b2a27b157424184f90ae51f6e3ee87daa27721e4402c84f100944e636e85510e8944de08e815ea223156c1c19110a26b1d44861856a895f04cc257456789d611dc2b351338902117a898c70f2165442e1b9910aa25f046c0cc512d899a3fc2895c63b0e321d02894c5bf03cd41760cc905d10e13fc62b18ff0a2231c3c8888fe89fe30e1c7f851278aa212ba892c87310e242e2856c53f215943763e987d910e620b43d0882b21ba0692825c4912095448e8568145105e06943d4c7dd0f5144861ba8e64a23f023430a511d8a661d1288dc3210f9b217c3e651198a7e13b4856815f222f209c88ac85f0f1d444e37886ed0b4544461b390b2a21f21a4433872ea21b1c3c853510b8e361d12884c7d30fb221cc41687a110560694285856aa0e341c40d250a786fe429c85c506da0da21c2883c7d3073944162b1838f1fe143be2ac853f21dd416e1c7905aa19f433c3d05103808204dc880c01901651c7624a871d0d6543fe2dc86148f1312443c450fd90e61e847f950e18ac2438287dc491095d43e629e85550fa6208c43283a10ada1a1439750f78b72190287ac491095543ce416882aa1e3187c3489050a1df13b4864856aa1db051c0af50eb833243a683c878ca0c306040a2906103493fee7fd815e872b15841ca86630ebd439e0a983f309c1439638f8561072a1d6a871c54f0e8943861ca875ea1bf1e8443987d307411db62ec85b90ed9437625c856aa1b71b1436990d98cce19ac2d150d78d8e1b542d1465b8dde158436186cd0e2a196a86ac11d210b1234842465b8eb2195e32b865b0b45434e2aa8feb104621cc3d08fe8a1a3140c0bb508b8ab2422a867c87310454336370870aa11715ac41188730f4221c484550a18ab24282855c55d215506360c680bf0359423e274848d211d432e7f590c9873e431e415882d0fb142de29c90b6a18b13fc306870a877b0e141de50c3904643064398870a17f1c3c7f58823217b21cc43890b2a1771c3c85cc5590dd20dfc3a850b78242425285ac8231fd542ce2ac86e907061d42858c2570b4542be30686a4a15b13b42b550ab89ea15342bb50a98ea2429e4388873214b1f4c1cf50a38702156c850c53d20ca424c43384b710d220942b5509f8dd20dfc84950878aba421a84ec3ef084d426e4348866a13321ac40684a0a12f2044416886d0e591036206880b90161fbe43487ee901b217c4065095891a139425085f91fd5424e2ac870f20ca1d44848c86710d221d2847c4a102be423640588690f19422e0d284c10ea1422638f86ef0ac20e243ad508789f641da842c4a12107203442f8799033142062ec8758a0ff1cb42b59003a006219a83ec6b50e5941ee36186cd0b451e9e41687a6a0f321a43cb50778a9e15da83ac4df0e0d41ce1be8ff320e30e7c837c7a120db21cc3e9506b8e3e41a61c890678ac21bbc3ad50658e1e1cb2831c1811fe641860cc905f8f4241764398794a0b705347f84433886614d2324c55d0c91416637790578dae415627a87068f5f01cc2f3c7af10c21dca2f2c5e70bca1382032c1d70bce0192829c041016541462dc8642a09f1cec2e08646a09b137c0bc504b8a9a12ba824c4ff0c261c2239bc04101661cdc1bc50479fca02ca822c1db05d21abc16447e790421f9a821c73b06f108b611681f8a083043c81fc041026d40f61f980229fc70f1c24d83d690b7076c7f1476d8d221852032c06503f11c363b6885a8e0b1c14265870ca0771efc41ec85d107940e60c98191004540de1c283648ec31d84002503583220da23b1c76300091cde39f87371fc9215642a8863107540a681482aa90af075402382ff03d91f0e27984ae8f2721843e1477182c21da63b887928e971da442c47438e86147c3a543e587960f92422c06509c11f963f2884510ad40ce35487658fca1d9442b86bca063075402181e4a05f21843d7502d83aa012c2e581ea906f160c3b68836a05718843118534a0531ebc43087bca04f075435785c903da002c16450258e761902811c3cb0096172c1f050218796012c2e583e28f1313d425847698ed21e223dbc8610f6d407e31286428f8b218c3e247e390ba1f8a80ec1d50096172c0f446498a9a13c42ba46458c8a161c324501b83a201540f8501990e61e8280bc4c30f4a217c40a501580a217440f850138b46197432147f3909e1fca808c55d09f212142ba4c9d841207f464e500f8aba13ec2bb4fff8abe3ffa806c419081e1382805c7230e42168a214c18d0045108e21484c908454026280817a8bf320942fbc869101515f62fc857d0bed401e2a2849f032e4016406885f0f31400e43488249bf337e411b8e30900f338411b8ce68edf1dbc40344bb898212ec3a850018aba11e47ffc3ef08bd3ff638f875c9ff71e84439878a9ff31d441b3c7a7105a21ea0bec6290a6905ce0be84cd02e50d961b3853306c93fde2e7861d0ca93fd60a8818b03693fce2ad81811fdd3fc60c781ae9fdf0df47f44fed8cf619dc7df4feb8aaa139429c856a9fd305240d24fe789da159a7f2c09d014214d27f1c10f0591) (ReplayFast.packedGroup 6 0x1e9c0d4520589f615ca901c0cd08b948060668102a3ff199422e45f98bf212728fec53f0ad606044119019034547ee04784ff0c2647328fcc5f7104a15aa8fbc3d3093e10fc3fd880ea3eb127c2fb88250ad146ce2a083d32366127a3b7c44d0d121dbc42847ef880e1fbc21f51f38e1e1d428f8d16f0e5947be435872ca3db171c1f051eb89f615ea8f4c5690bf212828f3c151022547964098808a3c7152408e913707a6442240cc767103147862de83e0a3bf19d422651dd813e02ca8edc6310d111e1e3b08786a3b3012c2e581eca3af1c543ac51d5885a11328e4c53f210144ce87a90fb026a0f82897c43f0a221cba88cc04907c14426846849ea1cf193c22650dd8b7a0f72431c8630d491d8e014811900e61d8c3ba501389ea404a86ac3332391425601f90858b860f82830c51f21e940ce08a84b0a02b17042e1870309b6107a809c54d0ae5401e02384b0993b1ba43a7487388d218c4434c43f089a1ffc3fb44ab892212aa431c61f202521862a2908490bf155488c485d8aaa4422427c55b20c1211e2a290d49087155486e484185a240ca41ac48d200d20ce29c90949063152c897482d8abe44ca410c56321cd08b60eb822c902f081c64e4757841e40520d3c55b034d15be2aa856e8587074c16141f1839e07c2129c1d104a50f5e1e383d6889f155c22744a1891a128224ec48d0939128e24684a28adb15542b647518ab21d420d1c55b034506a62ad81a88ea715643a9474f8ab21d3a229c5590ead11462ab8452889b155c22641e18aae11420e6c1cd03c11e1641687848f3b20b43ce477790ba1dda40ac863102d1d8e43187628fc3218c3f047ab90c61eaa3fdc84f0ff51fae42f87ea8fdb21a43f6410990d204223fcc8690ff11eee43487ba8fa321cc40a476b8fa21daa40fc7d1108d20763e888408fd31f443f4478190421e023bcc8210ef1160e430858287db21841f6476190c21d8240dc86110851df6430877c8b0720c42c14819906a160a40bc8330b05145e40f8516902b206c28b47ed903a145a261c81709851fae40a84c28f0b206426143ed8fd60fb23b5c7ed07d904263c28108800b1dac00245678aaa159a8e9c149034b156c0d2508189da15a62aa856885d30ba4357811105911d562ac87549fdf156c7f750678ac24202813c2ef204d3ff62b08ffc83db07540f641eb83aa07aa1eec3cb07b90f8e1e583e28d6712543594113892e044a0f3c1d503cd07a60ea81e883cb07540f241f983ae07e22bcc55d0af115de2ae85768aeb15742ba45738aba15ca259c491096512b624884ac896312442584435879e10d21efc3cb07bd0f861e583e088b7157c22d457b8aba15ea1fcc3cd07f111762af845c88b3157c22c445f8abe117a230c55f08c11d662b087588593076c16441b38ac606ca0d6c563035906be2b181ae8363158c0d8475b8ac21d6a3afc5610ebd1c7638a90668de71bcc38e4ff58ac63fd28e8c4ff0c1a1c220dac5630369473e23a86311fad47361f7847b084d472e318842d087d47260a38fe789da15540b091171fcd471e2768feb238b1dc441751c389fe47063068702a1031bd4840514d85ba0b7c75f418d8ac6063284cc6b921311e863d08873229946fe08e91638aaa0ccc8b151b18d7246c28dec181222146ee43687fd905a1ff284cc48d0a9642628dcc81110d91fbe3f787f8a36f06040cc51b58e1e152c396507f8aaa41fa84cc72d024642628d9c80b080d42b62aa90ac817f02fc0628022a363152c842456b8aaa15aa433c86910ce1cb28d7c55b028a06928d6c46b081544a60ea9128a0db1b44383439da0da0e728d5c7190e2e168a3f8c85f0fe145d68ba8704a353445c0ad51a58b4641ec3768702a2d70e6c8b581608fbb18f48d2479f8fba1e7a8d3c54f2279469631d85a2a34706047f4487190e615644388750a0ef157483b51a18c3e190a845d08b0972467e25b8ff8a33b1b441a28704895f13dc257449f891a127a8afc5630a9e13f40dd8576895712ac1ec86428f1f457c3c7519b8aba12242b951998a8a465e08e908ea0df156c8375195a0f21f528c9c64b1ffd102e1f4840aa32321cc3d08fe8a31f0454893c4f5224d46362a88162a3170df48bf5189865e0aa41d1430983aa0c228c3c70b0bba13828c2c6ef0e0d460e0918198a2e70c248b9830aa10b048c8424767800a20843b351818e361d728bfc53f0302448e2ad9122895f1b74257517d8b72168a8bdc14502bd45e61c0839ea2ef43f4411475d87221d728bac6910e853fa62ad83831fd145ce02381e8a2bf217c8af4811905a20428b8c78b0fff21cc3ff41638e360dd4368874482b7058c25c815aa0b715740dd905a8ebb15843ae516f8a2a14240cc516d82be45ae88a87d6a24f12448935169897212dc192475d8cc61d72426c84f109941d62669074a2cf1bc42fd8702a2cb1384381860d07f1458e0a39118a0d31c6c83451618e360e4c833515f8fae0e923e1c4910aa21b743e15159868a1b443a191590e0d449e3679126a2bb0cbc1cf515b8ac603240da513789d244da257c4910aa212ba8abc14d0ac606dc0d6817b02ee02fc8ab51598c7a18ec8895157825201ea415c82b105a1f641d250718ab641c28aac491095d454e2a5811b225e43a40af4ff98ab23fe2854c5592151454615a83baa29f1b242d151358aaa)) (q (ReplayFast.packedGroup 6 0x4dd69ba8ed6a7073b3412f8d44a6db4e0c9b68d1b04c2341a9b6c26326d94e0e6a48ed104be3c929c0c5c50e854dfe06b80f108b54a4619e9290a6fb007400780b2a6f700f49bcc5c503d147a627291e8a6ef06e40d7414189ca05029bacd4f26e7097c7945371838e41da9b7c5c903cd4db61358e98a6d73d0c7a982d1059e0b347b88db525fa3aca9b4c78d20f20652773cea11dce0974758536785aa37a29b2ceb31a2209a47744089859a3802040c0890102008a7bbc20f1d093aee11c81e49d2b3d0c75e82671f1936de6db8e951e7a096475c4e9584ba09847524dbf803204fa6dbcf171e16099c74a4d919b6e36fc75d82dd1b2136fe16d82d91b7d36de7bb8db705be3ad2681d3651a060964693536584be096c75253639a2e3c2c1328e94a6c317140f3535f808204fa0cfc549016206720cac1950a16067a36cc5510c7a1b643a0535d8a7611d42b4535b808e012c2565359a56215aa7b4cf6901de34c29abc37b22fd4bde97b8824a6ab17fc32f86a4a47348e43d1527f885a193c221927f0e9d4d4e8de8984a69f43d49a790faa6a343ec87a810f269f012409b534d8a3e14841b5529d87064a748d1534b890e1844213534983ea17a29a3c7a723454d162188022a687117c22e84dd0a6206d2999c6230869130e279842681834ccc0604429900a130a0d9c5b90495030605f9333036606c40a98428810b0304063802280fb021403e8022a683010c97851c9a39244da99fd1d904954cf6276856aa53f05240c08383253e069299dc1bd070e0efa99cc18f03614cde26684dd08494c1e0479306a66b1ba489a5333831605440d753318d7220ca8fcc53923f1479e0c591e6a65f05447f8532d828a4b82995c5f3265301cc993c779107d4c960a392e0a64710b40f0508f8242423a990c71b06d14c7e3278754a3ef064416450e788e610b41f490e6a3bf11cc21691df23ed4c7606481b0a6370474274931983023fea98bc385077d4c56193815ea62713e42428426a623046c6c551418aae4502987c4f9090a15ea986c11d1b15465e2a28147232d4c2e0c091aea3cb0fa48f252b982424ae2847c543211d425e84b84a09a5f34bc12f8f12a61318e439753078c22121c2115301a6024c249838f0ea61309641328d1aa60f097c69553019d524c0474c530584b2099c792530384c23d72980c25b1a0d348e12c82651a454bfe0858154a5fb011c969c5c903d9430e969815e9ff705147fd91ae8bbb14242b5441d8eaa430c2b44411883a104427045db8bba176c27052fb8a72128297cc4e509d2139c4e452f78ff2110a962c5bb25894bd67e68f7d05aa3b5a979c6e925b74b6c2b452f18b8a07b2976d2ed15454bbe1c18b10a5db0e0c5b652eb87a6127a974d1b920c94ae62a192b8a5cf100c737511b8dd2446c43b51b78a7e46da972c37d029221741cf52e3865a454a970c11b10bd4b7e36d8742872b1bbc1ca52b582364ad296ed115226d4b6e4388822a5b317ec3824141a19e4a8209dc141001604ea96bc11d10bd4b5680c91a2a5a744544138feaa5a313fc306841ea573051c35c92b8a59f051c42f52bf8a8a4afc7f552cd89ce47da965c11d0a8a0e0c42752c9865a217a963c6d10e094b162dc8742a587034423052c18e1e426240ac8150be94afe4129079236d4af623e92bb8cca1a9295cc32d211d4ade28e8572a56b0cb40af52b39fd64ac69098822a55f0e141b452ad807e0f92955c3cf0a694aa619e824c87130e24953c6631ff94a9615a92a3870a0eea950c5390ad14a7e8678feaa53b0d9c3aa5191828a0484196815f211e1e2c2859190a5371f3c3e687a7227f21dc89f476b808607b2002c76b00094a662e0861f0b454a5e38f8368a52b184c385529384ae0daa946c827222a208c3e5814702be058408a806925194a4615683baa51f07a42ef800703f14a36185824d058207bc191528b84263d4a944d0fb21ea1d040989084a50f06040d2528587f21382941c3d31fa54a060918dcea4ff1ff443d527d829244c437487eb10ed49ee2a78162a4f3171c1ee5277a1e615aa93ac3ef08b149ce41291f1a0f2426c8f852718a22110a937d0f30ad949b6040814f248d49ae37686b2a4d3132c26f8174a4cf01141ef526589be05da931c3e923a94986281860f069a1c2a8fac53909ca11c41e991f4a4bf183c1a68704a3f347e4250525d8c1e1c1292dc0bf03691d2638d83750e914966332882c80cf07cc0335257a19e15a292ac34d24a7022c0b952518e2a493e3778758a49b132426e8178a4971ba48f94c9d8c9e3272924c60b0b45491e281834d02f149162e583e4a487137c0bd5241900a20a291fc14d02f548f623391d4a47719ac333907aa47341e40cb51c9a22e472291bc80510f21d52206c3d30a82103424f5235808a0f82919c66508b144ee226913b0e9d1da63b4886ea463183c1a18704a45f1b3c87a522d888648ae3fd879aa453184c30583e0a44f004c09b52258dae0d0c383475b8e3e1d6a911c877028e1faa910c49907a6482c7e9521f8e1e1d3a90ec4db0e15486e846815aa43314443a752178a2a1d4290ac25506d5484e80c90c1227f44fc7f45211831e06d2405c80b0939481e1c192072165483e1f7845aa41b459c8d58744902b205441d520b807e0f7a904c5c10c81026e04d80b2a40b153c902520790f6) (ReplayFast.packedGroup 6 0x4ce29d4c0cd241f11ec90753a58c9e11a4345538b88fe15d426484cd08b614c40d652eb8a824baa2cac59503ae07642cd8671052d4e0e29f9358a11f1ae484752b5828e4ad2903c149240d1036273840ca367139c8d950158b724052600c1d718012d2e23a8b4aa3d314e48f4530385ba4ea2912c2592605123e27a92248213123c08443ed87920fb2891c56122454de61bb9024975f171c5d75377829a4dda9b8c09f27153aee01e8ebaa68b13ec8c241b9829a06e25d8c4f117614cde27e9370a5fb0c1497e46f3858e1bca95fc123257d422e387838121150fde22f845d07ee4d127f8c1c7215506e60dc8ff0a5a311ac1f4844c90d310b44344873885a151c43951b1a362145484c527f831e06b2924c1b7029a05ec0c6807aa3bf10b49d2512389260f3428186ef09c1425e1c6871ca04b1b443a150098c7218d44b24dc78d72425a6ccc46924fd32de278854d21e9329e1e783cd08fe3256066845a98af36446e382cd1b312f6e11c81e88a6714cc3a34817992a2f6c40b8e8d0426329a626d3372011306e9c18f2098331d4460ac4c10349303e1af8534981b302c78d82671e19302e12c82611e99302638d87469267119c238893297e314ec233842d25ee4a825f2cd291a76097468c4bdb992a32dc75682011de92f661e583cd25a12f5e11d87ac97a313d42564141828206925e6c1230a8a418a5e5c6d10a060d148c24bb787a62482218c93f07a62562061c0c30862116a398d079213645bc3984bb587d2152427783d3023a127c8d988090ffe477a5d8c54d09592ebe25483e2908f180c924473389d2211a395c72b0a121cca5d6d2b10ad92eae284851522452e3e60c8b8f18192ea6162836897472b341c18a5a974301145cbc5c307c92e5632f86590b452df61c18b3a806300c46254757852209320bbc1db03b20db2018c031172a2df462b8031072e2f5460d8c4d279e0d4c0bb8c1305fe09645fd41cf839e1d5a5cac0ed17a92e4e9e28368971f09645f24b8d80864de23d6c5bf09b3010c0f4417789b2131c9eb81768b6b16d45cb8261174516d612f826b181d14965ca8bd904c62fc2018c031176e2e3c5ea85b500620e5c81285270a4a2e345c980db0f5a4ed25c9c55d09b2158c26382ff278e072a5c7cbd501c200c45db47ad85da2e822dac031072e15742b185b5276e2eaa2dac7ad0b6a0b8c5d48b8f0a4e14945c98bcb04ca0dbc1398bcc8b6b2ea45e880e10b692ea65c785270a4a0bcc1728368971f00c45c782f3176a2e3c17282f30a4e14945d0c28906d92e3e0188b8d171e09f45d64b8f80622e345d08b8f04be09c45d74ba1806209f45c64b998d520b0a5c6cb8d17322eb45ed825b05122f625ccc26504be2ec41448c0a971b2e3c5cc8b9504b20a245cb45b5974216d45f2403180622df65ea87ad872e4f6a2dac265183100c65ea8c150062312c1a98c1b1752096c609403197aa03cc1cb8bd5182a312c5eb8b7d0596157426c8563098e072c0ab817906062ea46308bfb171a16d401887ad03992f5e293852517ae03cc9da82ed27892df66258c15072e2df45eb827718722fec0ff8c0897af157426c8563098e0bfc9dc4b7d872e15742b193dd03964f845eb823516f94f8626c84c705fe4f7c0bc53dda7ba306a9efc5bf27bd4ed62ae84d90ac6131c9da53df84824f5601e81e8846b08d49ea53c584e20db29dcc1cb01e605e260acba9182a40966268c5798360e6461c47ad809e4ee43d64c1581e6312c60a8c3900620e5c1658b8d042e013c9e280710eea1eac0e6826b04be16942d685b518ba304c62b8c610c4a1a6481253c58aba158c9e253b98ef201c260acbfb072e157426c8563098e4ee25f0c615170b163c32145e38bc607e25bfc42d0e1e4e725becb8516fa2f6c10b8b7e96fb08741088b7c970b30545f0821317094f7661c821f18ad4f6e1a293cea7b305b40e553d781ce05e2600c59303ee008a5fec5df03f12f5e5eb8c1517b607fc5fe4bd7a7ae2f5c1088c00a7af08140fe8be0a7ab177c9e9c05d03f14f462248ff6a79f15742b181caa79b013c039436786ce114a9e5c4eb16414f2629f84eb26b14f1e06d8178a78b055c0e553bd80a24ef29e1c67d0b9e17ca9e0c05527794efe02a81f0a77b17540f853bb80aa17440f853b985fe4ed29dbc34503954ed60bc81caa543139495053b38dd2139489a53b18be64ebe40e87b4a75b13f42bb53ab8a061c2a9d4c2d91da90f8681183e1007e093a9d3c41720454c761c5931ca74b0fa4235844ea74713f40e38176a63b06f498e43b98566070c1dc53858d5e0b22917c2d9059e3a9275cd22f05b20b3c75c522f9d8a0b4c7ba4b4b88ce11c45a541679b16380416c8e5680b7016c0b393848cbb13d42a8922e87eb19741fa84588837106c2de803f07c54e862dc85c10e054e7e275856ea19f12d425f8569219e06929cec46f0c9e21e6402874f096e12f42b492410899201643c887b100a43cc22684b50ad14e6e32790e70dd248da9ccc4f7010604c40ba5397a19215aa9cacd2b1d5209ac7ae53938c161c229c8c03f0b7a106c1f0538f8c4a4e362e28642a717010c0595389909a20a29c3c55107c9328e006801b016532662e185c70e85325664c82150412088464a4c999932086c1018ca29eef4e1c7b04c999eee32629c3ced704ca353a9c2c03b0125))) (q (q (ReplayFast.packedGroup 6 0x214676894b1272921262f292848f0f1ba41924507972a1a7a25ac11b109d04963c38124889b212442887ff21e615b42b78507096a1132a75c5510e2a1d026f4cde91f520b6477654e9821a04da228c491092a1b7a0f0c45103c212f490c538b81964e2c0df851d0a42116c26e81aca9cf002c00382c90b2207e2a72c12107ad538e0918cd8a9c30d2c9d554df8aa21b3c885514786fe451c85d54dd86fa05240c090dea9b712248f554d9868a455e8ab818b2491535e1bd90d2a9ab14fc2b554d3823a213a0d3c381034d493e38a866f249d069e8609019034d534629e856ca99f211c3854067811e019a9c5c1bf2715405627f9014a5f7139497d548789ca521aa03c487280d4bae27392eaa2cb459c8b2522187f64882944c55125111cc62a58730a11714f4845536b85964daa971c14725c549f62ac927ca3c713a48f1519189d246425dac4691769533617786af0dbd400e29e9002a43b132490e54cb8702193ca5d54978292525aa64c66f0ebd531e194839e8977181438441a7834e06a428a84baa98b0ca49eb54c3824247a2a60c4ff0c1a1c0c3829407069d52fe3748fe90a1e204a972c32925c91d7e1c8875e90cf41c41cf851510ce1f52a5ec60f0e1521c643887d2a977406486087530eaa145460a50f9a18243e2a5cc5c90dbd21761c087d30fb2217486090f30bba12eaa5bc3270e1152d638794b38652429aa58c2691a0d52be378870aa95b211c12754ab808e07b2a54c1f50499529e300870aa94b170436f54a38e1e1cbaa50c497092a0b22a4fc5830d755276381949b8c1e0d3aa3ec4ed06624b92a36d47d28da2c92a3ec47728f952661998ac8975713b40a283830dd24d645d5850b1ff1525e3748ff8a92b183421150d580de4352a49c6050e0952460a281a8a91f13b4a17548d867e0eea303c6070bfa168aa45c63908854aae24992aaa807500c41154899d463ba41318d10a007400c39754878a721272a42c6330e5d520e3f0883aa90303bc07686a6a8ff0fbc92c546d88ee51b2a3ec46f163d48de327923723a951ee9c18a20a487132c9215215a07248540115479829604a40ba54778c9e288aa3ac11d094151ce006801f026d464e23d9192a8e304748fa546f8fd6209a89dc47321ce193c21683e9100644ec28687eaa8db11ac597468f854a1a3aa35ce0103fa3852a34cc992469519e8549457a8ae0e7aa32c10f008e04fa5d7c049175d518e15383a0a8c309ac71b47b5903e1ed2a2fc37d21914e7e1f4939f10461ffc91e545da4ee1f62a2dc04703c951663ea83a4832304a40c8444f81f6041405a8463089d515e3ea907922dd51568bb8feaa8a7081c9de54518a8a44dc08e90eaa89f0a8c4d3544d873238baa25c2a90d19512650f81211495511e0ed81d906c9030e23f80c2a4b3033492c462f8c5e4512a22c3e908ca10227fec3911ff9510e14b829b00c301840fc46578eb21bcc32b54418b86170487a522ba29650dc9159270a297152c8a5540789b6132c3089406a29718e4a1b914b0e5d50fe35a84b08c5f1374317543d8c562f9413182691e19371e2a18dc6a8770e848ca819a9e2729241e98a368323064478954398c6a38da837c14920dd214e8ca94368b07160c42954378a9250d2572c2a705462b92a1ac0b1033550ce15383a4a82f28c42328a3aa79f0df43e24729887e505c39450dfa1be06923cdc79b0f3e1fec43793cea4c711949315431847a40c2a17c53d0ad5115622a84e0834705140d1512f8a8e44baa16c4870d4d50ae15483a4a85318c4526542796ce12bc58b54258b860f72a11c547261150867bf8dd305a63b6a36dc6db0d96168a9dcc2a7277146ce1f491b288f313e423c8572a83f18a421a4445a3761112953c391254d412e278904aa83b13e41f78479084140f61e6903ca8371c6c80f836aa833170c2dc841ea82f0f4435a8cb69b8f04846e3541584b23b5aa09c14920e150462168406a81f073c02887aea81b0a8c1d2540b8a8e18e43e2c39f20e21ec63ea8515221d0b0e3d887c505851d9e3b387b2a81311ec7ff5407811e109a7b9c06f02c13afe75f8f7305a6370aa02c5e503f12bee1e98afaa80743043aa540180964912214d0e707d210a29ffc42d07d21fac28b53fd99320f72347c6350d1d4fee23d9200a7f3011c97853f78b1a166c32151ed89e2412c8f68bb0a55f1c6c95751e1882a47829fac10f05ce0b229f9c10f06d14fc64ee83d3139d3e8e7d18e52a7df172426c4fa39b0e05646474f9f9e9a3e7c33e8fa2a7db0b346de44c7898e14d29f5c5c10b8612ca402c8050ea94fa606683f6a7cf119c2b750bd870642f29f2c0cd1ffd4f8e8168422a7c317240f5513f8f4a44fa901c4810cca480a9eec5cb0ed517e61e985f90ad14f6e31c872a895713cc25553d7870241c428a90a8a17b051c0af8ffb0f16145485e53cf8e5e49c62849270a78f18c439553c5879a124c27053b98c6a1a2a932cf3108ce28ba7b6c53b0acd3cc6232847114793c4e16292649dcf3b9c789826704b23cc2789cf6d04c23c4a932c14b02253006265926487e730040fc4067818e0fcc033480ba6c2079c2e487408fdb3d5c7af849b1b5518be213842107cb16f41f24407891a15043f64079917222ec01140779016101a000c077000201e21eac4730c5e0f5421f53b791da23bc01153b5871e) (ReplayFast.packedGroup 6 0x1fa441f877b1c42386c0ac88410002386420182eb1c463e8e2df876a9c4307ec113823f1c06388c2e884030d0617ca6b2c029191e37b431595912b1e010c70e95931c4e16bc7f184030c72388c2df823f03da386c16582eb02b2049c70c45f1991e37b431593df1c46169c7d195911c2e563c3418e1d1c4207ec1148e030ba217c441c902f277e034c6b24e21807a564c71395912b1e4f7c711901d03ca387c16582eb05fe38646bc86a9006e1d941ff80eb1c413e8e6478ded17b6172c70f80e91c2310f46724b99820e2e62647c2611c511d869b792fd0b924b4c3b581fb004a012c01e95b32b22323caa58225046e567c7128d871cd6566c7d18e1103a2025c1e3805100ea1dcc3b08107204e391aad9c1fb199a563c67b8cf118ca552c11282370b6233d46718ceb08061744028815900ea1dec40e86350be55666acc8cecab63126c73755af8d3241420f8c5d103e1567e131959e991f323c1318c8097b700f45ed55ad9c52097c70055ab89b61c0aad4ce1d04be37d2739c5970dbd169642b82ff0b4a171473955a785f608dc9b055a5a75e17d2ad1c773265340bc0e74e73aa96009c02381e503f60894ad082631ce6566c70885d100a24ca42fa55a19c4a567e21e8e1eab3b08dc382559b9ce6100c73555999cc2098c70e5597ab2e339412c8ce0ab2f099412d8deca907520c2be55958b2e191a252c8570602564c36f94b1094a4d6aac9c30125a55646ac8826904c6385aac8ce2504b638daac7cce719ee0974672558d81164c22ac5c39f0fae562688a90ecab0f0cdc97054bb870252eaabdd57b25d54c6e1be833126354c262819308821304243b05217a42e4a82984c34d02f54b462a59308a43348649685585823a127aac1c551224e1b3c32e874100924212ac0c38122fd55fe0de93b4aafb500c856557b90121ffc931475b8dde1d6aabcc1c9201d46ee8dd872eaaef50dc28a9422aaeb16f425854758a8a51d28f7c80d0a2a47baab9c515033555c62588115032955be2a2811d032d55b6309954c8af713ec0e0857aaad71bbc8245077838241daaadc1432ab555a62a88534a117060484555678f2a41e486088250ea212dc2b55565838a421aab1c18f029a06dc0d755618a060d140bc555f8dc253b2aaec14d2ab70e3c90854d98a065362aacc1810702066c3ca901921824a1c26091f2881b1c14a7685eb0819555e15983c0a2ab1b5c8aa5555811605e27fdc33702423fea9dac0c92769554e15983beaaa316f4381554f82964342aa6c4ff084d07c60f893af0be104a60a581292a4910366009243022a01a420651a9a35215aa982c6cf0e894896127824d03c607cc90a514d8da248c2864d0c921593fb627690ad104e445495a4fc583b607641b74fc194da0f4c5384f919f2237ba749c2631d253e4670b825f19cd3b461c081810e1e42a426090708a0b051c95a811b0f161e3440990790a1e14140cc43e389ea0f8a754cea91fda3ed433a8fb69d533ee47e086811f893a6674c9305244a3c3a74ccea91da2097474c4dc39b8645347c8554b847644a296fc63d25bd55261949072a7c7121c30693e3102d460e2a29182aa8f06ec3f252958a060d3494a55458a7e418a935c5a320161b1c163926aaa8700a42d4840309360f5ca4185f4a4ff05340dd927eaa831ffc86091d5097a1d3aa9fc4ed226954f61b88385252152162a59484a2b3140c8ac553b88ea15b2a9cc33121dd54dea2e83a0a4ef12dc93b4583866e160c35e5535904654ce86090baaa631ad48da552f8e1e548aa96c337023654ae374837f28cd54a637790e4a4770cd4a1551d78dde48ec8eb5527869a4122a92c34521a1485e0f08822a1f343e4925485d8fa6217442190c1096e485aa91c331214d43f60c0943721fa1e52a90d079286d547e27692b4a0df0ca4837521b82420cb490d544d8b721c1272cce59289a3932a8ed3eb096643ec27992348d8316cc360551b882a0f723f2c4fd0af51b0624d8fe30fca1b023b2c49b0eca3f8aa8cc4cd00c701940fc806309c1545e666812719d13dee7bd8d951daa0b5c75b4f7b9ef636e416a8dcc9ef70b7c1698f7a8d571aac358830e8f7302ec3c087b8aa2b399473483a91c75544e1c0884ea1db0cc48765511837e4c3a27cc48509f215caa87c1c5275954361c1939aa5f7045497d50e78c62152c38790e7221e20029c5c1c72759486e90d92ea8e9711fc9c546bf83de0a72062c14f036e03140d64127820e126c35481270e961afaa85d50b05b20b4c7bc550b9b920b346e055098402084c77b55079b160b4c7254f7d9dae373c1698f7caa0b33142018fb285e30bc442d5503885e1182a80c67d0d063f7a91bc469246d53fe0c090d2a9fb41e4412856c83d740b40f585bf08494bde21684670c624bdc2b654fb9c2a0c7472554f9807a53de2df81eaa9eb494c0458857048d539624b8491027d453e1c583c08db3154436c914f0e814a1602787ab804e01ca2dbc5a70ba2101434085f2839b16dc3d587e129ca0732428d28510a1455627b9154a9e7528461448718e1e0e040c090df0742130443841e18ffe43040f054f18a86534a847c337211d524e37886ed0b4641eca4954ef8cc24942a76c5030e0d52c65e886dea72b0bec9f04ec39d4e3b0c1048e869b27364c16b8ec6a50b4a149ca82651a914a1613582671a55)) (q (ReplayFast.packedGroup 6 0x1de418a8e3f05da36040ac802900e9049e01b85a504c6097464781271bea396c71782372039049e093822319e2201c80e422385e61dac81885cb1bf1049e0938def044633822f8d3291071088e2d380e901ae03c463e8d611bf6026402786810be237fc2248ff7044602ea2f8cc7d1ac210142d8827b1bd516c62e8820f0be64ebc80d4127824e38022c0c6770baa112405d86550447207c3c1412785e6088c71893dd19cd00de2d2826304ba323c7328037024e3804179822319ce3e8c71a422385e608dcaa5903119e9049e6478e010be200dc73285a504c609742c08e3519ea3944093885705fe162481882251c1e216c18a8e44824f010cac98e751ca200b403483d11b0a05cc0ac82dd0936049c72282eb0445049e2d881268b0317c40168e650b621694131825d0c5616fc42b85f52b1e33ac666954b02b20b2c18082eb0b0233e22fac5bf10ae00b42d880430f5a1dacac9823b05960bac7168d7b1c7238ac0ac81278c72049a2f8c0370b4a098c12e85f10bea320c6328bd7191917d69ef8e3501d233d22f8cc8f1c0117be27b90f484730c5411742238f1226ba01bc03707fe100c2d28263044608e463280f719e5160631c9516847303a40788c8a844700dc1ff84030b4a098c12e8ce7190603ac71940379cca1694131825d191e08e41118def19ce010c818959305960bfc71c80371af5088e11c8e650b4a186c0e885810be2010c81893ef03d20b2c17f82eb05e6161411193d30bde17d472483151ca917d62d883c7006e35f46bf86a90ba2083440a42238b02399411c85f120620bcc17582ff05964fbc2fa8c87044632422fac5811cca08e42f8903105fe0b2c9f785f504f217ba2fac2390b0217c49f78e6520620bac17982770bea399c72483131ca917d611c85810be24fbc732903105960bfc17582f30bea16c41118d651c7a1f7c35dc793173117d66c482231afd17c62d28e65047216042d882630c5617c43b081e51d76079c67c8007008e31942c28ccd1aca1f7c81781cf03f2338a2f8c2cb05fe0c04666803719f1088e01b8c751afa1aa411145ef9aee00dc70945818b4a098c6478ce1086e03c46fd4279841e17c211cc5a504c6323c13c802d0bde08e467080e918f908e62f7822f0ba207ec2d8826304ba08e42c086ba8bdf07ec2d8826304ba37bc64182290d8238142e88581ab4a406a13cce650b4a098c12e8c8f04f216042e885ef1bde339c7028043044e08a4ac98e2d190638e411182cb05ba0b443b58d7b0bea38aa2f7c2790ba2160473285a504c6323c11785ef046e08947048ce30086564c709822305960b74168876b1aee381c2fac58910b517be64782790ba2173c3f0427983f639942d885a504c6097464785ef04f237bc67386c100861aecac98e392a8617d46bd883b05fe56d213cc5ef0eca16941318279044a338c06b8d6284f3323c2f787651ac209e46f545ef83f617bc2d28c8f20361f9c41f87790fd24f3411747e983f6169412e8c8f1bde381411493cd19051f9e0fd85b10be91f866f5827b1bfd08be1178c7f044a31f2117c22f047237aa2f7c5b10bdd1d960fd85f10b4a098c12e8c8f0d761b0411c80e919c11b0667380d31acd1aee6418c6501ae31ca2f8c5d1080616c40e785ef8c6a4ec201bc0370b62359436087650fce18cc2c0883f0bdd088e2d882230c7218d435d88550af9169670e85a51c3617c470f85b1191e37b431582f30fc208f411b823f1902564470b8e230fd2563c70c8e208fc30bcc8188e108b4b17c470f85b10b4a0fec6478ded0c560c9c3f08ce51c4e387442081e503ce011c01e85bf1af232046268e2305ba088c0ac899699cb1d842e4884103d2010cacc47e19c3a07ec2f88e1f0b6216941fd8c8f1bda18ac42087e10ec2552c75d82251c4e388c6408e030ba256842fa954319ca386641d8d79008656d23f0cc8f1bda17c470f85b10b4a0fec42081fb0c56564470b958f0086564c713876b0b7e388c341857d10761f846b28d792b3e023c6404d65806e3f8a420c84105fe00dc6bc45f1991e37b42e5804b203a07b470c8e1b1aca320411485f11c05359670c8d651c3538666478ded0096172c0f682f31c3935966478ded0b9640740fd85a507f6359470182250456385c71186831c3a15f442b883f1af21de40ac80009acb323c6f6804b0b9607b42f8c3151c320bac70e45a5991e37b46b29483191e37b4acd823b1c46089470185d10be2169c11b81fb0c5638746408403005a0f4442087611c4e56cc02385a50bea339441d95b58fc2567a420c2ff060235e471388411fc5566e6478ded203a387cacd8e230f5a3842acdcc8f1bda566c02381e505fe3872acdc5f11902323c6f6901d1c3e100c0168d792b363842ad9cd791902386c0b9815905ba26aa420c3011c4e126c420559ba03a387c2d8804327de0794713849b1fc63874420c2eb05e638644208e1aa90717c46408c8f1bda18acac88e172b1e010c70e94830f5a40740f28e231c3e0bfc1798403044235e470d817302b2266aa41cc8f1bda18acac8958f0086385c70e95931c4e16bc2f88c8103f6566c42b82ff0b7e172c7118e1f08061a0ca41959f805a100c1eb8499027e0064829559b991e37b42f88c811af21fa46b2d0231c3d1fa60fd8c8f1bda18acac8958f0086385c70e95931c4e16bc24d8d650fce) (ReplayFast.packedGroup 6 0x25924a4c48317b1251e2438bd8928b4b9c73b49438796256432e896a923b0f2c48e4941ab121e6248ec95f0cba2532487c3cb001e008400e801700f2197446548db867650aa45bc3cb001e00845d88cb70dae04da1dec945128615741de894909f61bbc6ff488f830243ac8bd43bda22e236c4a190e5128e153c4a2888f077a24741e5865d1282058c45b890f02461514a895117928643944a3854f220f1c6c76350e5928a223c1de952f1239371e2748dc69287251444783bd123a250c27690e51292441c82f89469e8b0a8c7a25107a1ca25244a2888f077a24744a184ed116e42b4ac0882711b6445438d8ec70aa22504882c11d21d943964a18945111e54a446d90e5128e1c749ab88b6a1cb236c45b8945111e13b4a17882520f20f2c0c091b71062045408e890f1282380e27a8e029bff43943ef49459bfe250c0e288b7220a236c4a289491bfe250c1de891d23461ea443e90bb210e251a882cdff20b6250a4a2c945029a448a4a2c3bd123a22dc46d8ff320321f4c1be910528c62512882cdff0f12250a82fc37f266937fe28183bd123a22dc29f905f11b6158c0a69123278a25243708dff128244067f58823104a433686090792172424e28a94369bff0ef448e837f079619744a39093296a1ad46ff890ea0bf0ef448e88b707960604aa4837d121e434c4a08fe38dae37fa763c563031e4aaa6ffc4f71bfd315e6c88c57059e0b4c7634e3f848253e21dec3bd1c7e003c2ce80210b16417c4a1813f1fc6223c1a5933727461b7c83a4fe39c7e250482f8943116e151427d83bd121e4ae44a3907711b642247f184b4a0bf417c8448948a0bf38fc1de890f219a223c4a0853909ca4d6482f50cd9282430e2728121028e0cb486150b5867e0e2c0de9556870f06f41c343bd86e222dc19f90b50372236c84489491c7e250494f8943038e0ef285ac371116e38fc4a0800f0042223c09c90b1823a373a71fc3cb0cba13d44a38e3f067e1b5c45b8cb7230a12c44a1894902661c3c44790ad1fef209484d92d09c7f0f2c32e89472112252471f8ff720bf06e446d4e3fa0be250c1e5865d128e13d471f505f8796003c0108bb11fe204da7fbc70f216621ec9a388b69c7f223c29e890f0796003c01088b7026e50fc71f4fe38706252277cc4eb235914ce29085329ccf1c6c8a487469ca30dcc3224e4f8a9e15ca2c0c6190b01393602382ff03c9390e27d870290e70fa41e988729c7f42b408d92729a331724a664ce5847a4e523e8c557085a1f446724d059a52341412c8d189c7343cca6847838f060f2c32e4e35a85e12dc8f9478389ea1e0a719c2fb270207a2184c30922e538c6010813e9c573ae46e24e2784223bda711c14d2b190e1e0c7871b070e0dcc0d8836b04e64cea710c46f0c9e485a70fc1bf210d38760df93b49c3744b483b4e198e36560a70bd1d72309384627d919a9c1f07fc7a54e0da8ea56142d9949e9c1305149eb4e05823646da701c6d7096137fe09984b09bf752ec85a4df9829a06dc8824ded88de35e68bb856c9acf052494d87869ac70dfc9098331220d358627d94bc99f31b5c8254cf589ba55b2679c4690c621c3ca518cf18c9e33a6aa0886499cb1fdc22141ad829a03240d64ce3a94654cc4324ccd8082440409c4c8f8276362a646c1bf29b5322e2f590cc990f1224902485990b21c12641c337024245ea2e3c4fb227a120c30690c50a9a1c1426d85c687bf0f7c9058172990305148f14c7f88fe1aea63ed35b25a521260eb81d504911e860c087a11fdd171e20f954d0b8e4ab2422c845109101de27383d308ca0fa403b4c738662465a632c1810e653136006947323d92166809904b196e01248f048558c1a21520d2c181236e417c0d248558a064eac26d8705083e109c36786cd255905f60be836e9083498430782b1292618ec32c869e90770e141e042f18d5e0bc241cc6f10bf61c2a40fc30126dd205637886ed100f1a9c94c86a48fd30ad48a747e7a1620a6a2e5c5510922197436791270e0a41541e585bd009251cc26b86f10dda53a42d191ab0b951f8687491368fbf005c010815527891ee677c82151ddd1e4e01d813c87bf01241ef4789838a536a3c1c65d0d9e154464c920c8ecb0dcc3b0c2b5262d1b069b0936f0e851aee0e287e48d2b1514a69461b8912404a2fac483202517c688b90ec8b9740ac3a045b7809e100c03993270af9169630f86950c8508e631c89b4845f011482342238b7a48d2093c099089201d63dc8252806f323c7008127006e1694131825d00ea088c7188cf10086564c5eb8704844701d409385a504ba323c2e5804b203a215c0f6959305960bac1118e2d1c7235ec71585af0d5208bc71982391c6a08ac2db423983f61a0411c8c83045216de18a8e04845f012c2e581ed059640740fd9023248a4e9c1fd849919061af40ac80010ef22162111c04b0b9607b4175901d04c60894111822f01e233ac674831519c508be7278e43062a3832111d01d044a08ec2e5804b03da0bac1118e451ca20c547074223a03a08942e58bdb009607b417582cb03f6564c42b8681044608bc6bb8e131c0e08e6202857d0d7620e2111c1fb0446321c11c8c84844717c42db4075824e00dc2d2825d0c56566472d8e2f1c9a172c80e8bdb0ed607ec11d82251912397c705805101e2397420285b7107e)))) (q (q (q (ReplayFast.packedGroup 6 0x221c45b87f111bd02de1e5800f0042252446c84890f12227c809888711be04e46eb4017802e02dc1e2906b12610f160198431078a12f60e494da8863072484343c5a11202dc019957912d625a41e585990b16153431f863103924c3c2188e6a816f12f401983c5016e15342a7874d077a16642c981c929b619c473f858b0b3218fc1e5864f12a224e41e990091cd512f601983c5080f072498743c58066005c1de83c508d21194494894912350f1600b8033016e1534490848d0a6e22bc0c083bd0aae153c496870f085a145c406840710ea20041e289291292246c3c48bb709ce561444543c58c9e475425e921e816f02dc00b803309f60ef42b98577078a2484a878489090a222c49488af176a246a1e2c033038a22da05bd5790065005e83590fd002d007683c88f6802f00cc05b80172aca232a00bc8cb06fa15741e5800f079e124c010801d002e19742a7871b00f2058c29a888309d222ac0bf8ffa816f233c05b872500660ef42cc85930b161e240e2863f118619c432785f0816f42ec43e87db10f61e9c43b911506fa052401983bd078a003c010801d002e220c43f88b7066246bc03c81a91ace0e8c287818909d202dc93e90ed02c20fa41038762900b150c7114033806620144b18391111923be15394dc911b00cc402875b12c50d9e1c186e906ce468a402c0330172238c45f878f8302468ca9087a287af0f5c1d2466389d20cc43c790ec8be318c473c40b9806602e470e957f124911062a38cf281734ed41de8033017206fc0db8893117e1ba41bf8331028e1104a97891c888344dc8f1878b126e43044a3931f12b90f5e96e87d6817341ac0198e1d12c500ce1de84410a76119c33188050066251c1ca893f09d637e444d88cf210236442f84033877a119c29d842d0342159444686ef22c2438438f864b1d8e40249cf844d0aa615b424c8823104a1ffc3fc909b264648f421f844307d6025401980b90efe1f8c1eb85ab0b661a24395895e911b20146fc889b119e0cc40a38d9110bd20160c7888d100a14ec1de9161211224b449488af01624bda446c18f072a201698e89308cc711041de84670a7610b447786e9100a1ba447784670a76193c4468901031e4ed41c78662911b23bc44684eb07d2119c29d85570ad24b6c41188270a1a1ffc8ef87eb016a556a446cdf9112a251c44649018dd2155c2768147066215a496d8fe71046209c417850d0f9644543ed8813064a43b41d183e907d6514c01482070f5d23be233818f276a0dec1bf86638a760f2c0db81bd0ada22bc4458825104e13b48ad85f7222a4ad426684df1216198c490848f0dae23ec258811522c5198e0a384ed023a51d489b91f522c61ad4193891b209223ea220c44120d60ef4331890111de25a2486c56d1046484c49849018cc6240431a83bd08ce14ec2b688250ff210b422180b1119d24061de88ef88ce228a331c3bd0796003c2cc80210b2623ac33190890ce223cc5bf864f11de439432e8e31110e227c3f8c139023a379a331c3bd0cc64a6c475846716fe485a331c5990b2623ac1de864b0ce21584377906924e6119c1e583cd273e113446c868909fe17ac3ef808d084911061de89471266198c3f888d9085a13ac9f38823104a209c86087f9222a0adc7fe88f3128e236429d83cb1202235c85d844121c9240615b8385241a495c44388d32a3e227a3f8c3bd128e24cc33185570fe23ff4480891b12620fa4275814907061ba49f388232032204c28791d29203251c4998901127e14ec2758569104640647f988ce9203251c49988a38a762eb2220c3d31ec61104134843e8fe30afc4a3890d09d64f9c4118825104e1ffc83c87f123be02d445182bf070a483444188f7830250da451c2bf0b32162c1c29257053a24d41b986470d3e17ac3078ef900de240445188f7030220c249ac3850b26005c91683ba921b14ec4864663928e24cc1de864b0cc64e7c46c46638c96251c49983bd0a764e7c33182bf121b0e149069257111a2434840882520f2381445946638c964e7c4a389350932490449d891b2116198c49f5241a73e22ca49ac64b128e19cc92092ab0ffe208c9f392a109d624d2955c64b128e19cc93189350cc637ec49f52419236248493192412541447e27592630ffe447a94dcffd11e521e629d842d10f14a661c2834907754a1e1b9834b254949ce31888eea4af0dc4a46524589fe1092916c34903f12dfe29d8b7e8bdb1ba42f65219856a20ea2f6c64f2431102e2f6840aa42f1ba446b88eb21ca0dfc3279403254148360e1834b0781482e19892d6a3db13b42f84d918236364448b51ad89121f92848d0910e5d453e2a883cb001e00848a784aca28b05348a2514fa29e43d28b9c3cb001e00845d88cb7229f1b7409b513d9dd2356c12f8f32a25b10b42328549286e02c4916512384b633ea701cf291ec209747e44d9397624bf465b4d918796045408e8e0312b124d64a889471269315e62b8d9105a20b546c9511f90464f9a88bd257250d43ae16c8e3ca1cb0f2c0078021003a005c46f865d276d25964b288bf0a96151448e493b879624d432e893a92cb14f44b24e3183860d2c1e5800f0b32164c2c5865d0c864de47189255180205cc88f94e09baf0f4c08e8dd690e7193c4394e238d72427a6ffc1b71c45259629f8539121d257e1e589510cba) (ReplayFast.packedGroup 6 0x3a960e1808b057253d412385bf04993a7e23a91da9d3745bc397465b8cb639ca040c347010205ca746c37f25e53a2e38f836e9a5b34347578f1104be34b271ac3a10fa61f646f5d0c121e638d26a8c2cd05a23bb268ecdeb1bee0c746f84d099aa2347474d82631a11347613582611a3935466a88ed904be3caa744cfe520a53a167428e891e820b347584e8985b60b447524e859ea23a9c16a8f369cf33ce47a482d11ecd39ce27f86ef238139ae1a488470e09390e2a591f09c6332dc88c904a9c4740149754e0f8a060d148364d91876638ea66ec39319b9329686284ff069e0bdc38145e780e2179c9de4b858b0a2e12627c20f187d311636186b2987f009ca0743e38b7a40341f184e08c2b16fc11d8614884313fc21047af80a2073c20280290f5d30ee2e28856986714fca7e8194985f144c28a91bb08852fae5f58e68982b3b6c1668f7e980f001c9134c059d920b3c75e4b8397063292601c123023626f25f7c4f517dd2ffe35c8c6497e7051c9644bef97be1b4c3814bed88d643525f5cf9707663eaa5f4c12114492f7e2de85bb21e92f760dd93ac977b09d47944bb9839639925c1cb831e012ece03d8174973317841fc4b8b82864b825c4c04729ed06ce2e281b29707086c7444b7b81160abc1274b77a42620223e3c381182a47ca386c1c524a51af61c7925a8bff0e7c85492770fb116a609d928088370d0c9c942e38e76482202ec5bd2a3500be017826517ed00be171825b1822133c268841b0b5200bc2ff86bc805f16a420d805d05c6096c60884cf09a21af480e8bbf188a31042e28bbd187a00bc33e81e90bd200f41428b870b6e2eca35ec269188517fe9a48bbc8b53131420d830109a2383a20dc05d04b6304420d8c4906aa0c0417993df04d213142698179183a12445e18b8b189e309462c8c35093605644cf822b1809106e2df825b182218945de841b0bfe1a5c80e864706ea30f421c8c3e8837096c9c78c1080bb017410282690836364462182f31869106e02e820703fa08140fd825b182212442498bff16f6106c2d48be889274dec5c1405d980e096c6088bb900ba177c6c881d9092a124c60145a9887210f45f58bef05d71a5c10fc62520a1017602e8bb916ee0b2c5c482651b222fb410f8bdf05d60bdc5ee8bf30b521aa45cc87c70e1a30bc35e8be8985f12445cb405d977201742ef8be3042a31025c4cc2f042a084c5c44c2f96f608845f6405d977207ec0fc805d17c6084c5c34bb983f62ee49e9825b18222ee45de8c2f04d22e2a617c25b18222ee45de821d185e0bcc1348c34985f310c60e8c21887a30f260ec49128012ef60ec8495092618942e285a29773177c5dc821d044230cc1798c409773177c5dc8b89043e2e0a5dcc58503f64f525bbc25b18222ee460e8b77043a2ef41798bbe983b07642498497007a017412a8022980718948be4bb984ca2ee25ffc1fd1c452f9e10493ba85c7096c6088e4317fe308412d8c11186e38c4171826517ba0c741458be697ff096c608828b17fe0bcc172825b18220a1c60f8c3b063a300a5ffc25b182230847358c2f185a0d541438c1d063a2ffa735c25b05163042610c25b18220a2c12d8c111c860c5418b8c3b06aa3082721c287180d38c61328be285d70bac1718bde8b5316b42d48bf28d7b126c35e4e2384122fb25c1cb8305e62e1a70dc31518052eee18a8bba980b0c54602495192a21c2a707c2f30e11381611f94f69bcf08ec3844b97807e2e5a3c9c491092e0bd40b787929bb30e3c1b74dd7943604745864dcd808253926b2c73b1ac9131e26284c69b8717549e087b50ca9334612e8d1b10ae3342695cf5d1a56098c7874be5a87a2f9412d8f1a9a4350f47a64d0d9a1a0994134825b1d3d343667f8d0d04b2348267fc25d04ce33fa6c8c26504d22fba6b2c5c108a13416273914281231404048909c995f3c747d382631a7d303e6e193031b2a0b6c6e645819b4a32bc0ac8f1c86c30d84607405580aa02542c04cf3a00615ba672cd0519ca3a9c12d8e9699cb099412f8f0c99c3565c7c84cdd831e4a5a1eec3dd24f2554242ec38110b9073626f9518806b00d40e640b989ca02e266bc54b294501de2a0807699ab13a4ac24ca78382386a5dbc6ef1c852e6616b8b9896ff13a4a3a496b8b6635924b1cca7002d254601e8ce49293028ca0f4947802e459249fc4872981195e38f86569277156489d493986e64aba49bc4f7251124d62a3948a92671594932491b8a824b32480c08f269523de17f8047026d23ae29f9116818305349cc80c091b3449c08a88ab82920692446c9b7023a287a443c04705f20792261c0451742130c842487f84ce09a467047f185a60b5c77647b98f721fc475582091dbd1fc610181fd1ec91ee67828ef3042a3a2a106c7b90fe23b0c102820d1d591ee643f87b90422086477a487f9d0e3a1410f8e8c8fe307f41018e0e8f4f32f41008ec88ec70c7475a46718c4a413a2f8c5871ce5164e9b38d9a8aef3e0c6ec82cf1f3515ce66b8cdd05a233522aecd571fae09ac770451785a643aa256c08b248d0f1626d954c877b139484c43058682555209cd0f5060a12b205cc11d23f102de2a8910680670fa4a3740178172005c01983bd0b32164c05b906b0ce223cc44f80b711d6193c47585990b1604e4ab2863f24e63f7a09cc00f0042)) (q (ReplayFast.packedGroup 6 0x17e42b48017129210b441291130ff210fc7f383bb0e161c141af871b15ad3f9e2768569104e44543c18327067e3f9c0af8403289227c4875919114253eee1b985331eaa34142f58bd9057e1a948708fbb0cca24ca88bc4c92b55438615f86a50c7a0764361905097b318ec31e81d9090e1e0c5ec84ff2226470c83d83f12a9a2e5c20f4d059eaa1d9415f90e1222e341288cd0510d49445e31d863d03b218345ec84ff0d4a444c3858703051a0eb436191069a0b43847aa863b06e614cc0ec91171eaa18ec84b863d0eca14cc0de837303b234144998471116627c451c90eb1a56444c8c88a13067e1b447fd88710fb9341629d84ed03b217e42b488250bee1e0c89d8d051176446289dc2bf1462530c509838529194466276853b0ad220942fb863d057e43546828a07213a0d2492e86c310c5445e223801712663eec78d8fb4a1c30764276853306e61d947aa8463090e12042fc8697212e06f40a3855527ce208c87090eb07d21e0c80c89f5297e292a875c78314614386a61807714260cfc96345f9945e1e0c29d85f914753d563b283730a6613b415f87430d6a234c2318487090203bc00b885117521a7c2f58dab0e321d1c29b85510ad220942fb909d290e0f4c7aa8a2ea13b28c486a860f140d3d56a61807726f2284a6d5c74303b23c6a5d4c7430d861d0c2e4909c91a71d0c15f86a30d4e0a3436580ff27be2142365c62703b24df478d453386e614ca2c8c3ad064e1e0c1a4833f16061b2a299c5330c7618f40ec82bf0e3616442408697002e252488988d307761c2c382835f15af1ce426348d38a6616443598387212e13b40ec82bf064e0d2419f8385077e03bc58188d2959f1c6c7aa43f387e640e45d446b383b21e0a2c8c1d90f060e1c29981d9057e1acc2c8838511a71c6c1dd834921c21b2a3f0c71b05fa0b9c75746cb864e18ec31e813b26c236ac538814711a6466488991e30d6a470c53645918d660e1c299863b0c7a076415f937d070a027c9b880b30ec24a94003803901aa0c9c1a491070b2207e414e91130d861a448e1881714c229740a3847123911ace299863b0c7a076415f90eb014e4df41c2809f26e202cc3b092a5000e00e406a832706921f84883859103f20a7488986c30c961a4433291c3102e2b3c88f8ad68d571c6c16386cb0d561aca883c5a320a20a742ef86a4a1d71c6c299909709da0afc9ab83bb064e0d2458190e19eee3d5617d82e51d5f45243a24b038302051409d93611b5651449778b029b57046c6ca8dab04ca3362581c14526164c643d2811b1eaa44543e68b11156e058410387868fd3119c5814533857e14cc1b987430fd2438495247e986e61d0c2318eaf06f6399c1df902701de2142299c5330aa20dcc60445338a660dcc3a145338a7e13b415f86b50a66189c351869f08c615a441288270bee44545bf86fd21d606f43f450eba56a4de45384533a20e445c29981d921d5445e0ec835b21d74c74875510786e60afc35a9197064e4a8a875c2bf11be3c6c353869f285a1204872c64b1516447c54a50e18dfa1a9a862c5411a0942760ec9050a133414434f45d98d46176435346c98aa21c5c3648744824f18740934ea7879a3a9c00b500581de03d42439004a0db048ca718d9504ca36aa824d04920a3199400b8b94a0931a94071829ca01318ec15f8691053a036c06a80cd018e005c0118607200b4ff402647e1830205143f0956ea007155ca0848638902218a7fdc6d125b13c9e7af8d4d04b63c9a7cdc0f51c7e1a9a792c28d0d453ae612d8d4e9a5714bc1fa91aa9a3734ac68d8eb904b6352275ccf251a3709a412e8d1a8033006475c4d979b2e363a7cac4912ad13e46a358e3a9f073c541338f329d6b3a8c7498eb29d4f120422d4c0d801a007c09f4c0b981a302a712c503107241eca4994ec9bdf004c003813e99ef3cdc75a82671ee9302e6058ea699cf00dc67b8ce71c6d343601c80b299ef00dc7124ce784b237f243fcce710fe37f41328cf699cf37bca308ce69a0334346804f49807a4f7c96987049e17046c6e44ea18aa212ca690c1230236277266dc2691e15334e669825b04c636ba669ccd304ba336a5f2cbe51a413a5e63e90f48a0f497439d85069d27096412e8ee89a5b09641328d249a2b3d247594d019a5a34041358e929a0334041308d14981b303474b4d0f9a1e096c7504eb9801602ca74bce9704ba3b126cbcedf04ba365a715c2671d724fb47154c05aa1630146cd4d3b84ce34d41668d3a9ecf3d9c8db4f7f84ce37927b3d2d50f293d967b28f671b520b4c79b4f6785b20b346d34f659d4e48bc6c74f499e2a097c6984f479ede3ce61358d309b7f00246df4f2b813e414a688cd111d66096c7514f1b8bf641ea6c6c25b1b19367e16f8da904b2367a6f4cde91e360b6c16e8d9a9e37372416f8ec89e2316fc42b45078d861b3430785069e1f17243b54f0d9e8e3e541338ec09e0b4dac78e825904ba096c7648fa7268234fa77cc22b22513bd601e81e49de709846d74c0b98163c3276fcda31b3a099c6c64ed9885a246a763c2a126ca099c1328d5a9d8739f41da8f6e8deb0bec9b7466b8cd61bd43af4eaf828a13b44754ead90da1e740ca4bdda6ee14845ee4eab8e360dd490a4871858e1aca3e3c54b10e21f1caac87a3213609a466b47c783021f1a280c5012399) (ReplayFast.packedGroup 6 0x6ec0a6817491a7007c006816d026d22ee0ec81db206d22d61648f7a90c728444d48af115d651c45774817902e218a44fcc0317d225ca10dccc51dae086c7e148839a9e3f241318f288fc3040c01c81008197032c24087e090c72afc4cb8ab313fe54e455c47e1871e1f8240bc329065a26623f0c66526851ee66d48f5105ae3cda3c2c71b1bb11b2e00c935e86db14841b646b39daa3d7c1328d4c8cbf2ae42388ab48bf34a1c00245b78b6e3de475e82db1f1d17966678d8d1b1d00161b980048b9b3a0416f8d8a8b6f354476482d51f510cf6681936280bf339402f8e84828318f432e91130092470c842405f859a0b446874005857e017c00281410086173496f81e9067a0f0c07780e70b6d173697892d30e8516de15f86a70d4a4d0419e8757252116465c6833d268100460038011016515fe02885d12655081681493ba800b001415f9301040a409c00290368a671c6c1b64453805a16da102c2050692017c3824377879e3a9a14bc51d0a420292102c6c125be07a401e8007203a017c00283970ce608140fc85cd052e0afc7b0429786ee096c7918cad052e3c7a1bbcc6d1a86351c14bc4030b5608842f9903b0555081602f86c125be07a401e901d057e00141628d311eae32cc7788f5b00ef100c627405f800a0afc02f814127be08149528077075a03fc68d83770d220a5a1f9c2c51ec10dde1158060858b3ae47944205a7be0f0c03b810480c3177c03041f7840a07dc11a82c51ea607f477d42c583fe389a102cec91d6608741028ca1046a3a42108c1f71d923acc10e8ca083ef07dc65e8211197107de10b928a835315fc32a4141857e0014088cf29282a3d82063c3cd079e116400b405f800a0afc34b805f01de0f0c74c8077847e1eb202fc2bf0d2e346c002c2bf000a0dcc3a1807700be214481383851ccd01de3b2800506e60afca40869f1752214202fc0050eca0dcc3a182bf01de1b2c3514005857e00141b992a2800b0c9c31d863d009a076415f805f06ee0cf43b083ad0e36463412a87e1159e1aac8288005220e1a94142900900cb0b1481a400583b201341bb86ab0fba09548c6871b0ec206f40e48005057e121c07a8697200a14cc40b81f707e5017e1b98349009a18ec31e81d922260afc3b083ad022201dc229869100be132426e84cf09aa019414e80c7019a251a088c1d90f061d840de81c906924d8484b8005057e121c077814102224be42778b4c828304ec0d489b082230c9c1a487830a66164450c8a3300de050202fc761075a06f41a4804d0c7618f40ec9113057e01dc88585190a36452422986910e0217ec27080630222055402f829c88a70014193834903b21e0c3b081c9037a013431d863d2226470c2999361057e1c0c35284e3050e0a3422980e7102d14ce56d8a63141226846408ad088a71d841d681d90f0606f40e4813b06924d841939097000a0afc07f806908a629cc50c8b031361114e3c181410353275c836897a82831e0c2c88a45243628ca03bc6fd0d864462026c3cd079e005c2409232800b0dcc15f80050e86013403b81410d3e1bf41e180ef10a2183c3604141800a013403b84810e86197c313801703b241ea03bc743057e1a8c353828d0d9603fc0808f9b10a101369bc80058c7a0afc0d48005009a07b47bb404d857e4a8c0d48761057e0eb45678f76800b06a403b82bf070a4524a4680770aa20afc31d838507760d2400787610e7218f4315851d000a05040ec813b26c2539c802911323864ff402680db053a47fc34880b119b2114c4e881231359114e2338bf10f72267a0d4c761037a01dc39c863b0c7a147428d85190282076415f937d01de0e1404f80d526e202cc07391ff254a4524883800700160d2435882c702aa539c8e18947053a1c0432588171336447c4ce40778e3601dc04f81a9016501de38d807703534a941c287470ec206f431d863d0e8a076415f80070016003c0aa904506d214b429386fd0dfe1b0c83d85e5209101de952871b0e8a1d1c03b82bf1eed01de17d92f080af197c2fe86a4800b050415f80050e3218ec31381a90d3e121c24085eb12ea25dc1b987430e8e1ad42a8807712f100163b284530c7a18ac0a0909713021ba444181d9057e0dcc0de896d02920e0c3c1897909ca015c00286c31e36119c431897688a7050444182bf0352121c240897512ee0dcc88f864b1b561a7a1afc09f1a1906a61b988d2828314cc1b98765037a3d541af86b50c76425c31e862b028e13b40ec853b0bf21acc0a088cf149606a42b48825104e1fe488a871b221614742298a43090251fc1fa923314721f7426d91f510e25122229c42d087e126c98a92a4835311c42338a3928fe290a0a0c53b0c7618f427681d900ae22ec88991c321d611c486a909d140e02be1a4870480af1ba41c1863b0c7a18ac2aa81d9091a0014231847100ae51fc45991131a561d1428e83f50fba3114160923309920f9c3838785064e1f3c1904057802e24cc88991c2800b123429d85550ad2050441188250a2614540c381892032430440987f9088606a422983e7079210fc05780b500ae192c2e9844b07a620b445a80048d6714ec35a81d9113e444c8e189f108e243544f5834924b917e61b986b286bf14cc1b98765037a051c7aa8d050bd62f6431d90970c7a18ac27681d9057e14ec7dd84630902))) (q (q (ReplayFast.packedGroup 6 0x5cc86888ff15b2020c0a5847f27d13fbe0918b8a90a738745568fef14ce0cbc853851510a53fbe0e282af0c8a0a9ca1c4f51a0d616bc56a8e0d0b5e3d444f2931b1c3a2ab27a8cf510b5d3ea627491049ea30dfc70e8e531d37484c3e994629ca70dfc8ac89929c1b387487e8ab099eb051c19891e295ab16bc8358e1d15aa201409186b91c861f548d884e71c1a2f340e28aaf15264014046848514d233d49844e0d979a383256acad51c6f42ec75c887495cf54bc4c24ad58b5e41ac2a28e9b1c6e2b5458d834520c641cc08a832f0e1a2b9a56ace3720e60c9c0e2854529ba418c15481150e1a05cc0468f5108e62b5271bc1c51c3a2abc53c83450c6219141538e371ca60abc1978a689d3738748358e0d11de4c6c4f34e0d955e26543188e9a8b5f41ac2d74dd38e2638323d4cb7309ca3fac4118827203244547f99105156237e44f445af8f5216ba5c5c3292a551ea65e687a902462e2c7f58823104a323e860907922de42e25c5c7a9171637e4a5a8aa89717048c1658499072e04ec6c581cb071e0dfc6e947a98f5240d45588df922ca0ca45c589e88f532aac5b98df92572278a396cfa9162d16be3968c8f03020df47f790d30f522dc42d78b6e991f23bc396469583023ea41be869513c51cb6647872d228644ec53c8a7320fa29da8a1caa7155e41f4556513b8a8a44ec1bf914309ca0a9ca9b5143955242ec38788752136521289dc34515622aac7f58825105e41e484d87db200a29a40458633290a1cac8b786b5022a41d4ab04c8f8e5a0e5c0e58e65072e072c836849920be047489d8c8ea0bf263c4ca905f132544ee08e8d8b05ea4022849d049136e26d44d8907d86fe4eca824c33122b24b5c1bf8b168e5b37e48a191650e5a3fac412907921261cb47f588252136208c86091690a8a42e489d907d13d11cb68b4904913c21cb435a913aa2d3050c1988c7325ae1ad4824913aa287450c8b25159823a13a47af51438a8a050c8ac914320924b5c865837f13cd4126393904909d22782824c72716e627841bf90488e4f1c3c4f18e9b0e4e31ca8b2c18f071e456a8a1c5450286450c8acc327066241d44f389e50d6a427a8a1d0a716e24b5c4f3472d8a8a427c396886d21e620447f58b7f13c544ee0a19075064e429c15383a50fae1f6488a90f3226e3fac4f14f51830215147f790631ea21e8a88cc6112859441e19790728997132c26f8304a1d3320c87491828f2f1f540bf8796a1d717dc9754663823a198a870c2a71c5d39a671d83991cd142368468cd4a1b303cc06e93389cc7360472d849b1cc50e4e1c9818f06dd435619489b0a13b126409d8397039642744c28123065235fa84ec11d066235fa848c32f134141b627284e9131d412608e8f5ea08b19bc00b90d895770ca455d503b865e0ca455c50378ad6208c41790190fb63fcca638a7495770cbc55d503582464cc27cdd31b1f3540261988e56928304742748940a00b0cbca154e9b823a13a42a290ed0f1a41e484d8e9a9fcf4afc4d94fbbaa9226c27d4c37d21a53e6e5538f79828e482a5dbc54f24a21c543689345176e1d041a1876c8d1711d43454f5f8662562a3b4c7690e5d3d5635a93c69ea3426c3fc8631278e126c8974f37828e0cc41bf916a9de346540ca4e39866241ca429c85328651fd6a978b668817102c03787718ee21fd26abc63913350ee61a583b8969f11d42388b4e98db071c8d64c0386960dcc1dcc38507710016106800497d32a7c71c8b6497bb0e2c5ee4b4d88ea2eb256ec08d27f510c6233846916c5001621884bd000910c656e843100092c0e31c863516d12b7600281c9070a0acc1e08349160638ec5b482a515b92c0e32286391cf90016abf8005148a25e463689f4800b300c0028b4d13b255fc5a689d708ea300c5818549175a26325a6d57f180600145a64bd981f203b46ab4b4d969a300c84b8ef117b22fa2778c2b3070a0dcca464ed5816230ca5adced50e9d2d365b18a9f028a0604601909716ce484c37483830fee4a747fc864b0c9e2d6c0669409169a11cc76ac0b10c6a49c2753d0ad1ccf3ae44124c03aafe300c4ed8ea71319300e73390ad104a300c75cd09b20f255da742c7050dda1b7a5a9ce8513b52d465a991bd16a13a9e8448e85a37a2772733ca9f16ca422471cd1bd16cd340e2cd802292a7254c4aa94d8841b0e1468141f783ee0832713c2611edd02465ae861301213766304926a9b571f4c3ec87cb21e645a42b54d8f954a29c4a5a8aa29b1b49bc3ec4d51aa922c32695c60d0d41341623080169a070acc9064ccf9c7221b265ec33b2819078623781e0995b137c26683430c1e1c22640c4dd242131b65d590891495300e551917f21124bb256bc70f29092b461bf833109da2b5a388c33115a10b0e388820705864ef2568c37f09da0e7c568952297d32c0c5258fed16212f6627690ad1046209c80c911523462ea695a8a709607425c4ee4ad792920e8c568c50928b92b3e306808d0a011f1e1ba91588c330d3442045af90fa1f1a2c1c70f0a7a13b4850942f226a208c412882f0dc61b9c860909b0fb61d4ca51839f0b5e18642c14949a1720cc41ce436192920d8209cd02302712ad60e490aa935b151c4cec63113371c3c4cbd09121651ca6327870f0a8e18c421695410fee2194394440b89de01bc205494789fa) (ReplayFast.packedGroup 6 0x226444d8bcd136e1b447fd837506321ea63ee8742897312e44ca472798e626522b8d06b005e00cc2b887270f524c6c8de8837a20e26923d4ce53221a54bc396c32f13051c9e393872d0f3306041be805d28251cb655585c70cc515c62b8906b00661c9c2b2872c8e4f159434a4571806600bc83587270f3200bc30782b1109200cc24c872d09f649746b0919b257a20e437680170dbe201c2e485c10ae2092434f82911cd2395a3ccd06b005e00cc393802f0c1e00cc15888490e5a13ec92e92bd10721b1c00b8489100d1cb6835906d21d11c9e393860f0562212422584fb24ba358495e848910721bb400b88068e4f183c158884924ba1b5436390510d4a1224555837d15562dcca7889e28d5341441e792c3002d1a361bf90ca8afb0dfca1d9125074100ce6fc8032800315f49938000806700bc64680328cdb048c328ce230329120e387901682b7047427d85450b8e120c30683270e06136caa6841f00d20f44846815a87eb133426f8702806700bc019906b07ea1944880837f0cda26c409180b1032a1e6483c880d0faa4bac8ae89c9134213fc8b284dd120119b644888930da20dd418c87430fba459c26691648ca300cc835802f16fe0fd61fa865113c622341cb91f5139e24fc35a91e908ce032c4ea45e18c1a13fc8e184270d4a1b0c2f088068ca7050c8b2465187ea0e5c63986b522ca133426f949d20e90fd60c7871b09321b441ba831902c64b7c3a181770a3a18ac31d84b913c6226c3ee911301622fc48e189d527fa4fc41fa8d4301de396a25cc11d016225040ca41e38ca2194c41b4033806641ac0f18fef0972244c48886a9136912e60f18fef06fe1ba4a979093136212e489a41e383c627a45b98b1d052f0cdc99241e383c640d48498147136d078e58b89e30e4e371a019d06b005e0e3c8b2856301920adc1bb81cd0d6a1b5436381e306ee13742a2837f213e31cc44b89e1172a1394a9b882d00660a5a0e6c4df09a6133465691670e0607343028295053a07645ca900b10e116be35a84cb864e41d20f1c7a922ca078c4f183d789ca399ca1741e382860cc463983d70d6a32b40f1443389be133484f910d0d6a52da14bc2a3134900ce374855909ba050c2668545091a240465692f90d6a427c4f089d3139a00cc7f541e380ba033c96b944e819f0a8c571405d86620cbc4d3402f8b5e00bcab285af005e017483581e31c3e033c7f789b3263629d20f1c5af24f600ba067c9e7155e383458d402f80ba16bc835868d0cda00bc6fc8545019e13941bf9036819f3fbc589402f8cda1b4438d8375019e0c642a2910103220d140188503154e25744ad8181242641cc83194dd0f2a0cbc08a819b15c20c2c18880a7005e132c93681e30e12021490a80232072211c1ae829708651a3602e906b0cda1a3424c813b072e1cb40e5930d13be3f9c4c8472da2ca050c7f7904913651a3602e906b0b5e19b43468f9b06fe277ca7f89908d1b45940c7838f099a137c1bf915913be22548659143065e268a336cb710cda3fac41190190d1a2c6c95f8df9155d1a36281896712d20d148ab8ff3155d19b65b88feb104e44547d489e68cc7265467a8a9280bb16bc331956500b918261e98fb288972c5c5e68aaa86370334281808d241e50248e68609085e19b4935405d8cc637e402e906b0636112c0c0838121a60e040c08545179a052490986e929ba41cc7fc87f7253a40ec288864f0cf219fc58291fb15f610fa225c44b1fd620bc3ed88250ff2208c86084e50a8a1264374837f1fde42e48029537263e1d5452c851114de19e433f91fb1f8210fa225cfef14e50c6e18d8181179a1cb218dca7922d62aaa02ec5af0cc637e483590cd00b90c6638d86ed058e311202ec37522fa3fac411882f20321f6c02e844b0d1a0abc870405d9fd620bc3ed88232032209c2728499091a1a340c8834506ea1c6c04591fb055e3d442aa8ff311e62a4c1539463286611dc659837b06320c6c7ac92250fd601741fe8f5688973fac414884d105e1f6c4119019104e1394246834508961a367f9900514d1112e0c883750e36022c1578f51002e15547f98a9d08de0a9ca3194331eb20dec18c831b01c648943f58d6d0bd6112c346517d91de2aaa8b5cfeb054e0ca441540cfaaba034400b80cf0e360e3c0c78fc5029a0dd41a281910da23aac0978311007a5582331c5af20d6198a35fc64b0d7d198e3319087240a03bc07c82a7016234c2331c663219b0a9c866516986fe54da866c37f07421f4c86687d49ebf0dfc7af51438e363f141ba86d110e20d0c8a14663854e1a5438d818f071e45947e284cd09be198c4f1889b1fd620bc3ed90052866269c1938329136e0dd4368887122870dac3848257108d1a5634a8aab1ef226526e9c2a7228d1cce2a287328d531564246814709d21ba47d4878b10260dfc19887cb0f0e175c63983210d521e342fb90c10a8a3fbc6e990b8a24b1f4c28a912496ff0dfc8ac47338e6647bc5bf513b81a25572882c2731e512236091888ca1d30dfc72981812636434c4f0506daa5e46f4836905ea1070cbc5335017865e429a7a8c1d703aa091a706c18109d243a256cd08325d52b5697484a090a71ba42ac91a30292405a2d7c5af1ea241ac56a8e0d0f1e214a041c6e9253a192c90987d306fe193c8c481c520c641cc08a83270e1a)) (q (ReplayFast.packedGroup 6 0x4e6a060c0c1005e10d406242c381925022067c7d3191e1f52062c0cf058610cc893865d009212442a880b702560312219c2c3224e197402486cf09ea154405b871b031e03241c791651fea3f140a98eab269d0b0e26582c301920e3c6fc9165072e0dfc219834f0d7e26d41948f968d7f0dfc3a68397221a120c40b443386fe1ba40a182af086626d419494c70fa61f2c86087870d7e1d52219c37f0a7e52d499a843309d6184c4d544cb8dae0b0c29f916509960dfc374839f21521f5428a872685870b0c6fc89e121aa4432161c89513c2443484887f522c9045e8568827222a208c86087cb09da1ba41bf8331028e2b4441c8787217255f41908161022e0b0a3cbc37f06621e5a096c0b702591fd626f848e8f2f515c0d6466d8aa21b3c9a7453381623ab4a11443581820dfc198952306ef0ddc1cf41ada1520e7c26084b722d9033e0d680cf08690b9e17394c6886b0dfc6fc89af298e52cc1bbc7d50a2a54820d6c0cf06620dfc8778376819f033c1bf8375071e3eaa067c0cf031e10d429981ad13b514ce24194b5156e37fc4d7443586fe0cc4a9790ef16c9033e21a80cf12a6276a067c37f0a921d3438780cf2176120cab3933510ea21ec275909b21e61cbc2b6843b08ce065408a8533029a06dca92453393a2267c8fd89c6886b54bc3888b64835b06dc0d64377aa5a2c2a067c94b129a53643fa89d68183387401795290182033a19ad1270cba01242a88491025a073400f80c528e5073689386cf0aa212442b1818f0e3638643a0902b028212aa060c725128603040e684f5224e045419a812b036e14fc0d6956302fe0dec0cc90790faa20941cf856b064e13ac8a28840818b05340db818d0ac6063c38d913b018a14d46818434866b449c367855109ea19b4096c71b031e0dd40bb812c839b37e40e642e788ce36320e6c9dd215a20bc3ed8827222a547c58889dd0662063c3928943071e459426684df22860e941518ade81831c944a18b6712c2449c32e8549022a01240e6814d1bfe06dca13812b15c60634060833500460dec0628797073d073689386cf0aa213d44b0866d025b158c2a8818f09221c6c29a91270cba012436784f506ea0c643a4812d210a40aca2091130b46208430080230e12028c1738532819f54a40178897039a0ddc6fc80cf12222c7414b89e8922313d41cb82b722ca137475389b7065224441a789a706f23d12488c9011133399c30440cf96e637e4067404b8096108a067cb1713c6046c19b84f5072e459426e84df11320d3c82a86b51c861f5406783a4913324045ab84ef256a3ae43c6437796ce2c446fc89dd1a4220e20e6c8990dae158c064838f056e45941bb81cc91332db44ac8b6712ae536475389dc912f1524a94802f11322444489854909ea37e448a8147112d24564f489e7112711d4449856c912f42b42768331104a4b8483c87f921362c6c44b8b1c92272dcc5b88b170652226a488c02f2a52152444c89131221224e41290790ff2426c4494913912a1b5c8b284df20ea123c193891313d2226c4f34913a15a209441787db074a3ae45724911aa5200bc2a48899112a2dc45b989e30662226e75c87d5286522665b68b6716d611d4733856c912f3d544474895829a06dc099952491274f1c35a88618c6221843974891a3b2401a447c4750c6233cc430d12f22de0f44819485585463ae4a2c468b8c621a2a424c1d703b20a52420c93d249120e68f690ac8cdb4d3c08591648c1314fc856856b09d6273a25cc54515b1112e327957a85631c3c6e34085802e02120adc11520c500ce9fe8608805f00bc0ad8789056200bc019815b089612e4a2a84b9179a12e41c081811fe61e8c80c90790fa615140cc81150cda457455c466d8a060d3493084df2aa912e625c866d14e60dfc09187a1a2ba1a560588ef08cdb151427282a322d1198e04684872a9912e625c8fef14b112e61a6925d24c2137c281860f057a022c12792fd02f1112e0ad802f0f120ac4017803302b620e41bf8163068a112c5548feb2196209484185f70d29112e1a28545078a139485091350d6a557a1e2c16306fe2aa4925909f221a0cbc43a91470d6a298c83c909b195a198ca51811504d20652158d06b005e00cc0ad84b902c60ac4ab2844a85630ac41a684b902c60f145e685e1a20e2afa1e2c4b902c629e409188f311e247d454982b70c1a023424383c50bc10ac625c81630a8a0ac48d380b10f4229e43368a92856312e40b1844b10aa0604272816305622f3448a8917157e0df47f981491c4a0cbc80c88eb0c7619643e9846307360a8435142b18c1e497415886b51092218448b884090ab12e40b18a79024647d4549848710a9058e38d86d1068a383c8ce837502c618148ba87430a4218ec34b8177018e444a25cc4b9107306042a28ff30f461c9e83c94348d2b498492e84df0d6a4bec331c503060912e6558878907ae2aaa0adc4b9005e00cc83586950cc6056c3938c8710720e5c64381cb22411c9e1938c870d1a263a331c6632636321c7bc8aaa8d2b12e4019906b02b6198c87e8327221a264a331d0fd1329056e25c8033005e41ac5bf815a8ae354bc554415b89d204741938545111e1a5439386630d6a056a25cc02f006641ac1cb85710972321c0e59121093204ec1cb81cb213a4c3441cd29f179a26c225cc4b92636) (q (ReplayFast.packedGroup 6 0xf8a095c60f057a0d34045824d03e6093c7a884f50e12137c376940702f204ac098885b004640e412a902320c20dba08bd2a7022e13041fc41178ae20a5c08b8305a96a2b9a14bc995052e29e202ec2e701820594953805d02660d142a48305078a132c2418501220e2ba49e48ad28a033fcc75c87a289070d1426584831562420c548837f09d64e5a265c08d0c1a493433144458c7202c48a592d10a261112241c4cb21761ba4241837f10f644d487984eb0ada2974233808d0c1a140452f44cb94d20cbc42a43c5a54e43f41e24457868a113e36b84ca860b04cc27a87f506090f162a483c51555017617380c102ca4a9c227805d08ae1824337918b106d19be84587988c13501c247445788ae462c4f493c91399115e84591770c110176953805d08ad045e388899280bb045c953805d0cde1b96198872c80bb045c95386e50732451c02e46e5a54e045c1bf899514d242b4282c82f0fb6503208bc2cb254e123ca0386e5022e4a9c24794070dca1414198866e8dcb2624275905e8cdf432488689948a0b4a9c247940706fe2262227c0c102ca4a9c2b88731030241cc198911113c50f6604693e282cb0b9c06083d90a0a1bcc0b2844f2a922c6c8458b18889f19bc3ef9549163a1dbc1c091fb0ed1059606082e707b2113c28286f30a7e13d40b2954906fa3fcc81b901909d6208c839906315fa15b41938abb022a023430984630dc9059606082e707b2141437981650cde1f7eaa48791a20e2af20b2c2e707b20594227476f8a7e37b4584476995fe0524275847711d51bce83586f314ea2abca5a8aac8de714fc3378ab114ee1ba41bf94c70fa61f6486090f3263e1d542b68f6d1536192c23193e5152119be27a866e8dd752d4549468994f2120c52c466f8a7e224a1f1c36523ee0daa0b2c6ef0ebe19bc00b83910ac213d4045834d055e3d4486d952727260594258848b246a0f8c14980fe82cb022c15784910262059442281ed048d05961cb816506f23962282c0c107b2141433386612a9219ae8de8b168ccf29cc55494b5155514161ec844f05ce030428286672a922c4a333c0c105ce113c47785048cc3552458a4505954e2aa42a588e311c21bbc27a875f0cde436c54b850514c640143ea90790ff2426c23488608a0b1bbc3af866f152e238447190db0c9613d41a695270e122a342f583e908da18c4344876f10961444887444f87b203041cb81cb20d6198422784c189821414ac081452b0e2c72260d08b28fa12feaa489b6889f113c22bc9930e222ac2227c44f130a52d44ca444f8a7e13b48568823104a20bc3ff90790fb6115c53a811b066e561c41891a9032a0e9425f851300d2029c15080fb089e033454c4457a15a20bc3ed8825213641e441190c10ffe13b429f866702360cdcac38831235245bc0ca83a5097e130428980690e5e029c1508679020a03ec2278e7f243e115c54e466795ce29e2330c3f90ae3263c2b88aaa8a0b55244da43f99c723eea1ecc2e70dae1bac1ec43e3aa4e408c12343d98a0a14fc06083d907c60fe48c589e913ca0dfc42e946287f3060429f908b28fa279c1be884328c50f8e16583e31326045e08b8ab087c70e5c0e583e31322374c4ca43e387c654bc55743e3a15a20bc3ed88db07c60d0c80443e3aa5e29a21ecc0c10a0a0b9c1ec86d728fa23bc7f9907320320c9c197882313465354ab584eb13950f6637786d709ea1d7c325866f07c6264c54d88ed215a20e43308823022a1ffc258926307b22a421f1c6ef0ebe19bc36b83e306860fe4753899087f314fc1fc898b130611bc6c6900487c71bbc3af866f0c9613d401886d70e1217ac1f186671322239c41c8661022a55d2333c3f91316260c237844d28950fe627a84ed215a209483c87f92136223a1f1c4f50dde1b5c384875f0cde199c33587df0de6124420d956b108e1da400a800d003e43d40aa83f907c5141617386d70a0a1bac39347698a42147c1c88fc50cc11c9e47787268e6338e44f047279c72277a282c2e70dae1414375c345099741d426546618de618b6822875e8a0b03044c783311552226c55342e7818200bc31685050c6e0b9c3309549161d1986845906b2a922c42173c53f14e2363c7fe875b0cc20dec1738a948d7f1afca3e9549135d1afe538829713191416017862d018218dc282854b0d7e10262048d508d7f18dc282854b154229c46c784750dde1d7c2b6864b0cde2094413882f152a426c88a87db223e4f1ca8f923b15161ad44c6952714c118de54f9549161518b6060802f0c5a41ac5f482cb0c6e0d14281853f0d7e418c7f981152032208ca6a856d09d6118c5a8808d0c1a1b9692684268d7f2a8c71b8aa48c6f18dca3e89dd2116276a31bc98d022e2a92316c50520d618b45508b6321162daa316c54b0c6218b423a856d1046209480c909b19ae3fcc552462d91de2a7a282caa316ca2da422dc53f081311d46bc4185a24e457c8b9927b28e607320c1c37f129102b61c780d11902116a035c4ef2026118c08d854d25c643b4282818503061e343c886e10dd61b9483c87f317de065471880ad0d6a1cc431b862d087a206403584088d7b046c2a592e321da14543b440cf86fe033c1d0403f807e1af2219c18f071e10ca265c6d702663f8c1a2956127221c1221ad3910e1110ce7e2925a8183387406040c586fe) (ReplayFast.packedGroup 6 0x151c3cd42f385e638ca17bcdcd0e6d0a5e2e484a4831b11246e1417da3b2364a0adc2f505ee412a0a0c635225904e68f3812a826b2094a68412b829a06dc0c68bb2819f162c2ce86a881830cc44154091879a0f3c68240678e3610ca02ec37f0e1e43e2018c6cf012100be01780c1006201743c484fb2336147c3ae861b190e033c033898d2a5e2a8a067c4fb2336147c3ae861b21fa2a92035d00b02fa168a02ec03100ba01ac041c54d2a1d01ae018805d0a9a01ac04180cf025604d4aa48e39136904d68de8e39097d04ae45b854d0dde1c7c5f784f90eb2313409a406b806201742a6806b019f13e470c406b806201742a680c10106033c556899114ea2394474901309f22a3c23f8a990aae0fa403540cf8106017401888b70a9a030480984f9189a04ac06786ef0e3e2fbc3ac8135a1b638c2067c995019e2ac2095c305132654b453b40cf94f2121454984ef0c621af2041c05d00621b5c8258135196e153427d90ab202613e407780f923c204e4842870505ea214202ec03100ba559401780c100620174041927b019d020e902847f0a9e13e4550898d15162a540a384ef01062a94374893a81072a2c2779251176e192c5d4917124c5017601880c1005e0174095906b06fa06040a08b6912aa2db4a4b8509010505068398327220e152c8de906315be0454386412b95422a8c8358dd315490176017805d20d6019a067d5491c7226ba033ce3916a50176060802f15462634a97812a8063030402e803100ce0a5c29f815b224e045436780cf095e497c0f9814106520c6ca9588f08637197436783cb012313d48b3855122560244893414183e6449c08a8a790282296214bc297224e04542a49062852f033c25781f30d9e497c893811514c62aac0a0c37f0f41033e32e83cb09ea1b3c8b385512256449c8c694730123050438d86d880cf017401880c1005e024403386bf019e4604aa4853f16224e0c5d684eb0fd22b3c57c40cf94e20ca40678aa5214e0dfc1bb40cf91ba237c92894ef0cb64392033c091153e0df4067806712961c9448e8618819f2a7c58589d70a9212d2048d14d00ce460487e80b10a7e2984151857d1549019e54f910715b500c6060805d005e00c4048829700ce033a0adc15b224d033e89381150636033c5c58a7486db11d476a40cfa24e045415380ce863707cc53c8aaf0652449c08a869528650b9e83c82a98162065214bc1f3224e045415481f3052e0df489381150302418c2849496855329cc5c58aaa83e719741e591270d9e154427a84910ac21bbc38e92510e2a53ac8c28bef0e061d1430f906706a231142d19473069a05a4806876c812300c404886370a7e1024552837f03e50246018871d06f602440f9853f081107ce29f8aa114e211d46c694c6812300c438e837b0122140c392891d16162d8c54f894b030241bc1548adb069a385a048c6bf0c6d00c60f982e7012200c40339127022a12bc18d836d0dd21b94a33436d895e449c08a837f063500c60188067a24e0454aa24031a24e04541a1865d026a12bc27a914f0aa212443688031107222143a49229210a510438484df222640ac0339038863720e44ca409185ce07cc29f872501220db41be839b08b6257c5b5894f175a10c45a7831b16b90db65508aa514c211d41bf8d8d231102460f982e70a7e0db41be917f078a116c5b58bad08c610c40488b4e878b27745a689d886db14fc5508aa508ea0dfc2b6882f0fb6518a173c6ef0e2a0b9c893905705ea44e2173c3971796072c38e837b03e614fc173836d0737060429f917f108627648c4899e86db2a84530898d08ea4624863908085cf2f2c29f86d1068655ac8c28b4f09c615a441190191fe640244c641f383e60b9c1b684af0e4d0db62579127022a2aac3cb898e85cf07cc5b18a9f06fa3a6c5b341f38e2a07cc893913905ea41620f9cbcb16c62a7c4eb8ff3066240643e9871d06f60a9c1cd41658a1206b2095d06b1549045e1a285030dae04cc7f18173180210d202ec1650256030402e811706da07cc173838103020f1429f908b10860f8a173c4df095a04541c088ab0dc20e040c086610a9641748f941f382560db40b280c105ce017408b839703e60e041ec853f211621741f1d4c70f210f661cb81f3078b40ec768866086db04ac0b2805d078a0f640608165254e0174095811706da137c29f815b09590f6606082e702ca017408b812b078a4a9c1cb81f306db14fc0c0837d10860e7c19485e083e70adc27a808b069a183c1278f51049a07cc38481f50d8a41441ec900b0b46095c1bc902706da31f21ecc0170902031a1e2d2a7052f552458b41f389ea1b4c25d4131a0a21f9a095c0c100ba0b9c0b28117254e199c060853f025607cc14b83c514ee420c53394c702621f640f790f30ad60adc27583d915210f1629f86890e1e0ca42ff429786fe07ce53c812b14d20adc0f9936f0546077c75941f394f20ca429f84f5052e1c0c53c832914d214fc26d866303e50a5e534860d03e72a4c27585050ad504ae29f84f501160af41a6860f049a07bc095837f026207cc1948a7683e7183c85086b50e121b84a03913509d61bac53641319b560e7a095c60f057a0d34045824d03de14fc53c8329025636aca63412b91e6183c15e834d011609347a8839706f607d409586c50da6402c2d1825706f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353a20bc43b087a3ef420b8fb280c71bec031462fa02618bc7de470d81ce3dda379c08f260e184499f462f887610e431746eb86fa0e0c5a046e5a8ee28b236ad5051f851b4e234847316911aa690180cd0cca20b428e84c9233519ae5c6821a8ccf27c41e989f48cb70f4c51c465584f63c0a2d4c6450b523f2231bc6450bde3f22317cfc9284a3eca2ffc547294517be31a863914a516a631c863516dd15c6a148a4e83e31a0c2d381f08aaf35ec6ba82671b0d13c66cb8edf04b23bca1efc1c5011a1214317411b88d25502019c02f0066055c041818502360f7c09d82e709e22bc21efc11b030a020c0198dcf023a449c017857115dd046e0c280830066055c08d8dcf07be13c62788041026e53a4087893889e3353c27893f905663dda1efc0830066055c08d8dcf02760614173802f07be440c6a784f127f20abc7bb44f19f921d0c135866a871738bc67682651be906161c584f10066020c2b88ab5056617bc0de8185077d13c61c580830066055c0178af105ce04ec8588aee8717020c01981570236373c09d838b09ea0acc2ab813b23b24bf402390f5026e53a41c2851f27e50e2e01981570106046c6e7838b005e2cfc2788b3d0c6619147e444f1805e046c6e783df02ae0af43078fc3065a3e4c2788557a2063dda278d1d9047a4c1ca828b2287bf2b1c0ef83391dae221c7c9438b82760b9e0be84f10a9a404c855848901de03e41ef4185805e0e2c5784083806600bc04182e706e62bdc578802f030a2bbc08e86371c3e29aa0c2c02f030a449c32d8a6a85cf0de417380330106155cabf85ee8aaf0de4002811d02ae04ec0e48d8a85cf020c173865514e64ed40de837885cf2ad41bc414186aa4daa041c03301060cb417340838066055c0a0813b0106046c1d98d8a85cf00cc0ab814102763c2a0a0c033065a0b9c27a84910066020c08d81570aae0ecc1a49311180e4bfc60383a707662fac0a08bd5021e5014a7d45578236055c6e485ff1d92155c2d48f528bff3c4497e87048aaf09948818d3e866b09a467542e780660cb4041803302ae046c0de932f0282395a0cfc2071d2105066c5843311ee04dc700804104ca33ea041c3790066046c017814116822494196808315020cd459a8147226e0b9c3c6414186f2046c01792051c3e11fc2448485028e050431b86e9150629ec2ab8a7c828300bc5438b33168a2ca40c0814081070e0c33340338bfe00cc0cf8083077226c22ffc033033e020c4d881b906e6067c01985ef8caa29ca280cef503ca011c0b9419f810608340418033033e17bc25f94df0a0117be0418033033e0dcc280c9e10a9618e44cd85008a8b1624aca4501aafe263a271c4f723b231f42f744c1826e3012041c033033e00bc4df8df90f1e2a02019c19f010613042a7933709c60dcc55a800509f200cc4d544e3a66e138a260c4c1041a17fc55a84bd000a04ec32286c502463792260c4c1266e13ec83b83730a0113063698ff1000a151426086a90c6a06e453b86e90e1e02c46cc8c7f14dd1aa60dc84bd14e913067f88005024613043398645016218d46ad86cb1bc913062608bdd097a2ab2260cff1000a048c2a281c7098221b43ce91eb08c602c431c86a88da712f432281c91cfa1b1631a863913c91afe4c292c113251af61668d268107067c3c780828d57234c2db46898c86188c93a44a38a962672095d1bd15e9020e0cf86892aca020c017812b14d62a1453f854b0e1e4b0435c84c1024612dc273886510da29ec86088110e9e128c1e887891506193c53e808d283904ae1bc84fb005e1e244b186450d2a02c40958d488d2b18d431c8b428d1300bc4c389a90cde04ec44f81bf210e0de46e7466f8a9a06fc807457b87a62c92095cca300321b2c09543df90a24c04a20901e833f15ec0cf89e3005e08345a0419f83021a243379337038e0d2c8558005033e2c742038c6d0c722c041ef86452505067e0e391eb08c642ac0029337024612f42038c7f033e2dd45ac8b610c6a3b620cfc1230162067c31c83048cdf1a244db866f13d2138e1b984e28cdf1a2405889b70302152c34a80051a4219ba34acab50d1300bc4e29565016200bc57b8181168e152c0418b3b024619be35c819d0f3e21bc9ed457b805e15ec4db8af7037229e22bdc02f0af62aac4f181b9168119ae97e8ed68af719ac344866f0a961a5400281230af6071c35591ea8af7152c4ca857b0d57118c0588639060a1aa6617819e8d2b42ac7f881c113291a2699b8ca7132919be55881b913d119ae0178a8720b62712333c1450302213c98c8509233d19868938aee8cb7045431b46558cd62c5231bc1810c12484c3ca916e8c130e0ca4b45ffa37a26d22f0caf5237a2bda2eac3e7246d03ee04680fa8ae3055c2b845bd8d9e04ea2d4c3b51cad15f61db8e648ae3001409d90b08ad3430464e455789de24ea282c4690e5114064c284e3a9be12fa260c6b9236912fe2d48004831705440c5915a82eb03b4074817483c3193c0f044bb89e2153487a8e31204616f412544b588ce21e2179c2f303c912961c18d668907175432a43f7818e0fda22dc2bd2231106e36a841a886b0dd4355443387623642218c26919fd102633d93d0819f0f3406743938e3e0e4a1fcc72110e10f8e3768c4487b3151466a43c5800a28921cdd44724290dde7a894ac860b) (ReplayFast.packedGroup 6 0x1d47b083f70832353c0558fbd08760a2421183cb280213cc21383f1043a1894162428987ee10646a780ab1f7a10ec03a85c503aa3d8407f90f1018e0b14312938f0c8e18442fe860723564d8414482c70db63aba21dd0230e4102ae20c83f700ea02ac243843a815733147b084191a9e01d41fb85c520463ecc2d38fc309063f2c33e80aa8b4f01d434b843ba71e0fca20cc3f71ec2331403a937100864d045c68f2926fa026c6b984190e6e3ef421d8423098650041f8821d0c3e188435291390c8908762e281d5043910ee878822b1f963c0c33f861d089208d220cc3f7008602cc0508cc5006a1cdc7de85e308ea24cc9018a3487ef3ddc662843b07ee1064211804523ba044220cc3f71f7a3d8476b821300ea00d42dc811119460064008937d013e18940118643008a4c1ca3f846714090fde1fd80751eee3d8476b8213005603646b993cd0ee61dec817881d07ee3f0c2d68be727861064088443b9eee10ec7de8cc5006a178c23a8933146a4aec21d8fbd198a178c01a8475146a3d8476b82130c1e280a21dc0751eee185c06c8d7307ee10ec7e140759f92169c6a7863700e919ae0708e648c6f1c9c2d3862f9a9e3f241348f608b63038c73245a79f9218bc07880d701d23ef46b98cc50cd64dc45eb8f291f86169c34084050b623c0c112901d0c6d19ae76b82611e52027c05980450c6f10dc7d9462f8c5e4dc4701462f9ec23f241338ed68be71a1c10245aba7124d722d4c61f0d4915fe6628fb32a0a116a241c6932341116e01685ab279a4c9c9e1443b9dae16b46628f61042600aca8293cd0ee61dec088902f103a2f9c9e184199e060a1c7e543f78b721a5c148c6430c4a044211ad4530f6a120a111ced7198a097c2d28f291f961894139901f2b5e35cc3398fc3043616b42e79285264e17ca10ac5c517b507ae21c8fbc81a703d473240ab8442096c7948027080616ac9e1857f107e3c0c3bc9285050a35ca03fc097012a1c7a03ac43b1f7900d601a807500fe3d842d480ab01a6023c50481eb171a3b5c10a81fd1f8608d478141eb890e3ef47e4942d086e4e447d940d38b5202ac243807f1ec201d401a88bd117e331406981eb0c224c1c3528ba10b86130c30f83f1043b168c364864683d728245c682131dad034e66285a90156121c7de807f1ec201d401a8fc908b650b4351843714123ecc1098207043a011420c840f1dae3c0c7c981eb26e20a441728364815716a403f8075006a22f451980ab01d6034c01c8fbd1e62088c8428fb307fe3f0c348801907ed088e7de8fc90d4e10dc11146178b8648d2055ccc500ea00d451980ab0bc710142008fc30447088c7d945a980ea1cdc7de8035149a01fc7b086850d0e19fc7e48fc31f9615c62dc91a0885f035473240ab8e6e3ef203fc075006a03a403f82bd141202ac34c866a815700d403a80f11f7a3f2431c8437149e3ecc38d8747008a32649c3407f80ea03c47de80e901ae00d46248c4b149a11cc2348a33147a483c28e852f085e01fcad7822f084501fe01a8fc90e8e15c203ac0351a9e01d4055808f00fe28242d48f610c2e29342438fbd08723ecc9c88fc30d4a08242f18f028c2f0a9450445a9815615e60798e64815701d46a785790156121c7de80ff08723ecc1f98f770e5250048ec871b227102ae2bc8035015629322bcc7271a9e00d47de843b08723f247d98579057a1a64504901d043515e601a8d4f1f7a10ec7e484391f66170c03a8a4d08d228f42d2868880eb353c01a8a3300ea105c7de80f71ec20fcc7bb8269007a408c7e492f11f6618942e283d30c8e46345224417887610e47e490951f6502ae31a83f31eee4e3c7e44075806a28cc6a78cc500ea02ac7b08f7704d2408c7e48fb32a0a10047e186971f7902ae662803514660af450480ab1f7a1a747e1821b20465412055c43b080a3f2434c8fc280eb331401a8a331a9e29342398fbd0916111c2d480ab0c6a3f2420b86430c2e01d431283f280eb03946b9804f203e01d47944417993216e436a40358af212243c490131f7a18bc27c930f082e03b407380d51ec233146b9804f199a373c01a8f29269a049c7e582911e06081c3d7825d1f861a447e440358c5e4c3c20b80e7198a15e424490130f1233346e7802901aa35cc0768f6107f6027c9b880b31dae01141098fb3260e4f344b780350ee9105e317857909123ef48098d4f082e18bc2bc91a7091218dc7b080ff058a1ca614687158d461a9412b85b90c8d18be3178cc50e5a15e424487148c5f18dc7b0857909123ef480987890c5e353c9338fb3005a10044ba8a31199a373c0ac8121093639947c98a131f9a072406a82fb144235cc76b82a3006a1dd49e6462f8af212243174637856e15e639485791ec2312462586370a9e1c6c3a287470b82190c815862503263434162472d81ce3992394c729198a1cb46a785791ec21cc439bc0ef1cc91cc68098fbd24ce3ecc2008a350d0e19fc3428fc31f963f242dc861f240a18fa396c579014e18dc2a7871b0e8a1d1c2e0901f07e515e62bc80f301ee47aa2bcc5790e5313e42a786368af318dc2a7871b0e8a543c3a385c1203e3ca43948ed704be353c07680f10af11ca65c28cc52b4e408c97e86151f26373c7e181592a0a25d2393c0f91cc9105e20b8fc9172e1c8621c8fb28e3f44146b947158c5e)) (q (ReplayFast.packedGroup 6 0x18401a802f00ea3c0c1038ac9012a3f0c5f3867d0f663f2c3bc8757171a468476b85c3005654140394095998a3d84781820700ea16e48d08094817702ec0d482850352169c0e780c71f7a3d847e1868700c200d40178cc5080a116c59241a980ea073c0638fbd1ec23f0c3438061006a00bc6628405164a108c2e181fb0351073e05d81cf04560a1408841cf80ea16e40638fbd03f63d846628035005e06a6781872d0e6e3f2a063c5b1017702ec7e18f611ae607ec01a802f00ea031c7e5867d0afe0aac2e187bd0f6e1cc4794861d0132094a063c0c7050e01d430f8570818f02ec7e18f611ae607ec01a802f00ea3c0c0d982050cfa46847e540bb83f601d42dc8747012a08ac14840ab80ea087c08840959ec235cc7e580750b7233140278035005e3c0c9e0872d0f663ef43bc8781082a407c7948099040101861598cc500ea3d840d481cf00c2084c1108ed71f861a4434b80c7171a17ec1624061839e06a405580951ae61ca4149806101c61a9204ac1cf035219cc7b08cc5006a00bc03a82811f960aac3df87bd0eee1df404a8fc30afe407476b802b279a173c3ab4095809e01d42dc86971f7a11243ac80bb07f6100404a8fb3246a353a140c04f0ce600d401780750d261a447de8fc3080a1d643bc87c10555073e055828f03f606a43398f610156331401a802f00ea35cc0e78fc305023f2c352857f05561efc3bb82891dae00ac13293cd1a9e173e1fd86168513121c8114281839e0a220d4cf610156331401a82811f8608840d485cf016a0a4c3948fcb0cfa2b840de81c314ca268c0a284ed23f9173e0d48f61198a0a047e18221015601d46b985cf1f9615fc2e186890e63407c03a46899ec201d42f9cf290222096c5c68d4e8b9f0a1c0888075171a1d720d4c0ab03520a3e142828f0776169e113811083533d8466282811f8608840558035005e35cc2d38fcb0b9e19f42bf82ab0f7e1ef441e881b0be63ef4202844903524f0a2f9c0750b86407c7b08111044e0b1407783c28b4f0a0414480aa8ae301d49c6811085130a1c1448110850302ac03a85b9039e1d745c68290839f08ac11983bb05060442055c0ab056a02ac3398f03198a00d40178f61040e073c2d38fca839f3c0c66280ab1ec2073c7e182070ce600d40178075040a1a246b941cf840e00d401780750d221a5c7e5872d1f7902ae7818cc50e6215c40558fc3039e3f2c140866b1ae50a06107805127821c9c3d98fbd0ef210143ac41cf8502331410780511ae601fc7de84052b461d6203fc0f11a9e01fc662820f00a2073c61f87b307f61e04100c0bb088e122a055c5711e06080413e8fab1cca0edc055420180ea16e42b88f03198a35cc2f98fcb0e4e3ef4100844900a201d49de87b30f0202ec04c901f1e5117ce03a85b90b4a15c2100c20104163b5c7c9833f2a9515c63988f03198a00d40178f61040e17cc2b88fcb0e5a3ef406c875d80ea0fcc9c78f768ae33c0c39885f31ec201d42b88689851a044434482c48eb301d43d580731a9e00ac5c68ed68be733147b08207006a00bc03a8d730be63f0c2dc85711f96514c39687b31f7a1de420a8be08be73d846628207006a00bc5f385f30f663ef43bc875701de4c5a3abccc51a9e3ddc942901d2a0915c62b880748e8f43c403a4737a34201d2398c2ad25311cb633f85a6882b0fec20a93cd005a3eca394c28f077d1c060058041116910ee21d87008e4316142c786468bd317a42388467163d06ae0d581ca8db71b6c45e471f96962d542328b5e8dd71bac54047019f6a33042018fac8da711d436946db805e248a2fdc5b90c4a076430785fb22264d842d190d707f11a269a092a9171918de66c8d43093635322f4cb2308ca2cb2269c4d302f104f6006801f0279088e11185e88c0f1704a2645fdab5233b22f1d34d0e8916b62dc940917c1169e81494528b3b00bc4be4579959200bc5054483967a00bc526421b8b3a0f3c822821a88b74874ab6443b88763ebc2028cbe88770ffc2008cc2882f105c7df4427884e3adc1678d94884f0b3416c8db887ef0fdc7db44198a060d3a204c4091705105e76782611e4510262048203041e326a204cecf1986080478043f79e42098476642898452089c14443178fc625aa144c7570775088e2648702843b311c61e849b177d018e2ef870100c5000e00180ba84370f3468241eb8806116a069c04f017502ae18b8f92806b00d42bc80aa806b02ac03a81eb0b8a00f401a808f03d100d601a8d4f01a63ef420b80aa806b034c10d81eb015601d45c6808f0069034e06980aa843707ac9ef80aa83d707ac7bb40359ec23ef47e18687015601d401a90951f660ffc51a92bb126507ae39680ab80ea3314055821b031a353c10e8fbd08760fec0f58fb3203a08ec1128fc3189e3c0a0c6c5c50b4a3f2c9b88b8d17ae03c479480d703f608947e18fbd0c3a35cc781867b0319086e05580751dae086c6a7822305123f0a111ccc5043a3ef410d8d4f015601d420284391f66170c11142898d3216e480f9372843708747de8cc51dae00ac055807501ae35cc027828907f60fdc7e1821b084601cc02285c30ee602cc2d2881b013e3f2c2048f2887ef35cc7de8075006a1a648788fcb1ffe112423a8a3e851301d4055821d1f7a331401a85e308ea28d434c82bd0436280a10ec7270157) (ReplayFast.packedGroup 6 0x1ba40a391e507b1045e27d854d02b644cc5ef870481eb047401781a9032a0c9c3cf870510de184c03d8187293101ee1998aca805300bc2748c65023a2b54542402389f6008c2a795651c3e421c90284f92336118c23f80f901ea00a4516898113fa28e452a8a43028a13bc03d8a1f0ba20cdc25b840b02be292c507878b0d9e38c425d87cb06fa2fbc0f786e1064900a6011920508fe13ec70f95650a9e466c27c802912e627bc51083d5144613bc9318801100617dc88a83751422173c975917b078a0c9c2e540298046481423f84fb1c3e55942a7919b09f201ec052837f00524292052c331065225c2014c37f242600a203dd27b004500a64fc828f273627ca011c029145a295c2a3811b14aa18c40118e1d143e045c4fe40238052295c08d8a550c6223344678a2d0046053c0e2950f0d7604a41558345011a01ec28e852108c603ac06f8a4b1472029491086710819053e0148a57023629543188547145a260419881471c3a4f3c4fe411b8052295c46688cf145a1e24646861b130227f45258145211e287c0628a0f0676013c51c865b00de15c43548a42805300a4515814f145226b408d414f915a22bc3c48c8d0c3625cc4f783c5028a4ae4508804f14420f4c0628a01066601bc2b886a914450316244860f057a48c41a188151ac1025621683e908ca204c3fb843e809f13ec3c4861b0912536c2e3860d0686329426d841f26262e5c079942c805300a40e287890c8a17bc73e4029812a013c0a780c508fe404c0148292829f186c0a782938afe25fa0a7d52f13f628745249191096e1ad449f8a36809f02541bf8293009e25fc4be814f12d9013e14985ef012a013c2a38ce2809f294c02789fa85270254149897f018e25b2149d52f09f6051c30d8489149213a419882931e2628dc30e83dd0c9a15c4232806f1f320d0c506461d8662051c244861d0c9b1aa4520461d8dda1bc446388cb0ae201bc50682b70c1e201c91842938b8e18341a18ca5141a136c151931300d23cda062c029052625fa014d52f00510256a8881bf191a42ac3a58095148228dc0628a52812b1d2c1498dd3012a291a2f9ca41146e294c789864f09f9174608a91272891173e08a9127113d16c66298c5b087a2e9a2d6c1492989169e4028a46852725dc220897c818f031c14940ab8a8e02aa2bfc971100a25e22b8c4ef0ee2511225bc4ef096d14460ad86d710b1141621e8f628053294c01489fa89fb0fa443444b78a8204841e9910919050a061408b4288b7362cad88e80889729040178b3088932d0c0178a52882b2a1401789fa880b1594041409589d212345148a3f146a025452a43d58dca28a2181ca8714f629f453f8873150902ae35c80ab20c90bd6a97896c858b045408e8cf9167500a60178a1d14ae0cdc014417b82f627f2155c54d22a90a4e3879422852329fc01789f4851f29ec01789f084a72cec38782528513151c975891b101a1444435872e84f727144e189bb0a0a09ea140cb4716722c9c2258b3084a72cec1298b2a84f727144e189b9137a21cc4dd42538c9e33a40c34231865a2bb210fc32d15ed084e1968a10840b46f454142018c62270a0e7c383150906b64e28a87028a0604a2841a9828e04749b49136823727bc516874b0c6217fc3878a230dca046c43240c386fa030a0bdc37d029f0524061411786fa052419487c4818718cc153946321be142c3d8402392c613ec01781a91c3a374c46689fd035a26041a281c5248651e408b817b02e6292c26e814f022a04bc18183df00461c2451c85eb08e646cc0618a42835b05141be8331281506a627d802f14aa1c3c0d4897d00ea0d140e289f9022e05cc5238115025e42cc1ef887521d628d20d4c02f2a5e29520d0c3d1031b1fe484d912e830f18c42ff412787223a2a027c33100530e040a2802f119223149eb9071073e12dc37186e70a16144c28a818703121f4c3ea87d7035a4064a6594bb0ff24454a488a410c9619340b080b5009e00a4800881907aa28da03ac1bb00e9031e9098864817b4b2c54240bba37a261a055d1b9218902561f4807f8ab21ba491190ba80eb13f44a382f5247d00d601a845e80e3319c637826118d100d622e84c90a3a15d2015c04f024d000e04a866b012a01846628035005e35cc0558fbd00063f0c202802b1f96112433d807e805709ec13a8f031e52083c015400381563ef46b987471f96112403a800300c200d401785ad165e11d45964003800619ac04a4003812a01846628035005e35cc0018f0304623f0c0388fcb01563ef433d8405089201fe5928fff165d01c604a8655000733146b9804f03f602540388fc300fe3f2c9e087270f663ef43bc8781080a1124001807280ff35cc04a8cc500fe3ef45de802b880a17440278075203630fc3d98d4f031a1de476b802b00e501fe6b9807f012901c66628d73009e07ec04a806104763b5c01580ab1f7a02ec7e5844927821ecc3bc878100e202f40ab8e650342072a05dc09500ea16e42d240ab8e4e025605d8f6100c2331401a802f012a031c78182931f9602ac7e182210cfa2b22063c061006a00bc05d8cc51ec2081c5638ac9012a16c47de846f019a2b0a04ac0bb1ec201846628035005e01d404a80ab1f860884564867d1f960a1c2f940ab81763d8403a80ab171a4e3c1624095998a35cc02780bb1ec2))) (q (q (ReplayFast.packedGroup 6 0x2ee05d870f06fe0a4ca1140bb817600fc1b889ef0e1e14f4140819105210a067f183d1088906461b883d713dd02ee01f80bb00460e5c0e5853d03220e0471a82932946099c134803706a633bc9b88df6832300bc17a40bb807e0dc405d89ef175625ca05dc03f06e23a9c05d403f9bf2007401f906b032200bc4c084ed285e20bc3ed8cbd141e0af441391150c1e0d0c198814702c201a41279165060232b20c8d06b007e0dc40adc281138900fe6fc803f0e1e14f400e91652a4600bc84f91470d6a0a8c656896e807f0c3427a86d7031e0d9c0a68345032204cc7f1817902b60f2c01f436786e214f41b38973075313b4192c325285d0d9e00e8ea706e21c3c29e80cb137602c431c914b08ce30ba186cdf90a7a0c341e28feb064b209484d863929450c36abf83d71d4e26f2181d3651d8e3ce476142c59d8e3d1c9b242c39a2a34b4688429390ca37ac436405d9a4a09ac751401d8046007402e80f586e203d202ec01d20d6008c02e83711682030e0178a5080bb00740118371090600741b8863300ba030c129845709461c3c0118a450a86265a061c01d00ba0dc41298023237a0a4c0a280c3144d0a4e011897a84a7008c540802f13ed01766fc8371003a01740cac023144e54bc4bd405d804600741b8848315ae21b43fe8865218200bc38786e92496327490f837b165a192c8b280d1268613742318461085602c449a401da0d601741b881a9003a06541b8805d08921054129828987020a9c1d0827b8fa6217480c90c10a16142460c42539456115c94f8b38803b06541b8805d003a00bc0bd401d882a28ac00e89c283532d1c0178a56832b0dc402e84491bf20dc402e81a9005e270c8b290ad09be20a44268253091e065456585eb08ea1a3a129d0ad104e44540a1802f1672053c2d7913683530dc402e8253145505ee388897e818316744e0405d8352030402e870f217221ec8798711005e09ec4be40c1835200bc8358a5520d606a401782a7018226040bd802f119e2334a6c427b88ae3fac52341a986e241ac13d81a905122a0c8de8a28851341ac0d4870f04f614f414486332946219486090b313dd0a2683581a904f61c3c29e86e915ae21944369019218243cc8d18c9d0e9e159c53e864b14f60334a0441a984f62d145438a2d030206a213dc27b0512249c49494d9051228a475389c085131c3c29e82890c66528c43290c1193a0a4c89d8a22852714f431994a310da43cca47897285130a2456b88652182492c1bd956285131c3c29e86e915ae219443690c121e632743a78567215a26ec32582c3137109ee13d82819d4e28b213dcdf91389094e017839712fe11242768331054e0e943ec90f326b9030627680c1285d087e1518a0a83df13949e541ad8a7a41fa0d4c633016211d4915401da15a007441241958dae13d4381415b83b60754186414fa15a02e441281299d722ce208dc3ab0752339a08bc41b0c5903d659f802f149d037e17f824e818b00dc73e40ab84b63cca04acd3f1ea609a47d340759a6214147b7402987a6150427e4023a0d6025403a80ab0046295c2a380f523d642ac23180050052287c35c80c51472196c862880f0ff6536c23f8a552396290a03ac09500e902ae1b9802280eb031401180df01ea47ac8559087000a045c08d80ab0046031406f80f523d6421c08b90ab000a0f4c19f80750c8a17bc7e9411ba01e14dc85591eb08c6421c23f85ef0be5045e2318a37146a11fc387818719e228ba055c47f0156286c4398a1481eb072401140df897a008a062c407004502562b28029010501d693c90dd0e0900a61b88023804600a493d84048053008c0178029168e025457b8075018a2ca406f878918fe543c35d8b45166615342318631085a2cec091891a81bf00bc5948075150e060457b89c5028a13bc10f9152818b03d40178a87138a13e42a68bff167501d682d802f00ea19bc59d4075805e01d204ac023005e00a45a3854909f6144459d848d018a2a1c2ad80df068a03d459484e707a61e2463f86bb168a2ccc2318631029210b41f4809519161fba07ac4850d75037e0178a87030227140d682c518ca0c9c25c86b516521c14309833315990316011802f0052144459d892f12625364011802f005201d64e28c8d168a1d2ca888b33176a2ca2014c0230aca00a4041404fa1ba509435340298046152401780290556013c3c481c50d7631fc9878463018a01d459c8253166d01d60c08559005e037c38786e9029226b42468b2500ea2cba06fc48d0ab22c9c5a18b3109ce1ba40a48428818b0c0c541407589ce4ffa027d54724fe037c03a4029804600bc08d804f0052270c4c389ad138100a6011811b005e00a407a80c50dae045a07ac02f09f21534062c291237a2ce2014c0230236013c2a480290d6a02c407a811d005e19449658a7a809f00bc27d919b0c361474244804f018a270c4c389b9137a1c3c0c091a309ce12341b387a310a6192c80183e708b226ea062c02f02520a44590891f124205148d184ef018a1e94562911506663dca094c02f028e4b2c46a88d7051e478c19980c514b502f601780bc8237008c0178c8d0e9654440df91eb2156118c08d827b1381046e017811b16562c8459c90e7166d046e017811d05021c3c08d8631030e0a244328569163d046e274848d0ab200bc2bd8b25165e) (ReplayFast.packedGroup 6 0x47424f85b30e1e00b2067c031111a29e49988ab080e7162c10d4065803a0192016c6b7005901a619f801d00a70acc951402d89ca14fc2b588250bee0f644139115023a051c0ae802d22c60f1c41190c1091a00c42aa86e900d21d3c40985d300a601cc3b9877b07da193c47281e28197048c8fa40319bf200c2063c133068a1b5c7f19023060d02fe21983708113022472540bb9cae392c18a8e1481530d24a98925c80f7333c0c34031aa52032c27690ad104e445495a807b2afe032c27690ad104e445405d80bf01521ba40a3802f120e242c8568827222a20942fb882309da155401880c715de458c1ec806915660f449838aea819702a406580bf2afe00bc4e2807b13521ba405489bb22ca050c26f802f1116222401885cf137a123427288331fd61ad441191c3228226e205fc0bf1fda55fc054802f019e032c4dd40cfaafe00bc05f89c3138a1c3c1de89bd015213d406789b9090e183425a838f0c96032415b916505361a8426e82572832191a067c02f2afe271438784eb08d618e467940bf80f655fc01789a915ee2bd4856870f1fed02b6306942c815302b4276957f00f642b44139115017602fc95a90ad104a426c03d802f22ca13340a88ad715ea00bc48289090aca031c8b192cf156602a411891fb0cda218a054c4ed215a209c88a814702ba4b3c8b186e9104a41e441190c10ffe14fc2aa846f0c9e07842f68c9d083a1454286881307d6065c9428313004e02a40848772818f00bc08a811d0cc102fe01792b515e502ee01792b515ed02b6abf807b005e26a44e289c1015a173c1b640ad805e14fc4e1870f138608043978475199d01ee03d8395015901ee0c780ad005e42d400e80cf071e459407a818b288e13340a18153018e02fc85680bb104a034436b807b10be045425890fb203a147c1cd804507b6191c06fc2b710a103468568825005e01ec96b812880f700bc75c807a817f02b4067801d071e511c85a9165099a031c01789c5017e270a063c01d0da20c648b387a8817f00bc85a9165099a1c3c1eb89bd0dae037a056c01d018e0e3c8b29447099a137c0568cdd058e045a056c0c7216a459426f84dd099a00741c794470316063c07a802f01a20f3c0078017111624c449480bf015a118437490ad08c6192c411882521821fe45ad40d18686034436394ce82ef148488e40c786f242d438d818f003a0e3c1b5825106d20b048b284df028613340bb9161025a1b44101801d031e0e3c07a802f018e08648df8b36818f42b44139115104a17dc41184ed0aaa00bc47d8acd158a1ba496b8069064e031c5604219a15a20a44268827222a20943fc84ed0a7e00bc1529163066604740b08b3b00de11d431a80b108864e940648b210856483c59540c7818e1c22101c02f138226644e289bd054a1ba47f58823104a20a43e587bb109a11d431a80b10d1e09b410c820306450de61c78379003a15941db4379a16a00bc1bc8acb16860a9400e8f6086f300742b28379076f436400143799d4e00bc85a801d138627044cc8633054a19147ae4375876e3dda1b8c57d1ec1018e119806286cf0af4379419584d20652188c01d20850c2600e830885ef007417b40a5805e0292014c46500510b9e369871e81070074041422180460b9a0f5c22103d50a460028290861f007496f430d803a0c3a185c01d06150c1e00e8310860b00741834301803a0de2067c5a1019d0bfe38b83e285eb00746b24281803a373213dc01d1d75094e00e9030839f007462541cd803a4a32098c849026106b616d8d9e8353124c9b0419599a210c20c6c6f1230d02de05b81cc82f70d1c75241019a46343a068c3f9108e1c2205fc0d1002e02fa07ac7232525031e3008dd8803b0dd400e40c3895e2cda034c48d023a0f6440983fd02b900fe15b855f24b2120490180cd099e147429781010fc2411a00ec023007e03d400e803f20d60dc40d4401d80d200fc00e80c7072e00bc06184150702053c1d082a3141a022c1a2860f16f60c0417f8cad2ac1053e1c0827a818f00fc061837114561e3c54240c39bf201a205ec823104a430483c95730ea101a6034802f007e05ea034c03f06e2270c0a38a2b09da007403481cf150a02f40c08fe9034a2ce480c81150dae13d441190fb0a3a4f9c901844a80d300fc1b88a2b138600748b280bb22ca28ac0658069089502ee65686b50dae053a034c4dd1386051c29f84ed159601ec5f68b270c1a121caa68069238a42b201fd06b004600fc05d80c3017641ac011803f06e22d0205dc03f06e202ec0638252817702ec1b8803f068a140c01186db22ae056e45f802f124902ee1b880bb007e065205dc371007e008c01789bf01761ad436b8733166902ee011802f0e1e02ec59a84f501bf152c05892d1088a21b41e8879d2ae102ee011802f137e1c3c08e8532807f02ec17a802f20d6056c1a2801d007e292c0998fe309960f4451c863909d611c4a17818d104900fe83582f5007e02ec140802f0a7a056c1be8345003a139486990cb2a6e145419782a1035a283c35a80de85eb41ac01f80bb05020dc4516815b003a0d140c083d7167604cc2658b290c7202c4a1b847106090a061b8819082b702ec01f906b06e206440ad802f28fa26020add06b06e202ec0ad419193fa00bc54340df8116183c65680df095902ee05d853d1aad)) (q (ReplayFast.packedGroup 6 0xc49c188d4801b007c09b800d0a7a071c093802f065222740a492e5296a0cfc27588cd0d6a39cc458401f83b607641c9800d038e00bca5a88cc803713b419b9396801b00341bc40159c52380412f8cfa801b071c033813702ae00bc0ea801f001a006c0ed801502f604f403c81211b82366c16a883280cf00bc0d1889d001e00bc00f800d1102053403341a382f604dc0e3802f11721394972417b838e07540ed86cf224e1aac1bb412781760c2c0fb81370a7a00bc05d88c10432220427683370ad6208c41790190fb60e941cf82a106f621240bd80b50192049c44e817f0345086601782191bf2227210cc02f065208641be8149119a41c40bf812783b2076c09341f783ee0de601788c686ef07540ed83719c02392c16a8e8083ef07dc835802f1182071c01781370176233444e8219801e0e040a7802f0b3e166c0ea8329175646241d18881058e0a84045834d06ed07de0ec81db031e1e120ebc20f192d04de83580bb06e20e341bc821903ee04dc05d830b0542075c05d830b004607540ed8f7d25ea1b3c60641d7805e2274463870f06520e74859413781760c2c01181d5003e00340ed81d7037604dc7be41d7a156008c0ea801f001a076c09f81d71ef50e3605d838c86f302ec1bc838d925e00bc466437981760dfc1b8c03311590db63f8859283ef02ec36d8023194607da10cc0bb0db507de0ec81d52601075e2cf858d210e1b7a0e3c0bb061505ee0ec81d7038d02ee05d8373117502ee45d80bb117605ec0ea81d7043223d40fb83b31f2107de0bd821911ea07540eb81f684330d247a8824901ce0f041bd81d503b20862124c1d503b20b0a0bdc37106da05ec1a4824882f70db41a4817b06da0dc41e080e71ea105ee1b688bb03aa007c00681d703b60e9c0bd84c0849307540eb82490b3607642c68d010c1e19021b6c38511760db401188fd11fe228401888d1030244443ad890286db075c0ef81db03aa0db41d98d1c86e322ec05dc3b1076a075c0ed80ba86db07540eb81db03be0cac76087631d0d071e2ca80cd052907061b881c714ea08d458981c1215608d458981c714ea07041b689b3046a2c4c011813b1bae36021b6c1c714ea08d45898a1b005e2f7457941c786e2286c0c081c71366286c11a8b13156a101c5868dd715fa13a41e980b11069071e0c0836d163608d45899337038e4e2c3f28ff1163214dc2318b0d0c721c3c24680b10fa231fc583436d94361d6c017838d15e508d61b6823514e90db60188a1a846b286c11a89b322fe2eac1bd875b163508d611a8af318060db458c4371846a2bca1b6d089163646f450d4235805e286a0adcf531e3a09747d3409195e200bc50c408589d214e42b5882f0fb6208c86087cb091a051c19886e906fe42e43c391c707461d548a08713046901ce4fc897d009b2eac52a402186060ed40fe40178b561a2a007c04d0b32162c007864326fa005c0488371001d005e159800f92c6056c039836d009a00bc46184750e4a243c9508829109a11d400b800f079e00842d083cd010a118432593b886db01cc4b1815b12ca013449488af08ea00c446b836d121901ce1bc896300e6056c49888af125a00c48de88d686f3258c02680730b16166431f815b12ca005c01788c3119e232c23a91cf0e1e11ec45984eb1d190246181809086e3003c2c581ed2a7a07a21b6d24f002d02469b6809110a10dae281904d27550cfe1be88668677121ca4a42b9829e45e20c4d5071c01047e15c824682330cec27285390ad620bc3ed88230f960dfc0a387870746081c8e340598e1e13a42468331094a01fc85e9111240e01642eb8119023e06243b393be86670cb49964323806222b218cc927005e2302185c907005e229a163c8f9005e228214dc033141109b652d802f13d509462da852484630ec4670421ba24638a210cce012a2a096471442178cd2540a108c2631e29080e1e081ff01ce0842100d1d91d2d024613a8273012107fe18183ba83fb380473e826b19f5078e0c0923926150216066808480e7168403941e18c0652a20d0ca1f00622c5a0cfcefb1952085c748419d8c0652ba0cbce850e15062e35a830a82bb1bc427f94a682a707fc65041518e3a00ca0a1c031006504ce0e483be82533c1c1078fd4822f033c5044109822e0424a84819e822f042465081fd1951042665c95091d6503ee2c482c881eb1ac49fa40d182920e0c88d9130819f283c4b78bab13d501ce00b80cd00e502e639586b5022a0684258407b88ea01ea054cdf1059e37ca034c1151ecd00b6002802d00d208347f5882520f242248db84e527062232016c069000a422401685f9041a1394018853f019e15ac35f8825104e047484d9115256a00c453b916301522962016c02d06e60ee4016837300d2001405c8069005a0dcc25f40b9806226140a392d7064e014a016d08900d2001427280310a7e00b405c8aaf14f22ac409186b9094217dc412935c8173070c018853f017229dc5568123056603442898515273a03d2068c03101a203d654d8add23ea2a42068c0310a7e388423780b52542208c41287ff218241e42f6819d1522029c07d40b983861394018853f25821c3c53a82b315ae219443690c121e632742b38a6f15ba29b2016c4e5006214fc067856b0d7e209c88a802d256a29da016c0b90a7e13942b588250bee) (q (ReplayFast.packedGroup 6 0x277c0bd81e3022a04745b186dd1d421f0ca34417b82c20e0c5b840cf855a033a0b0d097090505460a88a4c8273081c0b041378696113c002811f005a139429c935914a9047e5268b71237a2dba08dcc11182e09645f140cf819e1b449b740cf823640741b9811f026e17145c681e90612011c7508139077600141ae80ce8273407409b85c503d2011c75083730e36001409c8e63075e178a09cc1370b8a046c08f830906e60d8c1389151283504de9bc811f86e61b0208dc3730dea046c9b0874282371bd41728373070a452488540cf9e4e1fb431b825b1b42126c78f4037806e37f205fc5f9010102ee3f6863704d2372c7d8849b1f8d020e7308df504ce38ba010c081057e008409b8021023600841b98083019e045404082bf1816340400e820d07823ad40bd80e704c2160411c4083817e020415f80211a020064067801d18160b3c16e8db7270a3b9a010c0cf022a0d5405f8c05017602fc040820d057e033c18183890042020c1af8373003a06f47648159194102ee1a980bf0102083415f80cf06060e24010808306be00441aa8373003a02ec08f81bd02723e9a0dec971136a26dc018935282730564664411f81020afc00e820d04ce08e408f8cf702b232c208fc2bf02723c3418e8eef1c5a047c16d41398626056465a40bf82720ecc73e8267017d04e61d98e00819f020415f801d041a033c1d9829b10fd033e106801d01020afc09c835506a6008c1c4802101060ce40de80ad041a080c0ff80cf014e440c6198c050cbd0ce61068081057e0c0c00e829ba206155a010c08106a60afc1e08021023f0afc07380ef023e0a1c35141399a02440c278408386e6020c00e81c90535020e00e81c9041a020c4bd8a4f143218e419c81df1d89003e0078138877b003c2fd43b9801e4692098c00f026101ae007806a876f003c78d43a5801e444a1cec00f0a0d0e6e00787dc80fb003c03e4393801e18621c8c00f21b50e3600794d886f3003c3e34377801e49aa1a3c00f0db10cfe0078656867b003c4234337801e40e219ac00f23ad0cae00791aa8647003c83d4315801e168a185c2bf0101017689e948904c201720e4c2b30392008c98b42db850e2ff434f42d9a6da09d44284265a8da2c8c596846d1679086e7fa93848153086c28b80a8843735f46bf82cd1ae9032e011802f158e2b140658ac0833f067c61c420b90b616da0e1c329065628020d6c0810601068e61c8bfb059a30aa0cfcbfb05b631820a9c21b1c7504f642d8de8824f0ed400a4101844a1362055c19f0f4e082c0a9401f9a02339439d801f035a0b742f2408185b2070c055813d01020dcc362834707820d4c01b4081824e0cb4040810102ae00748818f11027a0b640e180ab23b2068c11e82271cee324c73782791c29068e19a8e2c8103007408091d90102068c00280ab08b5068e04081c30156049c00e810123b2068c196803726e2099210cc2d71ca904f60e180ab0202094c10c813c83473a8425884f70d8904f6080801d038602ac280813d06e61b1209ec0ab003a040428081e504a6516c16c80810386049c01b835506e6068c09e42d98202007404082d38762552c382419585a60b6416781951b390b6666d8d1685a7334c12e8263059e349a040c00f0156040497e95930012207c00e800d0016020478781c3024e0dcc362832d04cb395c10cc3b11c7609a467d41f798e209a465c41a597ca071c16781a4829b05340fb8f7505ae3e920fbc14d05ba0b3c7c541c79e7a34d412d8f16838702ac7288e7c828337941678f8c8157049c0808e51003a0ecc0a08ec31f4e02ac6f292fd10ae3f842c482d110b63e32055c01d05ba0b3c7f08f8d1e1e0d540558d5a82830dcc1da83b30756049c080801d0282071c3b5801926e216240e182c90d8a0cb478241c783ee071a0a0c26304d2050478a41f79a62354c12e83131a4a0d5469c41c79a7e09a47a941a599a6368a0a6cde31b7a0b446e2413d827a0cb40a641a389ea22420a6c57304d236a2093c127003a070431a81011ca205340d2881f2b260d2401e81c71ab63e9c12d8f3303463f7412682872a01071e31a8ec2834b3944080801d0382049c31a814d1ede356c12d8f331cfa0ecc7d387050347007477c8f0906aa0c547c64127801e0404129801d1e1e1dac2c38589001a39aa080ce51020200740e08127056618d40bdcee91ede0964799835506a63a541898fce829b0a8476141278202394400e81c1024e18d47d34127820200740e086351ca20ecc73e41019ca20acc093814d02020d2c764410182f6098413382c502023c520bdcee9058a3dbc12c8f3302030d5479581011d29053609382b31ca20c9c0a681c319ce3cac1af8172824f0acc728812702f600741629103180a0d5475a82d909e1049e72883b3018a007472882b3058a440c1d98355024d05ee1598e5118163b2405dc355017505367288020827b1b140908b02826f0ecc67341279d2a3804080c2d31efe36d205dc0bb1e560404093826b0d7a34a2093cf3d059a3d32080c2651a7502ee7158f6480f30ec42db405f80be0cf2033c02321c5007e0808d2f1d61003605d801f03b2076c006839106020d92006c0bb001a04dc00f892b0646235449791bd1159007e00680bb120e04dc456803111aa05240bd891f0246007c497871d06f6069200fc8ad09ca) (ReplayFast.packedGroup 6 0x280209cc017003a53cc5fb82d518bd04de2af8454826b1abca58412f823a05b41b8411d86da3af408e8f8e825b005c095c5cd1c01047e7708fdb05be376a08ec2df1b8102f6132802f0179045601182650122045408e8a8f08d62a6208ac023023e04542368a8c823f11dc2378a88822b008c54b8091165902e605c8e9d04d6347a05cc26104c6342a048c397012241a41804091802e0ca404882b902920df40178397003a00341809071073e432c28587d9149643cc18d856d08ea006a048c0b9012200bc011906914a102e61cb830081231ba42d6801680af0adc27f860d090e02b402b863d0c760ee2034c6e91c11005e00b8023003a024400b801d00460dcc50c90890309005e00e8017023e02e457b812d00620454034929f15dd02e60968031022a060429f811f002e0074377812b01722bba095c12d006204540c094d7023e1c74180406980d21bbc0968031022a060429f811f002e007405cc1f315ea4a9c0e080b9033241e441294d1299211bc57640b9823e00740f9801715ea13d40e08475026a426c23a8631017101a60968031022a047c00b801d15ee04ac0978069224d04be00b811f003a2bbc57b812d09ca00c49c181148257007400b811f15ee04b4018812b022904b600e80171422047e8448373003a08340de812d023e3a9c58e411f823e04541b9801d041a2eac0de412d86e6007410681bd023e04545d58a1e823f0dcc00e8023006206e450e89710a7a13b484483250341005e08f801d025a07040178017143e04540a7838107420a8415c8327001a04bc50e839d054627fa097c01d025a07040178017143e04540a7838107420a8429e870f05261cbc315812f0c964ac4a1794d109d6118c6958a12825f00bc00e8017143e045485186b5025a070415c83270702229445494bb1bf6208c2c1942f12e213ac50991d10c1a136c331412d803a00bc00b8a1f0512045200bc01d022a00bc377812d064e41a450e853d254e1d7ca6481c10c96285423794d1089a208c41287ff213604bc50b84e50c62005c8ea872f07321454867412fa54e070432586ef001a13d41c887090bd63a7a096c01d005e04b450e871d06f607cc8658a16825b007401786ef022a4a9ca6481c1142a11bca2f94d0823f00c408f801d2afe284208fc031003a008c1cb830122c206843888df912e1045600e8115003a422453c837314ee047c4c2802314e618e42ff886d21e642b44f6411f803a083408aca6b005e27b2052c0a5042625ca061d535291d03060c7838f264102f605e8a3d08da28ca05ec47708de28ba042cd3919be0b5c6ae40739b6a3d0c16b8f70809b5104323402d805a279c84480c0805b1d3400dc01b023e00b452a804d000a01cc0dc92b313f101ce00d804d000a00b452a811f12fa01cc5298085056208d2042c02d0036013452a811f00e6001452990bf216a27e2039c01b023e00b452a897d17560e1c4fc404d8036537c00d811f005a01344fc8a5514a606e44be853d0751013600d802d009a08344be404d805a006c026811e805b006c08f853f005a02140c08073017a279c99e9521104902f61c18bab237a22ac8c789e480e7021403981c10036047c0168565095e04da042c01b023e00c4061801b023e42b44129079010a045415440858036047c856882520f200c455786e900e6070400e853f005a02c405e819b06f605fc75c8aad0aa21b743a493eb283501ce00d811f006201cc1068fed132101ce00d811f066602140398333237a08344f240858036047c04291270059021600d811f022a2fcc0188085018708344c840858036047c19988ab070601ce10689e68037006c0398a29010a061400d8a29010a2d0c0a880310409021600d807315e628a40a8808500622a0c0c08fe907061e8c83c88d923062cda042c01b027101ce00d8a2902a201cc5418085025e06045d5838321a6030c4e04085803628a40398a8302a202149a3887a810b054400d8b430e1e01cc8598a8280e7006c5148031025d006e0a886e906fe006c097802f02ca1b440b9897d066213b4039812d148e04647f58085141620bc51a83430fb6184c1d182a1039905ce01784af148e14e40bd416582a21ba41bf801b025e00bc18c8a532a7e25f41c6845713f242fc523401b825e08d40178151003652d4529401b82a204bc0b98235005e432c1cf8a47029e449c4fc81151bf225f40b2801a82f700bc27293591bf227e20b9c329046905862a68023224e1b3c32e80670e86012438c84ab21090516523802f166d04be08e811f025e0514060802f14aa0584a97844882c300bc011854f1c3e13e44fc8a3502c249ec0e04161805e12dc523871b2609051608f8139823a2d145148033027249ec5a14139945246f470e8a82825f047408f956508920c640978a29030a0e3454191bd168904beab28449038a00bc52a812f038242ac2d3412faaca112401781c509f60aac1a28a470272045409783df146a4baca998808827300bc18c838d13f20d142a3925502e615e404690bb065e28d443a80d107a6139c2fb82c10316127202cc1450e1e13a41989213094a060c02c878b027105465a2802f14a9047e0e4811d89060474abf8aa6823b047408f9089090504762418385090655fc0b08b71154e0e0c2418a4d016204740408d40823b2a9c0a88a4d0a92120c0588081041a))))) (q (q (q (ReplayFast.packedGroup 6 0x303c01a41bd8b8a011c0f441a78c4a1714323419586924d8207dc1e503ce002c07d4057834e044201ac195006a005c0068a11037a0704578803114d64a9c3c1805715ee07bc9c141c1990e06f601a8195142206f42b292a7006506f69538035032a284457880310bc229aa0cac195097a0afc00b81bd0e1a01820dec01701a201820d3ce0326820fca0cac0170ec1061e2ee90b88293121c8574135801a0cd201ad06b005e06f44f68a1f038e070401a813514264ac47b64135838e070401a81351046065209ac1bd038e07040178a1f13da069ca6594bb016a464c50a4035805e287c0e98a1d217621f43ed86e9006a28640e381c1037a27b41c0918913fe184c24291fb011e28542ea954c806b00bc5098a19038e07040de89ed143e061c325864f142a033423f845f006a0f9c09a84ef0291061e0178a1f03a6287438781bd13da0e043a988752136071c0c381c083a700bc50c81c70382287c0de89ed0a9e074c50a84f92a1a284a0e9c02f14321c6c0e3802f037a27b42a78a1f02c211e40338a1714261ad45bb90c4838f00bc50f81c7009e28620e3c02f143e00bc0e3882303a63fac50b864b0cca28540ed8a1d0e1e12d20edc00d002e1e0a0e9c02f038e208c7f58a17001a0c6c50e942f29a213ac2318a130c1a0adc35241c7805e06f490989ec837b00bc0e98a19038e07046fc8971072a06f20e9c1c7191a07020e3c397005e37e44b88e1d143213b423a856f105e1f6c0529432837b1c4450f41958a7654ea0a4c149032906e610481f0830b1bc41114069866201a203fc04300fd04ce011813281a307347a440ad83b61abc18a407f85961c0202cd4252802499c428404f991a12243c49013240a1aa415b8185015a0344017804f12f228ec518941709de0fa462a927c809f0344027802f00b201fa068c02f037a27ca03fc977034a25d202cc4e900fe0cc406883c903a601620d2c3d3037102b62449205056e02b20c2c2b7005e29040c280ad8c1a02b435290150c3e191a0c2c02f072e013c0c28f130371037ea12940124ce037a0cac1950a1e143430441958ab21ba43f5913e80ff4444287807e830b28dc0178b26828b0a2c3504135838a25c204ac47d0cca025423e866504e6481438a409588be117426492b6805b00c45004001a5fa172400e95931e1e00f40ca81e108a204d401694b90d5a00040a2809518f22de40ff8184828b15146d74095a5fa00740ca81e1005a3464a5c8001028a165c04a83271e1e005c0e382e3034a0d4c1898dd0838f00040f0801d005a52e468c8195012a0c9c40f81fb2b2600f48ec8f0f002e4bf4339860f049a15140d28dd51bba0a142298d5e828b15146de400183c2007401694b90d5a165c68c81350b9211440ca80951e1e005c167800105c6071c613835b0a6a008c2a94001903e00748ec819503c200b468c94b9002e0254167814502b207ec339860f0a8a3e140008f80828b07840168d192b2600f41028cb0805b07841808081003a476497e8bd10a4205140ca8095064e564c01e8f0f103e005c307824d204e00b40d24205826a00742e481e108a20654ac9803d1e1e3464a5c8cbb170231ac356825b195607fe1ad81450a6904d60f0851d052e151409a418598ee096c631413583c214742e492fd003a476409a8195012a050400b402d864e08ac143836b0d3e0614196802c83c3065404a83272b2600f400e8f0f103e005c97e81d50e7607fc81381a50c5207820ffc73d0e6a1cec0ca8095003a3c3c97e9027064e005c0d281f706b614d461382cf178907de61282cf178506560fb862b012a0074787801725fa1724813819483ef0d5404a801d1e1e4bf400b81f704d204da0fbc32726d6005a09bcd39059e337a04ac137003a3c3cac9803d103e0254113823f03ee3dbc102801d1e1e564c01e881f026e0254113823f03ee47647b581ff1ec5081600e8f0f2b2600f440f8137012a089c11f8cb903ef08140fb8cc8840b00748ec82051ab63c247ee80771fa508161348d591aaa09a4101c2791a2507fe13c8ef683e7349412e8d5a83c733ec73e82691c75025600e8f0f026e02520f0c1e10645055626284d2828b078c40f81ff02a904de39d813703e605140ffc73b0a3e0c041d58671204e0dba0f9c1e302aa207a0f1c73b0c8905561888349243104de29081370e7605162a28296826f564c290800b000e00748ec8f0f103e4bf435a8bd103e6078c113834d06921be437f818f026e008c0a24137831e007434f86a70a4e14b40aa84e1026e0d9c5cc4145839605120f1c01d1e1e078a0f9c6fd03c70d6c5f241cd847a3bd20dec397051e00bc333804f037311947e8401f81e6039c00f41a183423a220d7c74103431544365419b9f2e305400b4199a70a0bc4aa74145802e066444f8d851b0e35ec341802d028a28a46328a828113022472b4199802e008c017809113ee25b485b82908317062c33f86851fbd062e7eb86791fb106160c2818b1e9a3cf41678dae8317062c0cc82cf1b6219d46d641999e9619d47a7418b9e7e19d479d4185830a19e43418ddf1f0e0b3c7d041859f3e06141678ddd0cfa37820c2cf850cfa3e22000c4030001060e38284190e0505fe2db801682f7005c39d811c82e73a8c6d282df1e690596174835706a206ba0a8ceb31b6a0b7c7b840cb802e032c0a7c9eb0122) (ReplayFast.packedGroup 6 0x135c2688023035a02f40718217091502f63a0851d0036008c0c58c95017906b639f902a8317005c73c801d0316189ca5581af00bd05ae1a681ad02d6088a0d6c22b24be06b2115c34d043e1bdc97e824e844720ec180421f843e49840d6421fa52a140c1a68707175e007432e8dbf20a60074281834d0e0e067400683230e76078412b8d00843b08f49ea421985da5192104c03d25e1081610282091b120b3c724420985a20b746be41ff83fe36146bb8c7504f2360a0ffc20904320b5c70981ff192108666428e0704f23902109ce471b0e0b5c73d407183be01c2107c2371c9907c644f802f03e1082673a82d71c89081671e82191afd07fe13c8e6c83e302444b681210521076e4b98031137d064e07680c48147064c7f28535014601720a6c14d03b609a40f887b883b7076c2b941f382f203cc86841ed864e15dc16e82d11b7506961508ec7040a07cc6ad8d4f003a005c00091d91aba07fc0d28d5503da16fc1aa8d591a720b4469f81cd044e080c6384205854209a412d8fc91e66005c0008fe1040a011c1aa8126840b09a47e4801d23b23f4c15080011fc2005c12d8f3303da07942df83551fba3e341688fa7039a089c66480771e11069600b8047034907fe00b8e4d034b0d540424059805e404c027809500b2292c51c81a5148507de01782a7043d07c60f882dd059e3d020f8cdb305a2369a0edc1db1a6e0b3c69e41db85ba0b5c6994115847e44a2089c22701f5021e00e800d022a108c20f84dd0226021c81e41d78a6a065416f8bc6826704cc083415582aa1cec17e92fd03ae05b40ed86cb03f907be15b909883b71b3c0aa41d782aa0bf42de415582aa0c020dcce3b1cfa39dc70a81b919250746563802f14110676281834d033906a611493d282b31a5401785ee82ab0c2c054814980020082025c03d0095033e0678305006904fe0ef813e805b00b456341299dc204a477a8cc6827f3b94748820f194104ce04282631fc2049e7c682d71bc9041e78c8da505ae3cd205cc00d074a060a038c10700e202e413181d71d05041e7478ee3041e327a038cd0b19fa083c038410189121a9a067c4271d7d01be7fe828b0eb501b6248806f000a01b407682b700da049c29484cf0a361314067857526fe0b9c5e940cf81e201b60368127092240842d8406d856e033c03681011859033e083806f0922049c8108133027e033c0ac8bc108060cc459040cf80da08540aa806f0922033a09fc101042a2e1a099c1011882049c092cb850c29041e03684d1098a06f497e8de680df31240378101803a1344262806d2a960bd4384406f8922125c037810100de12440939021020e0494177821c824b125c24a82c900dd041e0378495092e00741644101808e0bb409f406f80da01bc61a8c250202005c0fb82d125fa3162080cc4300df01bc080822504de304462480171c9a207c13181da8203124424b8101008e041c00e813e820f01b40f7410180de01b42488127204207bc00b8101186210f45ce4101820e04045cd4107859e2eea080c491024e408421e8c2280df2f5c03684d1098a01bc97e870880df01bc04bc2af04a501be0368491024e4084616821d183e17240808e1a80db01b411b825320620b94296852b172501b611b8491024e4084036936100de005c40f945b012e041c1318c1106aa10f40994107802e125424b82c903b5025e24a849705920522037c23700da4d840f8406d846e0c9c00e82f905ca0bec0f8806f182201b40588b9e80df14b4295827106d101b62e281e9004a1244093902103a230f410e8b9f183e2efc0d483c71462281c04b810700da01bc09241f18922049c81081f0837301440dc41fb803a4762093cc1d024d07be6168e1b183d049e09381ee83e3310c6108b9e83df07bc71f84d1098a254426281ef1c7e134438141ef898a133c21286132251076e5c88ba505ae2e6a0a4cbc318b20b5c612413398a22f0416b8c22824f007462440cf800a26f401789788153076c0a4812703b602a409983b5019d076e0ed813303de0dcc02b41ef824e076c09980a90c8a015c1d982c326c2000492e41db815204cc00e83f2838f181c323419597ee2fec29a41338c4a06542e281270152071c32282bf0266181a0e3c5c506e60dd430341958c8617e4323413387663dda093c1270c4a04cc32385c10b8a065400b835506e1065609386250266191c2e280a907160524099c1270eca0204054938f2aa609c47bb4127824e071c05481330d360fca099c19502660d242e293d5038e02a415f8104832b049c1e182b5038d04ce0998127824e06540548231024f07bc0ed80a9024d07be0ed80a919c1076e00e81c726c20aec41d4195803a06520e3c08101520fcc04086450152033e0679374826717f4054c13301ce0d7c07480a9078616440884133856602a41c2813300c1052615a8644826322d401a40bf861a3dec01a40a9803a4d0400b820d2206071c05483550ce2315a054c1c7003a08348819341002e37a404080bf0a8a071c00e820d22060afc9a08017209e1704310861f0292185ca58852102620dbc1d580a8826302fc2a285c101020afc0e3872106a20f0406a8130838f076c33881c683b70ecc00e820d22064d0409641c7874e020405f8545003200741069103057e413c2e086210c3e05249c2861706de1484a5841c1860e)) (q (ReplayFast.packedGroup 6 0x9ec01e801d25e201fa042c0471d6a3a4c713407f808e01e60d28f6f042234c203ac107010a096c039406b802e31840ca82df1791011e023830b008e02a40a4806a80df0914049406b808e007403782d3008e01bc03a8355002e01ac3828f11029901ae1aa804700de007406891d9002e04541d9834903ce07947268585000e07e40354075803a094c7d180ae80df011c1aa801700de047479582c480df01e400b406b83fe084a033c75b0011011e0378009801200740068047016e0c02023c00900020074011814300ce01ac03a832700fe021c0238a4a810f00740a1802309d2021c7af8a50810f13a47f58827222a194c0af407f92f625e4346898080eb000400e813b00ce00240a180a51b9101c600e834e80d7007400481430002005c01181db078a430c5134067802e000444f801d0012050c011806712f625e44c080a50d19019e00e8143002e008c0909449008f1c4452240098002005c00e80230396002409d81f11b1500260358009008e019a004c00900cf449c1804009804600040e584f5002e0074004865d0601011e01180010396007447b8047021e392c9698c3b002e0074740800b05a2395c0338227047a06e2035c0230002072c18084f50002005c00e86cf0aa219749a8902d06e1019e0238e0480bf28145068441141d016e015805b0c4a00dc02f86cd0c85017e38d806680b7421c90280f90046015a01bcc87056e00dc0118f7700ea00dc0e4802323ba010402f854500d60404038805b038101c635786fd019d017e03a805f093200d403f80710dbe1814080407f80ea017c24c8035294a01c203ac05f093200dc01193011d322e842a294a500fd017e01b800d0046017c2a2872100ea170c18a862526022e842fa861680eb017c2a28037004601d4980807f0442529203fc019196e1b2c011813080eb017c2a28037006a13ec83580230c4a191c0e385c1274232dc03886b300ea03d403f80b1078a013c525407f9a0e0b7c66c4075806a008c7bd8789027501c6011807f23b9017e01b80231d3221448ee8041008a00dc0118bb100be17c424481010bb21bf430280ad019d017e01181c100be01ae307810080bf072402d4037839200dc894936f0e0a016e3c4834e806f05f427d860f00b608dc01b85c5020100de27d817d00b60d343b5803680b7183c0cb85c924b900de0e48023091200dc15e954b26de0d3c382403781a203fc01b8f251a3500de2e293610c8e183c2d4402b8046153c60440138bd200bc499400f803a4d047d19480801708ecace40098952129c9a88370800300ac00780090002140c00b801d05e24e14a50835506a2004c005814b0eb64f8402d873b06e6017c0f986fd02ea3424128810d280a2e8c0ef807101e600da02fc0191a01016e10683008057003c004801d036e05940cc400f80560d2c180800900561bf400e800d0e761b3436181ef00121cec367802b0dfa0d2c0008503003a016c00d936f02aa008c00e800d002e003c02f942106a601ac0ef81d104da053c04892bf158901ae7728ee91d6a19d413f8eea80bf005c0868ba303be18d4774405b8012007409a402ba0d6083400480010a06007400680171bf24dbc180873d0e761cd436686c30346301401580a320a60b1402e835b04e209bc035819b031a0574086805b01562e8a015c01717ee30a41668c3680130074004800106961c1489494ed0dda005c09e801d0e0a44a40bf400980120c0200fc127002d002600e8001005640b432e825303ba017c00f83730a0602e438d880b05e64d8407d81cd022a516c0f3851d0a42001c00481a50116060c88b858500ea08b413a827324d24914ab1846101f2021c09480ca8173000405c802a8117094c00b801d011502e61298017003a0d441a9808ba6c2516c099402b80be007c0008017003a1c6c09c80b903be2fec05e835106a604740b4816f011600ac0d082c28057005c0ef8ca11d462fec13b827d04fe04fc6b48eeb0df600ac77080f1082243fc02e40bd802e02e40ef837300461d6c76d9563021a1bac05e80e2821b02441bf819081c728b41c189ee817b005c05c81df1db61d6c1b9802f017a038c95f8b7c81c702f41b980170172077c02f801d0eb6006c1528eb32ac63b6c5fd8bf917ea04e400f83270a060a440c884e502461ba46cd816902de37bc045822d027e3a4437d831d063e138417083e710261f2205ec0170172077c00f912702da380205cc01f00020dcc00b802303a202e43ad9563029e09b401792bf1746236456240b9802e0d44097408b80020dcc281801d0b0a163c2ed80b880bf0074006850322ce00041b9805f0c7618f41cd80b905fe1a44ad7835506a2510a02fc01d001a0c6c02f801701161b2c08e835502e63a4c15b81508117017c15b82c480bf000400b801d04a64d8407d945b034a0adc039401f8002140c00e801729da1c1483a86ed003e2e24105401f802e007460081791c7e315c1aa801e8003140c00b834d00be0004382907502f209046f4400181160abc02f834d002e0074923814b270a0004602405f855e0d3410f816b0116017c37b81e1049d017e0b5821f0dda007442d819d069a003400b87050c26182c19e832b126e02f4290810d0e824d7c61d862500bd02f600e834d0e0a184c006821f0dda06740b5860b06560cf4377925f0116490c1b9885b09b6) (ReplayFast.packedGroup 6 0xe2a06fc00101bd04760008416823700041fb411580021b5205dc0010175044e000932081830004060411180020b62029c00100a5043e0008176821b00041f9410b80023aa2084c00127f9041e0008c988207000460d410180024b1207dc001229103d60008d4681c700043a240d98002350a069c0011add03460008fb2819f000478f40cb80023d5a05fc0011f5d02f60008efc817300043a140b780023ee2058c0011a9502be0008ed6815b000476940ab80023b2a052c0011eb5028e0008efe813f00046a24099800235aa04bc0011c1502560008c88812700046b8409180020d92045c0011a9d02260008f02810f00046b9408580020efa041c001077501ce00080a90c5d018e134806e80c3099c03740578002015a02ec00100c100c65918031144100560e5801480b30004204404b80023972020c00126e900d60008fca805300045e74019805e013c5074013800202a43158f770222027c9538019006a00ec059905306be0114084801309122ec404a86a50846192c02c8ac1158a00a45614013800200d47bb811106be042401d80190152004c07780d90081004e00081d11eee044404f80b3008a0d7c352802308461994009404180023ddc088835f013e02cc0228041020500ee00081110c4a16e43238691006a3ddc0ec809f20a60edc00080bf06ba10bc14e4035800200647bb81110c4a076404f8c4b007616e42ef804b00ba0c5401a80830d5e018c8298c0e807700040888285050e3ddc35280eb007600962438616803300047bb81110c4a076404f8019004a0a1414381f500ba170c2dc80410d490176323831520a610d2012c62503b200949aa835f048e06cc1a08647062a46346668434804b1a5c02e401980023ddc012869700320176075824a803300040128f770222189401a805d03b20a140fa80190002191c18a86c917420102012c0011eee044404f8625006a01748299355004a0a1c352823300e60702012c00126aa00d402e81110c4a3ddc04280ad00023ddc0888035013e414c0548c0f02a202cc1af802504961a44a4d8157198a3f2c0288f02810b0d7c0d9405d80020172041c001006a4d8402ed2f500ba3df2040c001198901fe0008f6080eb0b9408940738b7602b2028c20700a2179a01ec03d035208a42c281e880df00047e4406b80023dda033c0010875017600092fd1eee3cac00092fd0221012e0008495023607643128314808f00042a88f95098e073c1008b8e80830004349869701d600ee7d98f611ae63f0c7e581eb1989008e0008fbc80430004088401f8002397a00ec0011c05005e0008e6480230004041400f8002220a001c0010005002e0009598801318bc000c017003a0024180800f0022000439d93f900ce16da000c00f0002011c02e92fd00fe002c7264011801e000402380110012008c007801f27b20004023801d27f2005200fc00f00120c0400e800d276a06dc05b813a80230174107807e801f0024033800100120c0438d8047002e0044007805d00fe007c40f8237195e04dc01d8140803f011c0998016801f005c00e80230e7e1cec0bd880b001e4bc42e282bd046e552c07080f90b4a190c025862308ba0b9c010401180020024180871b002e0074008873f0e7605ec405800f046e0812008c0470189000600e800100220104787806b00ea025c00b807300de097400f4075803a01043b580198b120064164406b802200740208f0f0ed6162400c8047002e0b2408340418002011c03a40118002004400483010e36011c00e800d050201040d086cb22060cdc28c8523182631742718261032900060048301002e007401193410e76000417b8563033e4f645ea400180120c0439d873f003a4d0438d8047002e05ec00081732a3a0d5c5d0806b01424ccc2238081010a035407780ed023e054412c8d691dba366c04c80d308020c5c3bf408580120c0400e93410e7604b2040c009060200749a0873b008e005c0b98eed04b20544076812a80d7005c035853503ae317a03ac193010901c607c80c4804307b47ce400f808e01d400b4009841a0074040830b0152008403f9103001e002201dc1fb008e098c21e8f2c8003000400b8ca118f60b7c6654009808e005c00e80c52682059c1d880708003005c00e8009010e022c01d80e700024104044403b802e022c0048c050076019a045c0870012011c00e827b2682056c043801d268209ec787806f1c7e011c00b82dd01260244045825d1e5d024600e8087268209ec787803b0012005c6da809126d5024e00b8087003a4d0413d8f0f00de0b74168803b1bca3e34048c30106b206ba045c017010e00749a0827b1e1e01bc16e82d10ed6161c2c2803b008e003412e86831b4a3c641808359043253ac1a3801a810f021c048403b803a034401d406f808e3cd47f0825d1ee100ee0548020801300ec037800907620ecc0384085808e3ad40428f828013005c01d800900de019c073818880e3011c7148e0104b238ea037c01d286100ee045803b014601c40b88cfa8077011c00e83b1039a0b0a004c16f008e007400483b106923bd488182c2801305540b787930076007404980a5207e301c09d8009021613d4377870309c2104c03740a582de00741a780a3808e090c11e82c281271584004406786a2019a045c08b014e024602382c301e60052045c0a7010f))) (q (q (ReplayFast.packedGroup 6 0x9bc013d5af00b1007e045800304be006c067800f803a10e408180f92b59001e00d800300de001c007855d086e01ba007c003008e0072003c0d904d602aa001c01b003a003c001869b0d3200da001c08b001e001c040801f004e00c400e8081000e003c00f8027024a13fc0418002804f006c00e803701ca034c04980770131007e040800700360074013803701f200ac04b8c4f003d009e0078027006300742e2823b00f62f82013c01d001e552c0e7823b037a009c05a85c5000e01b40ea801b01fa43c4ad7864517c20a7c03a92050842014c815924d00bd009e9c7800f8102001c00d800f003a01bc01b80270062036405e8c4f017d00c607c8031003e01dc04b4031840603d2015c01b0229009e07c8068804b00c400e400f801e01bc003801d04ea009434e808b011200d4011805500ce021a012c06f000600ac02d4007803a09bc0038071003a089400d80370b7e4a3a003c01d044a17140f48007056e2e140fc401b803a0adc012801d002a009c02280f101da000c324801b07ca01bc085827502361a0408e4027803a013400a802500de007408880270cee1574023c0f903f9009e058826b015900960238025004e01248934027804e011c03a807321090136157901c808f009c3224031855e0062012c027004a170ca00901f0081009e15b801c804b007430b8025004e1a6c34c84c2804f191403a8072804b2e842488617008a170c00e84d507e20adc32293f700ea0cac823401d804e007401880450c2e170c5d084f3194602cc8ee809d0142011c012804f09aa0fc4207804d1f2a0142023c645170a0cac023404f804e00740188617174213cc012890109861eb40094025804e0074012803180620214001402f88ea11a4027802f14790216018801d004e021407790870c89021627d801d0062020e727864480630074018833b001900760418027015e4dc400e408380de01fe31a8014804f009c004407b890a000a03ac54f000501462d48646809b147c310832b0099009e0868027271e01aa013c0270076121c00680af204600c201dc0ff051a1a92013c0810c4a009c006803b01fe0a14028407389f2000a028c5b90c4a190c308807f0112081c00c403b8b7201ca013c5b90c4a009c03980fe804f01fc03a83fb05d60414064828d019a0a140288027204600ea028c3fb0c4a014430d80de80eb16e431280310c85014690290f6804f015c1738157014602dc04f802700a101ce34b864280d3251404a406781c2005a018c0310229006e3249400802b41ac00d4005800a005202fc0050355016e002815880af00140e5404f800a2cb2019c033001900de0338423001900ce73b8e7107fe39ba016c02d17b23da2016ce3b1ce203c467d400d805a0034017906b147100b600b802d006600dc002800d005e1c444ba804f146a37e41478475114500ce019802c809f00340278056805b001402d828f001a00bc016803700d207144ba405b801a00bc51b870f005a00dc0dd805a805b00340178a37001a00bc2b2802d00f628d202dd52312e900ce00685650e9a00cc93d81d280670b2c02d400d800a00348358565144200cc006927b000a003402f8e1d14f5017e0028b27000a41ac59491bd1441003602f8005001a0a3c510891900e64a9c59491bd00020de45934073800a01cc59489b9001a0a3c01b84ed28f501ce8348005164e2884006828f20d646f4594405f800a017c80c800d14420a3c8d1906b1651017e0028823164a00dc510853f2a7500b6000906b005e015c51b80371472017c51880c70059017e01b8057005e28dc83e8a3880af00bc01b88b1063628c400081630da24534090830f12ea006431d83a502320cfc51c4037800a2c8c0178a32805b030c4ba4019800a00b4017906b141e00640e8803700ae09b490988231fd6281c22b89ff03860ae202bcdf9006f0014016802f20d6283c374837f003207444b7811709da051c198953f071e063c506811305820c843e787cd21e621dc0c3402da0d600145668a01003200b452d818103a20b1c5d191bd1146434c5658ac5063611d42bc4019800a0064017803700ae55944cc4057800a006401780370a9e015c7088ac880af001400c802f006e153c339920502c213e423f8ac515822ed45614037800a00640178acb006e015c8f54037800a00dc00c802f090a11fc2448ac11586439c2bc4057800a00dc00c802f159606fc8de8a5a806f001400c802f20d62b3200cc0190a9e00dc0b08a0700ae13e4501405787f60f4c08480d0806f001400c82c7234e0c6c5018109140e0f4c0684019800a41ac5008019000a41ac5078a0100be00dc02b847f1ac61aec4b7405fa0d627ac02f874b006d017e00280191401015e00281f7140100de002805f0af100c634b8074801b0014018400180020adc0574001856e003401b805726c2183c0398393000a00048b280c9071e030410d83f480af0adc02b9371001101d606880810802008a039c057034e004a02ec0ed002d014e08086fd0c020cac0714005870a0acc03980a9039202ec029805d010a020c37a800480a70acc1c2808501aa02ec9b88091052a01d402940bb856602a403040af8026018603f8061015d001680e83ad110e03ec05d84b3000901ce15683490105017602e82e500a501760398ebb00b900060008bb882430004812411f8002) (ReplayFast.packedGroup 4 0x6c001851d0a9e00940f180db00f2118c290808f011a001c02b920f036a00bc0a28014804b0004009800326e2039c062401b80264f7c001400180261714004854f0a3a0004012801b0219009623182b70b4a005401792750045000600985c50012153c28e80430136000423180152342117401740138012153c28e8027004a00c407680d5002600b2018c04100d609cc15b802d802a00bc9078022804b00242a7851d004a0182015c0e70005009e0138011004e0024231854f002601ac010835f002a480401740278012118c2a7851d004e0adc00a802f004649d490785a521e203740838422804f00242a7851d004b118c15b8015005e008c93a920f01ae0442011c473001900260118009003f03dc0014009803e00940538008804b008c00f80a70e72000c01282150b8a04349ea821d24ba4e3a012c0f700d5007e00f800301d6008a00fc01d054200b200ec009021a01ac00dc001271d006605781a70011000600c86d10001006605c863d056e02bc00c810d077a1c1410e803b0d26000405c863b0c7a07541de8705021e0ddc17281850506044a00cd341229a2e32007c23d1719001e26e84cd203a4f7c20f40038006017400e40038036000c045801f0156003c001801d000e1894157826f004e006200fc025000e007c3128003003a)) (q (ReplayFast.packedGroup 3 0x2e34047800527be003c1f08032800f00140104001800a078c0038005001200a400081528013073c10480028003001c00280010e36000c12a85c504924f54104807d00ca4e3c01f8360800f047c002c003000a007c079804a800b0adc0028023002900160028001000e4042002c001000a001e0798002800b0adc00a802f08c6001c9078fff0a6209d413f81b1001203a40468005042a002a004d20f0a5e14a41f7855f01fa08bc2104007856e0054066802e800314742a7800900020adc00a802f2752008a000c0010aa2004ca00800900360094003800d004e0ffc06c80630195009e052806301e9001e00480130002) (q (ReplayFast.packedGroup 2 0x36c000800b001201e400885c5001a001a008c00b001200f414c400180020052007c67300fd00260048014800b19cc002400d8cb20052005c2b700290006000801880130adc16140078002191a002c6450003000401580050039000600380c5000e000400293710021001e000800301d600e48ee80070b8a) (ReplayFast.packedGroup 0 0x20014007806e8003005c001800b01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29862 : (runProg 6 (evenMask 217) (s29862,get4 s29862 0) p29862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h38 h64 h72 h78 h87 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5078 u78 78),Z992,Z992⟩,⟨Z1850,Z6364,Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z175,(R Z4050 u78 78),Z175,Z175⟩,⟨(R u87 Z1184 87),Z5272,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u72 Z2085 72),(R Z6766 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2852,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z403 72),Z4308,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1351,Z5624,Z1351,Z1351⟩,⟨(R u107 Z2277 107),Z6934,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3098 124),(R Z7534 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4920 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,Z5988,Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3388,Z7714,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R Z5148 u78 78),Z1008,Z1008⟩,⟨Z1885,Z6502,Z1885,Z1885⟩,⟨(R u113 Z2712 113),(R Z7326 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨Z2178,(R (R Z6792 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2889,Z7421,Z2889,Z2889⟩⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R u27 Z1383 27),Z5755,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2317 109),Z6967,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7599 u30 30),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6068 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7218 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,Z7760,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R Z5176 u78 78),Z1031,Z1031⟩,⟨(R u38 Z1965 38),(R Z6582 u30 30),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R Z2782 u86 86),(R Z7346 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R Z4174 u78 78),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1254,Z5373,Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R Z6850 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2972 u60 60),Z7445,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4652,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1453,Z5782,Z1453,Z1453⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7001 u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3205 u128 128),Z7641,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z813,Z5017,Z813,Z813⟩,⟨(R Z1676 u128 128),Z6206,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3550,(R Z7788 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),Z5202,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2048,(R (R Z6712 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2821,(R (R Z7366 u16 16) u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z387 72),Z4234,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1328 u30 30),Z5408,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6917 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (R Z7478 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4706,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1507 93),Z5852,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z907,Z5049,Z907,Z907⟩,⟨(R Z1780 u102 102),Z6312,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2613 113),Z7287,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R (R Z7851 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R Z5083 u78 78),Z996,Z996⟩,⟨Z1859,(R (R Z6400 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u124 Z2668 124),(R Z7310 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z181,Z4082,Z181,Z181⟩,⟨(R u87 Z1188 87),Z5278,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u72 Z2095 72),(R (R Z6770 u16 16) u30 30),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2861 u64 64),(R Z7402 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z429,Z4431,Z429,Z429⟩,⟨Z1355,Z5636,Z1355,Z1355⟩,⟨(R u45 Z2300 45),Z6938,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3102 124),(R (R Z7563 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4928,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1602 93),Z6010,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2508 113),(R Z7186 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3418,Z7727,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R Z5153 u78 78),Z1018,Z1018⟩,⟨Z1889,(R (R Z6530 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2726 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4139 u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1219,Z5305,Z1219,Z1219⟩,⟨Z2201,(R (R Z6805 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R Z7425 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,Z4576,Z488,Z488⟩,⟨(R u27 Z1414 27),Z5760,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2322 109),Z6972,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4981,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1653,(R (R Z6100 u64 64) u128 128),Z1653,Z1653⟩,⟨(R u49 Z2524 49),Z7228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R (R Z7768 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z5181 u78 78),Z1037,Z1037⟩,⟨Z2006,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2006,Z2006⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z7351 u16 16),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R Z4183 u78 78),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R Z1304 u91 91),Z5378,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2228 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,(R (R Z7452 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4672,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u124 Z1457 124),Z5797,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7005 u30 30),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3209,Z7646,Z3209,Z3209⟩⟩,⟨⟨(R u72 Z823 72),Z5024,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6232 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3563,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u22 Z1111 22),Z5207,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u38 Z2052 38),Z6718,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u87 Z2829 87),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u72 Z391 72),Z4239,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1337,Z5417,Z1337,Z1337⟩,⟨(R u43 Z2246 43),(R Z6921 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7485 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z594,Z4720,Z594,Z594⟩,⟨(R u93 Z1515 93),Z5858,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2457 u16 16),(R (R Z7081 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3326,(R (R Z7677 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z932 u86 86),Z5056,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u43 Z1789 43),Z6322,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7292 u64 64) u128 128),Z2626,Z2626⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z5117 u78 78),Z1000,Z1000⟩,⟨Z1869,(R (R Z6446 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2673,(R Z7316 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z187,Z4102,Z187,Z187⟩,⟨(R u87 Z1192 87),Z5283,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R Z7410 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4461,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5642,Z1359,Z1359⟩,⟨(R u45 Z2309 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),Z7574,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4933,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6034,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2512 113),Z7191,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3436,(R Z7739 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,(R Z5159 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1931 109),Z6542,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u38 Z2748 38),(R Z7336 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R Z4154 u78 78),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u87 Z1234 87),Z5312,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2205,Z6818,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z7432,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u27 Z1419 27),Z5772,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2326 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3183 u30 30),Z7628,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨Z1662,Z6124,Z1662,Z1662⟩,⟨(R u49 Z2528 49),Z7235,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z7778 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R Z5186 u78 78),Z1042,Z1042⟩,⟨Z2020,Z6646,Z2020,Z2020⟩,⟨Z2801,(R Z7357 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z346 87),Z4190,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1311,Z5385,Z1311,Z1311⟩,⟨(R u107 Z2233 107),Z6904,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2985 124),(R Z7457 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4680,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1493 93),Z5805,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z7012,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),Z7650,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5036,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R (R Z6260 u16 16) u30 30),Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z7268,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R (R Z7822 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3880,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1176 87),Z5241,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u38 Z2060 38),(R (R Z6730 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2834,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z395 72),Z4250,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1343,Z5612,Z1343,Z1343⟩,⟨(R u107 Z2269 107),(R Z6925 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7503 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z608,(R Z4908 u78 78),Z608,Z608⟩,⟨(R u93 Z1546 93),Z5865,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2476,(R Z7140 u30 30),Z2476,Z2476⟩,⟨Z3339,(R (R Z7687 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z959 u23 23),(R Z5064 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z6336,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),(R Z7296 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z5122 u78 78),Z1004,Z1004⟩,⟨Z1877,(R Z6460 u30 30),Z1877,Z1877⟩,⟨(R u49 Z2682 49),(R Z7321 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1197 87),Z5294,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,⟨Z2879,(R Z7414 u30 30),Z2879,Z2879⟩⟩,⟨⟨Z463,Z4554,Z463,Z463⟩,⟨(R u27 Z1366 27),Z5648,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2313 109),Z6961,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4942,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1630,Z6056,Z1630,Z1630⟩,⟨(R u113 Z2516 113),Z7200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,Z7748,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R Z5164 u78 78),Z1027,Z1027⟩,⟨(R u38 Z1956 38),(R (R Z6568 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u38 (R u22 Z2754 22) 38),(R Z7341 u16 16),(R u38 (R u22 Z2754 22) 38),(R u38 (R u22 Z2754 22) 38)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4166 u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u72 Z1244 72),Z5347,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2214 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,Z7440,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),Z4608,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1427,Z5777,Z1427,Z1427⟩,⟨(R u45 Z2330 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3201,Z7637,Z3201,Z3201⟩⟩,⟨⟨Z809,Z5012,Z809,Z809⟩,⟨Z1672,Z6174,Z1672,Z1672⟩,⟨(R u113 Z2549 113),(R Z7239 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,(R Z7784 u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),Z5195,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2043,Z6694,Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R (R Z7362 u16 16) u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u72 Z383 72),Z4220,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1321,Z5401,Z1321,Z1321⟩,⟨(R u107 Z2237 107),(R Z6908 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,Z7464,Z2989,Z2989⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨(R u93 Z1499 93),Z5816,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3258 u128 128),(R Z7654 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5043,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z6300,Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z7281,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7841 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3884,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1180 87),Z5246,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2080,Z6760,Z2080,Z2080⟩,⟨Z2844,(R Z7392 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z399 72),Z4274,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1347,Z5619,Z1347,Z1347⟩,⟨(R u107 Z2273 107),(R Z6930 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3082 124),Z7526,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z615,(R Z4915 u78 78),Z615,Z615⟩,⟨(R (R Z1571 u78 78) u86 86),Z5964,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2485 u128 128),(R Z7175 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3357,(R (R Z7696 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z986 u91 91),(R Z5069 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1833,(R (R Z6347 u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2654 u60 60),(R Z7300 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R Z5079 u78 78),Z993,Z993⟩,⟨Z1853,(R Z6366 u30 30),Z1853,Z1853⟩,⟨(R u124 Z2663 124),(R Z7307 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4052 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1185 87),Z5273,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2092,(R Z6767 u16 16),Z2092,Z2092⟩,⟨Z2853,Z7398,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z404 72),Z4310,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1352,Z5632,Z1352,Z1352⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6935,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4921,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1591 27),Z5990,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),(R Z7181 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,Z7721,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R Z5150 u78 78),Z1009,Z1009⟩,⟨Z1886,Z6506,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7327 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4128 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1212 22),Z5301,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2180,Z6794,Z2180,Z2180⟩,⟨(R Z2890 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z478,Z4570,Z478,Z478⟩,⟨(R u27 Z1384 27),Z5756,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2319 109),Z6969,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7600 u30 30),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4948,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6088,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7223,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z7763,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5177 u78 78),Z1032,Z1032⟩,⟨(R u38 Z1967 38),(R Z6586 u30 30),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7347 u16 16),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4176 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1279 u29 29),Z5375,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2225 43),(R Z6851 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2973 124),Z7448,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u124 Z1454 124),Z5784,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2335 45),(R Z7002 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u72 Z820 72),Z5019,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1677 u128 128),Z6218,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2554 113),(R Z7248 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3553,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1105 22),Z5203,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2049,Z6714,Z2049,Z2049⟩,⟨(R u87 Z2822 87),(R (R Z7368 u16 16) u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z388 72),Z4236,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1334,Z5411,Z1334,Z1334⟩,⟨Z2242,(R Z6918 u16 16),Z2242,Z2242⟩,⟨(R u43 Z3011 43),Z7479,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4708,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1509 93),Z5853,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3319,(R (R Z7672 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z923,Z5050,Z923,Z923⟩,⟨Z1781,(R Z6314 u30 30),Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7288,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R Z5084 u78 78),Z997,Z997⟩,⟨Z1862,Z6404,Z1862,Z1862⟩,⟨(R u124 Z2669 124),(R (R Z7311 u16 16) u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z184 72),Z4084,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1189 87),Z5279,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2096 u102 102),(R Z6773 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2864 u64 64),Z7405,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5638,Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z6941,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7567,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4930,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1606 87),Z6014,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2509 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,Z7728,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5155 u78 78),Z1019,Z1019⟩,⟨Z1890,(R (R Z6532 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2734,(R Z7332 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u38 (R u22 Z257 22) 38),(R Z4140 u78 78),(R u38 (R u22 Z257 22) 38),(R u38 (R u22 Z257 22) 38)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5306,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2202,Z6807,Z2202,Z2202⟩,⟨(R u113 Z2921 113),Z7428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨(R u27 Z1415 27),Z5768,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2323 109),(R Z6973 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7608,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z753,Z4982,Z753,Z753⟩,⟨Z1654,(R Z6108 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R Z7229 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z5182 u78 78),Z1038,Z1038⟩,⟨Z2015,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2015,Z2015⟩,⟨Z2787,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z335 72),(R Z4184 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R Z7454 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z542 107),Z4674,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1458 124),Z5798,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2339 45),(R Z7006 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3210 u128 128),Z7647,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z5025,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7261 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z150,Z3876,Z150,Z150⟩,⟨(R u22 Z1114 22),Z5237,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2054,Z6720,Z2054,Z2054⟩,⟨(R u87 Z2831 87),(R Z7379 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z392 72),Z4240,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1338,Z5608,Z1338,Z1338⟩,⟨(R u43 Z2247 43),(R Z6922 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7487 u64 64) u128 128),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R u93 Z1516 93),Z5859,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7086 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3327,(R (R Z7681 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z933,(R Z5057 u78 78),Z933,Z933⟩,⟨(R u43 Z1802 43),Z6326,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2628,(R Z7293 u16 16),Z2628,Z2628⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z5118 u78 78),Z1001,Z1001⟩,⟨Z1873,(R (R Z6448 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u124 Z2674 124),(R Z7318 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z191,Z4104,Z191,Z191⟩,⟨(R u87 Z1193 87),Z5284,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,Z7411,Z2869,Z2869⟩⟩,⟨⟨Z455,Z4463,Z455,Z455⟩,⟨(R u27 Z1361 27),Z5643,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2310 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),Z7576,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4935,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1614 93),(R Z6040 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2513 113),Z7192,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R Z5160 u78 78),Z1024,Z1024⟩,⟨(R u109 Z1936 109),Z6550,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u22 Z2749 22),(R Z7337 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4156 u78 78),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5342,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2206,(R Z6820 u30 30),Z2206,Z2206⟩,⟨Z2942,(R (R Z7433 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z501,Z4596,Z501,Z501⟩,⟨(R u27 Z1421 27),Z5773,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2327 109),Z6982,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7629 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z775,Z4987,Z775,Z775⟩,⟨Z1663,(R Z6134 u30 30),Z1663,Z1663⟩,⟨(R u49 Z2530 49),Z7236,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5188 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2021,(R (R Z6650 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2804,(R Z7358 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z380 72),Z4204,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1315,Z5388,Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z6905,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2986 124),(R Z7458 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4686,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1494 93),Z5806,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7015 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3235 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5040,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1742 38),(R Z6270 u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2587 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,(R (R Z7829 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1177 87),Z5242,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u38 Z2061 38),(R Z6732 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2840,(R Z7388 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z396 72),Z4252,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1344,Z5613,Z1344,Z1344⟩,⟨(R u107 Z2270 107),(R Z6926 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z7506,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z612,(R Z4911 u78 78),Z612,Z612⟩,⟨(R u93 Z1549 93),Z5868,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3351,(R Z7688 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u87 Z968 87),(R Z5066 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1819 107),Z6342,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z7297 u16 16),Z2651,Z2651⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z5123 u78 78),Z1005,Z1005⟩,⟨Z1879,(R (R Z6492 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7322 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1198 87),Z5296,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R Z6784 u30 30),Z2175,Z2175⟩,⟨Z2882,Z7415,Z2882,Z2882⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R u27 Z1367 27),Z5649,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2314 109),(R Z6962 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7593,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4943,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6058,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2517 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,Z7757,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R Z5172 u78 78),Z1028,Z1028⟩,⟨(R u38 Z1959 38),(R Z6570 u30 30),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2762,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4168 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1245,Z5348,Z1245,Z1245⟩,⟨(R u43 Z2221 43),Z6835,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2968 u60 60),Z7442,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4616,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,Z5778,Z1430,Z1430⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6997,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3202,Z7638,Z3202,Z3202⟩⟩,⟨⟨Z810,Z5014,Z810,Z810⟩,⟨(R Z1673 u128 128),Z6178,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2550 113),Z7242,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7785 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1098 22),Z5198,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2044,(R (R Z6698 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2818,(R (R Z7363 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z384 72),Z4228,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u107 Z2238 107),Z6913,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,(R (R Z7467 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z586 u16 16),Z4694,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1500 93),Z5838,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3260 u128 128),(R Z7655 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5045,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,Z6304,Z1777,Z1777⟩,⟨(R u113 Z2603 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7842 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3885,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1181 87),Z5268,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u72 Z2082 72),(R (R Z6763 u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2846,(R Z7393 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z400 72),Z4276,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1348,Z5620,Z1348,Z1348⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3087 124),(R (R Z7530 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z616,(R Z4916 u78 78),Z616,Z616⟩,⟨Z1572,Z5970,Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R Z7176 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3359,(R Z7703 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z989,(R Z5071 u78 78),Z989,Z989⟩,⟨Z1837,(R (R Z6348 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u124 Z2659 124),(R Z7301 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,(R Z5081 u78 78),Z994,Z994⟩,⟨Z1856,Z6386,Z1856,Z1856⟩,⟨(R u124 Z2665 124),(R Z7308 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z179 72),Z4054,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u87 Z1186 87),Z5275,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u72 Z2093 72),(R Z6768 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2856,Z7399,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z405 72),Z4429,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z6936,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7552,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4924,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5992,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2506 113),(R Z7183 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,Z7723,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1016,(R Z5151 u78 78),Z1016,Z1016⟩,⟨Z1887,Z6518,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4137 u78 78),Z244,Z244⟩,⟨(R u22 Z1214 22),Z5302,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2195,(R Z6797 u30 30),Z2195,Z2195⟩,⟨(R Z2891 u128 128),Z7423,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z481,Z4572,Z481,Z481⟩,⟨(R u27 Z1385 27),Z5757,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2320 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7601 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),Z4950,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6094,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R (R Z7226 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3463,Z7764,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,(R Z5178 u78 78),Z1035,Z1035⟩,⟨(R u38 Z1968 38),(R Z6590 u30 30),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z7348 u16 16),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4181 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),Z5376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2226 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),Z7449,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4660,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1455 124),Z5785,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2336 45),(R Z7003 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R Z7643 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u72 Z821 72),Z5020,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1678,Z6220,Z1678,Z1678⟩,⟨(R u113 Z2555 113),Z7253,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R Z7791 u30 30),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1107 22),Z5204,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u38 Z2050 38),(R Z6715 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u87 Z2823 87),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z389 72),Z4237,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1335,Z5413,Z1335,Z1335⟩,⟨(R u43 Z2243 43),(R Z6919 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R Z7482 u64 64) u128 128),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨Z592,Z4716,Z592,Z592⟩,⟨(R u93 Z1513 93),Z5855,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2435,(R Z7055 u16 16),Z2435,Z2435⟩,⟨Z3324,Z7673,Z3324,Z3324⟩⟩,⟨⟨(R Z930 u86 86),Z5052,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1782 u102 102),(R Z6316 u30 30),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z5086 u78 78),Z998,Z998⟩,⟨Z1863,(R Z6416 u30 30),Z1863,Z1863⟩,⟨(R u124 Z2671 124),(R Z7314 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z185 72),Z4088,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1190 87),Z5280,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),Z7406,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4436,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z5639,Z1357,Z1357⟩,⟨(R u45 Z2307 45),Z6942,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7568,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4931,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1607 87),(R (R Z6028 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2510 113),Z7189,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,(R (R Z7729 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R Z5156 u78 78),Z1020,Z1020⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6534 u30 30),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u38 Z2742 38),(R Z7333 u16 16),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4150 u78 78),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u87 Z1232 87),Z5308,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2203,(R Z6809 u30 30),Z2203,Z2203⟩,⟨(R u113 Z2924 113),Z7429,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R u27 Z1416 27),Z5769,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2324 109),Z6978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z772,Z4984,Z772,Z772⟩,⟨Z1657,Z6112,Z1657,Z1657⟩,⟨(R u49 Z2526 49),Z7233,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7776 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨Z1040,(R Z5183 u78 78),Z1040,Z1040⟩,⟨Z2017,(R (R Z6628 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2789,(R (R Z7353 u16 16) u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R Z4186 u78 78),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1309,Z5381,Z1309,Z1309⟩,⟨(R u107 Z2230 107),(R Z6901 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),(R Z7455 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1459 124),Z5802,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2356 109),(R Z7007 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,Z7648,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5027,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6248 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z7263 u30 30),Z2575,Z2575⟩,⟨Z3575,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z151,Z3878,Z151,Z151⟩,⟨(R u22 Z1118 22),Z5238,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2055,(R Z6722 u30 30),Z2055,Z2055⟩,⟨(R u87 Z2832 87),(R Z7381 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u72 Z393 72),Z4246,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1341,Z5610,Z1341,Z1341⟩,⟨(R u43 Z2249 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7488 u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z603,(R Z4904 u78 78),Z603,Z603⟩,⟨(R u93 Z1517 93),Z5862,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7109 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3328,Z7683,Z3328,Z3328⟩⟩,⟨⟨(R Z934 u86 86),(R Z5060 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1807,Z6330,Z1807,Z1807⟩,⟨Z2647,(R Z7294 u16 16),Z2647,Z2647⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z5120 u78 78),Z1002,Z1002⟩,⟨Z1875,Z6456,Z1875,Z1875⟩,⟨Z2677,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1195 87),Z5292,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z7412,Z2870,Z2870⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨(R u27 Z1362 27),Z5645,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2311 45),Z6959,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),(R (R Z7577 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4936,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z6044,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),(R Z7193 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,Z7744,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5161 u78 78),Z1025,Z1025⟩,⟨(R Z1939 u102 102),Z6554,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 (R u22 Z2750 22) 38),(R Z7338 u16 16),(R u38 (R u22 Z2750 22) 38),(R u38 (R u22 Z2750 22) 38)⟩⟩,⟨⟨Z300,(R Z4161 u78 78),Z300,Z300⟩,⟨(R u87 Z1236 87),Z5343,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2212 43),Z6821,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨Z1424,Z5774,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3191,(R (R Z7632 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z776,Z4989,Z776,Z776⟩,⟨Z1665,(R Z6136 u30 30),Z1665,Z1665⟩,⟨(R u49 Z2531 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7782 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5189 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2028,(R (R Z6669 u64 64) u128 128),Z2028,Z2028⟩,⟨(R Z2810 u23 23),(R Z7360 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z381 72),Z4214,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1316,Z5389,Z1316,Z1316⟩,⟨(R u107 Z2235 107),Z6906,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2987 124),(R Z7459 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4688,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1497 93),Z5807,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7652 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5041,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1743 38),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2588 49),Z7274,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,(R (R Z7836 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z165,Z3882,Z165,Z165⟩,⟨(R u87 Z1178 87),Z5243,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u38 Z2063 38),(R Z6748 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2841,(R Z7390 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z397 72),Z4262,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1345,Z5615,Z1345,Z1345⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6927 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3042 107),Z7507,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z613,(R Z4912 u78 78),Z613,Z613⟩,⟨(R u93 Z1552 93),Z5871,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2483,(R Z7173 u16 16),Z2483,Z2483⟩,⟨Z3352,Z7693,Z3352,Z3352⟩⟩,⟨⟨(R u87 Z969 87),(R Z5067 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),(R (R Z6345 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),(R (R Z7298 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R Z5125 u78 78),Z1006,Z1006⟩,⟨Z1880,Z6494,Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4122 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1199 87),Z5297,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,Z6788,Z2176,Z2176⟩,⟨Z2885,Z7418,Z2885,Z2885⟩⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R u27 Z1371 27),Z5652,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2315 109),Z6963,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R (R Z7596 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4945,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6062,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7215,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R (R Z7758 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z5173 u78 78),Z1029,Z1029⟩,⟨(R u38 Z1962 38),(R Z6574 u30 30),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2771,(R Z7343 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4170 u78 78),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u72 Z1246 72),Z5350,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2222 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2970 u60 60),(R (R Z7443 u64 64) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z509,Z4618,Z509,Z509⟩,⟨Z1450,Z5779,Z1450,Z1450⟩,⟨(R u45 Z2332 45),Z6999,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3203,Z7639,Z3203,Z3203⟩⟩,⟨⟨(R u72 Z811 72),Z5015,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1674 u128 128),Z6194,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2551 113),Z7244,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),Z5199,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2046,(R (R Z6700 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2819,(R (R Z7364 u16 16) u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z385 72),Z4230,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1323,Z5406,Z1323,Z1323⟩,⟨(R u107 Z2239 107),Z6915,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2991,(R (R Z7473 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z587 u16 16),Z4696,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1503 93),Z5839,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3261 u128 128),(R Z7656 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z883,Z5046,Z883,Z883⟩,⟨(R Z1778 u102 102),Z6306,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2604 113),Z7283,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R (R Z7845 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3886,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1182 87),Z5270,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2083,(R Z6764 u16 16),Z2083,Z2083⟩,⟨Z2847,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z401 72),Z4294,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1349,Z5621,Z1349,Z1349⟩,⟨(R u107 Z2275 107),Z6932,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3093 124),(R Z7532 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z617,(R Z4917 u78 78),Z617,Z617⟩,⟨(R u27 Z1578 27),Z5972,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2490 49),(R Z7177 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z990,(R Z5072 u78 78),Z990,Z990⟩,⟨Z1841,Z6356,Z1841,Z1841⟩,⟨Z2660,(R Z7303 u16 16),Z2660,Z2660⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R Z5082 u78 78),Z995,Z995⟩,⟨Z1858,(R (R Z6398 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2666,(R Z7309 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z180 72),Z4056,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u87 Z1187 87),Z5276,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u72 Z2094 72),(R Z6769 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2859,Z7401,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z4430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,Z5634,Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z6937 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7556 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4927,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1601 93),(R Z5994 u30 30),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2507 113),(R Z7184 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,Z7724,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R Z5152 u78 78),Z1017,Z1017⟩,⟨Z1888,Z6520,Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7330 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4138 u78 78),Z247,Z247⟩,⟨(R u22 Z1216 22),Z5303,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2199,Z6801,Z2199,Z2199⟩,⟨(R Z2892 u128 128),Z7424,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z483,Z4574,Z483,Z483⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6971,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3163,(R Z7603 u30 30),Z3163,Z3163⟩⟩,⟨⟨(R Z748 u16 16),Z4951,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1652,(R (R Z6098 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u49 Z2523 49),Z7227,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R (R Z7765 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,(R Z5179 u78 78),Z1036,Z1036⟩,⟨Z1996,(R Z6594 u30 30),Z1996,Z1996⟩,⟨(R (R Z2785 u86 86) u102 102),(R Z7349 u16 16),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4182 u78 78),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u93 Z1287 93),Z5377,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2227 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2976 124),Z7451,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4668,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1456,Z5788,Z1456,Z1456⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7004 u30 30),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R Z3208 u128 128),Z7644,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z822,Z5023,Z822,Z822⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6230 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z7255,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,(R Z7792 u30 30),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R u22 Z1108 22),Z5206,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u38 Z2051 38),Z6716,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u87 Z2828 87),(R Z7375 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u72 Z390 72),Z4238,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1336,Z5414,Z1336,Z1336⟩,⟨(R u43 Z2244 43),(R Z6920 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3016 43),Z7484,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z593,Z4718,Z593,Z593⟩,⟨(R u93 Z1514 93),Z5856,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2456 u64 64),(R Z7056 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,Z7676,Z3325,Z3325⟩⟩,⟨⟨(R Z931 u86 86),Z5053,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1784,Z6318,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z5087 u78 78),Z999,Z999⟩,⟨Z1866,Z6436,Z1866,Z1866⟩,⟨(R u124 Z2672 124),(R Z7315 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z186 72),Z4096,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1191 87),Z5281,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),Z7407,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4444,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨(R u45 Z2308 45),Z6944,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3108 45),(R Z7569 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4932,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6032,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2511 113),Z7190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R (R Z7732 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,(R Z5158 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1930 109),Z6538,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u38 Z2746 38),(R (R Z7334 u16 16) u30 30),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),(R Z4152 u78 78),(R u38 (R u22 Z266 22) 38),(R u38 (R u22 Z266 22) 38)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z5309,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2204,(R (R Z6817 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7430,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨(R u27 Z1418 27),Z5770,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2325 109),Z6980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7626 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z773,Z4985,Z773,Z773⟩,⟨Z1659,Z6120,Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z7234,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z7777 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1041,(R Z5185 u78 78),Z1041,Z1041⟩,⟨Z2018,Z6638,Z2018,Z2018⟩,⟨Z2795,(R Z7356 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z343 87),(R Z4188 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z5384,Z1310,Z1310⟩,⟨(R u107 Z2232 107),Z6902,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),(R Z7456 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4678,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1460 u91 91),Z5803,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2358 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),Z7649,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5028,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6258 u16 16) u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R (R Z7814 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨(R u87 Z1175 87),Z5240,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,Z6727,Z2057,Z2057⟩,⟨(R u87 Z2833 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u72 Z394 72),Z4248,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R u43 Z2251 43),(R Z6924 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7502,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z605,(R Z4905 u78 78),Z605,Z605⟩,⟨(R u93 Z1518 93),Z5864,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7138 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7684 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z936,(R Z5063 u78 78),Z936,Z936⟩,⟨(R u107 Z1815 107),Z6334,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u60 60),(R Z7295 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R Z5121 u78 78),Z1003,Z1003⟩,⟨Z1876,(R Z6458 u30 30),Z1876,Z1876⟩,⟨Z2681,(R Z7320 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z4114,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1196 87),Z5293,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,Z7413,Z2878,Z2878⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨(R u27 Z1365 27),Z5646,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2312 45),Z6960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),Z7584,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4939,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1625,Z6052,Z1625,Z1625⟩,⟨(R u113 Z2515 113),Z7198,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R (R Z7747 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R Z5163 u78 78),Z1026,Z1026⟩,⟨(R u38 Z1955 38),(R (R Z6566 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2751 38),(R Z7339 u16 16),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z318,(R Z4164 u78 78),Z318,Z318⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5346,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2213 43),Z6824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,(R Z7435 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R Z506 u78 78),Z4604,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,Z5775,Z1425,Z1425⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,⟨Z3193,Z7633,Z3193,Z3193⟩⟩,⟨⟨(R u72 Z808 72),Z4990,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1668,(R (R Z6168 u64 64) u128 128),Z1668,Z1668⟩,⟨(R u49 Z2532 49),Z7238,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,(R Z7783 u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5192 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2032,(R (R Z6688 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2815,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z382 72),Z4216,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1317,Z5397,Z1317,Z1317⟩,⟨(R u107 Z2236 107),Z6907,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2988 124),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z565,Z4690,Z565,Z565⟩,⟨(R u93 Z1498 93),Z5810,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,(R Z7653 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6296,Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R (R Z7839 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3883,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1179 87),Z5245,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2066,Z6751,Z2066,Z2066⟩,⟨Z2843,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z398 72),Z4264,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1346,Z5616,Z1346,Z1346⟩,⟨(R u107 Z2272 107),(R Z6928 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3080 124),(R (R Z7511 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z614,(R Z4914 u78 78),Z614,Z614⟩,⟨Z1558,Z5962,Z1558,Z1558⟩,⟨(R Z2484 u128 128),(R Z7174 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3353,Z7695,Z3353,Z3353⟩⟩,⟨⟨(R u87 Z981 87),(R Z5068 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1828 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u60 60),(R Z7299 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R Z5126 u78 78),Z1007,Z1007⟩,⟨Z1884,(R Z6498 u30 30),Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1200 87),Z5298,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,Z6789,Z2177,Z2177⟩,⟨(R Z2888 u128 128),Z7419,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z474,Z4566,Z474,Z474⟩,⟨(R u27 Z1377 27),Z5754,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2316 109),Z6966,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7598 u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4946,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6066 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z7217,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z7759,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z5174 u78 78),Z1030,Z1030⟩,⟨(R u38 Z1964 38),(R Z6578 u30 30),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z2781 u102 102),(R (R Z7344 u16 16) u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4172 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u72 Z1247 72),Z5351,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2223 43),(R Z6849 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2971,(R Z7444 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R Z510 u78 78),Z4620,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 Z1452 124),Z5781,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3204,Z7640,Z3204,Z3204⟩⟩,⟨⟨(R u72 Z812 72),Z5016,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1675 u128 128),(R Z6198 u30 30),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2552 113),Z7246,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,(R Z7787 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1101 22),Z5201,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2047,(R (R Z6710 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R (R Z7365 u16 16) u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u72 Z386 72),Z4232,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1327,Z5407,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2997,Z7474,Z2997,Z2997⟩⟩,⟨⟨(R Z588 u16 16),Z4704,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1506 93),Z5843,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7049,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7658 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u22 Z894 22),Z5047,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1779 u102 102),Z6310,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2605 113),Z7284,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R (R Z7850 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z3902 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1183 87),Z5271,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u72 Z2084 72),(R Z6765 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2850,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z402 72),Z4306,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1350,Z5623,Z1350,Z1350⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6933,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3094 124),(R Z7533 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z618,(R Z4919 u78 78),Z618,Z618⟩,⟨(R u27 Z1579 27),Z5984,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2491 49),(R Z7178 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R (R Z7711 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z991,(R Z5075 u78 78),Z991,Z991⟩,⟨Z1849,Z6362,Z1849,Z1849⟩,⟨Z2661,(R Z7304 u16 16),Z2661,Z2661⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29862 ok29862)
