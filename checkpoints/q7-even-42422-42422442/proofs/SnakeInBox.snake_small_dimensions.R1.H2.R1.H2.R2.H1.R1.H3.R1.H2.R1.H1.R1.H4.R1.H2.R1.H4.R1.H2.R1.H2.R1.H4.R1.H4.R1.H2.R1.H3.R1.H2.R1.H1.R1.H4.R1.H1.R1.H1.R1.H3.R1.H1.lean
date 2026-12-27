import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s17864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122606552858660) (lf 57349) (lf 57349)) (node (lf 1044931881915941000) (lf 7674611236765148987428) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1777863) (lf 3391773)) (node (node (lf 9597722763) (lf 738665109840494600) (lf 9597722763) (lf 9597722763)) (node (lf 4228309043) (lf 7231970450385677025328) (lf 4228309043) (lf 4228309043)) (lf 1843297) (lf 3318163)) (node (node (lf 12013707411) (lf 6567806579146423091212) (lf 12013707411) (lf 12013707411)) (lf 12953551008) (lf 1117020816129425576) (lf 136349643374616)) (node (node (lf 106113677910161) (lf 8707709960891962720276) (lf 106113677910161) (lf 106113677910161)) (lf 130305886822541) (lf 8121131113) (lf 1736788))) (node (node (node (lf 2483200005) (lf 1098994318964588586) (lf 2483200005) (lf 2483200005)) (node (lf 4094042149) (lf 8560136017098110894116) (lf 4094042149) (lf 4094042149)) (lf 8120901705) (lf 3162407)) (node (node (lf 918813498284261508) (lf 8781442887394336833544) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8120705049) (lf 9003074054247129382960) (lf 8120705049) (lf 8120705049)) (lf 133056612319460) (lf 3195253)) (node (node (lf 10671562903) (lf 846753699920838668) (lf 10671562903) (lf 10671562903)) (lf 1026937276964839556) (lf 16846250155) (lf 9371783745845017919518)) (node (node (lf 125355601207428) (lf 1098968479770247204) (lf 125355601207428) (lf 125355601207428)) (lf 8781650092566125265038) (lf 17114816755) (lf 109964048269376))) (node (node (node (lf 9597689991) (lf 1044951124644003900) (lf 9597689991) (lf 9597689991)) (node (lf 11476983951) (lf 8707709970787567370278) (lf 11476983951) (lf 11476983951)) (lf 614427) (lf 3277113)) (node (node (lf 26939175854093) (lf 6936615359831718608908) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393267) (lf 8781587031169715273788) (lf 138001394393267) (lf 138001394393267)) (lf 16443613413) (lf 92368640737296)) (node (node (lf 972865490711134356) (lf 6936723447322287325198) (lf 972865490711134356) (lf 972865490711134356)) (lf 128107132035209) (lf 17114718415) (lf 109962437656616)) (node (node (lf 22542605918217) (lf 1062942981286101034) (lf 22542605918217) (lf 22542605918217)) (lf 114912858316945) (lf 134156258083004) (lf 123159127523406))) (node (node (node (lf 79791760605869320014209028) (lf 6493920521460625080328) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11879653521) (lf 9002812842170206535722) (lf 11879653521) (lf 11879653521)) (lf 761941) (lf 3391821)) (node (node (lf 88520417992841) (lf 1062937482385784844) (lf 88520417992841) (lf 88520417992841)) (lf 69823350956063) (lf 16577781927) (lf 112159850332176)) (node (node (lf 1279072873453092876) (lf 1044923084413141012) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 59928820162573) (lf 16443547861) (lf 139650191573046)) (node (node (lf 57727649128457) (lf 1071960076145508412) (lf 57727649128457) (lf 57727649128457)) (lf 1744981) (lf 3219847) (lf 116009215361044)))) (node (node (node (node (lf 1138821) (lf 950356289807319082) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 792723698531827748) (lf 15772115115) (lf 15772115115)) (lf 2023635) (lf 3522845)) (node (node (lf 10403045515) (lf 6936723444023752441864) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 9002857881465015205936) (lf 100617327796375) (lf 100617327796375)) (lf 1013431976714698912) (lf 3162467)) (node (node (lf 5704458261) (lf 8707628891700623392780) (lf 5704458261) (lf 5704458261)) (lf 46734412161093) (lf 1925227) (lf 123155503644696)) (node (node (lf 123705863905425) (lf 1062930883168157716) (lf 123705863905425) (lf 123705863905425)) (lf 8707854109071898132620) (lf 136905775554793) (lf 136354475212896))) (node (node (node (lf 10000343173) (lf 1004406082808283184) (lf 10000343173) (lf 10000343173)) (node (lf 7315365937) (lf 1062939679261179940) (lf 7315365937) (lf 7315365937)) (lf 14564368585) (lf 3326247)) (node (node (lf 1171471) (lf 7231970428395444469768) (lf 1171471) (lf 1171471)) (node (lf 1405189058061467672) (lf 1062947375842574386) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 7047258181) (lf 3449251)) (node (node (lf 12282159251) (lf 8707709956493916209164) (lf 12282159251) (lf 12282159251)) (lf 1646665) (lf 1639370194860933196) (lf 139648580960286)) (node (node (lf 1324114369164148775) (lf 91270203031590) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 53331750412365) (lf 16846250171) (lf 116561118134336))) (node (node (node (lf 11208351879) (lf 129757338239038) (lf 11208351879) (lf 11208351879)) (node (lf 96768433111182) (lf 6567833617236861780010) (lf 96768433111182) (lf 96768433111182)) (lf 2056413) (lf 3506491)) (node (node (lf 44533509398543) (lf 6936642381429482881036) (lf 44533509398543) (lf 44533509398543)) (node (lf 1126003273486450842) (lf 8781713131959281877052) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443547813) (lf 102264245534736)) (node (node (lf 1269787) (lf 846754799432466446) (lf 1269787) (lf 1269787)) (lf 8560262142083443769480) (lf 16443662515) (lf 9371873823335123632168)) (node (node (lf 57727649128487) (lf 882802294725836848) (lf 57727649128487) (lf 57727649128487)) (lf 123709085556937) (lf 115457101795695841518534718) (lf 9371954912317672259668))) (node (node (node (lf 92919001391241) (lf 738678308946083848) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436873746) (lf 8560136020396645777450) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1843421) (lf 3457359)) (node (node (lf 114908697043081) (lf 6493992581253686394892) (lf 114908697043081) (lf 114908697043081)) (lf 69823216672799) (lf 66527500509225) (lf 136349106503696)) (node (node (lf 1302559) (lf 6936714443421567451156) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947084) (lf 8523800631) (lf 1523770)) (node (node (lf 128104447402149) (lf 1098986071956291652) (lf 128104447402149) (lf 128104447402149)) (lf 134704470204565) (lf 3350935) (lf 950356288330924052)))) (node (node (node (node (lf 1204363) (lf 1004406082405629994) (lf 1204363) (lf 1204363)) (node (lf 3288686605) (lf 8781442902787499622436) (lf 3288686605) (lf 3288686605)) (lf 2023623) (lf 3473695)) (node (node (lf 7453250302387237781643) (lf 6936741458422261956616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252212596886) (lf 1062946276330946608) (lf 135252212596886) (lf 135252212596886)) (lf 942183) (lf 3342697)) (node (node (lf 954846693886673028) (lf 792710504392294412) (lf 954846693886673028) (lf 954846693886673028)) (lf 11953940565911115702276) (lf 7181262891) (lf 100066161770526)) (node (node (lf 1008911880453079192) (lf 801730904363253796) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 61028331806735) (lf 1121531563521933528) (lf 139654620758136))) (node (node (node (lf 11074117765) (lf 1071972721602969648) (lf 11074117765) (lf 11074117765)) (node (lf 7315169293) (lf 792724798043455526) (lf 7315169293) (lf 7315169293)) (lf 16711950553) (lf 3309867)) (node (node (lf 13892722831) (lf 8781496930589865377800) (lf 13892722831) (lf 13892722831)) (node (lf 34638710399027) (lf 936852081955291196) (lf 34638710399027) (lf 34638710399027)) (lf 7315693605) (lf 3359103)) (node (node (lf 1677893641) (lf 1098955282677481484) (lf 1677893641) (lf 1677893641)) (lf 57729796874249) (lf 1957999) (lf 113260972589096)) (node (node (lf 12282306727) (lf 1098969579281874982) (lf 12282306727) (lf 12282306727)) (lf 53331750412305) (lf 16443613405) (lf 112163608428616))) (node (node (node (lf 40133852274697) (lf 6936606350433440595976) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853696225422) (lf 7674638261661448142890) (lf 130853696225422) (lf 130853696225422)) (lf 2056403) (lf 3178821)) (node (node (lf 44533509398537) (lf 747685508469276684) (lf 44533509398537) (lf 44533509398537)) (lf 499771) (lf 7449927719) (lf 136349106503696)) (node (node (lf 10671579283) (lf 8781496933888400261134) (lf 10671579283) (lf 10671579283)) (lf 12175328513094859710474) (lf 2007157) (lf 139649252048936)) (node (node (lf 3288670245) (lf 1098975076840013872) (lf 3288670245) (lf 3288670245)) (lf 1008921229322191048) (lf 140204243271902) (lf 950352988990685192))) (node (node (node (lf 7379382255801213173892) (lf 846764700003172360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816619585683) (lf 1098971775351898154) (lf 102816619585683) (lf 102816619585683)) (lf 794719) (lf 3391829)) (node (node (lf 97317584773257) (lf 7674584201973245181964) (lf 97317584773257) (lf 97317584773257)) (lf 4362592317) (lf 108807751456828358694338600) (lf 92369177608216)) (node (node (lf 86441664369572064459407374) (lf 6936741465019331723284) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 112713566560397) (lf 16712130743) (lf 136352327729216)) (node (node (lf 97318121808009) (lf 1099008062188847212) (lf 97318121808009) (lf 97318121808009)) (lf 9002984002601856041108) (lf 3326217) (lf 116009886548010)))) (node (node (node (node (lf 1409359877) (lf 1044951123436044330) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 8707664933691781955620) (lf 7315218469) (lf 7315218469)) (lf 6510288981) (lf 3195173)) (node (node (lf 5167521805) (lf 792708305369038856) (lf 5167521805) (lf 5167521805)) (node (lf 8120705079) (lf 8781532981377116962864) (lf 8120705079) (lf 8120705079)) (lf 1990885) (lf 3285391)) (node (node (lf 2080579607) (lf 9002803818478277361676) (lf 2080579607) (lf 2080579607)) (lf 1026937276964864197) (lf 15906726059) (lf 1294366)) (node (node (lf 2751766533) (lf 936838893184614436) (lf 2751766533) (lf 2751766533)) (lf 131405532717199) (lf 2089211) (lf 7600923351756606799930))) (node (node (node (lf 13221798021) (lf 1062965522482430002) (lf 13221798021) (lf 13221798021)) (node (lf 16040468651) (lf 846767993571999782) (lf 16040468651) (lf 16040468651)) (lf 16711884953) (lf 3326259)) (node (node (lf 13892837519) (lf 8560226073697495678984) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124558541550600218) (lf 7674728343549600366652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15906709733) (lf 6198790635077291409424)) (node (node (lf 119307280490633) (lf 765699907113009166) (lf 119307280490633) (lf 119307280490633)) (lf 128107132035269) (lf 1648386740300070990) (lf 136350717116456)) (node (node (lf 1035927981128999046) (lf 93469226287146) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 53331750363153) (lf 137455329968348) (lf 9150539935839179931724))) (node (node (node (lf 79791760533807327459983364) (lf 6936615357632695353352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670225) (lf 9002803834970951778346) (lf 3288670225) (lf 3288670225)) (lf 9224371956932425629850) (lf 3293509)) (node (node (lf 79724190736521) (lf 87970325970956) (lf 79724190736521) (lf 79724190736521)) (lf 35738356244535) (lf 15638257831) (lf 9371783738148436525072)) (node (node (lf 12550627467) (lf 801728704534691860) (lf 12550627467) (lf 12550627467)) (lf 1053955576194228362) (lf 1675405039932047444) (lf 116560447045686)) (node (node (lf 7046766629) (lf 103364830937148) (lf 7046766629) (lf 7046766629)) (lf 696403) (lf 8120967233) (lf 116007872479244))) (node (node (node (lf 7379454317793767399556) (lf 1062937482117349384) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 133053122240658) (lf 7231925414389403238448) (lf 133053122240658) (lf 133053122240658)) (lf 1843423) (lf 3424599)) (node (node (lf 7674638247921714299016) (lf 6494001588452941152268) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 532541) (lf 136904835915945) (lf 112160387203096)) (node (node (lf 999887088878010510) (lf 8560081965106489327636) (lf 999887088878010510) (lf 999887088878010510)) (lf 121510062301325) (lf 17114783927) (lf 136353133035596)) (node (node (lf 792726454291169416) (lf 6494019616045590200356) (lf 792726454291169416) (lf 792726454291169416)) (lf 581655) (lf 3277077) (lf 1004399484933111844))))) (node (node (node (node (node (lf 155655) (lf 1044957720103157796) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8707628904894762926116) (lf 1400875) (lf 1400875)) (lf 2023641) (lf 3440925)) (node (node (lf 10403029131) (lf 7674584199774221926408) (lf 10403029131) (lf 10403029131)) (node (lf 3691405351) (lf 7674692308155511570480) (lf 3691405351) (lf 3691405351)) (lf 12986944728738600517712) (lf 3408225)) (node (node (lf 12013756563) (lf 6936741460621285212172) (lf 12013756563) (lf 12013756563)) (lf 12953452704) (lf 1049465172316979368) (lf 139648178307096)) (node (node (lf 123705863954577) (lf 8781496937186935144468) (lf 123705863954577) (lf 123705863954577)) (lf 130306960629901) (lf 991349) (lf 136353669906516))) (node (node (node (lf 4630683653) (lf 950357389721616432) (lf 4630683653) (lf 4630683653)) (node (lf 3288637453) (lf 8707709969688055742500) (lf 3288637453) (lf 3288637453)) (lf 5973286937) (lf 3211559)) (node (node (lf 112159850864778) (lf 801715504623796232) (lf 112159850864778) (lf 112159850864778)) (node (lf 8120508441) (lf 9003083061446384140336) (lf 8120508441) (lf 8120508441)) (lf 1876069) (lf 3277173)) (node (node (lf 10268893319) (lf 7231970430594467725324) (lf 10268893319) (lf 10268893319)) (lf 1630279) (lf 15772246187) (lf 105563719991326)) (node (node (lf 15302172804) (lf 765703206855852070) (lf 15302172804) (lf 15302172804)) (lf 8781650092016033906830) (lf 17114816747) (lf 112163071557696))) (node (node (node (lf 10134560903) (lf 1044957721713770556) (lf 10134560903) (lf 10134560903)) (node (lf 16040419495) (lf 8781496947082539794470) (lf 16040419495) (lf 16040419495)) (lf 104576584825608356753915930) (lf 3326265)) (node (node (lf 44531361898509) (lf 720657313635139596) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916399583387) (lf 8707908141265799938108) (lf 103916399583387) (lf 103916399583387)) (lf 15906676933) (lf 7822176171160722800656)) (node (node (lf 972861642219094152) (lf 6936741461720796839950) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262142083443769540) (lf 1144045712696983758) (lf 9150485872852442087464)) (node (node (lf 57727112241189) (lf 1098971778305130538) (lf 57727112241189) (lf 57727112241189)) (lf 123709085573321) (lf 8523833455) (lf 136353267253326))) (node (node (node (lf 110511187370119) (lf 6567707497755597504520) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953460881) (lf 846770192595255338) (lf 12953460881) (lf 12953460881)) (lf 761933) (lf 3539277)) (node (node (lf 97316511015049) (lf 1071944681640542220) (lf 97316511015049) (lf 97316511015049)) (lf 34638576148511) (lf 15503777959) (lf 113259361976336)) (node (node (lf 1279072875734843412) (lf 1062937482922655764) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 59928551661581) (lf 1117027414004498644) (lf 109963645616186)) (node (node (lf 7046766601) (lf 936856485370658884) (lf 7046766601) (lf 7046766601)) (lf 64327135043605) (lf 3252619) (lf 87970863112212)))) (node (node (node (node (lf 1204357) (lf 1004399485335765034) (lf 1204357) (lf 1204357)) (node (lf 128655344099466) (lf 7674638258362913259556) (lf 128655344099466) (lf 128655344099466)) (lf 1728663) (lf 3359007)) (node (node (lf 11476787339) (lf 747672309095251976) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 882802288551772208) (lf 135801968418983) (lf 135801968418983)) (lf 1013431976446263456) (lf 3178857)) (node (node (lf 10182981044251920580612) (lf 9002776796880513089548) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11953940565911115726917) (lf 7449976939) (lf 92369580261406)) (node (node (lf 123708011454617) (lf 747687708834709540) (lf 123708011454617) (lf 123708011454617)) (lf 8707854107422429315212) (lf 136905641238745) (lf 139653010145376))) (node (node (node (lf 11074084997) (lf 116010288398384) (lf 11074084997) (lf 11074084997)) (node (lf 7315267597) (lf 6494019617145101828134) (lf 7315267597) (lf 7315267597)) (lf 16711885013) (lf 3162411)) (node (node (lf 43432789811215) (lf 7674692286165279014920) (lf 43432789811215) (lf 43432789811215)) (node (lf 11511308769138040963096) (lf 1098976173398409266) (lf 11511308769138040963096) (lf 11511308769138040963096)) (lf 7047258149) (lf 3187075)) (node (node (lf 10671546503) (lf 8781496932788888633356) (lf 10671546503) (lf 10671546503)) (lf 57729796874309) (lf 15906726093) (lf 100066832859176)) (node (node (lf 1324114368224616454) (lf 882796797167697958) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 44535523155985) (lf 16846332141) (lf 123158187999296))) (node (node (node (lf 11208417415) (lf 720652915320127496) (lf 11208417415) (lf 11208417415)) (node (lf 130853696258214) (lf 6936768498711723900970) (lf 130853696258214) (lf 130853696258214)) (lf 1810587) (lf 3162431)) (node (node (lf 26939175837705) (lf 666609714825691148) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126003273486385306) (lf 1099008059235991614) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15369543845) (lf 109960827043856)) (node (node (lf 253979) (lf 7674692289463813898254) (lf 253979) (lf 253979)) (lf 8560262142083443753096) (lf 16577880243) (lf 9150539916047970631720)) (node (node (lf 2751782921) (lf 936845490254381104) (lf 2751782921) (lf 2751782921)) (lf 114912724066449) (lf 1148555360443678942) (lf 136354475212896))) (node (node (node (lf 110512261177481) (lf 747685508200841224) (lf 110512261177481) (lf 110512261177481)) (node (lf 1378164162030911539) (lf 8707709972986590625834) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 14832804045) (lf 3539279)) (node (node (lf 97317584773261) (lf 6567779557548658819084) (lf 97317584773261) (lf 97317584773261)) (lf 11732696719620923899934) (lf 13282196222757368004680) (lf 139647641436176)) (node (node (lf 10551960965571011592206) (lf 6936723450620822208532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100344827939109294114897932) (lf 16712130803) (lf 136351925076026)) (node (node (lf 97318121824393) (lf 1044949473497514064) (lf 97318121824393) (lf 97318121824393)) (lf 9003002018649834406084) (lf 3178761) (lf 116008409350164)))) (node (node (node (node (lf 80273610948740) (lf 116009885745194) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315267627) (lf 9002803831672416895012) (lf 7315267627) (lf 7315267627)) (lf 1630359) (lf 3490079)) (node (node (lf 1155085) (lf 7674611221371986198536) (lf 1155085) (lf 1155085)) (node (lf 1107986125593821334) (lf 1071953475719905328) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1594336947366314084) (lf 3342701)) (node (node (lf 116558434312338) (lf 8560081960708442816524) (lf 116558434312338) (lf 116558434312338)) (lf 117111747322053) (lf 16040960235) (lf 102265185058846)) (node (node (lf 1008911880453079184) (lf 846766900637040676) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 100948774286038799349235726) (lf 136905708339416) (lf 102266795671606))) (node (node (node (lf 13221601413) (lf 1071979318672736304) (lf 13221601413) (lf 13221601413)) (node (lf 7315365901) (lf 8707655927592038826022) (lf 7315365901) (lf 7315365901)) (lf 15101272217) (lf 3244337)) (node (node (lf 10671480971) (lf 936823494652968968) (lf 10671480971) (lf 10671480971)) (node (lf 34638576115755) (lf 1044938474622795836) (lf 34638576115755) (lf 34638576115755)) (lf 7852564549) (lf 3383707)) (node (node (lf 10330573011789929414664) (lf 666610814337318926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135754527527676485877768) (lf 1648386740300103782) (lf 116559507521576)) (node (node (lf 15503532199) (lf 792727003643379754) (lf 15503532199) (lf 15503532199)) (lf 53331750395977) (lf 16443613373) (lf 113263120072776))) (node (node (node (lf 40134926016521) (lf 7674476113383164837896) (lf 40134926016521) (lf 40134926016521)) (node (lf 130853293572238) (lf 8560081977201117233194) (lf 130853293572238) (lf 130853293572238)) (lf 1728667) (lf 3195205)) (node (node (lf 10035244958226898321416) (lf 765699906978791436) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 532541) (lf 16040927463) (lf 139647641436176)) (node (node (lf 10671579275) (lf 738678309751390228) (lf 10671579275) (lf 10671579275)) (lf 13893214411) (lf 1675405039932162148) (lf 102266795671606)) (node (node (lf 26940786647049) (lf 97867272798258) (lf 26940786647049) (lf 26940786647049)) (lf 1008921229322190992) (lf 8523817057) (lf 950352989259120652))) (node (node (node (lf 7379454313395251101828) (lf 882793497022201864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 133603213631667) (lf 9003056036550084984874) (lf 133603213631667) (lf 133603213631667)) (lf 778319) (lf 3424597)) (node (node (lf 114909770817673) (lf 8560027917512914272268) (lf 114909770817673) (lf 114909770817673)) (lf 4362592305) (lf 13282196222757367775272) (lf 100065759117336)) (node (node (lf 88521357582479) (lf 765693304674533396) (lf 88521357582479) (lf 88521357582479)) (lf 130305886871693) (lf 17114783987) (lf 1638472)) (node (node (lf 128104984289445) (lf 6567788577942053109796) (lf 128104984289445) (lf 128104984289445)) (lf 9003002017000365523092) (lf 3293455) (lf 122606956314666)))) (node (node (node (node (lf 2483101701) (lf 1062965521945559082) (lf 2483101701) (lf 2483101701)) (node (lf 4093992973) (lf 846766894060372004) (lf 4093992973) (lf 4093992973)) (lf 5973385241) (lf 3260709)) (node (node (lf 106501) (lf 7231916385199915925512) (lf 106501) (lf 106501)) (node (lf 3691323417) (lf 8781587024572645507120) (lf 3691323417) (lf 3691323417)) (lf 1925351) (lf 3342703)) (node (node (lf 3691192343) (lf 6936777489418304241676) (lf 3691192343) (lf 3691192343)) (lf 954875284611965060) (lf 16846282987) (lf 136350046027806)) (node (node (lf 1315106069458231300) (lf 1044925284241702948) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 8781650092566125297862) (lf 2056435) (lf 105565599039546))) (node (node (node (lf 1006706695) (lf 1062972119552196658) (lf 1006706695) (lf 1006706695)) (node (lf 11879637135) (lf 7231970444888118886438) (lf 11879637135) (lf 11879637135)) (lf 761931) (lf 3178809)) (node (node (lf 7600770206283894702214) (lf 8707800026287440527368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 94905178115550791936065562) (lf 8707746011679214305340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16443580645) (lf 83572547584016)) (node (node (lf 119307817394313) (lf 792721504877281294) (lf 119307817394313) (lf 119307817394313)) (lf 114912455598217) (lf 17114718443) (lf 139649252048936)) (node (node (lf 1384489) (lf 882798996190953514) (lf 1384489) (lf 1384489)) (lf 12396576851988690042896) (lf 137455329968316) (lf 123158993305676))) (node (node (node (lf 79791760605864921497911300) (lf 7674485120582419595272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362477585) (lf 6936777505910978658346) (lf 4362477585) (lf 4362477585)) (lf 1810525) (lf 3342661)) (node (node (lf 88520417992845) (lf 882793497290637324) (lf 88520417992845) (lf 88520417992845)) (lf 35738356244511) (lf 16577847527) (lf 105562780467216)) (node (node (lf 837756402512576650) (lf 846764700808478740) (lf 837756402512576650) (lf 837756402512576650)) (lf 1679437) (lf 16712114419) (lf 123157516910646)) (node (node (lf 57727112224777) (lf 936852087324147772) (lf 57727112224777) (lf 57727112224777)) (lf 1745107) (lf 211114689232960) (lf 122604942245900))) (node (node (node (lf 2885787659) (lf 1098966279136378888) (lf 2885787659) (lf 2885787659)) (node (lf 133053390676114) (lf 8707664940288851722288) (lf 133053390676114) (lf 133053390676114)) (lf 1827023) (lf 3359067)) (node (node (lf 1204243) (lf 6936723446222775697420) (lf 1204243) (lf 1204243)) (lf 532529) (lf 136904835899561) (lf 116558433779736)) (node (node (lf 999886538786652302) (lf 8707655917696434176020) (lf 999886538786652302) (lf 999886538786652302)) (lf 130306155323533) (lf 16577781943) (lf 1687630)) (node (node (lf 1044931881915957412) (lf 6567806592340562624548) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 103367511432038938879508502) (lf 3408153) (lf 950362886474530852))))) (node (node (node (node (node (lf 1161938600137375748) (lf 950352991003951142) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1342130966965346314) (lf 6567833613938326896676) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1777815) (lf 3473693)) (node (node (lf 11476770955) (lf 8707601867903835865096) (lf 11476770955) (lf 11476770955)) (node (lf 4228309031) (lf 8560136023695180660784) (lf 4228309031) (lf 4228309031)) (lf 1013431976714764496) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 765688906628022284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115489988768) (lf 1117020816129196200) (lf 112160387203096)) (node (node (lf 123708011454623) (lf 882786895388983316) (lf 123708011454623) (lf 123708011454623)) (lf 8707854109071898132676) (lf 8121131113) (lf 139652204838996))) (node (node (node (lf 4630814725) (lf 1004400585250062384) (lf 4630814725) (lf 4630814725)) (node (lf 7315267621) (lf 8781496945983028166692) (lf 7315267621) (lf 7315267621)) (lf 8120901657) (lf 3227943)) (node (node (lf 112159649513604) (lf 7674647250169005228040) (lf 112159649513604) (lf 112159649513604)) (node (lf 1405158271735889944) (lf 8560136024794692288562) (lf 1405158271735889944) (lf 1405158271735889944)) (lf 7315726437) (lf 3342709)) (node (node (lf 12282175639) (lf 7674692288364302270476) (lf 12282175639) (lf 12282175639)) (lf 5302198343) (lf 9224444023324234301610) (lf 9371810767442782191646)) (node (node (lf 1368103) (lf 792724804620124198) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 17114816699) (lf 113262583201856))) (node (node (node (lf 11208302727) (lf 1062972120223285308) (lf 11208302727) (lf 11208302727)) (node (lf 16040419471) (lf 882796790993633318) (lf 16040419471) (lf 16040419471)) (lf 1810643) (lf 3359035)) (node (node (lf 26939175854089) (lf 6051198665889813790732) (lf 26939175854089) (lf 26939175854089)) (node (lf 846779546229620890) (lf 8781695117560772362300) (lf 846779546229620890) (lf 846779546229620890)) (lf 15906676901) (lf 92368640737296)) (node (node (lf 972865490711134344) (lf 6936768483318561112078) (lf 972865490711134344) (lf 972865490711134344)) (lf 8560226109437932765320) (lf 1990771) (lf 112161460944936)) (node (node (lf 3288670247) (lf 846773497706807344) (lf 3288670247) (lf 3288670247)) (lf 114912858284177) (lf 8523833407) (lf 139651802185806))) (node (node (node (lf 84122371432581) (lf 666607515802435592) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995911824) (lf 7231970447087142141994) (lf 105564995911824) (lf 105564995911824)) (lf 15101305045) (lf 3359055)) (node (node (lf 88520417976457) (lf 1098966279404814348) (lf 88520417976457) (lf 88520417976457)) (lf 69823216705591) (lf 9076870068535266164902) (lf 116557896908816)) (node (node (lf 1279072875734843404) (lf 1071944682177413140) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 100344237589254090412032012) (lf 8523817079) (lf 116560715481146)) (node (node (lf 97318121824421) (lf 1044942876427747396) (lf 97318121824421) (lf 97318121824421)) (lf 102762089264516544363790356) (lf 3285391) (lf 122606285127700)))) (node (node (node (node (lf 1138823) (lf 950357389318963242) (lf 1138823) (lf 1138823)) (node (lf 3288686629) (lf 8560081973902582349860) (lf 3288686629) (lf 3288686629)) (lf 1827015) (lf 3408159)) (node (node (lf 11476885643) (lf 7674593206973476683784) (lf 11476885643) (lf 11476885643)) (node (lf 100617260679318) (lf 936845484885524528) (lf 100617260679318) (lf 100617260679318)) (lf 843877) (lf 3211625)) (node (node (lf 117108257235077) (lf 6567833600744187363340) (lf 117108257235077) (lf 117108257235077)) (lf 11953940561512800755716) (lf 7315742763) (lf 92369580261406)) (node (node (lf 123708011454609) (lf 765702107344224292) (lf 123708011454609) (lf 123708011454609)) (lf 8707854109071898083468) (lf 136905708437736) (lf 2031736))) (node (node (node (lf 13221568645) (lf 122607358165040) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 6936741474914936373286) (lf 4093943821) (lf 4093943821)) (lf 14564368537) (lf 3195179)) (node (node (lf 9961593089371192508422) (lf 8560136001704948105224) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1405189058732556312) (lf 8781713126461723738162) (lf 1405189058732556312) (lf 1405189058732556312)) (lf 7852630117) (lf 3219847)) (node (node (lf 12282224791) (lf 9002857861673805905932) (lf 12282224791) (lf 12282224791)) (lf 44535120437257) (lf 15906676941) (lf 102265856147496)) (node (node (lf 10847144912192706764806) (lf 1044926383753330726) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 53331750412361) (lf 16846332093) (lf 136352327729216))) (node (node (node (lf 13356032135) (lf 6051162634893771505672) (lf 13356032135) (lf 13356032135)) (node (lf 1071953479747289230) (lf 792726997066711082) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1827019) (lf 3350935)) (node (node (lf 44531361882121) (lf 8707529812508821061644) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 9003074085033454960744) (lf 1548349) (lf 1548349)) (lf 7449944167) (lf 123154966773776)) (node (node (lf 483355) (lf 8560136005003482988558) (lf 483355) (lf 483355)) (lf 1663051) (lf 16846315699) (lf 123156577386536)) (node (node (lf 7046766631) (lf 1044931881311469616) (lf 7046766631) (lf 7046766631)) (lf 123709085556881) (lf 140204511772894) (lf 139653010145376))) (node (node (node (lf 110512261243017) (lf 765699906710355976) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378164161762451474) (lf 8781496949281563050026) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1810645) (lf 3293521)) (node (node (lf 114909770817677) (lf 6936714439023520940044) (lf 114909770817677) (lf 114909770817677)) (lf 1581121) (lf 13282196222757368004648) (lf 86871619387416)) (node (node (lf 10551960982613777399830) (lf 747678906165018644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 130306155323595) (lf 17114800375) (lf 139650460008506)) (node (node (lf 128104984289447) (lf 1062977066146562152) (lf 128104984289447) (lf 128104984289447)) (lf 8117540287063797563540) (lf 3227913) (lf 116009483894820)))) (node (node (node (node (lf 1089541) (lf 950367284923760682) (lf 1089541) (lf 1089541)) (node (lf 4093992997) (lf 6936777502612443775012) (lf 4093992997) (lf 4093992997)) (lf 2023575) (lf 3522847)) (node (node (lf 139277) (lf 6567833598545164107784) (lf 139277) (lf 139277)) (node (lf 135252212498582) (lf 1098975073886781488) (lf 135252212498582) (lf 135252212498582)) (lf 1892581) (lf 3162479)) (node (node (lf 116558232961156) (lf 8707655913298387664908) (lf 116558232961156) (lf 116558232961156)) (lf 112713432342661) (lf 16846266603) (lf 116558836432926)) (node (node (lf 1008911880453030032) (lf 90170691403812) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 100949364644900102929465358) (lf 136905574121688) (lf 8265006136212335362102))) (node (node (node (lf 11074183301) (lf 1098994319367241776) (lf 11074183301) (lf 11074183301)) (node (lf 11879669927) (lf 8781442903887011250214) (lf 11879669927) (lf 11879669927)) (lf 16711885001) (lf 3162419)) (node (node (lf 13892706443) (lf 1062924286098391048) (lf 13892706443) (lf 13892706443)) (node (lf 67624193450027) (lf 1062952873400713276) (lf 67624193450027) (lf 67624193450027)) (lf 7852564517) (lf 3506559)) (node (node (lf 88520954929289) (lf 738678309348737038) (lf 88520954929289) (lf 88520954929289)) (lf 128107132035271) (lf 1648378493627318350) (lf 123156577386536)) (node (node (lf 12282290311) (lf 801734202898137130) (lf 12282290311) (lf 12282290311)) (lf 44535388905489) (lf 16443482301) (lf 123158724870216))) (node (node (node (lf 40134926082057) (lf 8707493781512778776584) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 8707655929791062081578) (lf 1450033) (lf 1450033)) (lf 2056395) (lf 3227973)) (node (node (lf 10035389073414974177288) (lf 792721504743063564) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12953559227) (lf 16577798375) (lf 7084369458605781860368)) (node (node (lf 12550660251) (lf 765699907515662356) (lf 12550660251) (lf 12550660251)) (lf 13758980235) (lf 13724918087124272316500) (lf 109963377180726)) (node (node (lf 57727649128485) (lf 1044932980823097394) (lf 57727649128485) (lf 57727649128485)) (lf 1008921229322158224) (lf 8523817025) (lf 950356287794053132))) (node (node (node (lf 7379454317793297612932) (lf 936836692550746120) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102266796662930) (lf 9003074050948594499626) (lf 102266796662930) (lf 102266796662930)) (lf 1040479) (lf 3539285)) (node (node (lf 114910844559497) (lf 8707601870102859120652) (lf 114910844559497) (lf 114910844559497)) (lf 532543) (lf 13282196222757233557544) (lf 102264782405656)) (node (node (lf 999887088878043286) (lf 6567833605142233874452) (lf 999887088878043286) (lf 999887088878043286)) (lf 130306155323589) (lf 16577880247) (lf 136352864600136)) (node (node (lf 128104447385737) (lf 6936723459416915230756) (lf 128104447385737) (lf 128104447385737)) (lf 729111) (lf 3457297) (lf 129756533358700)))) (node (node (node (node (lf 4630585349) (lf 1062972119015325738) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 7231970443788607258660) (lf 7315365931) (lf 7315365931)) (lf 6510288969) (lf 3309861)) (node (node (lf 630797) (lf 7674638242969750470664) (lf 630797) (lf 630797)) (node (lf 8120623145) (lf 9003056039848619868208) (lf 8120623145) (lf 8120623145)) (lf 1990887) (lf 3482023)) (node (node (lf 3691241495) (lf 801717703647051788) (lf 3691241495) (lf 3691241495)) (lf 1026932878649892996) (lf 16040943819) (lf 139648580960286)) (node (node (lf 11275640964) (lf 1062939682751217700) (lf 11275640964) (lf 11275640964)) (lf 8191291231262545068174) (lf 2056427) (lf 9371873833230728282170))) (node (node (node (lf 2617319431) (lf 950373883201585212) (lf 2617319431) (lf 2617319431)) (node (lf 16040468647) (lf 7674692302657953431590) (lf 16040468647) (lf 16040468647)) (lf 761883) (lf 3211577)) (node (node (lf 1187857) (lf 8781587002582412951560) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 8560226102284798001212) (lf 103916399648939) (lf 103916399648939)) (lf 15638241477) (lf 83572547584016)) (node (node (lf 720660063086346376) (lf 846764700405825550) (lf 720660063086346376) (lf 720660063086346376)) (lf 128106595131529) (lf 17114718439) (lf 102265856147496)) (node (node (lf 26940786663461) (lf 936842191719497770) (lf 26940786663461) (lf 26940786663461)) (lf 114912858317001) (lf 137455329837244) (lf 139651667968076))) (node (node (node (lf 79791760605869319544422404) (lf 720657313366704136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1369129474381381648) (lf 801734196321468458) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 6510321749) (lf 3424585)) (node (node (lf 97316511015053) (lf 936836692819181580) (lf 97316511015053) (lf 97316511015053)) (lf 69823350956091) (lf 16040911047) (lf 9371810759746200797200)) (node (node (lf 4093812749) (lf 87970862841876) (lf 4093812749) (lf 4093812749)) (lf 59928820162629) (lf 16712114405) (lf 1490998)) (node (node (lf 3288670217) (lf 1044938478381236284) (lf 3288670217) (lf 3288670217)) (lf 1990867) (lf 3162371) (lf 950352989393338382))) (node (node (node (lf 2885804043) (lf 6567779555349635563528) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620322962) (lf 8781451916583824146480) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 2089183) (lf 3391835)) (node (node (lf 3422724115) (lf 8707610877302113878028) (lf 3422724115) (lf 3422724115)) (lf 106115557105825) (lf 136904835670185) (lf 123155503644696)) (node (node (lf 106113677910169) (lf 8781442893991406600212) (lf 106113677910169) (lf 106113677910169)) (lf 130306960629957) (lf 9372063017957968363702) (lf 136353267253326)) (node (node (lf 1044928033423917192) (lf 6936741473815424745508) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1777875) (lf 3424537) (lf 1004406082002976804))))) (node (node (node (node (node (lf 1106053) (lf 950356289538883622) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 6936768495413189017636) (lf 12550758539) (lf 12550758539)) (lf 1728711) (lf 3490077)) (node (node (lf 13624254603) (lf 6567788562548890320904) (lf 13624254603) (lf 13624254603)) (node (lf 34638307680295) (lf 8707709976285125509168) (lf 34638307680295) (lf 34638307680295)) (lf 1013431976714764448) (lf 3539297)) (node (node (lf 1220629) (lf 7674611223571009454092) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 1117020815994978472) (lf 116558433779736)) (node (node (lf 106113677861009) (lf 1044916484390240276) (lf 106113677861009) (lf 106113677861009)) (lf 8117504253868195217548) (lf 991337) (lf 1835104))) (node (node (node (lf 9463472261) (lf 950362887279837232) (lf 9463472261) (lf 9463472261)) (node (lf 4094042125) (lf 9002857874867945439268) (lf 4094042125) (lf 4094042125)) (lf 15101272277) (lf 3260711)) (node (node (lf 112159850864772) (lf 846751500897583112) (lf 112159850864772) (lf 112159850864772)) (node (lf 1405189058732671016) (lf 882803388063399986) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 7852597349) (lf 3252619)) (node (node (lf 10671546515) (lf 8560136003903971360780) (lf 10671546515) (lf 10671546515)) (lf 13893181639) (lf 1941613) (lf 9150539910550412492830)) (node (node (lf 1324087979945549830) (lf 846768000148668454) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 44535523156041) (lf 16846315707) (lf 9371873836529263165504))) (node (node (node (lf 13355786375) (lf 1071979319478042684) (lf 13355786375) (lf 13355786375)) (node (lf 16040386703) (lf 1098969576328642598) (lf 16040386703) (lf 16040386703)) (lf 1810635) (lf 3391803)) (node (node (lf 44531361898505) (lf 6493920523659648335884) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126003273486450858) (lf 9003056046445689634876) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16443547845) (lf 100065222246416)) (node (node (lf 972865490711117960) (lf 792711603903922190) (lf 972865490711117960) (lf 972865490711117960)) (lf 8560262138234951729288) (lf 7852679219) (lf 113260972589096)) (node (node (lf 26940786663433) (lf 96767761170480) (lf 26940786663433) (lf 26940786663433)) (lf 123709085573265) (lf 8523735103) (lf 123159530176596))) (node (node (node (lf 110511187370117) (lf 7674512142180183867400) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 7674692304856976687146) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3440975)) (node (node (lf 97316510998665) (lf 6272631652368769122316) (lf 97316510998665) (lf 97316510998665)) (lf 69823216705567) (lf 1908841) (lf 123154966773776)) (node (node (lf 1279072875734794252) (lf 6493992585651732906004) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 100344827885064449117683724) (lf 8121147447) (lf 123157785346106)) (node (node (lf 92919941079177) (lf 1062957274937262148) (lf 92919941079177) (lf 92919941079177)) (lf 102762974726248130400632852) (lf 3326211) (lf 950352989795991572)))) (node (node (node (node (lf 1204359) (lf 950362886877184042) (lf 1204359) (lf 1204359)) (node (lf 4094042155) (lf 8707655926492527198244) (lf 4094042155) (lf 4094042155)) (lf 2023647) (lf 3440927)) (node (node (lf 13624500363) (lf 6494019600652427411464) (lf 13624500363) (lf 13624500363)) (node (lf 135252212596902) (lf 1044931877553029168) (lf 135252212596902) (lf 135252212596902)) (lf 876647) (lf 3309929)) (node (node (lf 83572884127876) (lf 6936768482219049484300) (lf 83572884127876) (lf 83572884127876)) (lf 11953940565910847266820) (lf 7449960491) (lf 9371702681051725103134)) (node (node (lf 1008894837821472912) (lf 792723705108496420) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1695823) (lf 136905708437720) (lf 2080894))) (node (node (node (lf 10000375941) (lf 1044957720908464176) (lf 10000375941) (lf 10000375941)) (node (lf 7315365925) (lf 6936768496512700645414) (lf 7315365925) (lf 7315365925)) (lf 15101272265) (lf 3244331)) (node (node (lf 10671497359) (lf 8707709954294892953608) (lf 10671497359) (lf 10671497359)) (node (lf 1531963) (lf 882808885621538876) (lf 1531963) (lf 1531963)) (lf 7315693637) (lf 3416479)) (node (node (lf 1253401) (lf 1062926485121646604) (lf 1253401) (lf 1253401)) (lf 57729259970569) (lf 130307833233612) (lf 112161460944936)) (node (node (lf 1324114369164140550) (lf 1062940782262845478) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 44535523123217) (lf 16846266557) (lf 139650862661696))) (node (node (node (lf 1122313) (lf 6493884492663606050824) (lf 1122313) (lf 1122313)) (node (lf 130853696258190) (lf 7231916403891613597738) (lf 130853696258190) (lf 130853696258190)) (lf 1728715) (lf 3547567)) (node (node (lf 44533509398541) (lf 738678309214519308) (lf 44533509398541) (lf 44533509398541)) (lf 4362575931) (lf 7047274535) (lf 1179664)) (node (node (lf 3959676955) (lf 8707709957593427836942) (lf 3959676955) (lf 3959676955)) (lf 5302231115) (lf 9224480056519836713138) (lf 136350717116456)) (node (node (lf 57727112241161) (lf 1062946279820984368) (lf 57727112241161) (lf 57727112241161)) (lf 123709085524113) (lf 140204511707358) (lf 139654620758136))) (node (node (node (lf 6198790635083801870468) (lf 792721504474628104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1378164162030886930) (lf 1062942977796063274) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1810637) (lf 3375445)) (node (node (lf 114910844559501) (lf 738667308863750156) (lf 114910844559501) (lf 114910844559501)) (lf 4362592317) (lf 13282128667113555558440) (lf 92369177608216)) (node (node (lf 10551960982613777399822) (lf 6494019607249497178132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130305886871749) (lf 16712130791) (lf 1572928)) (node (node (lf 128104447402121) (lf 1099005863165591656) (lf 128104447402121) (lf 128104447402121)) (lf 9003002018649834406036) (lf 3293449) (lf 122606553661476)))) (node (node (node (node (lf 872488965) (lf 950373881993625642) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 801730897786585124) (lf 2885984269) (lf 2885984269)) (lf 9076798002143725928598) (lf 3178789)) (node (node (lf 5167521805) (lf 6936768480020026228744) (lf 5167521805) (lf 5167521805)) (node (lf 4362526745) (lf 8560172052492199690288) (lf 4362526745) (lf 4362526745)) (lf 1925349) (lf 3244399)) (node (node (lf 116558434312324) (lf 8781442889593360089100) (lf 116558434312324) (lf 116558434312324)) (lf 125908377247941) (lf 15906726091) (lf 123155906297886)) (node (node (lf 1351717) (lf 882795697656070180) (lf 1351717) (lf 1351717)) (lf 131405666967695) (lf 8523833403) (lf 113261912113206))) (node (node (node (lf 13221666949) (lf 1099000916437008432) (lf 13221666949) (lf 13221666949)) (node (lf 11879669903) (lf 9002812839971183280166) (lf 11879669903) (lf 11879669903)) (lf 14564270233) (lf 3195187)) (node (node (lf 10671480967) (lf 7674728314962298044424) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558541550665754) (lf 1071960072789671996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6778560549) (lf 3178881)) (node (node (lf 88520954912905) (lf 747685508603494414) (lf 88520954912905) (lf 88520954912905)) (lf 128106595147913) (lf 1648386740300103758) (lf 1376296)) (node (node (lf 15503646887) (lf 846770199171924010) (lf 15503646887) (lf 15503646887)) (lf 53331750395921) (lf 15906611389) (lf 113263388508236))) (node (node (node (lf 79790579942186610048679940) (lf 720654014831771656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362477609) (lf 8781442906086034505770) (lf 4362477609) (lf 4362477609)) (lf 2056347) (lf 3260741)) (node (node (lf 10035389090457605734408) (lf 846764700271607820) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12886450362) (lf 15638257863) (lf 7527091316375616405520)) (node (node (lf 12550627475) (lf 792721505279934484) (lf 12550627475) (lf 12550627475)) (lf 15772278987) (lf 1675403390463279188) (lf 112162400469046)) (node (node (lf 2751766537) (lf 1062947379332612146) (lf 2751766537) (lf 2751766537)) (lf 1008921229187940496) (lf 8523620417) (lf 1004399483322499084))) (node (node (node (lf 7379454317793767399558) (lf 1044923083607834632) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 133053390700723) (lf 801737494856351792) (lf 133053390700723) (lf 133053390700723)) (lf 778271) (lf 3359063)) (node (node (lf 114910844690577) (lf 9002749775282748817420) (lf 114910844690577) (lf 114910844690577)) (lf 4362575921) (lf 136904835915977) (lf 109961363914776)) (node (node (lf 999887088878043278) (lf 792714902438805524) (lf 999887088878043278) (lf 999887088878043278)) (lf 114912724033677) (lf 17114783975) (lf 1671244)) (node (node (lf 128104984289417) (lf 747687702258040868) (lf 128104984289417) (lf 128104984289417)) (lf 680007) (lf 3522833) (lf 950352990869733412)))) (node (node (node (node (lf 2483134469) (lf 1071972721200316458) (lf 2483134469) (lf 2483134469)) (node (lf 7315218445) (lf 7674692301558441803812) (lf 7315218445) (lf 7315218445)) (lf 6510288921) (lf 3326245)) (node (node (lf 79174300680324) (lf 8707655911099364409352) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120623129) (lf 8781713125362212110384) (lf 8120623129) (lf 8120623129)) (lf 1990891) (lf 3178869)) (node (node (lf 10268893331) (lf 8707664920497642422284) (lf 10268893331) (lf 10268893331)) (lf 1026937276696404100) (lf 16040943787) (lf 102265185058846)) (node (node (lf 15302197413) (lf 1071946882005975076) (lf 15302197413) (lf 15302197413)) (lf 8781650092566125297806) (lf 2056379) (lf 139650460008506))) (node (node (node (lf 2617368583) (lf 1004417078730031164) (lf 2617368583) (lf 2617368583)) (node (lf 16040468623) (lf 8560136018197622521894) (lf 16040468623) (lf 16040468623)) (lf 680011) (lf 3227961)) (node (node (lf 9346855575561) (lf 9002947931467330224136) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648923) (lf 8707800054874742849596) (lf 103916399648923) (lf 103916399648923)) (lf 15638241445) (lf 86871082516496)) (node (node (lf 7969714099905612644488) (lf 6936714440123032567822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 128107668971721) (lf 16040911055) (lf 105564391079976)) (node (node (lf 2751782949) (lf 1044928582776586282) (lf 2751782949) (lf 2751782949)) (lf 123709085573325) (lf 137454792966332) (lf 9150539936938691559502))) (node (node (node (lf 79791760605869320014209030) (lf 6272559592575707807752) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953460905) (lf 8707664936990316838954) (lf 12953460905) (lf 12953460905)) (lf 794717) (lf 3244363)) (node (node (lf 114908697059469) (lf 1044923083876270092) (lf 114908697059469) (lf 114908697059469)) (lf 35738356211743) (lf 16040911015) (lf 109960827043856)) (node (node (lf 1279055281267048460) (lf 882793497827508244) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 44535388872717) (lf 16712114389) (lf 136351656640566)) (node (node (lf 7046832169) (lf 1062952876890751036) (lf 7046832169) (lf 7046832169)) (lf 1728659) (lf 3187075) (lf 1004406080526581774))) (node (node (node (lf 5033517067) (lf 6936714436824497684488) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 9002812845468741419056) (lf 1499191) (lf 1499191)) (lf 1826975) (lf 3490139)) (node (node (lf 10403094675) (lf 6494019602851450667020) (lf 10403094675) (lf 10403094675)) (lf 12953551024) (lf 1117020816129425608) (lf 1245208)) (node (node (lf 123705863954585) (lf 801722101693562900) (lf 123705863954585) (lf 123705863954585)) (lf 121509793800333) (lf 2039929) (lf 123159530176596)) (node (node (lf 1044931881915957384) (lf 765702100767555620) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1827033) (lf 3375389) (lf 116009483092004))))))
set_option maxRecDepth 524288 in
private def p17864 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x112c1644b3588f22c6245cc47d0b3222e2323c6af0c8d2c6621984868a7714ec57e46778d6619dc1fd4afd8ae615dc25046698d3a19a22d3c47915f909ce2d382c9059609cc58c4b3389b2140a598c5710b1d168e16a85a2965f098c17f4b2d80a204ca56dc47f15b5107620e83b909052cae298824e90a70f6c42946158c9e18522fec6a90bf92ca62b7856b0941168e2cf85bc8b43168c2d084a0960700bc08780110149271e1ed8b0287df0f6c1f743eb86260faa17bc2f7138d2c9e1ed83ea964b144c4524b23820209d257dc14d059e058a03cc14b02322bec0b6407780ee001c03c4b2189a612e42814b1f821219ce1ec8672963b15b42e6c47d0b321732587c439161d1ac635986b0963702fc0b04b198412128258ac47916292c4e13183028ce310e458945fb8ce21abc2fd4b1788fa173258ac43115f919ce1f386730d52180c0b14b1382fa04840a04b1189a6172a587c12502812c2e2ad855d09411806357860095fb11a42434afb82c6182e30586b30bfd2bb6215858e917f054c0ba48bb89c6138420b45a58b4a22e62bc85cc809b138c02648b7805e0292459c4b90a01229625c852e913b06fc0cd48938b8e14ca446c0dd013d219e042820a8c77023422c40a7898216f2051c0a30012029a2f4c435082d0a2e2a5828b0bd206e2310c63b0c821aac34c86210c3606a40d3848d0002066a31ec2a70c321ab431e485388ca0fba1b8c45915a60dc405246598d0219623abc62d0c2d1a96052838386e60e0c22c46a3805e043a350c0851601195e1f1830e8bd3003c13e42d985b60b64388404d809a06e22f0c03715d916562f486a48b1b1634201859482b305640ab80128bbb12fc0d1426b88de16f2134c5dd000905760ae889d04d2131445d82131126125c1158853010a082c45985e1114a0abc26488bf097e22e432b81bb0b0a09ac1798281161509a60ae889d04d222ac1138b0e84d7151c350826a84d309a400a81a28d430a04459426982ba227413488bb04562c3a134c269161d18d62db85af15a5177e35086ad0d190df61c0832086df12cc1f1831084d32b4443382690b6622fa134c15d113a0844449851904d2068a137c37d06de1162134c15d113a08444498009007209a410588b7114a0abc25983e30a8e03f413786350bbe194404e83108caf067c0ae889d098a22ec115869f10a5170635586348b7716ec22485c08aaf0c442ab85f98cae179634c86a2821703f42a386510cae177c2f286350bf21a8c085826c8aab0a7c2aa410b8aaa0a7c085469f80620672349c101092518de2f486928c5b1aac31046258992067a2f1c5e30c491786109822915f6224a28ac5150a2e1162134c03110a600240ae889d044e08ac45588bb057a2c020d7c4c90a92068c005827882bb05740f28523116e067c0d7819c82bb1d5c433888d0d3e22fc26488b3050a0574455819f034606ec0f98009001600c401c88b910a6133c58881a90c46178431686371626224c1348afd114909a607e8268962701ec102850d0b6622ea588c8b710a60abc24988a50566224c105851911760e341b1877682bb1a7c45f84c90eae219c0ae8b0f90a62c3601881a296170a9c31a86ab0c751a7e446869f050a22ca584c03909960c72583c039160b132c18f4b018a32082a34fc75710ce1a7c1f188b715ff00e426581a28d3f223458081f31172133c2c281bb15fe1a7a581c42b07e11a7e253869f0ab12c063ab88670a4622dc25983e315ee22e42c28559039a133c34f8aff8bbe18840d44af7897e067a315c6ab0c5522f628c852e8eaf00d43ab88bb10b713140d147578eae214c01a81a3033a128c25f84c903ca22e444688bf0b0a06ec42d809f01d621d242dc4cf0022020442d8af30c42177c34f811507c215623abc527006a024c10f88930346067424c84bf099613240f28233116e0e34455836315ee22fc45c85850ef2223445282830eae15c414984050b210e36237838c8d1311b41f746558d4e1952249c54904f506be01a88670062214c00a800b0932128c25f84c5099222e445d88bf06c60f8c18886510bbe188434481af043e224a0d7c239046e08d445e885b111a142c266803f092606bc2a3827f04f22292291c03909960682047c523011e082a57ec549057a09ea57dc2bd11552be6264854904f6002c0d14af7857a040413d4af584ea09dc005849903452bce01f81aa95e31acc30546df898616e21dac6df076a1b841d386e28dbf1b7c3d883ab0f650ed61da83af0f6d141e01e84cf0355141628384950a092bbe23c83db084e105a1d0c47b074116a6042809e8a3b14742a145a78b52169c250434b82a6004a1a2c34b08020d12576c3e9098e0c8228ec51d0a361162575c43702852ba621b814489eb1abc33844f389ea123427943e588c20f940b086730d52180a573c45f02c2120c572c6010d5e1a0a309c42f08f20f0c309844709091ad623d832706a60ef41ce43a1864e0e82309c32708f20f0c1ce42c788f20f242338484828f184c34286b4827b051c202813c85870b0c046820a858b0b1c22b82c48a1f1334287853495c7049c0a8817a95c312ec27f4adf8a562b7629684a095af11dc0a58ad695b705540ba4ad98822100c036834695af0b7c56a47718e021dc414b875e95ab04740b64ad38106021c22c4ad1806a068a567c10104f1) (q (ReplayFast.packedGroup 6 0x50a538ca71041a084c10888ef17f624ba538ca71120a16cc5fec22b14dd2fe65fc8bf697f7144c57ec4c515f92fe614f86fe8dbf2b4c5bd456188da158436f8b2695cb2b940b24bf791721d7214ec8b9053a1d72382c08f0a3e0b0c22c429d8e0a2fcc14e873697eb08644b14bf3963a1e325f8c1f1033928665f88a190432085c48f4a199432087c4754bf194be27ec118890097db2fb45f88a7b041a28625f8c213043228125f7c01102292fb652f8a49044a27ea5f5cad317d2027a382c25f060519a659381148c1f183c475820d1219183e10b8211140910f6262819e82cf00bc08a415f82be10f40b3457d89aa15f223bc6bd076e1c1221fc03507e50fee01a803907d90c9630886690c1e11dc055832507f610fc1c94b87970e18322a5c2770a9a152c58b44498892112c1654be9805e00cc1f6434b824e05e40bb812b06952f9e57e85d097cb00c442d4add8b42224e58b853b8a76173a330c15502ed13d62028413068d120e11289fe88e3127c2b1415196ae0ada093c151024e05d2220c51315b90da620c8461076e025c24184710d06110433084f506d2224c1f34be38bde1a3a5f0c15704f12ef62e685990ae616f45de85be97bf02bc0bb4bd988ce2f625eec0af02f1122e21783cf09152f6e0a58b5297b30f342444bd7893e14ba5eac35908b1242e4858919042e2962243c405090d292e5ea8bd917ae292c11688fe97b30834111822112052f5e10a8217121d2f565ea8a0711d2086c4fc4bd597aa239c11389fc97ab084410788ec92170834111890a97a700d45e8c4c903450cd619f8335082d2f3e26b84d5082d2f365e3865c97972efc3c64bc789762f1a5dfc7870ba61e3a58dc2d505fd045e30081648227045c00581128ceb166416a8bbf0b4518262188b308bf704640a5841b021211842fd83e70cde19d45788609163605aa449c5511125001632d8004979300c404f4bc7897216ea5e2c04516b92f0e22e84829783097c0d881fa977f16fc26085cd1696173a5dec4c10ac52eee578864e9773144c2504bb784be0bfa5dac0ab02d5193e0a7864e95ab130c18e466582962b521fcc5ff15e219941fc816a9767131c18c4bb1807600125d7c081013d2eb626b8ae097570c9c1cd4ba995be2e9e32e85b8974b052c0b14ba380660c6a5d0c0ab02dd2e7e0bd80b3816602dc0094b9d80d204f25cdc5990adb15b42e544fb89f612825ccc4cb06412e5e0368aea972b10540a24b93824205121fcc3f907252e46171814f16c92e3e2b58276971b0c9c1e94b8b8a2614ba5c4c04503f52e1e3008160970b167c2df4365812e0d925c1c579162d193e1738b5288e700cc18e4333864a02ac19984728bf717ec1f343338c9e0cca5c0c42f090d2dfe334861096fb1a6c1a3438d805a009c1c6436588c61804330816108820d925bdc02f013d081e10382ca96f32b4c0504b7782aa05ea333c011021d11ce307866708e52dd6193839c96e719742de4b71805a0c6a5b7c4c10b212db604080a496d710c42424b698b5e11625b0c4270b4d2c7e263831c95cf154c15385950c85224e29385ba8d6716642e746af885e1212356c4bd063917ee2fd81328d5706c412846a983620a52353c465084e121234ec51f0415107e22f841e8d3710442c946998abe163234ac1b105191a4627e83448d0b00a401683ec8d03011c20b447388e62d8203cc47700f119fe2308b1e8aaf12cc2ab43e587b20f92238c47115cd19f62668892883b11c420e4507839e141a0b7c47702dd0e4e239839287cf0f641f3417188ee05c20b5c47702d5172623a85c8872b11cc1ca44438d0a110a303c6850c0d17b635385ec8c7f1a9c31f46538d5a194a30cc6ad0c3117d634e85f487f71aa41fd45e78d5e179a330c6af0cc1197e359865e8c8b1acc322464d8c9a1a6a33dc64d0d21196e326865a8cdb1a0433645f38d0217ca2f7c6810bdd190634c864084d31aac13446798d561a52325c6ab0c95110e33f84428cbf19ec22145e78cfa110a1fdc67907f50d4632f8350800b179c0024b67899e06b25b2c11d02db11dc0b6441f883e120e238848296c7004413d43eb885211ac1f54b51824205d2588c47d162122fe21c8b5089c311fc45f428b89c20a2a1b7c02306dd153e1ee854e820b0f7c082448988f21222243c479090d121623c848487e70f6c1f943ed87b60fb21f8c3db07e10e7623d839c891711e4245439f88f60e7a1cdc47b07350e8e23d83a28b9711f42e545cf88fa173a441c15d110505e623f817882eb11fc0ba417788fe05da2e8c47d0ba10b1e21782c695c711fc571417b88fe05ea5b0c16b08820e4a5afc35307112d76013806e81e703cc03b4b5b893a1402588c57716212d6642888fb039e249a5abc6470c192d5619b841696a711dc08c816c8cbb16742cd84a08c9f1aa432e46098c9e18225a8c5710b25237604b88dc969f025c0b24b4d80a6035a5a5c51315f92ce62318b388d1310ac344467388c219ca5a4c4390b1d2d1e2b6858e95ab11dc1748ad48b4b11f42d245f78c9e17da332c6b30cc92c665698027013d05fe234847902fe2c62344c3db0d110fae1ed83ea968b101420a858e968711bc2dc46898abe1a225a0c57105292cfe0578194967b11fc096815502f52cee209841105212ce604b8160851f0d4c22c428d851a10541474b378892) (ReplayFast.packedGroup 6 0x2eae1a983bd1755318611b82ca972b100c5ca420782b2081c00943e782120f9a1d6c3ad0f49317e10c89b698bb006c258819a903b00d408a464d806e2072314c64d0c51276601a819c8cd7071c5fc42f385de0bcc4e242f785ee2762024c0490371130e26184c1164d1856335861502d5316e28c82c296af2d5c15c4c598082004a5d1c37717450c5e231809d02c9096e18b83f284af095c12d86c49743053c5d04793812a0592339c1070ce50d661e6835887f302ac1a783f902c90b7e16d82df0f252e5e0928b96878710bc1e14c5795720d8c49245cb8812172a429c42710a5198e2fb866298ab109c5f48b1e87870f0c2424c53897213fa1e2c3c5074122ee45d81b898a3049414a4c4f852a0a342ba827a97330cec19c8201063700e45cc431986360c64584802d097a0802588cb110dad31361a08504989700d442d4bd78972080258fc42710a62c7c1f6431d86761a1418e443b89322f5a1b5c08f08b10d9e1b3843b06d5312610081f909b22b82356c3390d590f1e2658ad086b30f1c1ac4c47808201ba60cc4c9183131164b1813110f1310e1468295025209ea620c119176930fe2bc85d0987b0ffc22c4c3b8982130c1f94c398992068261bc5990b7d2e2604582508d972e2410043b387660edc3654b89971201c236cc6d901561e725c6c347171a0d1261ac04500e50c9e1cf83a3064e0f5a619c6c500a21d02618c2a30e6d11c624b847096ff1bfc14f875c827f1a1409f4393869e02ac0b58b7f072530be1058497034530b645984b9181d30ae11e85ca959b08d414a4a75959a08941068a74959b2a8410c8a5894e72a74566821314e5041608f810498430ff4205814097fb10f40cf84c90b71233646688c5044a231a149c40907ba09ec1494b75824a30840a2406184222ff202fc05f00020182243c17702f2112c2434893878a2dd22b0c599162e224c2018560985304b40bc4b4f88c62d3a606c0f518192d2e0148b4a974b117c5d2481d898e20725e2c1eb178919d626988b288cf119c33a4a71824229c25f8c02b17e12f760c08bdc984f048461343ed884e0fb20c5c43303152dae2348b6a984f05f456d4c2582aa11fc2cf846f08b10bde17782f698470e8c1e84c2188060a4a60fc42708ca2c9a5ddc1f10341241e27a8ae891e323c4483466f977619ba60dc197120608bc5fb4ba185ce2e8222ec45d15ca1062524c1f3183521163078a4887db11941f6481d87d20c7a27dc4f909f519fe20d867e8a37134c28d84a086fb00cc261837c8e1f02ac3874811903a204410c8844903b0854117881c978b039c5e24c1d80622cda60dc4bf183300c40d04c178b2a187a0fac4bf03ea305601581a0980707bc6014c138cf21a2a608c503181f126c2974c0d83ee0992605c3910dc5302602284df0371301e1a08072980b13640dc4c0389b201140dc47c38ba61f0a287c3910a1d3006014807297ff00ec02d4147828e17223abc75716dd2fee25a85470aa52fe601e8a6097bf00f40d6482f88f611fc040882e97870d041ea482f81b220ba5b7c03f14c12a1e269847b08fa144c2a14a6189a206aa52fc3b10e8d106620c8bc294b713bc523c67b0c5120be02080ba900710e42c947f9900620bc0ec87f8900707440ef8802943327ec538806e80eb10d421c8074941b196c2f849fb83022f7a3dbc0b916791ece20a8b1682e705cc18147b18f661ec41d687b68f670ea41d987b2923710ac236855f164d240619e84bd005a0c7a479c4b916dd022607f8089002523ae4878a0704622a1a2e6c02d097a0cf418e43218e020a6c39c429d88da11bc1904287853a0a1c17f4577942608b448c4441888228844938223150911062208913044223ca220c22d044e2832143c53b0b9a15dc2b985990b9e286422082870a97098c05142878b320a7450c84c10b7a131452f8449050e22e42a588eb1236296c11689009237085410b891a91d727ec50a821b11d523c64788a1f042e2492478c21b042a23c2483ca67120e08b45004a19850e0a742cc85cf117216fc2dd84c9148e08e4224854b1431291e1318a468a7717342cc853a92072fe45308903043223b2530c21f14c12fe64948a23042e29aa5fbcbf7043608b45014bf79212085447a4bbd838607245034b4b826e01ba59bc4c5034129c60be817494bf166411c85ce850f0a1c52f4675877e12120c5c18b0b4d0a1e14382670cea1da236bcbc70a010a1e14e82ff08de0a742cc85cf0b9a22e411c8263148e0b4411e86d714e2298c1438a2c94e30acc490821f042e2ad45fd8a1a8daf29c415986d7124129c648186d7813a025436b4a61846227f252fc29d0b9a100c2cc85cf163a2ef42df8561169519d614e8b370ce9291e14e85cd0812100c2cc8b1d08fa028c2378beb17790a7658e829d0f19045e08b860c946f1dac171871a923f147c433429d97ee0a7417e88b905aa173420484150806166423e8bf902fa061c5ff854b081216642e7847d123e28dc140890d148e02543644a4785c61c6251bc9110b062a542d985b515221c1410f8a4c923f152c20485990b9e11f448f8705048616d451b8a5f0506160c5234a5f8b062aaa51bc281050a160c51b491f8b32173c53882810b06247c4808a61045616cc52f491f842608443078bfb123d29c62cc85cf0b0629c25ffc0a308de2b4c04f8027005e))) (q (q (ReplayFast.packedGroup 6 0x47c4368027044a26cc0738527013e028c2358baf12720d54258838506260fa464b89f1037607dc0f58cc1134618c62c28567899e155601f8566823f086411888d3044a26cc2588527032e006c08f807b03ae19ec4aa8631137a155464f4631805e03bc051809f06b6004408a83e10622155632c861d0335151e0f68b32823f149c0eb864d023e04c45fa411f843208c446981d70c9a00cc00d804f0962066c30b861b0bca151c08f89c28a8f17040978113021e0f8407d8101136a151c2aa86308c9b086411888d30066006c11289b30962279c0cd861d0bde275c02b411f80660fa432681150226047c57449e7817a00cc0518baf06ee24e406389bc93af00ec49c888d8102223243cc05d00be00ec05e8baf127119ee0988107009e04f437f407b93ce265a01cc62517a613245e88b0d0376005401c802b0cf6273c43c8ca703ca31bc4e08963197227b462289af00f6133c01e805d0bd618b41348bdf01fa09fc0d789d698df087c4aa89bb137e268c1978c6f026200f432d85f100b919ee0dd88c318aa238446d884b194e079425788df11a20cbc267803d026201742f8867b09dd086e10d88d711a608744704cc3931a267410e899293e3270c10c89f08feb1fc410c87f493cf279c10c89ba97eb2fd44aa4cc1937e08644f64c5f998208bc62f4cc1938208544ef4cbf899e159a5f1c5c70f1d21e643c821f10d92eee0158bba894713c45f1805c84672f4c56884a3098a08ca65eca4709e108ce6538017006a08cc0ce81bb03ca328c10f89ed13ce32e44d784cf007a13c4346868f0ca617bc186809900b5328e4e089bf1376268c637832f099e328a65cc9ed065e279a119ccb915a212fc26282329973087c4e18ad1097e32e2119c9f10b0a27b210dc2331382086c4ef42338466087c4db4cbb8b06161c4f74cb98b0a26fa65accb511a608344674cb5844608444c6443f814615344d988d5043627142db88d5042e263c10d89c50b661314568895710b6274421f803913920f8c04a86e48a9b273c0518c5485830b042a6827a939f273c115821f1365273e4e08211139d315646a88e10426234a5bec52307e12d3e21a8b7c887f00e421f4b4782422dda56ac571087232d445f426f84de2b52215c55f08562d1a58fc09708ca109c5a786030bfa04cc0838b1f18aa214256dc18515b610145d3436587de0d94593416188c204240b047a789fa1e9a5d3c1850b4d04362198469090a157c48d8689021a2d242c6856f0d5a12f41ba8ba68313062458a4b4d84b22d3265bc12102fa05e21b2c307020e0d9265ac58f0aba140a1fcc14b012e0eac1fc4661815e19823d3c43506910cde20b8337028918ee25487a6881b10342008413080e2f3c0fb83370a05159e0d58a4709d90c4e235831307090b8e04785190c76082a0b8c3dd04f504762b3811d05c61084055814f064a05c212bc2570e7e096436d468182461a02658ccb1131d32ce10f89f8996326cc10b88d4995f11a424245e98a0614042b885e8995b10ac2368c9c822f025408b4ac78b0e2b1a655c1d7039627d2654ca3d037e287a588c5991621329e0f98af6958f160c5634ca58032129c19783e3061e328e63184f0994315c41484089811205e264ec5bd0b1a163c26a865c963f11943428b1e967f12e42c642f782ea2cfc0bd42f385e60bda239cc3b07e60fbc1c0842908e512ce2598c9c863f12f418f4c9f86ba0cb41864c9d87c6195c2fcc5f90ab132661c88c9887770e441dd4c9b81de028a31cc0fd0a8e18c425686390b2a154a64cc7a50f82175c3e247cb99161f2a025c04d0372012c20b47578eae066a64bc00d001201ca64ac9c5037a269a5fbc00d001201ba481c90317ee08cc10e88e69927039c648c0270b5118c62a3826c8be712d4010819a815b02b42f98630991f12ac0cd4c8d8506321259ac45702f51abe1708078879f0f3c357463f83122cd21a8c63f06a1155e1f185470aad2e363e78b8d07ad1f3e21a843107ad0d5e1ab83a28f971eb43e585d70f9d322e64587af0ba61eaa645c5d50bb21f3207fc0ff02b5321e643874e991305043a74c878ba61d42642c62d0b822f7c248826c8e7712a4197805f141a0c320a0c73b0ba61cd2044c439028a050402080290111320e0be830299030a1c5df4c7f87be0f6c08a4b698b6e2da263ec23b060504fe216810d027d31ee2a4827698f31294267833109dd31de254850717130c34475c6530c4508a647582288cdf2e2410543e7883611842c1866f07cd1486290820a98d70af4638827b002230ba475cc6b11d60884111892891d731ac48a822d11d531ae1178231044a243a114cc77045223a411988ea845308a46354c77941e23d41138a2298eb26844a983e3132d31ce07f810e98e3002c00482bd0416127c13d4c6f802e12941b187a7865e0c323cbc0bd0f2e1eaa2d1c46d0abe168a3cec10900f11e663cc82e705b61e9a3ccc79905c21e72082c15702092fae1ed8bea864b0ebc1924c438362310a636c42b0abe2cc234dc4010d35185636d85d70dd50e560558615072931ae11588ec98d313ec100425b97a2096c0d14c6787be0f7413c47a18d6a08fc5d543ad875a1e82632cc6504e51e5e3d083b90db50416138810480c7018c57543c181620f041a9c353073d11ee1d88796851f11ec1474c65836e0942631c6530d19) (ReplayFast.packedGroup 6 0x21c085402383ee18e2006c21b060e08cc10f821300f6008c194832f065600e41b787ed0fde263c46788691332047c01780a3013e0de4006801100e204e4189866886df00d45e9836f11aa21bc4e580e90146027c1bc800d002201c408a8139164d0dbe5e9803517e2212c43a811f0617028c04f837900220454087821d885a2c9a01cc023065e08cc109807b0072254c42e8bf112ad00e603d8233043e00e44678023065e21a4013832b0426263c08f87ef0fda086c1838313131e233c08f84e7134231d4185403980460cac19784af060e08cc10f82130a4e00e410e83e3087e235443789cb01d216142a6835b0bf20dba21fc21d09ce2fc4425811f06171614185858d0f050c2e1f9846b0145096e38089c70df508764e88bf110f5047e07380ef10e9008e119821f042601ec08f8023131e1a7c46a4023823e008c34f8233023e008c257821f0a1a149c01c819d17e2239401a884b1186132c328862d0cf2141c468823d11b219f447140238466087c03d88cf043a262c011830b047a26544cf825b06ba13c212dc4af04b60c32185c01d10d209a607380a2804701ec119821f119e08744c584af06b608f44ca899f04b60c341858015003a008c1f0886912a6039c5f7809e84b7143432886790cf9087603d821d10d2073c259421d80f608cc10f88cf01ce087c4678027099e07343fa8af3175e24d208fc4af0466087c03d81bb023e005400e8023043a215c267825b119e21a44a980e70146027c5d7835b002224d457986230ca60c2c1f0811484b7087442b84cf037612bc10f821303e22f442a9887b15e6161465e421d837612bc10f8213131e21bc5e881e70bba27444d28585099e32f4579411f8466087c109807b023e1244267821d131e23544d2803103ce2f4421f886e843b047c26784910466087c03d8857043a0794468803117a2096c4d8421d80f608cc109821f023e08742678857007601f40dd84af119e09a41868c9f0caf0d6c278cc9b133109a6328865b04d217c407d805d025e04c43518952843b133c278886d099e0794468821d126d13c6248898f11aa1774018855317a210fe12d89d0823f06ec2578233043e084c03d843f023e263c46a85dd0062154c5e889d10b0a329427889b312ad047e21f8657037612bc119821f10f2079443588d1126e13c4018808101ba1a340508653023d21e603d843f0cae21b649a823b131510fe0dd87f5095e08cc10f807b15e621b4346868f0ca617bc186835b087e215c01d805b017a21e40f280a3119d21e605188d0887f06ec119821300f6263c4d2843f03ce02f45ff886e90db06ec25784ee90d70794468858500622f444d8485790ae21ac0f2886890af07ac0f8898a8feb12bc52d4657837612cc119821f042601ec2a985dd03e2233c49a85df804e039c5d745dd931e235449d802b1369154e434886f1096215c10ec0311119086e1198213043a01ec2938cc3138a086c0dd81f103e6079443889dd134e12ce267832f095e296c283421b8a4e01ec10d8cc2861f008c259425b8b0a12bc0f185530bbe13ca119c25b046601ec4c6830f033a067c01a802b097e25544368907137e078c1f5c1310ddd086e34f821a861f06ec12d89bb095e08cc194807b131a149c1878039194e2fc40f289c3137e21b44d18585099e328c2788ca511a61a344aa803110f10c3e03d898d04b626ec2578233065206ec29389cf18aa00c45e889c3161a12fc4df858509e61a3432984cb12aa0c3c436806b00da15341f581128997008c32b425b80f62bfc4c640fd81fa3232119c07b131a08cc57f89ba8467149c03d898d0fea096c2ee81bb03e626fc25281e51346133c436832f060e00e44e184cb0b0a00d411984f111a626ce34688798ca60c3a2eec25b00f626342ee8ca7137d177603d898d13b21fd4436807b131a148c4dd832f09972554436813d02621bda12dc07b131a149c4e78c550062067403d898d0a4e273c62a803117a2270c25687f510da06ec12d8ad1097e132c4df89bb065e0c3c32c868f0b0a13ca187c01d065e0c3c31d83e106b6045400888b684b701ec4c68527139e315401887f510da25542ee89bb16122c141bf825a8bbb00640dd807b131a149c4e78c550062177432d85f1026221e419789bf127312fc58645dd803201ec4c68527139e31540188bd1138612b432b832f0bba26fa3fac07b131a149c01581f5137e12943fa89cf18aa2f444e189b30376079c4d184cf0b0a13b4345862d15e624e44dac0d9175d26ce015819c8feb01ec5f8898c8fe707dc19e8c968cf701c4326c00d013d18e607383e9804e325c04f411f86b60c3203dc225043226cc11888d3023e21b429387f518be01ec07380270fe60c4e2d685b515a6027a03dc52713e2149c2588219044a26cc11888d3023e21b4189807b17ea039c01387f30fea028c04f801107d20dfc569859f0b3609ec4dc89b50b060a0431c43e9843208c446982251366047c43680e70146009c04f83550a4e042e237838480f72fd401080e7004e1fcc3fa8c5f032e0fa44f880a3013e0d6c1bb837900222b4c03d83e306de042c16089b487d3039c01387f30fea317c051809f06f216b45694313844a08644d9823111a6047c43680e7004e1fcc29387f518be028c04f8011022a043c235842d15a60c4c1bb85ad164d0c4e10c823111a6)) (q (ReplayFast.packedGroup 6 0x6a44098285037e12442aa880d04da000c0d345558812102c0d2829518cd154e01383df0102316209bc3db07be044609b81108a9b0ff461e453589a22dbc31485348a97152c111822b0422280a2a5c54b11ea0834484454b8426089447345478976158a29cc92b144a08c45644537996a32c2152c2a50baa0aa2293c01d18ed146e00e873a8a1b12bc64f429387be0a4a15ecc7105790c665cc83188527102c14945078ade136440144f1836e0a52169c2d30f2512b62a8867288ef009c5d7416f8b2e0534166818705fa05f43668717012a0b9c0b285ff15e21914358816f0572172405482031655104e256858315cd0d2e118821714a90c56098805c862718945be42bf857e040c2494177844a08ac467417394ee285c111891c82a702dc111822511f902de519823111f100b618180b7005a054c04782390826082c18982370a3230a465b848701460c9c0b989af131608c4468417387a605cc23b829b0eb905ce0df8998816f054c0dd8384805b00b4225817702ea08dc0b9402d805a049c2098013016e0d2a016c4f102a606ec04780090416127c28c838b0a4600b418a44f182a60214433849f0626027c0138031062b13c418a817889e3049c096827d09e206fc0eb88870a02222a278c4f113e627dc280c2810eb913c60e5887d05061d721d4c3a90dc511de23b870888270024045834a870b067c0ce84970012082a0a9c153062b08dc1814153824e023c23f817702f2112c0a4845308ae054c62d82c3080a104c090812b0e0a125c24d83a300260944131825f090e0c545f480a30066009c1c283a507aa13d42808b450aa20b3427886b90cfe1b0a278c74d0de20fe439e4315811e104c1d1831507a61b143a6874514be237218ac389062a0f52275c4b10ead0c5618a838a89cf188415244cb825a313a25ec49916b512ce21c817d1725123e093827513a5122e46488c70442231221fc18d0915051e1748569028e199221dc18d16c110860c68bd8883f299c528822114010fee1f68bd3183d0fe60a6845f083e02541688ae487ef060458943bb9836240a1cac395141227fc10888ee8307060c58a43ab98be330a1cac3950446085c52643959222083448243938dd61ca405587c486ff14dc247853886e32f342df42db85b61e7a1b7c63d03350d3e2c18a9c866703b405142bd857a30ba195c87f038e27d2189c181015e19844fd8263049209440a9869c8623014421081190b0e0cca185c12d0ae21aa217cc463029611d41a783ab07262ed41ca83f70c1a170c2f342d788462cb214ec46102120be4357426b87f62f4212dc2f900f508ce0a5867e843b04845ee415782962e94305816c827326b40ec898a80db105456c806d0bc22baa011c46d07b6246c2af86890b1a2bb425e8037081e15bc2b58c7309421974011411f8b3609ac21d410f803a18ea07dccab111102b621e86250b7501ee230879c8073118c1fc40238a2a16e2006c3770d59001603d8233043e00e44678005132e084c4c785271986003401180ad06fe152a056c0330fde1fb45698263013d008e4ca82d5043a166c1318059133200cc44689350a1a027c08f8011133609ec25e87f30a362644434899f056600ec06380ac801b01ec119821f0072233c00289970426263c2938cc300661fbc3f6850d111a003416b8935017a039c07782af0b3e21a44cc803b015a267c09c80fb021e0a7425e8022821f00cc1b840fb926a0abc01d807d057e055c4c889950502081431785e30bda069c4c5825b00b6017c00c812f021e254a011c99b094a0cc4011898b0b6a2684185868b0cf2143c07d4139839604e2185c5850662078c27940ad80fa0e44056820484b70ca4198899b097a151a10ec5ad0b06268208fc4a500662234051809f126a047c434821b10ae04e464b899f065213342758c130a1d086e26781cd0aa904e611e898a823f0d6c252833103c6031c01184f313161a3c33683bb01f708f44cf4039800a08cc10f821315fe272446d803913c600c45e889e901de03ec4af8a4913ca16145f88873027a04c42c6870081f700c45e8830a8073087c46d869f043e236c10989c9149227940dd81f103ca21cc4d5803918f10376098801900b901660778377014500e6345862d0a0d008e26781cf09de291c579400d8066028c16b809f06fe167c56940058046013c03d800d000a254c09e81310dfd001603d800d0466087c4678213131e008c10d802f111a24d401d80050fde00742578307007204bc08a83e1085a037432d85f108da2c9c2d68beb017a03bc02c832d1331037600e84af193e195c1884005803a12bc00880fb013e03740778935133201f401d8005193d00e6017801d02262c0c08783e106b6004407d8311013e196c06e893500fa2ec2006c023003a013c00684af0466087c1098039139a237c0188bd1023e2b4424c869f037607944d6813913aa0a0c10e81131606043c1f0835b01f60c446428650843b26b44ea8283009e0c1c4838b750eaa0cb44f580ef0146027c1bc8011043a045209cc101159e043c5ca8c50823f00c45e889ef009e0c1c4b0813d02620f8c65d825a807308cc10f85271272329c62a4023801a08cc10f8213004600e4437884b149221da01cc1f517e22732011c07b10d201ec006899b0466084c4c7821f119e008c1a0802701ce0c1c29380a3013e) (ReplayFast.packedGroup 6 0x56a19cc5b3031609542bf818d0672028c1638c4908890ce6089825507921b3c06587810dfe0424466408d8b6611a42d6825508f215fc1ed8b61084e1a9c21d8beb030a09ac2a5808f08b2023407f83ed06720804222c6cf04b21cda1e4c3c9044a08ac42643398672102e6248504879322141118854867724bc11288ee82ef05dc4ce820d0446270443388e082ef0014433817680e31a9c232842707b611e4342807107920f0c19d83ed045a31cc5ea4139827207340df899a880f1b141db874485b30b6424743df98661bc20a0c74f050e0502091c49509362f9a032c18700ca04f2031c12300c502260be812101122d421eec09516990dae2a58a0f14aa085c48a41a1941227e450282b303410b0e161836a8797273c62a43c795a622da1c9c12d173d0e2627d858c86ef0a141418a7686c7125460743498f6a0c243e3433388de0e22198c46f16bd0c7e2358b5e862b11bc1c342ef95ba150a16fc29f05221d6a16cc28313510ac63c68c310dfd0ab637f867f0f0104de09b88888553076c4c9422d8012199a0d7c0bf111106b616c82df0e2504de09b8a3e82e3225c0e78a84826f076c4fa40fd87be05c2034c06904c20802048c4391661016e204840b0521015e19d8b70802f11442e5400380021fdc00b81f500021fdc1ee83db08120ff400188210992164c2b14003826e205400b87f100061f9c1f1855110320f6c20483fd0b2216143c1403786c6146a00ccc6309dd005e3e880010fee102c1fe80370fce050c0988017103200643e9809100b61bda00cc0170fa200043fb80370fce04c41fe840b0286006440483db080e032c02b831b160e0d241e586bc80af1f4400b881900021fdc01b87e702620ff42058143080e20541a3832f0ded005e3e880010fee00dc3f381ad0fa6005c0f4800115ee1fda00bc805007a005c00c88090196077409880570bd606bc07e880c835f0f741ef840908160a5413c41ad800224e43fb41a185021d4a0bdc02b03ce0672048c3db080e0ff41a3834906ee0c6a01bc3db07be207200cc0010fee00dc31280910fa200043fb803717a61f9c00c81bb03ca07cc4028819007a133c09b8815065e0c542f5862d035a09fc14181af101904de0008aff0fed00de04880010fee10241fe8821026e00dc0f988190b2216141e388190fa2101c1fe8815068e0cbc3ba403780021fdc01a88210fa2101c20483fd0a46068440a84bf103216441a3858503c600da09bc0910fa21f9c00c80010fee0f6c20583fd0262050c09b81bb03ca07cc4028819007a133c2538585194a20545838329094504de04887d1026200043fb83db0a4620541f18706812300043fb844f07b6102422283fd03e202442a987d3026e1f9c5dd81f50a46131426488190b2220541c5881b104216141f183630f7104de00087f7012201040f880e316961fc2048c0010fee07c44ec87e70fba00043fb802b03e2114c22783db07be101c204840b07fa2eec0fa85230992206440a88210b220f8c2c2874b039a2014022823d026e004c1d18c2101221efc072817b0dca02ac39341a98b8e0e4a02fc4d300bd016e1ed805a826f0f7c022801308a6113c5e2806f01c60242088c32f0a4d008608487808003008440780010442202202fc3dd09722ee2000c021000220142298451089e101c204840b047a30ac11d881f07461f74409817b0596017c13181370352044439041a98b8e1b6209bc453004211441658813101e0f741ef82b104f62032088c001100a08f440f85c71025017e010880f0002201440982ef08a61144165840b047605ec3ee8407089e08f41d1881f081230ac3cd805f0b8e1c9202fc79905ce1fc41c880ab102e03dc36e405b86520cbc19888151746205a01dc03b018a016a02ec37b066500de19787428043000440283db08120ff401b87e700ba1f4401087f100be20240e88111103204dc41085910b0a04243c141378fe2017c40485b3044a206a088c3db03de0424399402180ba1f4401b87e70042000440283dd07b61bfc610805f1012074409b81ef1202300c399881504fe12dc1f1819b1042186c25d86410222158a09bc0370dfe308402f880903a21f9c0108819191e186c32088091032161c17d82ac80bf01743e88001100a03c417e81eb04c9017601b87e7000220141ed840b07fa013c0eb813102861bbc37d805d104217cc1f1861d102a17bc09b81ed1012017c11187d280bf0f6c019831f001a0ca440b80d100bd04de410840907fa20642c885850e0101761fe80370816013c0a187e70262075c3778021000220140cb85b31036317430e85ef045a1f4c09b87dd0076017402b80c7018a205c40481ed00b220641978814826f013c228844f048e149411d83dd07b608046348546806f09b409b85b3006e208209bc1370fa500de1ed8113025e0f7c08a80290fa2075c01b8815096e09b43e9801f0336186c32085e50b060aa45fd827f035109b60178c7e845b16cc09bc231103504462bf82a880070f6c1ef8029022100061ed8001096e12c425a8815103620841be87d3045a16cc40740018002188c30c889d002a006c01087d10fce04dc3f8400190260a140df83db0006170430b800116ce06b440c848d113a009400d881512021f42000c1bf07b6000401e889d191e1f4425b8819120220520d4cc671019000e4098285037e)))) (q (q (q (ReplayFast.packedGroup 6 0x8962cd8b630a4106d62dc82e30a322a1c337404385aa16d42d68042833306c40928b4082a3117c3c9414f8b2e053c17381510c9d000616a80010ed1054e2e9876a80030a1c000878e80eb0044005809e80730a1c3c7400185fa000401c8a0905ce01d4046c17d0e3101d637f800100720bf41588023022600844b340398e6e000412c803905ce0774440806f01ca1b3a037c8010ffe0bf416a88ef072a0d94115403984b21c640c086ce80031cdc0e8803900de16cc17e81bf03ae076400083ff08fe103c41688370b1e0b9c11940018b5e16cc2db82fd05aa0234000882b036a2262000c6a105ca00041598074811b16dc136833880eb11cc1be85c700ea054c33a834f12f22a740468a9682a72a8c4be8a990b0602361f1878280eb0df42c68075166202343ac8a7f12ea0f8c53c4075886a2c844508a35008a009c03a406f807216bc2d985b705fa0b5439b806f05ce054c0e881bf03ae07640cc80010566085c30788f9109e244c3ea84b9180613642e38289122e089433a40019456223c52980010b8e12e460184d914ae19d45a28225966210042f441998fae085c4054153811e316c2a681d1037e0294171847f081e20dc2c78232814b201c12185c7106101be1ca81d100b720ac41682e280730bf401c805b05ce01bc052870b02fa06040c286ef0d821cd41fc83a5076e0ec439783310e6102960e881bf02a601fc1b585c704862a7a03fc231043223fc2e38243122d01be16a82fd0072016c17382e500de1cdc0eb819900fe039444f82190b8e223c48f88a080ff016c17e82d501460d6c5a1859b0b3a219c53a8225013e004403f827b02fa1c4405282338b061c6a112c00b005e009c019827b112a21842ab889a80ff00445fb827b112a0acc447406f83a21c2c0c0844480b70bf402d8b4300de05cc051818701ca2c0c03f822503a222d41f5898880ff22644bb81d707d501be11582311521016e17e82d50b3a016c111832506760214290405b952208c410c817310ce293201cc2fd050e0b342da85ad0072016c1df806f00fe07440eb882b152222641188173036b039458c407f8aa21c2c03f8187031a1bbc39a82330ba61ccc2af873880ff1c2c0a6859708ea1b0404a817301460d6c0da873307b2118433f81650bfe2bc4322865f16ca2e8415c82a50a2201fc1a841b597d6109c216818e82e70cec488406f829a15440be8181030a01bc377867f1912157c399406f83a206fc0eb8a9114622264118804500de009c488405b84ce05342d685b50aa20b5416682e505ce0acc0b981d103ae0c7c0da82bf02fa016c37982a30cfe0aea02dc47f05fa016c0968ad30522328404f8403004e2fa4447847105850afe38882bf0dda062c09287171942174c38d41b5859a15440a682e505ce16d42d68173063e075c0df81d105fa06d40a9431f830e06043768711057f0a8c33f871b18da1c520dac2cd0aa216d42d682e505ce05cc17e82d5036a1c4435f805b012a23fc3eb87050b8e245a0dac17d030a06d437986fd025a32842e98700836b05342a882a30cfe06d415dc75f0abe1d620dac12d19421e2436881b5012a0fe41db884f074a1de41c6806e82e70534395870b08fe05f40c08185025a1bbc3608735052219fc1fc83b1076e100c39983a50e621cbc5f5831e80730b542d685b50b2e0bf415d817318f60afc249800f0022002c09483cd05ce00e40e8870b02fa06040c28a190dde1b0404f8735079203441fc403985fa0f34249800b002200e41a583cf043225ec1b5809f030e060407286ed0262227a01cc4930022023c10580390a3e0f6e2e38832879f23fc04f818101ca1c2c0eb888e879b0efc01c808f064a0f1e548821914990c961128324877f2124112882c82e72fb41df85c702e629da1dfc3bf044a20ec55688390e090efe41288230e0a29f215dc2fd05aa0b34083869317da080c0a682bb0c92181c0af8223046229ea1c1c2fd05aa16bc171890b067316bc16a8635078e0ce41c143658b6e16bc171403981fa00e21b1c49709322d8c105422b844608ac5144359829e2d5c5c84173942e05cc112820d15521a8452e43398dbe060407f427784ee28a4192c20d14dd09de109848282ef132458640f383d22bda052cb45194102365988b8f0b1d01c613b8275093e00441054043811e03f463d82bf0a9211642078c4280730afc22c400988d20b3401c800903160b5423480430b4e2e9c657818d050e0e9437f87690d9e1dcc38c878f084a05341738b5302320f9c2b2860d064a1e041b2877b077e1dda021c18b0806101402184450d522dfa021c3fd00120b542348479031a01c402182d50b5e0b8c65a407188d206342448bd9080a0ff4004857f05aa11e407480710b5e0d8c31a8c53014a0d6400583db0a2901c616a80438b7216740bb40098afe0b5423484790b5a16cc046804300e200241fe842708e20b0c2a58ad3004e027c21080a4801316cc0c582d508d209542d38caf031a03cc3658009004e1a142a58471041501c623482cd007310bc16383cf07862e9c36787770ef600e438c40438316010c2178341195d010e25d8ae1175a126c24e84d50ac610ec038804315dd02362d985ad0afe0b54234847904aa023423883390b4e2e0424483fd080a0b0c2a5840b06b311e45698255040211141e68359014a116400583db97ba) (ReplayFast.packedGroup 6 0x84c49740618dea053418b81650df20184047838a80bf002413f805b0df611841ec803905aa1bd4172814d0b2e11d4089800115ea2bfc166897f056e2a9c32483e30c0e110c5558317069a16d42d9817707161be202dc2870f1e000400482d500b610b4202840315fe0fec48d827f15ea017c37e82df0f11017e2e9878c80b711b4007caff001d015654a8211152a24c41098be51595010e4bb88cb04262f944c4400f84d62c9a004c75d0012000457f82fd050e0b54166862515ee27640cf843d033a0e142c68499001600ac13d800f029a01542028125025a13d418980430f221c043c1871b05ce01ea02ac43d029a2cec0ce802b0c4a2bdc2c689d915fe0b3414884030626050c1a380430e721c043c1877502120154432885f0566218a021c0430e660a8c37d404380b61bbc37b84e90b0629ca007c19f09320674005827b00562764396876b00860a442018143001d010e3968125001f0a8c37a400980020a1c16a81b10d2a2be4007801100121db40a98766801306c416a80010d2a2be4008800f001100462b88b450529003e16a80010d2a2be40d8829305fa11e4234818d030a003c1608c4f04f616e42028499093a127c1718485049609241cb82ee801f1a540d8800f002204a415e82950496092420180bb072e1212004c14d05aa000434a8af904ce06c457f8287059a00243c587890aca010c37e814f0e2e04b426582950202100c1f8877f00b7160c33f4043824a05bc627845b08c204041f9877e8013053416a80010d2a2be40d88aff05fa0a1c166800902fa061c0928295189e100c2ba800f0022002c03a810107e231ac42d8b970496092405d8399072e0ccc3bb809d07662efc00fc45d0f05002634a8267050e0b340048bbf0f221c6c0a7870080130b54000869503620bf4143812d09960a54008800b15c615ec15e81a30172092c24b85428003000417e801f0086017c004875d0362016a004c2870f1e007c0388287179600243c6405f80de088c02f407180e2010c16686cf030e060401186ff0e3201ec3c0407180020bf413f809500be016c0d9804305aa02f403a82750146007c02e859700e209dc2d985af0a5a14ac56f8b290a9d01c616a846f029a0b34101886706b2125c24f8719175205f42a8855f0559017e02182fd05aa0e543ec81730fb60d9202ec2d50ed1010e021875d05aa0a1c02f878e8087000417e828705aa06c434a8bc1052607e402e836300860894038846900fe082c337801109a6132c6278125168a063c03584fe80ff127c62185711795017617e800100b6007c16a854b0492092c2db85af0972144c269852f05de0a3c05c80b50206056a02dc1f904660394648401f85aa0bf400f85b300b601fc2d785b700020a1c02e81fb03f2092412582330972134c289852f0a860e5c05c8399016a0a3c1c380ff12020cf434484fe80ff0ff420480fd106a208c404882b0b1e160c159876a80bb00040d981b1003e16cc17e82d500ba091c03f83ff08fe103c41b882d0b1e160c51b875e80ff016c00f85af0b6616dc00081bb05fa0a1c16a82ed01160e5403f8b2303420e0c25a8583011a2fec422408d8bca165430d864303360a9c04d8281121901fe289807f07de0fcc61d8403085212842a782750016040c137407f8f1e01fc02f896f0ea61d641738109011a1bca045c05b003e16cc2db800103760bf414382d5067211cc1be80a501162822052c78f00fe017c52c896f149e0f8c3ac408b952a25dc54584b50b0617cc1f18c170ab101fe3c7805f0ea61d6417382b30e22023457186f304ea04244ba405f85ca1da202ec05b05fa093c02d801f0b6616dc17e828700fe2f8c4168395152a017419c847301b6160c546897706fa11dc545805f113101fe02d801f0b6616dc17e883314ae284455182170b06245c02e833908e6036c54d897d06fa11dc54c88a100bf0cb4187405b803e16bc2d985b700020bf414382d500b61e3c02f81a5048602941ed82e280bf2c0404581fb04a2017c0da407183622f0414981b4803f00040dd82fd05da051c12c807f141e245400f807104fe02dc0218aa1096a160c1b740b780e21a54000407185fa051c03f89151522096414382d500e21e3c04a826d14f501fe17e814704b200040dd828705aa0bb4144823112220a34038878f121a01fc14080b70ea6188417382a70e22174c0c2875a851b051c17e8259051208c44888287051a2f8c48b428d84fe0bf400081bb05aa0bb4121851f051a07ec1b1804309a6128415d891885130bf40a388e914120b5412c8287012a0a94144827f05fa00040dd82d505da090c28f828d03f60d8c02184d30942284c15dc54508250a96038878f140a09b614087530d8e0b9c0c0871084b30dac12c823119650966474821911fd051e17e8259028e0f1c504414780020bf412c82330362051c136423383f208cc12441478a620bf414382d50f1e17143ae82e5028e0a043898bed030201d413a426d85fa0a1c3c785c714222a7c10c8a5684b30bf414382d5123e09b412c8a0905132f8c508426d85aa247c047800105fa0a1c06d80ed0d560e7c038826d128e2a4c54683910ef509b63c785c70a0229f212cc2d5010a219c284891f000206ec17e82870146027c1ad801504b22a445f18a9e84b312c40cd861f0c6e14a2119c0e508ed08ae00581030d49)) (q (ReplayFast.packedGroup 6 0x25c45c878e812f05440b48129035a1d74094815115ae1834300811d08c6025c07f8768823b0544011812902a61e043b4877704b60b1c37f8433023904a6367815702a2054c3c0875d08c204a203cc78100f21bfa08ec4670ee61e3c3bd8599023a2c5c2bc875c82a305440bf871882af16943c74153804617542b0878e82a31bfc1508022811715c4045414f81b211da0a6c01d0a190036019800c828f176401140118afe0042099c35b163d04ae21b8336823f157c656410d823e16ea04dc3910a69008e3c68011813600440868023002101ae0358690802300443c040fd858a2f84165409b8256004404d842b0f1d026e1768b1d01361f22008c0110f1901e6084807880232fcc1f082ed026611e45b5814702fe06240a6875d01fa02442ad855d08f222fc092857103122dac0cc8295052206dc1388ad509420cd41a0820908a62bac1398bd302ce0994008414d8d9e11840948718828f051c3c786ff053a1c620a3c14707c2044c234843108f2118417681830f1e053c3ae8571061604b40a88769029a0b3c2cb82dd15f61fac2ff84170c8a0adc1338b3a82a304b40aa87b704ae09944bb87e90b8e105c4be84dd0a39053e14b86fe828f042437f413f86161d72099cbf30f1e04ae2eb878681fb22fc092857105220a5407e81b1036e0cd456a407984b60bc423082f500f104a60a58ad70c160b4a08dc4470a49045e2e885cf082a2cd2081c5a10ad904060eb8a0681ff0534167816481ab18442fa80d48177063c18040b985aa2cba05bc32707a502d622384550b7902ce181800105fd02962d287ca81371e142eb87a8812704b42b8829518fa05e2047c6870bee0f72046c3af0621022e0928acc80ff00ac59b407b961616ea021c04300f60884111892c80f715dc5444043944e284c11388f68077107c02182150075010e0218a1e80e3216c5e885ba80df129c31840658b3609f202ec89114da19ac516405b90a224ac33588fa80ab07a426c80488087107c1078a0a8077299c1068a828073264c4db820d138900b604286a10a4216fa014c2d5170900462d9802880130044004818b0dfd00260048011005a01740a6803900020b5416686ff0f0e1b3c38c845f012a174c0b2878d0bfe2bc45c8803b0eb900b602e80110072002400086ff0316010c131860d0c02191c0a68597059a1e1c38c845f05ce2e940b282b9020e024c1018b9d005a14da021c2cd00020174004803900221bfc0c5814d0f0e1c641738b910ba61d740b6878d07ea15c46368b0f169212b43c0403b88722cc40928b0f0d263282016c19d13b2019200fcb290b1d0046097805d029a002400082cd005a2c5401d801f050e08e4011804302261184084867f02c625744b285510bfe171c578871d172208d4008876080770004016803b00aa14dc1e58aff1896246c010895512ae08444614055807600040168b15025e01740a68009059a0a1c01181130086042433f89551186154410b858d194e254a021c7150efe1e1408c82e70042055a01dc001000a00b40978023022600ec0108962807704bc01680230226002402e87810b5e024c0a6800105aa0f64230810902c21f843f1895d12aa1f942ff8635056a0acc32f8959069a08ac0ad8b68805b002438c828700ba0004166878f05ce01ec3c685d30f0e2d843c0400980020c0c01680090002097c021803b08d22e9c5c084050a0a05d422b8bfd02721cda01dc2d50002049c02184cb04be0a1c01d404384be0004143823b090e30a401dc75d177e0c82016c009050e017400082d50046007c016825f007608ec0bc8c29080a10540958c050b2500ee09384cb04ea00ec3ae82e505b100b611a802c8077044c3818785021225644aa82b312b9007e00083028013000400f80088053152c12c401f8ce212cc0148121024e05e464181150082038c48d855f0b1a07dc19e8c00801304840c58001059a29c4093817908960524640878917ba02e405986d10efa04fc04a83b1003d000616a82cd050e002402d800102fa061c01d876d0eca1c4c36484610cca052c08b403b800205f438c8009029a0a1c000818703160b345c8860d0c0200ec3c581510da500ee0048b910c1a18040a68001030e062c02d82cd0ad200ec0b784610efd00ee22f8165012a1b3a000c05b00120b54166803908ea15a402a811b00020b9417487650e260f64084841b030206143648767012a057c2ff86030c0219dc2fe868306460a7c09982d7053610643b5804f0ec61cb41d287a68003015402d8113001209fc16a800115ea0a7c01d8043026204243c1806111160a0c4514061805607d402fcbd10b19010e4bf828312d900ee0048055053e0a6c17e800105aa09fc57a805b0226017c57f80f300c204c44c28987003a12a419784f30d1a1a3c32985ef061a00ec04e8933008609044b94061800205ec02a805b02260084432405f92ee0ddc0988a3102f6226202ac0390012000457f82fd05aa1bd4172805f050601545188a8b01e605ec54788990b0e0cbc3808b4f0ded0156004805f05fa000402d803905aa1bd417282cd0b2e1bec230806f0506044c57f806104220154021858307c61c0452280f30b1901be0a6835905721bb432481810c0e1e4c35d40618012016c37d846100720b5437a82e5029a165c0008aff059a16d42d9817700c217fc32282b90422) (ReplayFast.packedGroup 6 0x22bc0f98a23003606ec052888d00662aec25b889d0c2e18b411f8bf91591029600a80a501bb03ac4ef40a581ea097c00a80f503ee22bc0f981bb014a2b244ef8ab503260bd42e381170f5d026e46b80bf127900be0178925017e252a017c0cd018e230200ac0f5002a07cc1dd823903e607dc10d803d037614e408e8250802b03d40fb81f3002a2234017809b047e08dc0f981bb007a096c08e8218813708dc1374015813603bc00680f503ee07cc0dd80dd002a097c052c23900ea096c17a8285025e055c3ae857f014a124c2dd401581ea06ec0f981f7013603bc00680dd04a602142d48b7b002a00f410c811d029a252210cca25156e260c17a82850262139a0a6c11d09d6286a06ec87f04de22a442c84b1047200943ab88b0813703d40fb81f30376026c01e822d111a00cc017823704d6082c10c832d029a283406e422d81ea06ec0f981f7013608c411c826b045a031c12f83ab01d60892118c0f5037607cc0fb809b007a06ec1188ac1023a2ac2118c03d037608c44a8811d129108c6063825f04c2089600886da813722ac13782391162142c04d823710b1086e43f823110a103d607a873683bb00ac61c41d1894a086a09dc829104e04ea0e5c587197d07260a0873e823b142c2e3811c80e716242c58072838f06fc503407396aa01ca0b8c1710392071c456410b945e077444440f583a2042c0e5888901ea28bc0ef81f5147d072e07a810b03ba28ba085c1d101ea042c0e2413b827627120e2c1c50396225a0e8c0f5044a28bc0e889f4844b03d40df81c5140d074e0c381d3140d042e0158c390b7503d6085828701e9042e056810b077603d4124823904c614e412885c7044909d61d183d4844b1d443758095037e23b20e7c44d179d070e4c981bf134d03d605680f483831ef43d185d70f7505d6112817481ef03dc0e040f5821609940a981c308de16fc22a80f50665070e0e78174834f06b409bc13702a505d600887a2826f04dc07881c281c7038c07d410b82ea098c0858175005b028c2378029005905d613280eb01ce054c15081c082170014085415380221cfa085c2a1014609940858153004e177c04f822d0106325c5fb829f14e20ef4113829882a709bc119826505da03ec12d81410afe04be01e8285034e189c32082ab025e04c40a982188217028c1328175004e177c04f822d192e2fdc3d08cb7021609d414c410b82ea009c04f80a306aa1fcc085417584d608cc051835b04de00f415180c7045a2ebc11f825b01f600cc142820b034e05d4475814c854703ec36242a1983216ea00cc0a306b6053c5d7813704de00cc00c429f8682325a07ac0f701ea070214ec23d17350a6e2838593086a01da0e7c22701f605b42e681cf19510a663a386c501561c3214bc8110ff90a4e0738027186908664b8896904322602144c289115507064d388710382264a07dc0fb195606fc43f4291948628940e088b0851f09c4105832f021e1964347858709e509b65638770803309c4119820b04e6133c1978018844f089c13681bf14410a3649f81c112810a2650f81c114790a06512821914d909f645588510186216210dc587043509de44488af11622164453850b0b8e00fc08e41759592288c0ba88ae8417082c55d4213958629a410f8926839f084c55d8213039d09d6136827084e712942558a2284e308a456141c39326269c0e189dc84df21fc4578219112109b60e68226800b03ac002426b84062afa133c2671442078c43f426783ae0764456425b94c6286c10c8ab4844b084c55f82251251073e1af8928826f073c09b4259929e2304118893e84a3286c55a8231124109261108a40824730fc09181b88467078452042299442086453441cf8452070c0e7887e845b253c115c93f0432250a114ca21115a070451f4227947e07644fa422586be2aea110c8fb046227d210ac8fb01862502109cc5706c20d74491420f947a222406389408417287410c8a648407299c10c8a1e83c327d410c8a2c83ab090c5178bbd0acd06460c889c483a7070444b40238046243a0dec0c7128904ee09d8135082d0576065815c81a303440de81c9144103464fa81d5147d032e06880cb124906060c088ab019221620dbc9f5127e28840378a26836b11bc61b41ad96221f2a0aec851019e0572062c0c510a2030442c40c5818a032c46041ab96162ca42c9840109c901ce039807708721a020d2c1e1038e28fa0d1c6e70dd2174c37541a181a2276a0cec1df03ba22b20c4c18910fe0784510418983aa074c45641878656074c0de8888830703944e2418181a203144a5417b81b60c1200cc019021d05d625b8025038200f41968b8914c1056625c80451806090401386a102b23192074c04503de03a20b6c34102d903a601380e9180d05ce1d486e082df13145dd416d81ea0f5a0b4c027188d059e0138b7882cb059c0b282db0f5d059e391872905ba1c7a0b2c2e105ce1e6a0b0c4a5197d056e00887ac82af1cfc34a875c800b00144ef4153845a2dea0a8c50715a9051e512892b042e29b2094c2291496130c45e40e18af613c204bc1d5132501e607082508047225c05f89448023051c0088599170601e404b80228023004417680790f95047626881ab0c5214ca07fc14f01022f240fc409785321d6a03cc15302a211a404b863f00f1025e01185d50d9e))) (q (q (ReplayFast.packedGroup 6 0x16c0ff81528103045c05b405b82e2043c51740318132093402e8b9b000a00cc26281f501c6042c0dd84fd09f2020405e80310162047c56f831b07a20704088811b05f6016a08dca8106be2a0a088c3d1124624943d88348806300c456f8b6c8103020405b811715be0f5a040c0310101042e04c810b02a5026602e8b9b0132098407f409980ba00cc07f81f30d361634002816f098a065c5f28aff169e06ac295851707ae0e6c1da8883124a2af451e8ab90222026405b408181022b7c050410f82e20694444405d821e092a02dc25d0c66178c02d821100b9042e0e2810a822f057444b890f019a2a0a087c0ff04be00fa07fc03301bb10f4002403381fe03745258033049a03640fc40ff81ba00cc12680ff14950376019826101b903d6071808281bb1acc019825f01ba03c60a380c70b8e0bd43d740dd84a600cc06e8033029e07f2074c1111579037612f87cb01c603a400240b78c2a1b9a053c0b701ba111c22a80a681d313e404140e38ab6043206ec52f0a2e02da042c6db0dd21764373408395be028a019c0850106292c019817b0499021604180850d8a292c00280a314960dec01d874d0772297c5d5874080071fec413820d000503162608b3e810700cc13180c501060372062c0c501bb00cc0a3808502822e6c06385c70ea103465108927042e29a2063ca1b14c6085c49040c5800a03141bd8c9a818b00cc04281410afe0bb405288ab156228f45608bf9050a189c32082a6814b1d3420386c514be0ee43d08740810b092c04280fb013f03c40e14085844e00cc04280fb173615fc176809b00b2171c3e685c70dd6176c35b867906fe0e3c1d88bc3195102161138005010a2c4407d8c4d0a0a30b40a388f11756068c04887cd0b8e026e51c81bf143502461d887c30f89021e5858c9c810b03ec041c5df04a501f664a89928067054c0198a4b049a01b406c807b84ae071c517407381a228bc5de8a8480db074c0c38a2e8067054c01980e304c901965858b728067054c0198941037e24fa019c0110065014e25c840d00a500ce019822680b3290c0df8a2480a705b41a0836d04e9012e0d788fa806709940198291144a29b40738217125500ce0028265007a00cc0258c0d01ed012e14480e711e100f625c83c1078a3042019c3910f490016002801a805f067454281e3112d001600282fe80330624503889703b62a1200ac1810032225a002c015046a0012006c02f04f9001e26c86d6800b001400a83bb03ca02b2002c00501ba005411e80a306b6001453580151592001c0dd81ed03ca07ac56188af099a09cc2c3828f09da0164019868b157e223433c850f129d001e1508015000e048c0028ac9156a171c511800d158607643a8400d802a028c26c800c803b01cc048400d88de0dc2002c015047a001400a800d03ca0a82006c015001a006c0518281007a09bc5e2804503d60a4c0a78bab045632dc091801c807b08a4140850b01460d6c11d825b007a19f402c869704161954087402d805a21c201fc6b30f9500de45f8507037100b615489dc801b005411d81ed149200dc11e800d178a039c022829301d232dc09183a104560a0400ec1a904b5003601b8a49002a07b41378737000a2924140850b052e08ec11582ed03da028c1ad803d001a096c10585c7095e00b400e84d903ae1fec4fe807d00a60c34328862b0c9619e4102837f055e0acc1c780ab142a0f54175828b067e09fc025402d805a2e6c375403d850208ac1018353018e302a003c0070c9900de01b823d002900de00a81ed09b206b45e3865d00f6046c2df4015802a0bfc00d4023818a008a016c1b50345006e008876e803306f4541401581ea097c00a8019147e290407a81bb003623ec01680bd044207c444485bb17a625ac098803715fe28ea016c01b002a006451f80f50b76269c2c3819502b6200c2b7855d0abe19742df846f00da2ecc1eb81748037006401680150032290407a85bb02ee07f401385a903c1006607a826101ea097c00c823700ca089400d80951251006e07a80190472019400a81bb0036129401e81f1025d00f611280f5037609dc01e809b197e064c08b8c8a8037253401f801a80cb006400a80f5037608e404285a91792009c11b8277007a0194561801b958a0474559401981ea097c07a801500322b0c4ef858703262ad417a8285027e1eb200cc0f500320eec0f880150376006c01e80a48037084c2c381608033006c00a80811792006200dc01501ea006c4a7825f03762b0c2678af30c46194c04181f1115e028c1ad810f1576016455f80c70449020e561803f00cb09cc0ab401b81ea097c00a80f5029a07c400d803d039607c400d80a30062027c041808700ea25344218841044a031c4ee8abd032a064c1bc8b47072611643ae828300ca2a920a6c015029a03d20e5c4a502af06ec65f80a3036a322a0a6c271094a06ec115803f039504be12c803f04e6072a052c851043e224200dc8ad03a2216200ac0f503e6005400d8249005b03ac4d3401b805a006c11b80f503e60054119402d81ea00540f98249005a08ca00dc0f5002a006c11c8a4314720bd42e387af134e045c0c9401b83e608ca00ac0f504c203d40f9801b0776005449481f7115e08dc0f98259017e097c0f983bb047214e412882f5050a171c36a8c3f0db9006e07a81f7002a) (ReplayFast.packedGroup 6 0x8f435980ef01d600ec01e89db13c2326449e4007800a00ec0178c1d000e005e23e8025050e16643d98033002e30fc5cd85d102a606b42018019008a22ea019c599050e0094002851300962c5c5e381530af2302400c4007804a00ec0178007000a3074059805e800f001426c84b9000e038c0198073094100ce25c84d90a2600cc2a1405f82a600640c180e5012e2772019c4df0cea017c590402f80661acc017803300760094002806100d21f2a035c4d90a0610d400f4069818a08d40cf80f080c3098c017c0330d660bfc01d81530f96009400280c500c2163401785b10b56077452587f90a32011c59485070b260ff420282e308822ddc0ef819080c3031426c8503086a007c28c80f3149500ce019823d004900ce012803b000a0bfc1218a4b098a137c289804b00661f2c02f8b21008d017e4498435088e021a01dc2610075016603e885080a72244106887e80870314081403b8076010c359404b89be150417740438076010c01284df000a144c0d8854105de00cc58e84c1178e01a41364043850e00ee002804b0a2e146424b802505fe1f2c0d9804300b22f940718adf023e0df4029839f007601ac030405385fe012c0128043000a06cc02c8be50a32014a025c02503660bfc3e580e3009501663e580591496031402f405981c62b7c26281e903ce128407c851715fe0162039c519049d01665a7869b1845012e5858388808700940d980050a26150c121804314960bfc3e580e31616128405a804b073a014e07680388097100420888f2808f2c2c2c6404383d213140d9851305fe1f2c2c685b100c900c602c834100450096021804b008e09940028031004a012c0218599008e01cc02981a680e7144c57e8b16808f010c025800500a606b4023815280870014018802500e61664021853d162e01de2b98082808709840214073808600942cc804b006200142a0853d163a098411f8239010a2c5c01985790ae6031c03988f1042a0bd4142847b0f2901ce56f83d28087010c01280050a5a14ea021c00500862f940fd8031164a0012030c7b10f6a1eec1d387c0808700c401285410a7a00142898033149609141778bc70982010a029cb1d0049012e14380248067144c26282ee804b012c019802500a601840ff406d89422ca42ad8b49031d018603081fa803f2c2c00f404b806208fc01980250062097c130804b00a602dc11c80050a2603142c68b8b0b620244036816f00ca003429f83d480db001406280b70a26031c17a879711e20f5429f806480a7009401980e30062001428984fa8097009401982610062012c0028be504c2144c06281fd0d362e2c013837306f602441ce854309b6200c33d404b81c600142698082806701743e5825f004b01b40258025006200140a98073098a014c0028c1d0a26134c2a180b1072e02dc0fa803280e7054c289807309a6150c058807a80971cdc0258025008e0012036c02505fd016e0028023002a0dec5c6869906f9012e00280310a26134c2a18b210d6a2c92023c073098a016a012c031047e01dc13180050062012c036843d044e1b140238239014a23c40628b8b06ea02540124091886a1e840488592804b23ec47689271182248c26784ab15e600943118619033501f6448821710fd011e002804b00da00c4289843d044e1b14052807d07d2011c13487a1100602462b7854280fb00c4002807d018a2e2a03ec35b07020dec55c88ab01d2083a023cbf7004e02841c0837b008d01de0368005087a04dc132406d800a00c428984b909a62c842a187a11715012e00280310096017617f87ca80971f2c1318c890cea068c11f805d044e05bc5ac806d039a012c4a0406d915a02fc4a6405d983a089a02cc05900fa01b202dc07300a7305402d40438882292c0398053008601742c084a703aa2512023c07716ba10d4023834280df2ac4490835f155d014e03980530881016602c88c080db25140618a8280631acc01882ff00d9017611181b680b3243c064892480a701740214031806201b412f80dc806301b412f806d00620014029851900b20bb411381c880db00c400280530a321f2c02cc0c500b1017647d806f118101660d5858c80a700c4002805300b20bfc25c87cb00be13e421e4059994e014e03682ff00da098c018805d00da001411b8c930972146445281f700a6016407184a109ee01dc21c811f0602240409a8315089e073a02cc031000a01740fb82370a32229402983531912068c04d8ca900b202442e387cc80fb033c060894a80db1f2c02e8005097200c402f84f909ee15bc26b815300fa01b412b813b00ed01f63e58005006212e402f84f902a6017404f826480f3211c41f8c990fbd01b603c807c80bb017417f805d00da07e40a9405f8a3214bc0718ade80bb017400284b90062146411b88a501c6128427d84f709ae017c04c836d0746098c1ea4099800a00c4131823706a603ec05286c5107a2b044a58ab1001a171c35083730e923094387405f8062001428c805d01c608dc27d826502a600f4148805f193203dc144405f851a216202ec05d00da07e4644405d8f96097c07d8c88806700cc02e8a83019622aa02ec0cd019e225a019c90f01962142018c033000a00c4015885a806300c407f805d04be07fa02ec0ff006607cc059803180ba00cc01880990056017a04cc0310132)) (q (ReplayFast.packedGroup 6 0x256a003c0030e3200040bf87868007006c001878f00021e1c0a580090dfe046400586cf000e1194006877307860b1c3bd82f90eed003600380010f0e0044083885307da131c18386a7074a109c232800f0296002437f800b0d9e025408c80050652108c02880130ef6119c3bb80a3002e0054094884d04aa08bc00680d6802702ac06a8c40802300043c38007084e052c00486ff00161b3c04a80111672057c3bb82d1058e119c3b485a30ee61dec046878c8023046400087870bfe180c57885fd02d62ed416b80a90ef6184c3b940078296002437f800b0d9e0254001878f00021e1c0028781004211842fd80070aa20ba43ae8609176e0ac2005c0010f0e10ec0c6843f0f0200845ec877308361ddc184809d07c90026000818b0f0d000e00882870edd000600d800300221dbc143878f0ba61e342d18000800f052c5c38bda8003000c16a859f00161e0400082ff01c6097c00481250116001c0708449020e00a41b48adf0eed0026071859f01fa0824009855d16162ca440184f70e6e00243b94013969216345e38b28800f10e40928105000e050c0318067040d000600182d5001602f400084810175002e36780b90005000600d82870001002622f83b9011e1072000c00904be320c000400980160024000817d024211fc538812702f21384229801900820074181823b190e04e40158012803b00742824019800205f40908179024e002c2408145027a2ba42168505022a00d4181823b02723222005c0010966013c3388107001605f4090845f14e205e40a480a906020c0c166825502c618142fa809501a5002e240800b0032068a00ec4bd0afa04aa00cc21d0001002e0448000801300040be812102f2049c61383030476132a000c0110ede0a1c00180010dfe0064367801d0b461e04089810902aa0b542cf82cb0592038c04a8279001601d45718071046e122a001c4810ed200240014001803a024c000801f163605542cf8c611679007e00e8093000204b42b88295194202cc11d80e315c609ea00ec481179500661fb801a802f0c7402b4015800a04ca001c2d1000500363318366800f15c4092819902a20a52002c0090035000e0128003047600140128003000e091c12082ff001a292c01f80d902d2154c013882f002a049400e88be802b03640b485070091001600b8025000e001400a8c1d05fe000c0a9824104ae040401e4017800a001c00a8c1d004a000c12080db0071005601280030482292c006c005087a001e0018025000a090412381b3001a001c0f781e714960bfc41780270aa600fc2c6855b0b5616c456f8b78800f000c012824705fe00fc0128003048e2e6c17f800d048200140038201149613f401680b7002a0bcc3cb88ab03422a0a00ac003004a09045258005018a00340d98015093e020a00ac1b300ca2c2c594806d08962d145a482f6800f00940f4858d0006091c5cd82ff001a06cc002855f17ca156c56f800701010036012800304820054002800d0a7613145eb400d804a000c1208015001a017200ac0d903ce292a006c0250006091c5cd82ff016202bc0d981b104820014062865d001a08042c6804717ca156c29580fd15fe07040b28b4f07a201ba006c0af016206c4120805509fa292c06f80db05e61d743d587af0e460eb41748ab0800f0c645c640038006009400681eb002a001c132400d800a000c0068015004a08f400386b304ca1f2c0d980f4801b00540128003047a007c00380050d661f2c05b800d04ca08f40d980470a56029a00ac003003e001c12f8015002e00941498bc5086e0014051838106f60d0c271804d15be2cec2a4810c802f0094001823d04be00540228123000a05bc11a8032802b000c12f801f000a005460e801704ce050200bc0050006097c00a8c1d003e099c00a800304be007c0038005014a028c296852b07020dec59483451156200c1ef4015850e000c12f8025047a08d400f8005087a016406880c7028e171c0f187508007007c00280150046307400182ff02a6005c00c4023800e000c17f80850046005400bc0050f9601fc00b4015804a00540f381b30006001c00282ff0f9600bc525803100ee1742018c7cb0a26012c24c8082805f090c35940158006001c00282ff0f96021400a802306f60f4c2a080a680070094003801f000600bc0228031006e2d72018c005004a001c00f8003005e01fc5258519018a011c594829a8007007c012802f0d36163400280c503ce06cc00382ff0062010c023865d0b62156c56f851906ae029c52580790006059a018c513008d00be17f801f000e2c7402d80b6803f00bc012823d000a007c26c88b3053a08d407180ad15be00c41348033818e2f8c0a34031804a00bc11e84d9003e001425c8503000e22cc0718adf014e0e8405682350146003447881730dcd00be002801f004a136445984b90a06001c17f802f020602dc0188033002a0564127402f89b222cc25c851300d5007e029802503de07b40038005003e00bc042803b004500be01281ef03da001425c84d9000e13f408180b7005e008a00fc053004a07bc0f6800509721364003851300961f2c05b801f00ca005423787ce80a700940f682fe807b014c44b403b802a00ce1bd80a6805f0054016c37b07ad001e017800701d6039c002803b183a098c0a9802d000a00bc0038263004a) (ReplayFast.packedGroup 0 0xd80070dfe000c38c80010f0e00140c28b6115b61da4089802105a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17864 : (runProg 6 (evenMask 217) (s17864,get4 s17864 0) p17864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h56 h64 h78 h86 h87 h90 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4453 u26 26) u56 56) u90 90) u120 120)
  have u81 := (R (R (R (R Z4454 u26 26) u56 56) u90 90) u120 120)
  have u33 := (R (R (R (R Z4455 u26 26) u56 56) u90 90) u120 120)
  have u97 := (R (R (R (R Z4456 u26 26) u56 56) u90 90) u120 120)
  have u14 := (R (R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90) u120 120)
  have u22 := (R (R (R (R (R Z5439 u26 26) u56 56) u86 86) u90 90) u120 120)
  have good : Claims4 f s17864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6320 u95 95),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z7417,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z2228 107),Z3452⟩,⟨⟨(R u65 Z221 65),(R Z6785 u95 95),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1361 28),Z7653,(R u28 Z1361 28),(R u28 Z1361 28)⟩,Z2435,Z3756⟩,⟨⟨(R u65 Z440 65),Z6960,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1674 u92 92) u95 95) u128 128),(R Z2676 u120 120),(R (R Z4988 u26 26) u90 90)⟩,⟨⟨Z811,Z7261,Z811,Z811⟩,Z1988,(R u64 Z3063 64),(R (R (R (R Z5639 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6442,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1106 22),Z7456,(R u22 Z1106 22),(R u22 Z1106 22)⟩,(R u43 Z2250 43),Z3498⟩,⟨⟨(R Z296 u86 86),Z6826,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1432 28),Z7683,(R u28 Z1432 28),(R u28 Z1432 28)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3843⟩,⟨⟨(R u107 Z545 107),(R Z7001 u95 95),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1782 u97 97),(R u113 Z2725 113),Z5267⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z7305 u16 16),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z2047,(R u109 Z3143 109),(R (R Z5757 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),Z7535,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2310 45),Z3585⟩,⟨⟨Z356,Z6892,Z356,Z356⟩,⟨Z1499,Z7784,Z1499,Z1499⟩,(R u113 Z2553 113),(R (R Z4786 u26 26) u90 90)⟩,⟨⟨(R Z614 u92 92),Z7086,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1882,(R u87 Z2833 87),(R (R Z5386 u56 56) u120 120)⟩,⟨⟨Z992,(R Z7328 u16 16),Z992,Z992⟩,Z2079,(R (R u126 Z3210 126) u128 128),(R (R Z5843 u56 56) u120 120)⟩⟩,⟨⟨⟨Z167,Z6752,Z167,Z167⟩,⟨(R u87 Z1233 87),Z7586,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 (R u14 Z2336 14) 45),Z3672⟩,⟨⟨Z384,(R Z6928 u16 16),Z384,Z384⟩,Z1582,(R u113 Z2616 113),(R (R Z4879 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z7183 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1959,(R u126 Z2989 126),(R (R Z5597 u26 26) u90 90)⟩,⟨⟨Z1008,(R Z7367 u16 16),Z1008,Z1008⟩,Z2155,Z3320,(R Z6170 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1083 87),(R Z7426 u95 95),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2233 107),Z3458⟩,⟨⟨(R u65 Z231 65),Z6797,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1400,Z7658,Z1400,Z1400⟩,(R Z2485 u128 128),Z3765⟩,⟨⟨(R u14 Z472 14),Z6967,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1742,Z2681,(R (R Z5047 u56 56) u120 120)⟩,⟨⟨Z821,(R Z7268 u95 95),Z821,Z821⟩,Z1993,Z3080,(R (R Z5644 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1110 22),(R Z7464 u95 95),(R u22 Z1110 22),(R u22 Z1110 22)⟩,(R u107 Z2270 107),Z3506⟩,⟨⟨Z300,Z6849,Z300,Z300⟩,⟨(R u28 (R Z1437 u26 26) 28),(R Z7708 u95 95),(R u28 (R Z1437 u26 26) 28),(R u28 (R Z1437 u26 26) 28)⟩,(R u49 Z2525 49),Z3861⟩,⟨⟨(R u107 Z554 107),Z7005,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1837,(R (R Z2755 u56 56) u62 62),(R (R Z5309 u56 56) u120 120)⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z7312 u16 16) u95 95),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,Z2051,(R u109 Z3151 109),(R (R Z5775 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6616 u95 95),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1195 87) u95 95),Z7567,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,(R u109 Z2316 109),Z3595⟩,⟨⟨Z363,Z6908,Z363,Z363⟩,⟨(R Z1515 u95 95),Z7791,(R Z1515 u95 95),(R Z1515 u95 95)⟩,(R u113 Z2557 113),(R (R Z4827 u26 26) u90 90)⟩,⟨⟨Z618,(R Z7137 u95 95),Z618,Z618⟩,Z1888,(R u113 Z2928 113),Z5402⟩,⟨⟨Z996,(R Z7336 u16 16),Z996,Z996⟩,Z2086,Z3237,Z5856⟩⟩,⟨⟨⟨Z184,(R Z6764 u16 16),Z184,Z184⟩,⟨(R (R Z1275 u17 17) u26 26),Z7600,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,(R u126 (R u109 Z2358 109) 126),Z3684⟩,⟨⟨Z392,Z6934,Z392,Z392⟩,Z1591,Z2648,(R (R Z4898 u56 56) u120 120)⟩,⟨⟨Z724,Z7193,Z724,Z724⟩,Z1967,(R u43 Z3018 43),(R (R (R (R Z5604 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1019,(R Z7381 u16 16),Z1019,Z1019⟩,Z2201,Z3328,Z6186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1098 22),Z7431,(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2238 107),Z3464⟩,⟨⟨Z244,Z6809,Z244,Z244⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z7663 u95 95),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R u49 Z2496 49),Z3800⟩,⟨⟨(R Z507 u78 78),(R Z6974 u95 95),(R Z507 u78 78),(R Z507 u78 78)⟩,(R Z1756 u33 33),(R u49 Z2700 49),(R (R Z5235 u26 26) u90 90)⟩,⟨⟨(R Z826 u78 78),(R Z7296 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2006,(R Z3102 u92 92),(R (R Z5651 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6482,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1114 22),(R Z7504 u95 95),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u107 Z2274 107),Z3524⟩,⟨⟨(R u87 Z336 87),Z6853,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1467,(R Z7770 u95 95),Z1467,Z1467⟩,(R u49 Z2529 49),Z3880⟩,⟨⟨(R u28 Z579 28),(R Z7014 u95 95),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1856,Z2787,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R u87 Z967 87),(R Z7318 u16 16),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2058,(R u126 Z3201 126),(R (R Z5792 u56 56) u120 120)⟩⟩,⟨⟨⟨Z159,Z6722,Z159,Z159⟩,⟨(R (R u87 Z1199 87) u95 95),Z7572,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,(R u109 Z2323 109),Z3632⟩,⟨⟨Z372,(R Z6918 u16 16),Z372,Z372⟩,(R u22 (R u14 Z1527 14) 22),(R u49 Z2588 49),(R (R Z4835 u26 26) u90 90)⟩,⟨⟨(R u109 Z657 109),Z7142,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1913 u33 33),Z2946,(R (R Z5414 u56 56) u120 120)⟩,⟨⟨(R u28 Z1000 28),(R Z7341 u16 16),(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R Z2096 u120 120),(R (R Z3262 u95 95) u128 128),Z5978⟩⟩,⟨⟨⟨Z189,(R Z6770 u16 16),Z189,Z189⟩,⟨Z1292,(R Z7610 u95 95),Z1292,Z1292⟩,(R u45 (R u43 Z2383 43) 45),Z3708⟩,⟨⟨Z396,Z6940,Z396,Z396⟩,(R u64 Z1629 64),Z2652,(R (R Z4948 u56 56) u120 120)⟩,⟨⟨Z750,Z7218,Z750,Z750⟩,Z1976,(R u107 Z3035 107),(R (R Z5614 u26 26) u90 90)⟩,⟨⟨Z1027,(R Z7393 u16 16),Z1027,Z1027⟩,Z2205,Z3359,(R Z6242 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6430,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1102 22),Z7440,(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u43 Z2243 43),Z3489⟩,⟨⟨(R u22 Z263 22),(R Z6821 u95 95),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u28 Z1420 28),Z7670,(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u113 Z2508 113),Z3823⟩,⟨⟨(R u43 Z519 43),Z6980,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1778 u97 97),(R u113 Z2714 113),(R (R (R (R Z5243 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u22 Z895 22),(R Z7301 u16 16),(R u22 Z895 22),(R u22 Z895 22)⟩,Z2038,(R u126 (R u109 Z3134 109) 126),Z5710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6518,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1178 87),(R Z7531 u95 95),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2278 107),Z3561⟩,⟨⟨(R u87 Z346 87),Z6869,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1490,Z7776,Z1490,Z1490⟩,(R u113 Z2549 113),Z4735⟩,⟨⟨Z606,(R Z7055 u16 16),Z606,Z606⟩,Z1875,(R (R Z2812 u23 23) u56 56),(R (R Z5349 u26 26) u90 90)⟩,⟨⟨(R Z986 u81 81),(R (R Z7324 u16 16) u95 95),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2067,(R (R u126 Z3205 126) u128 128),Z5825⟩⟩,⟨⟨⟨Z163,Z6739,Z163,Z163⟩,⟨(R u22 Z1213 22),Z7576,(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u109 Z2328 109),Z3639⟩,⟨⟨Z380,(R (R Z6924 u16 16) u95 95),Z380,Z380⟩,Z1573,(R u113 Z2605 113),Z4858⟩,⟨⟨(R u109 Z664 109),(R Z7177 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1939 u97 97),(R (R Z2972 u26 26) u62 62),(R (R Z5592 u26 26) u90 90)⟩,⟨⟨(R u28 Z1004 28),(R (R Z7362 u16 16) u95 95),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3283 64),(R Z6070 u95 95)⟩⟩,⟨⟨⟨Z193,(R Z6775 u16 16),Z193,Z193⟩,⟨(R (R Z1304 u81 81) u90 90),Z7636,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3719⟩,⟨⟨Z402,Z6947,Z402,Z402⟩,(R u64 (R u28 Z1638 28) 64),Z2663,(R (R Z4983 u26 26) u90 90)⟩,⟨⟨(R Z775 u95 95),Z7233,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1984,(R u107 Z3044 107),(R (R Z5629 u26 26) u90 90)⟩,⟨⟨(R Z1036 u92 92),Z7411,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u43 Z2223 43),Z3417,Z6304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6332,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z7419,Z1042,Z1042⟩,(R u107 Z2229 107),Z3454⟩,⟨⟨(R u65 Z225 65),Z6787,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1362 28),Z7654,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R Z2457 u16 16),Z3759⟩,⟨⟨(R u65 Z449 65),Z6962,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z2677 u120 120),(R (R Z4990 u26 26) u90 90)⟩,⟨⟨Z812,Z7262,Z812,Z812⟩,Z1989,(R u64 (R u28 Z3065 28) 64),(R (R Z5640 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1107 22),Z7457,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u43 Z2251 43),Z3500⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z6831 u95 95),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u28 Z1433 28),Z7685,(R u28 Z1433 28),(R u28 Z1433 28)⟩,Z2522,Z3847⟩,⟨⟨(R u107 Z547 107),Z7002,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1784,(R u113 Z2726 113),(R (R Z5273 u56 56) u120 120)⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R Z7307 u16 16),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,Z2048,(R u109 Z3145 109),(R (R Z5764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6584,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),Z7536,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2312 45),Z3587⟩,⟨⟨Z357,(R Z6901 u16 16),Z357,Z357⟩,⟨Z1500,Z7787,Z1500,Z1500⟩,(R u113 Z2554 113),Z4793⟩,⟨⟨(R Z615 u92 92),Z7098,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1884,(R Z2834 u120 120),Z5387⟩,⟨⟨Z993,(R Z7330 u16 16),Z993,Z993⟩,Z2080,(R u64 Z3213 64),(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z6753,Z176,Z176⟩,⟨(R u87 Z1235 87),(R Z7597 u95 95),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u45 (R u14 Z2338 14) 45),Z3679⟩,⟨⟨Z385,(R Z6929 u16 16),Z385,Z385⟩,Z1584,(R u113 Z2617 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R Z7184 u16 16),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1962,(R Z2996 u90 90),(R (R Z5599 u26 26) u90 90)⟩,⟨⟨(R u28 Z1009 28),(R Z7377 u16 16),(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2175,Z3322,(R Z6171 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1093 u81 81) u86 86),Z7428,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,(R u107 Z2234 107),Z3460⟩,⟨⟨(R u65 Z232 65),(R Z6798 u95 95),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R Z7660 u95 95),Z1401,Z1401⟩,(R Z2486 u128 128),Z3793⟩,⟨⟨(R Z483 u26 26),Z6969,(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1752 u33 33),(R u49 Z2682 49),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z822,(R Z7293 u16 16),Z822,Z822⟩,Z1994,Z3092,(R (R Z5646 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6462 u95 95),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1111 22),Z7489,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u107 Z2271 107),Z3517⟩,⟨⟨Z309,Z6850,Z309,Z309⟩,⟨(R u28 Z1438 28),(R Z7710 u95 95),(R u28 Z1438 28),(R u28 Z1438 28)⟩,(R u49 Z2526 49),Z3866⟩,⟨⟨(R u107 Z556 107),Z7006,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1849,(R u126 Z2768 126),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7313 u16 16),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z2053,(R u126 Z3189 126),(R (R Z5779 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6715 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u87 Z1196 87) u95 95),Z7569,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,(R u109 Z2317 109),Z3606⟩,⟨⟨Z365,(R Z6909 u95 95),Z365,Z365⟩,⟨(R Z1516 u95 95),(R Z7813 u95 95),(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R u113 Z2558 113),(R (R Z4829 u26 26) u90 90)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z7139,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1889,(R u113 Z2934 113),Z5405⟩,⟨⟨(R u28 Z997 28),(R Z7337 u16 16),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2088,(R Z3258 u128 128),(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨Z186,(R Z6765 u16 16),Z186,Z186⟩,⟨(R (R Z1276 u17 17) u26 26),Z7601,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,(R u109 Z2360 109),Z3688⟩,⟨⟨Z393,Z6935,Z393,Z393⟩,(R Z1597 u23 23),(R Z2649 u56 56),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R Z746 u16 16),Z7206,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1969,(R u107 Z3028 107),(R (R Z5605 u26 26) u90 90)⟩,⟨⟨Z1021,(R Z7383 u16 16),Z1021,Z1021⟩,Z2202,Z3351,(R Z6202 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6418 u95 95),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1099 22),Z7432,(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2239 107),Z3465⟩,⟨⟨Z247,Z6812,Z247,Z247⟩,⟨(R Z1410 u92 92),(R Z7664 u95 95),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3817⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z6977,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1768,(R u113 Z2708 113),(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R Z827 u78 78),(R Z7298 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2018,(R (R Z3103 u92 92) u128 128),(R (R Z5659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1115 22),Z7508,(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u107 Z2275 107),Z3547⟩,⟨⟨(R u87 Z340 87),(R Z6857 u95 95),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1477,(R Z7771 u95 95),Z1477,Z1477⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R Z587 u16 16),(R Z7045 u95 95),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1862,(R (R Z2809 u23 23) u56 56),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u87 Z969 87),(R Z7320 u16 16),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2060,(R u126 Z3202 126),(R (R Z5798 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,Z6725,Z160,Z160⟩,⟨(R (R u87 Z1200 87) u95 95),Z7573,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,(R u109 Z2324 109),Z3633⟩,⟨⟨(R Z374 u16 16),(R Z6919 u16 16),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u22 (R u14 Z1533 14) 22),(R u113 Z2602 113),(R (R Z4837 u26 26) u90 90)⟩,⟨⟨(R u109 Z659 109),(R Z7173 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 Z1918 109),(R (R Z2968 u26 26) u62 62),(R (R Z5587 u26 26) u90 90)⟩,⟨⟨Z1001,(R (R Z7345 u16 16) u95 95),Z1001,Z1001⟩,(R Z2099 u120 120),(R u64 Z3270 64),Z6050⟩⟩,⟨⟨⟨Z190,(R Z6772 u16 16),Z190,Z190⟩,⟨Z1293,Z7625,Z1293,Z1293⟩,(R u45 (R u43 Z2393 43) 45),Z3710⟩,⟨⟨Z397,Z6941,Z397,Z397⟩,(R u28 Z1630 28),(R Z2653 u56 56),(R (R Z4979 u26 26) u90 90)⟩,⟨⟨Z755,(R Z7219 u95 95),Z755,Z755⟩,Z1979,(R u107 Z3037 107),(R (R (R (R Z5621 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1028,Z7400,Z1028,Z1028⟩,Z2206,Z3388,(R Z6244 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1103 22),(R Z7453 u95 95),(R u22 Z1103 22),(R u22 Z1103 22)⟩,(R u43 Z2246 43),Z3493⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z6822,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨(R u28 Z1421 28),Z7675,(R u28 Z1421 28),(R u28 Z1421 28)⟩,(R u113 Z2511 113),Z3825⟩,⟨⟨(R u43 Z522 43),Z6983,(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1779 u97 97),(R u113 Z2718 113),(R (R Z5244 u26 26) u90 90)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R Z7302 u16 16),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z2043,(R u126 (R u109 Z3137 109) 126),(R (R Z5713 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6520,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1180 87),Z7532,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 Z2299 45),Z3581⟩,⟨⟨Z348,Z6870,Z348,Z348⟩,⟨Z1491,Z7778,Z1491,Z1491⟩,(R u113 Z2550 113),(R (R Z4738 u26 26) u90 90)⟩,⟨⟨Z609,(R Z7056 u16 16),Z609,Z609⟩,Z1876,(R u87 Z2828 87),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z989,(R Z7325 u16 16),Z989,Z989⟩,(R Z2072 u56 56),(R (R u126 Z3206 126) u128 128),(R (R Z5828 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,Z6742,Z164,Z164⟩,⟨(R u22 Z1215 22),Z7579,(R u22 Z1215 22),(R u22 Z1215 22)⟩,Z2329,Z3641⟩,⟨⟨Z381,(R Z6925 u16 16),Z381,Z381⟩,Z1575,(R u113 Z2612 113),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R Z665 u78 78),(R Z7179 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1943,(R u126 Z2973 126),(R (R Z5593 u26 26) u90 90)⟩,⟨⟨Z1005,(R Z7364 u16 16),Z1005,Z1005⟩,(R u109 (R u107 Z2129 107) 109),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z6072 u95 95)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6777 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1305 u81 81) u90 90),Z7639,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3733⟩,⟨⟨Z406,Z6950,Z406,Z406⟩,(R u64 (R u28 Z1643 28) 64),Z2669,(R (R Z4985 u26 26) u90 90)⟩,⟨⟨(R Z776 u95 95),Z7234,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1985,(R u107 Z3045 107),(R (R (R (R Z5634 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1037 u92 92),Z7412,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u43 Z2225 43),Z3433,Z6314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6350,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1068 u17 17) u23 23),Z7423,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,(R u107 Z2230 107),Z3455⟩,⟨⟨(R u65 Z226 65),Z6789,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1365 28),Z7655,(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R Z2482 u128 128),Z3763⟩,⟨⟨Z455,(R Z6963 u95 95),Z455,Z455⟩,(R (R Z1677 u92 92) u128 128),(R Z2679 u120 120),(R (R Z5032 u56 56) u120 120)⟩,⟨⟨Z813,(R Z7265 u95 95),Z813,Z813⟩,Z1990,(R u28 Z3067 28),(R (R Z5642 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1108 22),Z7458,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u43 Z2252 43),Z3501⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6833,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 (R Z1434 u26 26) 28),Z7700,(R u28 (R Z1434 u26 26) 28),(R u28 (R Z1434 u26 26) 28)⟩,(R u49 Z2523 49),Z3849⟩,⟨⟨(R u107 Z548 107),Z7003,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u43 Z1789 43),Z2731,Z5276⟩,⟨⟨Z936,(R Z7308 u16 16),Z936,Z936⟩,Z2049,(R u109 Z3147 109),(R (R Z5770 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6588,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1190 87),(R Z7539 u95 95),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2314 109),Z3589⟩,⟨⟨Z359,Z6902,Z359,Z359⟩,⟨(R Z1513 u95 95),Z7788,(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R u113 Z2555 113),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R Z616 u92 92),Z7109,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1886,Z2893,(R (R Z5393 u56 56) u120 120)⟩,⟨⟨(R u28 Z994 28),(R Z7334 u16 16),(R u28 Z994 28),(R u28 Z994 28)⟩,Z2082,(R u64 Z3215 64),(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R Z6756 u95 95),Z178,Z178⟩,⟨(R (R Z1253 u86 86) u120 120),Z7598,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,(R u109 Z2356 109),Z3680⟩,⟨⟨Z390,(R Z6930 u16 16),Z390,Z390⟩,Z1585,Z2626,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z7185 u16 16),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,Z1965,(R u43 Z3005 43),(R (R Z5602 u26 26) u90 90)⟩,⟨⟨Z1016,(R Z7378 u16 16),Z1016,Z1016⟩,Z2177,Z3324,(R Z6172 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6406,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1096 22),Z7429,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2235 107),Z3462⟩,⟨⟨(R u65 Z237 65),Z6800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z7661 u95 95),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u49 Z2490 49),Z3794⟩,⟨⟨Z500,Z6971,Z500,Z500⟩,(R Z1754 u33 33),(R u49 Z2688 49),(R (R Z5204 u56 56) u120 120)⟩,⟨⟨Z823,(R Z7294 u16 16),Z823,Z823⟩,Z1995,(R (R Z3100 u92 92) u128 128),(R (R (R (R Z5647 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6464 u95 95),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1112 22),Z7492,(R u22 Z1112 22),(R u22 Z1112 22)⟩,(R u107 Z2272 107),Z3519⟩,⟨⟨(R Z323 u23 23),Z6851,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u28 (R Z1439 u26 26) 28),Z7727,(R u28 (R Z1439 u26 26) 28),(R u28 (R Z1439 u26 26) 28)⟩,(R u49 Z2527 49),Z3868⟩,⟨⟨(R u107 Z557 107),Z7007,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1850,(R u126 Z2777 126),(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R Z960 u17 17),(R Z7315 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,Z2054,(R u126 Z3191 126),(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1197 87),(R Z7570 u95 95),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2319 109),Z3613⟩,⟨⟨Z366,Z6913,Z366,Z366⟩,⟨Z1519,Z7844,Z1519,Z1519⟩,(R u49 Z2576 49),(R (R Z4833 u26 26) u90 90)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z7140,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1890,(R u113 Z2937 113),(R (R Z5408 u56 56) u120 120)⟩,⟨⟨(R u28 Z998 28),(R Z7338 u16 16),(R u28 Z998 28),(R u28 Z998 28)⟩,Z2090,(R (R Z3260 u95 95) u128 128),(R (R Z5865 u56 56) u120 120)⟩⟩,⟨⟨⟨Z187,(R Z6766 u16 16),Z187,Z187⟩,⟨(R (R Z1278 u17 17) u26 26),Z7602,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u126 (R u109 Z2361 109) 126),Z3694⟩,⟨⟨Z394,Z6937,Z394,Z394⟩,Z1625,(R Z2650 u56 56),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨(R Z747 u16 16),(R Z7207 u95 95),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1972,(R u107 Z3031 107),(R (R Z5607 u26 26) u90 90)⟩,⟨⟨Z1022,(R Z7388 u16 16),Z1022,Z1022⟩,Z2203,Z3353,(R Z6234 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6422,Z35,Z35⟩,⟨(R u22 Z1100 22),Z7435,(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u107 Z2240 107),Z3467⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z6818,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z7665 u95 95),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u113 Z2506 113),Z3818⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6978,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1770,(R u113 Z2712 113),(R (R Z5241 u26 26) u90 90)⟩,⟨⟨(R Z829 u78 78),(R (R Z7299 u16 16) u95 95),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2020,(R (R Z3104 u92 92) u128 128),Z5667⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6486,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),Z7509,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u107 Z2276 107),Z3553⟩,⟨⟨(R u87 Z342 87),(R Z6859 u95 95),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1481,(R Z7772 u95 95),Z1481,Z1481⟩,(R u49 Z2531 49),Z3885⟩,⟨⟨Z596,(R Z7053 u16 16),Z596,Z596⟩,Z1869,(R (R Z2810 u23 23) u56 56),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u87 Z979 87),(R Z7321 u16 16),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2062,(R u126 Z3203 126),(R (R Z5807 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z6727,Z161,Z161⟩,⟨Z1201,Z7574,Z1201,Z1201⟩,(R u109 Z2325 109),Z3635⟩,⟨⟨(R Z375 u16 16),(R Z6920 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u126 Z1549 126),(R u113 Z2603 113),Z4839⟩,⟨⟨(R u109 Z660 109),(R Z7175 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 Z1925 109),(R Z2970 u26 26),(R (R Z5589 u26 26) u90 90)⟩,⟨⟨Z1002,(R Z7348 u16 16),Z1002,Z1002⟩,(R Z2100 u120 120),(R u64 Z3271 64),Z6054⟩⟩,⟨⟨⟨Z191,(R Z6773 u16 16),Z191,Z191⟩,⟨(R (R Z1301 u81 81) u90 90),Z7628,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3715⟩,⟨⟨Z398,Z6942,Z398,Z398⟩,(R u64 (R u28 Z1632 28) 64),(R Z2654 u56 56),(R (R Z4980 u26 26) u90 90)⟩,⟨⟨(R Z773 u95 95),Z7227,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1981,(R u107 Z3041 107),(R (R Z5622 u26 26) u90 90)⟩,⟨⟨Z1031,Z7402,Z1031,Z1031⟩,(R u43 Z2214 43),Z3395,(R Z6278 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1104 22),Z7454,(R u22 Z1104 22),(R u22 Z1104 22)⟩,(R u43 Z2247 43),Z3495⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z6823,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u28 Z1422 28),Z7680,(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u113 Z2512 113),Z3830⟩,⟨⟨(R u43 Z531 43),(R Z6984 u95 95),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1780 u97 97),(R u113 Z2719 113),(R (R Z5246 u26 26) u90 90)⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R Z7303 u16 16),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,Z2044,(R u126 (R u109 Z3139 109) 126),Z5737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1181 87),Z7533,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 Z2301 45),Z3582⟩,⟨⟨Z353,Z6871,Z353,Z353⟩,⟨Z1497,Z7782,Z1497,Z1497⟩,(R u113 Z2551 113),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R Z612 u92 92),(R Z7059 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1879,(R u87 Z2831 87),(R (R Z5369 u56 56) u120 120)⟩,⟨⟨Z990,(R Z7326 u16 16),Z990,Z990⟩,Z2076,(R (R u126 Z3207 126) u128 128),(R (R Z5834 u56 56) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z6748 u16 16),Z165,Z165⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z7580 u95 95),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,(R u45 Z2330 45),Z3654⟩,⟨⟨Z382,(R Z6926 u16 16),Z382,Z382⟩,Z1576,(R u113 Z2613 113),Z4867⟩,⟨⟨(R u14 Z688 14),(R (R Z7180 u16 16) u95 95),(R u14 Z688 14),(R u14 Z688 14)⟩,Z1955,(R u126 Z2983 126),(R (R (R (R Z5594 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u28 Z1006 28),(R Z7365 u16 16),(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u109 (R u107 Z2140 107) 109),Z3317,Z6118⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6782,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1306 u81 81),Z7640,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u109 (R u107 Z2420 107) 109),Z3735⟩,⟨⟨(R u1 Z414 1),Z6955,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1665,Z2674,(R (R Z4986 u26 26) u90 90)⟩,⟨⟨Z809,Z7235,Z809,Z809⟩,Z1986,Z3047,(R (R Z5635 u26 26) u90 90)⟩,⟨⟨(R Z1039 u92 92),Z7414,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 Z2226 107),Z3434,Z6316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),Z7425,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2232 107),Z3456⟩,⟨⟨(R u65 Z227 65),Z6795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z7656,Z1371,Z1371⟩,(R Z2484 u128 128),Z3764⟩,⟨⟨Z459,Z6965,Z459,Z459⟩,Z1731,(R Z2680 u120 120),(R (R Z5043 u56 56) u120 120)⟩,⟨⟨Z820,(R Z7267 u95 95),Z820,Z820⟩,Z1991,(R u64 (R u28 Z3070 28) 64),(R (R (R (R Z5643 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1109 22),Z7459,(R u22 Z1109 22),(R u22 Z1109 22)⟩,(R u107 Z2269 107),Z3503⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z6848 u95 95),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u28 (R Z1435 u26 26) 28),(R Z7705 u95 95),(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,(R u49 Z2524 49),Z3854⟩,⟨⟨(R u107 Z551 107),Z7004,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1815 107),Z2734,Z5300⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R Z7311 u16 16),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,Z2050,(R u109 Z3150 109),Z5773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6592,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1193 87),(R Z7544 u95 95),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 Z2315 109),Z3591⟩,⟨⟨Z360,Z6905,Z360,Z360⟩,⟨(R Z1514 u95 95),Z7789,(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R u113 Z2556 113),(R (R Z4826 u26 26) u90 90)⟩,⟨⟨(R Z617 u92 92),(R Z7110 u95 95),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1887,(R u49 Z2902 49),(R (R Z5399 u56 56) u120 120)⟩,⟨⟨Z995,(R (R Z7335 u16 16) u95 95),Z995,Z995⟩,Z2084,(R u64 Z3220 64),(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,Z6758,Z182,Z182⟩,⟨Z1254,Z7599,Z1254,Z1254⟩,(R u109 Z2357 109),Z3683⟩,⟨⟨Z391,Z6933,Z391,Z391⟩,Z1588,Z2628,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z7190,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,Z1966,(R u43 Z3009 43),(R (R Z5603 u26 26) u90 90)⟩,⟨⟨Z1018,(R Z7379 u16 16),Z1018,Z1018⟩,Z2178,Z3327,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1097 22),Z7430,(R u22 Z1097 22),(R u22 Z1097 22)⟩,(R u107 Z2236 107),Z3463⟩,⟨⟨(R u65 Z239 65),Z6806,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z7662 u95 95),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u49 Z2495 49),Z3799⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6973,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R Z1755 u33 33),(R u49 Z2694 49),Z5207⟩,⟨⟨(R Z825 u78 78),(R Z7295 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1996,(R (R Z3101 u92 92) u128 128),(R (R (R (R Z5649 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1113 22),Z7503,(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R u107 Z2273 107),Z3521⟩,⟨⟨(R u87 Z334 87),Z6852,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1466,(R Z7769 u95 95),Z1466,Z1466⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨Z565,(R Z7012 u95 95),Z565,Z565⟩,Z1853,(R (R Z2783 u86 86) u120 120),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z962 u17 17) u23 23),(R Z7316 u16 16),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,Z2056,(R u126 Z3193 126),(R (R Z5785 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6719,Z141,Z141⟩,⟨(R (R u87 Z1198 87) u95 95),Z7571,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,(R u109 Z2322 109),Z3620⟩,⟨⟨Z369,(R Z6917 u16 16),Z369,Z369⟩,(R u14 Z1522 14),(R u49 Z2579 49),(R (R (R (R Z4834 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u45 Z634 45),Z7141,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u45 Z1892 45),Z2942,(R (R Z5412 u56 56) u120 120)⟩,⟨⟨Z999,(R Z7339 u16 16),Z999,Z999⟩,Z2093,(R (R Z3261 u95 95) u128 128),(R (R Z5870 u56 56) u120 120)⟩⟩,⟨⟨⟨Z188,(R Z6767 u16 16),Z188,Z188⟩,⟨(R (R Z1279 u17 17) u26 26),(R Z7608 u95 95),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u126 (R u109 Z2363 109) 126),Z3707⟩,⟨⟨Z395,(R Z6938 u95 95),Z395,Z395⟩,(R u28 Z1626 28),(R Z2651 u56 56),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z748 u16 16),Z7215,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1975,(R u107 Z3033 107),(R (R (R (R Z5613 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1025,(R Z7390 u16 16),Z1025,Z1025⟩,Z2204,Z3357,(R Z6236 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6426,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1101 22),(R Z7436 u95 95),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2241 107),Z3488⟩,⟨⟨(R u14 Z262 14),Z6820,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u28 Z1419 28),Z7668,(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u113 Z2507 113),Z3821⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6979,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1774,(R u113 Z2713 113),(R (R Z5242 u26 26) u90 90)⟩,⟨⟨Z883,(R Z7300 u16 16),Z883,Z883⟩,Z2032,(R u45 Z3121 45),(R (R Z5689 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1177 87),Z7520,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2277 107),Z3555⟩,⟨⟨(R u87 Z343 87),Z6863,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1489,(R Z7773 u95 95),Z1489,Z1489⟩,(R u49 Z2532 49),Z3887⟩,⟨⟨Z602,(R Z7054 u16 16),Z602,Z602⟩,Z1873,(R (R Z2811 u23 23) u56 56),(R (R (R (R Z5348 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u87 Z980 87),(R Z7323 u16 16),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2064,(R u126 Z3204 126),(R (R Z5819 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z6732 u16 16),Z162,Z162⟩,⟨(R u22 Z1212 22),Z7575,(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u109 Z2327 109),Z3637⟩,⟨⟨(R Z379 u16 16),(R Z6923 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R (R Z1566 u78 78) u86 86) u90 90),(R u113 Z2604 113),Z4841⟩,⟨⟨(R u109 Z663 109),(R Z7176 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u109 Z1930 109),(R (R Z2971 u26 26) u62 62),(R (R Z5590 u26 26) u90 90)⟩,⟨⟨(R u28 Z1003 28),(R Z7349 u16 16),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R Z2101 u120 120),(R u64 Z3274 64),Z6056⟩⟩,⟨⟨⟨Z192,(R Z6774 u16 16),Z192,Z192⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z7635 u95 95),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3716⟩,⟨⟨Z399,Z6944,Z399,Z399⟩,(R u28 Z1636 28),Z2662,(R (R Z4982 u26 26) u90 90)⟩,⟨⟨(R Z774 u95 95),(R Z7230 u95 95),(R Z774 u95 95),(R Z774 u95 95)⟩,Z1982,(R u107 Z3042 107),(R (R (R (R Z5628 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1034,(R Z7403 u95 95),Z1034,Z1034⟩,(R u43 Z2216 43),Z3399,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6438,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1105 22),Z7455,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u43 Z2249 43),Z3496⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6825,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 Z1423 28),Z7682,(R u28 Z1423 28),(R u28 Z1423 28)⟩,(R u113 Z2515 113),Z3842⟩,⟨⟨(R u107 Z542 107),Z6988,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1781 u97 97),(R u113 Z2720 113),(R (R Z5264 u56 56) u120 120)⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z7304 u16 16),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,Z2046,(R u126 (R u109 Z3141 109) 126),(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6580,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1184 87),Z7534,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2306 45),Z3583⟩,⟨⟨Z354,Z6872,Z354,Z354⟩,⟨Z1498,Z7783,Z1498,Z1498⟩,(R u113 Z2552 113),(R (R Z4771 u26 26) u90 90)⟩,⟨⟨Z613,Z7073,Z613,Z613⟩,Z1880,(R u87 Z2832 87),(R (R Z5378 u56 56) u120 120)⟩,⟨⟨(R u28 Z991 28),(R Z7327 u16 16),(R u28 Z991 28),(R u28 Z991 28)⟩,Z2077,(R (R u126 Z3208 126) u128 128),Z5840⟩⟩,⟨⟨⟨Z166,Z6751,Z166,Z166⟩,⟨(R u87 Z1232 87),Z7584,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u45 (R u14 Z2333 14) 45),Z3665⟩,⟨⟨Z383,(R Z6927 u16 16),Z383,Z383⟩,Z1578,(R u113 Z2614 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R Z7181 u16 16),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,Z1956,(R u126 Z2984 126),(R (R Z5595 u26 26) u90 90)⟩,⟨⟨(R u28 Z1007 28),(R Z7366 u16 16),(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u109 (R u107 Z2141 107) 109),Z3318,Z6136⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6784,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1360,Z7641,Z1360,Z1360⟩,(R u109 (R u107 Z2421 107) 109),Z3739⟩,⟨⟨(R u65 Z437 65),Z6959,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z2675 u120 120),(R (R (R (R Z4987 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z810,(R Z7240 u95 95),Z810,Z810⟩,Z1987,Z3052,(R (R Z5638 u26 26) u90 90)⟩,⟨⟨(R Z1040 u92 92),(R Z7415 u95 95),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z2227 107),Z3451,(R Z6318 u95 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17864 ok17864)
