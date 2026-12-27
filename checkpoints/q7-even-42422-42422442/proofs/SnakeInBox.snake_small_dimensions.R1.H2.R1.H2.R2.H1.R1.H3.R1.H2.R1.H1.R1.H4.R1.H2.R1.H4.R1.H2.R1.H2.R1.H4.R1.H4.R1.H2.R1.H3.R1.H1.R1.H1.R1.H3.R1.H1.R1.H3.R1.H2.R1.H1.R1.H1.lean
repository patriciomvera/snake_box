import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25429 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3391835) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104984289447) (lf 116011094638640) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 129753513033766) (lf 61028331806735) (lf 61028331806735)) (lf 139104127639725)) (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 7449485351) (lf 1062952875280138248) (lf 7449485351) (lf 7449485351)) (node (lf 1827033) (lf 16375513168) (lf 1827033) (lf 1827033)) (lf 16846332147)) (node (node (lf 88520417992841) (lf 7822320306140008218676) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443154597) (lf 846766899428884494) (lf 16443154597) (lf 16443154597)) (lf 8389369933) (lf 16980599019)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 11812470832) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7047274535) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966025822218) (lf 1827004) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535523155985) (lf 129753781469226) (lf 44535523155985) (lf 44535523155985)) (lf 9298226494919463764140)) (node (node (lf 95117487743115) (lf 8855446040869469945872) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 81373255860236) (lf 3288702993) (lf 3288702993)) (lf 6510288969) (lf 136905641320661)) (node (node (lf 10403094675) (lf 1736788) (lf 10403094675) (lf 10403094675)) (node (lf 16577454263) (lf 9530114062) (lf 16577454263) (lf 16577454263)) (lf 2089183) (lf 1139548161054703836)) (node (node (lf 10805821584) (lf 14161084424) (lf 10805821584) (lf 10805821584)) (node (lf 99135164195684672269221896) (lf 1062977066146562152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129453998121) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 76974940848136) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192721) (lf 1098981675117740082) (lf 62128917192721) (lf 62128917192721)) (lf 140203773452495)) (node (node (lf 5301854223) (lf 139648580960286) (lf 5301854223) (lf 5301854223)) (node (lf 131953275011216) (lf 7231862344203410636812) (lf 131953275011216) (lf 131953275011216)) (lf 761883) (lf 9298262528114529304756)) (node (node (lf 116560313360530) (lf 116561655005256) (lf 116560313360530) (lf 116560313360530)) (node (lf 16912982196) (lf 104463537258516) (lf 16912982196) (lf 16912982196)) (lf 1594336947366314084) (lf 1148555359906676926)) (node (node (lf 810742502202318980) (lf 950350790772703252) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5302231115) (lf 8560081973902582349860) (lf 5302231115) (lf 5302231115)) (lf 132506789159081) (lf 3195205))) (node (node (node (lf 4899282953) (lf 3359103) (lf 4899282953) (lf 4899282953)) (node (lf 103915460010125) (lf 6125057697579801018376) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 15839232108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129454063665)) (node (node (lf 44531361898509) (lf 1409068) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 1062952875548573708) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 9372063017957968363702)) (node (node (lf 1261056275651919880) (lf 138552290541646) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11953940565911115702276) (lf 11141382182) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7852564549) (lf 3244301)) (node (node (lf 26940786663461) (lf 122608164306980) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 129753378816036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1044951123972915250) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 96768432144426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823917)) (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (node (lf 4228210727) (lf 8560145008904202862600) (lf 4228210727) (lf 4228210727)) (node (lf 1728711) (lf 130857722298476) (lf 1728711) (lf 1728711)) (lf 16846315699)) (node (node (lf 97316510998665) (lf 109963377180726) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702859460757) (lf 846770197963816974) (lf 134702859460757) (lf 134702859460757)) (lf 15101305037) (lf 14020088513050675347548)) (node (node (lf 10551960982613777367054) (lf 8265096221399022469198) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 127555966599272) (lf 15503843527) (lf 15503843527)) (lf 16577798375) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 128654404575370) (lf 1071972722945146948) (lf 128654404575370) (lf 128654404575370)) (node (lf 62128917192783) (lf 882808892869345328) (lf 62128917192783) (lf 62128917192783)) (lf 8523751535)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703057) (lf 792721504743063564) (lf 7583703057) (lf 7583703057)) (lf 729161) (lf 139104933028069)) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 103364831641620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12986944728738600517712) (lf 9335178535360133824700)) (node (node (lf 15033704592) (lf 122608164110348) (lf 15033704592) (lf 15033704592)) (node (lf 110514274869385) (lf 16375873652) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803303) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 6051198663690790535176) (lf 130304007577771) (lf 130304007577771)) (node (lf 679955) (lf 12752224318) (lf 679955) (lf 679955)) (lf 1144046262788341966)) (node (node (lf 113809185431687) (lf 7822230227550390878248) (lf 113809185431687) (lf 113809185431687)) (node (lf 1378131176279400466) (lf 91268860657676) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 679963) (lf 8121147447)) (node (node (lf 253975) (lf 138551887888456) (lf 253975) (lf 253975)) (node (lf 8523341879) (lf 9932767252) (lf 8523341879) (lf 8523341879)) (lf 1925351) (lf 3227907)) (node (node (lf 1026919682631049348) (lf 1044951121959649300) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15772278987) (lf 97867541135396) (lf 15772278987) (lf 15772278987)) (lf 8855486620552901755048) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (node (lf 6936768500368374268044) (lf 8560027915313891016712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 8560172060188781084734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13577312605488242360368)) (node (node (lf 26939175837705) (lf 1474612) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 107761535320076) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 13872496543863466164312)) (node (node (lf 253979) (lf 136353669906516) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 855777398426681386) (lf 125908377215173) (lf 125908377215173)) (lf 16443580645) (lf 3440913)) (node (node (lf 57727649128487) (lf 1044951123033391140) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 93469628776486) (lf 130305886871693) (lf 130305886871693)) (lf 9224444023324234301610) (lf 3539279)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 15637749925) (lf 116011631607876) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 1044938479052324906) (lf 131405532684431) (lf 131405532684431)) (lf 139104127590605)) (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 7449600043) (lf 1044909887320621064) (lf 7449600043) (lf 7449600043)) (lf 2023623) (lf 68727597867093)) (node (node (lf 720655664502898824) (lf 123157516910646) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512784544503578646) (lf 96766553096206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16980353229) (lf 1711436585663037532)) (node (node (lf 105014166282391) (lf 950349690455752712) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729259987013) (lf 12751994942) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1099005866588143720) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1071960077219250224) (lf 62127843418185) (lf 62127843418185)) (lf 8523735119)) (node (node (lf 7527046280383705464964) (lf 109961766567966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 87970326118412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 16711885013) (lf 136905641205941)) (node (node (lf 434197) (lf 131954818023496) (lf 434197) (lf 434197)) (node (lf 16711590057) (lf 93468420816916) (lf 16711590057) (lf 16711590057)) (lf 123709958095064) (lf 14093884496544902398014)) (node (node (lf 10773348927599370633253) (lf 950349690858405902) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 128107668906121) (lf 8560036937906308562980) (lf 128107668906121) (lf 128107668906121)) (lf 128108608430249) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884139) (lf 738678308946083848) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 127555966140496) (lf 1744981) (lf 1744981)) (lf 62129856946257)) (node (node (lf 711647915559436422) (lf 112161460944936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617462112403) (lf 93467883945996) (lf 100617462112403) (lf 100617462112403)) (lf 104576584825608356753915930) (lf 17114800375)) (node (node (lf 10671546515) (lf 131955086458956) (lf 10671546515) (lf 10671546515)) (node (lf 12819284126) (lf 765702107344224292) (lf 12819284126) (lf 12819284126)) (lf 1876069) (lf 3350935)) (node (node (lf 10847144912192706764806) (lf 14161182740) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710789) (lf 1062952877159186468) (lf 59928551710789) (lf 59928551710789)) (lf 1925227) (lf 3457353))) (node (node (node (lf 900799099506311300) (lf 92368640737296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 846770197561163784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729111) (lf 13153992772) (lf 729111) (lf 729111)) (lf 132507057856689)) (node (node (lf 10035389073414974177288) (lf 113261777895476) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443154611) (lf 130851279847436) (lf 16443154611) (lf 16443154611)) (lf 1810525) (lf 16712114409)) (node (node (lf 10671579275) (lf 136354475212896) (lf 10671579275) (lf 10671579275)) (node (lf 117111747289221) (lf 1098971778305130538) (lf 117111747289221) (lf 117111747289221)) (lf 15906676933) (lf 3375385)) (node (node (lf 57727112224777) (lf 14161313828) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 855787294433984550) (lf 130306960629901) (lf 130306960629901)) (lf 62129722466349) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 129756533588076) (lf 128104984289417) (lf 128104984289417)) (node (lf 1071978770998018190) (lf 104465013653546) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9298240007368016167116)) (node (node (lf 5167521805) (lf 8265060158517142978576) (lf 5167521805) (lf 5167521805)) (node (lf 7449403407) (lf 846754804666581004) (lf 7449403407) (lf 7449403407)) (lf 6510288981) (lf 68727329169461)) (node (node (lf 792721505079361672) (lf 139650191573046) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12282388647) (lf 1062952875682791438) (lf 12282388647) (lf 12282388647)) (lf 1040479) (lf 139104664527069)) (node (node (lf 8191075032088930599054) (lf 1044951121154342920) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 127554087092304) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 16376291444) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418129) (lf 1071953475720052784) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735783)) (node (node (lf 1171471) (lf 123155906297886) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 10738565132) (lf 132503030800529) (lf 132503030800529)) (lf 1117015867454554312) (lf 139104664330421)) (node (node (lf 117110136283283) (lf 131955220676686) (lf 117110136283283) (lf 117110136283283)) (node (lf 16644489384) (lf 855787293226024980) (lf 16644489384) (lf 16644489384)) (lf 123709958062240) (lf 140204578824383)) (node (node (lf 95119098552453) (lf 1062965520066510862) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262138234951729288) (lf 8707628904894762926116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136904835899593) (lf 3522871))) (node (node (node (lf 2751537157) (lf 3416479) (lf 2751537157) (lf 2751537157)) (node (lf 130304007577765) (lf 103364831543304) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 1062977068025610344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856716849)) (node (node (lf 927828394254614662) (lf 131952670539816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133053122248883) (lf 97865930522636) (lf 133053122248883) (lf 133053122248883)) (lf 2056413) (lf 16577880247)) (node (node (lf 12282159239) (lf 116562057658446) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 882795697656070180) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3227913)) (node (node (lf 126455112851590) (lf 1826976) (lf 126455112851590) (lf 126455112851590)) (node (lf 59928551661581) (lf 104464611000356) (lf 59928551661581) (lf 59928551661581)) (lf 16846266603) (lf 3440973))) (node (node (node (lf 900812294115631236) (lf 1179664) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288686607) (lf 96766150443016) (lf 3288686607) (lf 3288686607)) (node (lf 581655) (lf 15570108496) (lf 581655) (lf 581655)) (lf 132507124990128)) (node (node (lf 10035389090457605734408) (lf 136351522422836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685058213) (lf 792721504877281294) (lf 12685058213) (lf 12685058213)) (lf 794717) (lf 8523849851)) (node (node (lf 156136825372692) (lf 138554572243056) (lf 156136825372692) (lf 156136825372692)) (node (lf 1026937276696404100) (lf 96767761317936) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15369543845) (lf 3490073)) (node (node (lf 92919941079177) (lf 1098994318696153126) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097464460) (lf 104464745218086) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 110016824868412175078228012) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 950367285326413872) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 846773498377797674) (lf 61028197556295) (lf 61028197556295)) (lf 130307900154029)) (node (node (lf 10403029131) (lf 139647641436176) (lf 10403029131) (lf 10403029131)) (node (lf 4228259855) (lf 1071960074534895624) (lf 4228259855) (lf 4228259855)) (node (lf 1777863) (lf 129757942218856) (lf 1777863) (lf 1777863)) (lf 16443662515)) (node (node (lf 97316511015049) (lf 1490998) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443154581) (lf 90169483231246) (lf 16443154581) (lf 16443154581)) (lf 761933) (lf 17114816755)) (node (node (lf 10551960965571011592206) (lf 8265069198701746569292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 11946688562) (lf 13893181639) (lf 13893181639)) (lf 7449927719) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498123) (lf 14161526846) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412361) (lf 130853293113386) (lf 53331750412361) (lf 53331750412361)) (lf 9298240007367613317292)) (node (node (lf 112709673787531) (lf 92369580261406) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 738678309214519308) (lf 7583703085) (lf 7583703085)) (lf 8120967257) (lf 136905641320629)) (node (node (lf 12013707411) (lf 1835104) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 129751902421006) (lf 12282290327) (lf 12282290327)) (lf 1826975) (lf 1139548161054703804)) (node (node (lf 15033704606) (lf 950340894631034892) (lf 15033704606) (lf 15033704606)) (node (lf 99135754527527676485877768) (lf 15570567272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66527500509225) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 720654014831771656) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901283135817486237712) (lf 12617924658) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1144046262788374758)) (node (node (lf 87420906365067) (lf 94569274638376) (lf 87420906365067) (lf 87420906365067)) (node (lf 131953274978448) (lf 8707601870102859120652) (lf 131953274978448) (lf 131953274978448)) (lf 778267) (lf 9298276040562678857908)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16912982188) (lf 882786896194338836) (lf 16912982188) (lf 16912982188)) (lf 1892581) (lf 1148553160883421374)) (node (node (lf 1026919682631073957) (lf 950356288330924052) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13893214411) (lf 8707655926492527198244) (lf 13893214411) (lf 13893214411)) (lf 136904835670185) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 6493992579054663139336) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 15973449838) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13577312605488510992464)) (node (node (lf 26939175854089) (lf 7822338316140471222316) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 1071960074803331084) (lf 29140480991253) (lf 29140480991253)) (lf 1728715) (lf 2039929)) (node (node (lf 153937533648904) (lf 139651802185806) (lf 153937533648904) (lf 153937533648904)) (node (lf 117111747322053) (lf 792727003643379754) (lf 117111747322053) (lf 117111747322053)) (lf 7852564517) (lf 3293453)) (node (node (lf 22542605918217) (lf 950363985986175012) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 130852890460196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943787) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 1062965522482430002) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929432590) (lf 855787294702420010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091597)) (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 2886000655) (lf 104462731952136) (lf 2886000655) (lf 2886000655)) (lf 2023635) (lf 9224480056519836713138)) (node (node (lf 97317584773261) (lf 112162400469046) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322458773) (lf 93468018163726) (lf 134702322458773) (lf 134702322458773)) (lf 16980386013) (lf 1711436586065756268)) (node (node (lf 88521357615247) (lf 8855446074954330406990) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 129754989854828) (lf 13893165191) (lf 13893165191)) (lf 15638257863) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575370) (lf 14161576004) (lf 128654404575370) (lf 128654404575370)) (node (lf 53331750412305) (lf 103365904826416) (lf 53331750412305) (lf 53331750412305)) (lf 7584211023)) (node (node (lf 112711552868493) (lf 1294366) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 103364831576076) (lf 26941055115281) (lf 26941055115281)) (lf 991321) (lf 139104933028053)) (node (node (lf 1220629) (lf 2080894) (lf 1220629) (lf 1220629)) (node (lf 12282405033) (lf 10738630676) (lf 12282405033) (lf 12282405033)) (lf 1585320401457348696) (lf 1139544861982818492)) (node (node (lf 1351717) (lf 950367282910494732) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 6494001601647080685604) (lf 128106595147913) (lf 128106595147913)) (lf 132506789404841) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 6567707497755597504520) (lf 103915460059301) (lf 103915460059301)) (node (lf 1745107) (lf 1044942878306795588) (lf 1745107) (lf 1745107)) (lf 1144045712696983758)) (node (node (lf 113810124972175) (lf 100066832859176) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378164161762459699) (lf 6494019602851450667020) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 1007691) (lf 7986896951)) (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (node (lf 69823216672799) (lf 127553281785876) (lf 69823216672799) (lf 69823216672799)) (lf 1990887) (lf 3285391)) (node (node (lf 1368103) (lf 1062965520469164052) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 882808892064038948) (lf 13893197963) (lf 13893197963)) (lf 9150634525732254580904) (lf 3293511))) (node (node (node (lf 110512261111941) (lf 3506559) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 6494001586253917896712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 778329) (lf 1044939574134571070) (lf 778329) (lf 778329)) (lf 132507192107241)) (node (node (lf 44531361882121) (lf 139650057355316) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058227) (lf 9395896332) (lf 12685058227) (lf 12685058227)) (lf 1663131) (lf 1693419988264484952)) (node (node (lf 221203) (lf 138552693194836) (lf 221203) (lf 221203)) (node (lf 117111478853765) (lf 882798996190953514) (lf 117111478853765) (lf 117111478853765)) (lf 15638241477) (lf 3457297)) (node (node (lf 57727112241161) (lf 1062965521542905892) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 846773498109362214) (lf 130306960629957) (lf 130306960629957)) (lf 1941613) (lf 3244369)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 12617146448) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978770998051014) (lf 1062952877561839658) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104127590573)) (node (node (lf 7453250302387237781643) (lf 139647641436176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449436175) (lf 9127460872) (lf 7449436175) (lf 7449436175)) (lf 1630359) (lf 68727597867061)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512780695877238806) (lf 855787292823371790) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1135030266232471756) (lf 139105067245805)) (node (node (lf 105014166282383) (lf 116011094310920) (lf 105014166282383) (lf 105014166282383)) (node (lf 40136939708425) (lf 107762877595716) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1099008065611399276) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 12617908272) (lf 44535388905489) (lf 44535388905489)) (lf 110621361578709332567834702)) (node (node (lf 918828891648401546) (lf 112160789856286) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390276241) (lf 1044923083876270092) (lf 97318390276241) (lf 97318390276241)) (lf 15101272265) (lf 136905641074869)) (node (node (lf 696341) (lf 116561923440716) (lf 696341) (lf 696341)) (node (lf 12215287976) (lf 96766955749396) (lf 12215287976) (lf 12215287976)) (lf 1013431976714764448) (lf 14093884496544365527102)) (node (node (lf 10773348923201055662084) (lf 950350790370050062) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1044953874296258756) (lf 91270471270436) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136905372803301) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 747685508200841224) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 129754989428816) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946225)) (node (node (lf 927820697673220230) (lf 113260972589096) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 846773496364531724) (lf 133602945179827) (lf 133602945179827)) (lf 1827037) (lf 16712130791)) (node (node (lf 12282159251) (lf 136353133035596) (lf 12282159251) (lf 12282159251)) (node (lf 17047216310) (lf 792723705108496420) (lf 17047216310) (lf 17047216310)) (lf 7315726437) (lf 3514795)) (node (node (lf 127005875314855) (lf 122608298491966) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 1071960076413943844) (lf 59928820162629) (lf 59928820162629)) (lf 7449976939) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 8855193839290336739344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 846773496096096264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 680007) (lf 127556503011396) (lf 680007) (lf 680007)) (lf 132507124990184)) (node (node (lf 82209907429028706310520840) (lf 116560312827956) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 134702859460787) (lf 134149814779916) (lf 134702859460787) (lf 134702859460787)) (lf 6510321749) (lf 16712016089)) (node (node (lf 86871821664394) (lf 138553498501216) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964864197) (lf 11409817642) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906676901) (lf 3408153)) (node (node (lf 57727649128457) (lf 116011094556710) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472097464516) (lf 1044938478783889446) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68726792233005) (lf 3424597)))) (node (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 15637749897) (lf 130856045215854) (lf 15637749897) (lf 15637749897)) (node (lf 44535523156041) (lf 107763548586026) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368016167084)) (node (node (lf 42334217707533) (lf 8855355968876922372112) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600015) (lf 639588118269378572) (lf 7449600015) (lf 7449600015)) (lf 5973385289) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 1638472) (lf 3422724115) (lf 3422724115)) (node (lf 12282388631) (lf 1071960074937548814) (lf 12282388631) (lf 12282388631)) (lf 778271) (lf 139104664527037)) (node (node (lf 8191210140627843104918) (lf 1062965519663857672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 129753110380624) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 720652915320127496) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 11811815472) (lf 62128917192777) (lf 62128917192777)) (lf 132507192058063)) (node (node (lf 2080514063) (lf 131951999451166) (lf 2080514063) (lf 2080514063)) (node (lf 97318323159184) (lf 6272631652368769122316) (lf 97318323159184) (lf 97318323159184)) (lf 778333) (lf 9298276040563618513076)) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (node (lf 16644473000) (lf 103364025778196) (lf 16644473000) (lf 16644473000)) (lf 876645) (lf 140204310388927)) (node (node (lf 125905692598437) (lf 1071972719321268238) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044953874296258696) (lf 93469494558756) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136904835899561) (lf 3350935))) (node (node (node (lf 2751602697) (lf 3441021) (lf 2751602697) (lf 2751602697)) (node (lf 103915728511117) (lf 87970057682952) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974708232082422267924) (lf 1071984267280367720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129722695761)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 882808890453426188) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1810587) (lf 17114783975)) (node (node (lf 153933104447496) (lf 123159127523406) (lf 153933104447496) (lf 153933104447496)) (node (lf 46734412161093) (lf 11007164452) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3293449)) (node (node (lf 1035927981128999046) (lf 950350791846445092) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344827939109294114947140) (lf 1044925280483409956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726091) (lf 3457357))) (node (node (node (lf 1006739467) (lf 112159850332176) (lf 1006739467) (lf 1006739467)) (node (lf 7449485355) (lf 882808890184990728) (lf 7449485355) (lf 7449485355)) (node (lf 974871) (lf 1099008059235991632) (lf 974871) (lf 974871)) (lf 132507124957360)) (node (node (lf 79724190736521) (lf 138550545711156) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058197) (lf 855771899660582926) (lf 12685058197) (lf 12685058197)) (lf 6241820749) (lf 8523833451)) (node (node (lf 156136825372684) (lf 139654083887216) (lf 156136825372684) (lf 156136825372684)) (node (lf 1026937276964839556) (lf 1044931881311469616) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9003074085041038983332) (lf 3522841)) (node (node (lf 128104447402149) (lf 14161330214) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 107763280150566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091627) (lf 3359063))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1098994319367241776) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 792726998274670634) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104396091621)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 7449600049) (lf 12617580552) (lf 7449600049) (lf 7449600049)) (node (lf 2023641) (lf 130857453863016) (lf 2023641) (lf 2023641)) (lf 16846348531)) (node (node (lf 97317584773263) (lf 131953610063926) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915996881045) (lf 846767998940528654) (lf 103915996881045) (lf 103915996881045)) (lf 1024093) (lf 17114816747)) (node (node (lf 10551960982613777399830) (lf 8855365009061525962828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 107764757299268) (lf 15503794375) (lf 15503794375)) (lf 6912794663) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 11544125578) (lf 116011630723140) (lf 11544125578) (lf 11544125578)) (node (lf 62127843434569) (lf 134151828045866) (lf 62127843434569) (lf 62127843434569)) (lf 1957999)) (node (node (lf 112711552835723) (lf 98966650126366) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 747685508469276684) (lf 3288670225) (lf 3288670225)) (lf 794713) (lf 139104664576213)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (node (lf 16577388711) (lf 130851414065166) (lf 16577388711) (lf 16577388711)) (lf 1843297) (lf 1139548161054572732)) (node (node (lf 123156108132496) (lf 950357387305697292) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485861384) (lf 15839002732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807456308923179341512744) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 846754804398145544) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 134152364916786) (lf 696403) (lf 696403)) (lf 1080995317913796814)) (node (node (lf 113809185431691) (lf 98967321215016) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 90169349013516) (lf 1466419) (lf 1466419)) (lf 680011) (lf 8121147507)) (node (node (lf 954862087049461892) (lf 131954818023496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 9408965512754617893054)) (node (node (lf 1026915284316102788) (lf 116011094409236) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15772262603) (lf 96768029491236) (lf 15772262603) (lf 15772262603)) (lf 9150666052579048063176) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 846766899026231304) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 16376103028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 111225344864161882050265136)) (node (node (lf 44531361898505) (lf 100067638165556) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 12617613324) (lf 64324987412517) (lf 64324987412517)) (lf 2056403) (lf 13872496543863466164312)) (node (node (lf 153937533632520) (lf 123159530176596) (lf 153937533632520) (lf 153937533632520)) (node (lf 125907840344261) (lf 801734202898137130) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549) (lf 3326221)) (node (node (lf 57727112241189) (lf 950367284521107492) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 134151425392676) (lf 130305886871749) (lf 130305886871749)) (lf 16846250155) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 14161428530) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644899552838074382) (lf 882808892466692138) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091565)) (node (node (lf 13624270987) (lf 131951059927056) (lf 13624270987) (lf 13624270987)) (node (lf 7449436199) (lf 882780299124572168) (lf 7449436199) (lf 7449436199)) (lf 1728663) (lf 2007157)) (node (node (lf 97317584773257) (lf 113261912113206) (lf 97317584773257) (lf 97317584773257)) (node (lf 9002857884217955877012) (lf 846773496498749454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832804045) (lf 1711436586065756252)) (node (node (lf 105014166282395) (lf 950337595827666952) (lf 105014166282395) (lf 105014166282395)) (node (lf 1035941177416278150) (lf 1540256) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15638257831) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 15704875146) (lf 129756532932688) (lf 15704875146) (lf 15704875146)) (node (lf 62127843434513) (lf 1044938479454978096) (lf 62127843434513) (lf 62127843434513)) (lf 8523735147)) (node (node (lf 774698310208405636) (lf 112160789856286) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672361) (lf 855771899526365196) (lf 62125695672361) (lf 62125695672361)) (lf 15101272277) (lf 139104933028021)) (node (node (lf 172051) (lf 113263120072776) (lf 172051) (lf 172051)) (node (lf 16711606453) (lf 846766899831537684) (lf 16711606453) (lf 16711606453)) (lf 1585320401457315920) (lf 2089087)) (node (node (lf 29140078370853) (lf 1098994316951322636) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 846768000416923684) (lf 128107668906181) (lf 128107668906181)) (lf 136904835915977) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 9002677715489687502856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 1062957276816310340) (lf 1990867) (lf 1990867)) (lf 1974385)) (node (node (lf 113810124955787) (lf 1376296) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920813158069854226) (lf 846770197829599244) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 614427) (lf 8523800631)) (node (node (lf 450583) (lf 113263388508236) (lf 450583) (lf 450583)) (node (lf 8523341855) (lf 134150351650836) (lf 8523341855) (lf 8523341855)) (lf 1990891) (lf 3293443)) (node (node (lf 3691323431) (lf 1071972719723921428) (lf 3691323431) (lf 3691323431)) (node (lf 1053955576194228362) (lf 103365099520036) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9150666052579047833768) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 846767998537875464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729159) (lf 134153170223166) (lf 729159) (lf 729159)) (lf 132507192107185)) (node (node (lf 44533509398541) (lf 109963242962996) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170917) (lf 127552744914956) (lf 12148170917) (lf 12148170917)) (lf 2056347) (lf 1693419988130267224)) (node (node (lf 221195) (lf 139652204838996) (lf 221195) (lf 221195)) (node (lf 125907571875973) (lf 1044928582776586282) (lf 125907571875973) (lf 125907571875973)) (lf 15638241445) (lf 3522833)) (node (node (lf 26940786647049) (lf 1071972720797663268) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 792724799251415078) (lf 121509793800333) (lf 121509793800333)) (lf 68727060930637) (lf 3293521)))) (node (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 11879653513) (lf 14161510480) (lf 11879653513) (lf 11879653513)) (node (lf 999912930287337614) (lf 1071960076816597034) (lf 999912930287337614) (lf 999912930287337614)) (lf 130307497500845)) (node (node (lf 1155085) (lf 7527172381168909221904) (lf 1155085) (lf 1155085)) (node (lf 4228177935) (lf 134149546344456) (lf 4228177935) (lf 4228177935)) (lf 2023575) (lf 66528305913909)) (node (node (lf 792721505079378060) (lf 136351656640566) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11437512784544503480342) (lf 103363623125006) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 794719) (lf 139105067245757)) (node (node (lf 105014032031887) (lf 950363984107126792) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259986953) (lf 1062957274937262148) (lf 57729259986953) (lf 57729259986953)) (lf 16577781927) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 15839420524) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 107763951239216) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 918828891447050372) (lf 113260301500446) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 1062937482385784844) (lf 132503030833321) (lf 132503030833321)) (lf 16711950553) (lf 139104664461525)) (node (node (lf 5704687637) (lf 139651667968076) (lf 5704687637) (lf 5704687637)) (node (lf 136351657132200) (lf 846774596413046804) (lf 136351657132200) (lf 136351657132200)) (lf 1013431976714764448) (lf 14093884494345342271550)) (node (node (lf 10773348927599370608644) (lf 116011094360078) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 972888033719779464) (lf 6494019616045590200356) (lf 972888033719779464) (lf 972888033719779464)) (lf 132506789388489) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 765699906710355976) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 130854501072976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913489)) (node (node (lf 927828394321764490) (lf 116559507521576) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133602945163411) (lf 8707655913298387664908) (lf 133602945163411) (lf 133602945163411)) (lf 1810643) (lf 16712130743)) (node (node (lf 10671546503) (lf 138552156323916) (lf 10671546503) (lf 10671546503)) (node (lf 139650796011678) (lf 103365100175396) (lf 139650796011678) (lf 139650796011678)) (lf 7852597349) (lf 3547567)) (node (node (lf 100066833784966) (lf 14161281104) (lf 100066833784966) (lf 100066833784966)) (node (lf 44535388872717) (lf 1098981674178215972) (lf 44535388872717) (lf 44535388872717)) (lf 7315742763) (lf 3375437))) (node (node (node (lf 900812293645844612) (lf 8264952072126085890064) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288686631) (lf 792708306576998408) (lf 3288686631) (lf 3288686631)) (node (lf 778311) (lf 129755526299716) (lf 778311) (lf 778311)) (lf 1085498367919587504)) (node (node (lf 10035389090457605750796) (lf 123157382692916) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99517816152213) (lf 738678309348737038) (lf 99517816152213) (lf 99517816152213)) (lf 6510321741) (lf 1121531563521933528)) (node (node (lf 156132396138508) (lf 139653010145376) (lf 156132396138508) (lf 156132396138508)) (node (lf 954875284611965060) (lf 103365905481776) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443547845) (lf 3424537)) (node (node (lf 97318121824421) (lf 116009617457190) (lf 97318121824421) (lf 97318121824421)) (node (lf 990904631520952460) (lf 1071960076548161574) (lf 990904631520952460) (lf 990904631520952460)) (lf 110016824881924623630630956) (lf 3473749)))) (node (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 134154580099188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412365) (lf 11409162282) (lf 53331750412365) (lf 53331750412365)) (lf 8855504637150434525356)) (node (node (lf 5167751181) (lf 8265069165716397735952) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567661928462) (lf 78074720927756) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 8120901717) (lf 112434676543674628493180980)) (node (node (lf 82814444134824463330082835) (lf 1671244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819292327) (lf 12617629710) (lf 12819292327) (lf 12819292327)) (lf 1843423) (lf 139104664395965)) (node (node (lf 8191210140077751713934) (lf 1071972718918615048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 134151156957264) (lf 57729796874249) (lf 57729796874249)) (lf 66528037642313) (lf 3326245))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 846753704886501384) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 129754184122416) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (node (lf 131953275011240) (lf 6493992581253686394892) (lf 131953275011240) (lf 131953275011240)) (lf 761931) (lf 9298276040563618382004)) (node (node (lf 98966046916740) (lf 112163608428616) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100905971885) (lf 1098981673104474132) (lf 139100905971885) (lf 139100905971885)) (lf 942181) (lf 1148555360443678942)) (node (node (lf 99517145063557) (lf 14161133582) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044953874296242312) (lf 846773497975144484) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 136905372803273) (lf 3547567))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 130304812916909) (lf 1098966279136378888) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330671253) (lf 15570796648) (lf 121510330671253) (lf 121510330671253)) (lf 62129722695729)) (node (node (lf 9346855575561) (lf 138549740404776) (lf 9346855575561) (lf 9346855575561)) (node (lf 133052988022930) (lf 103363488907276) (lf 133052988022930) (lf 133052988022930)) (lf 1827019) (lf 17114783927)) (node (node (lf 1261056275651919880) (lf 131955220676686) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11953940561512800755716) (lf 765703206855852070) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7315693637) (lf 3326217)) (node (node (lf 126456052375686) (lf 950357388916310052) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344237589254090412032012) (lf 11006509092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726059) (lf 3490125))) (node (node (node (lf 2885787659) (lf 116557896908816) (lf 2885787659) (lf 2885787659)) (node (lf 4228259879) (lf 103363220471816) (lf 4228259879) (lf 4228259879)) (node (lf 103367511432038938879508502) (lf 15838576720) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132506990739632)) (node (node (lf 88520417992845) (lf 139650057355316) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443220149) (lf 87970460336142) (lf 16443220149) (lf 16443220149)) (lf 8389369941) (lf 17114833147)) (node (node (lf 1279072873453092876) (lf 138555109113976) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1630279) (lf 1062946279820984368) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3375389)) (node (node (lf 11879653543) (lf 122608164356138) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097415308) (lf 1044926379995037734) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057873101) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 116011094655026) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 8707655929791062081578) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057823949)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 7449485327) (lf 7231979435594699227144) (lf 7449485327) (lf 7449485327)) (node (lf 1777815) (lf 134155988795496) (lf 1777815) (lf 1777815)) (lf 16577880243)) (node (node (lf 88520417976457) (lf 139650191573046) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702859460773) (lf 91268994875406) (lf 134702859460773) (lf 134702859460773)) (lf 15101305045) (lf 2072701)) (node (node (lf 10551960982613777399822) (lf 8855446073854818779212) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 12617777232) (lf 13490512007) (lf 13490512007)) (lf 16040927463) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 15704883371) (lf 1062965523690389572) (lf 15704883371) (lf 15704883371)) (node (lf 44535523123217) (lf 855787295105073200) (lf 44535523123217) (lf 44535523123217)) (lf 69826572574799)) (node (node (lf 95117487743109) (lf 100066161770526) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703081) (lf 765699906978791436) (lf 7583703081) (lf 7583703081)) (lf 8120901705) (lf 139104664576181)) (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 765699907515662356) (lf 105015642841255) (lf 105015642841255)) (lf 12986944728738600517712) (lf 1139548160517701820)) (node (node (lf 123156108132496) (lf 116011094343692) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147973) (lf 15973220462) (lf 128106595147973) (lf 128106595147973)) (lf 108807751456828358694338600) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 78074452492296) (lf 97318390292621) (lf 97318390292621)) (node (lf 942163) (lf 1062953978281427006) (lf 942163) (lf 942163)) (lf 1144046262788374734)) (node (node (lf 87420906365063) (lf 7527082322370501181480) (lf 87420906365063) (lf 87420906365063)) (node (lf 63225610002451) (lf 846767998806310924) (lf 63225610002451) (lf 63225610002451)) (lf 1007699) (lf 8523817079)) (node (node (lf 116560313360516) (lf 136352864600136) (lf 116560313360516) (lf 116560313360516)) (node (lf 4228309023) (lf 1062930883168305172) (lf 4228309023) (lf 4228309023)) (lf 1990885) (lf 3162371)) (node (node (lf 1026919682362613892) (lf 950367283447365652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980235) (lf 846774597486788644) (lf 13758980235) (lf 13758980235)) (lf 9150666052579048063144) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 7231862342004387381256) (lf 130304812884109) (lf 130304812884109)) (node (lf 9002984002601856041108) (lf 882809985938522174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13577312605488510795824)) (node (node (lf 44533509398543) (lf 100067638165556) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412501) (lf 104463000387596) (lf 64324987412501) (lf 64324987412501)) (lf 1728667) (lf 1693419988264583256)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 103365502828586) (lf 112713432342661) (lf 112713432342661)) (lf 15906709733) (lf 3375377)) (node (node (lf 26940786663433) (lf 116009483239460) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 846770199574429734) (lf 112713566560397) (lf 112713566560397)) (lf 15772246187) (lf 3490127)))) (node (node (node (node (lf 80273610948740) (lf 3490145) (lf 80273610948740) (lf 80273610948740)) (node (lf 11342749833) (lf 116011228954686) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717199) (lf 103365502173226) (lf 131405532717199) (lf 131405532717199)) (lf 132507057627309)) (node (node (lf 11476885643) (lf 136349106503696) (lf 11476885643) (lf 11476885643)) (node (lf 4228210703) (lf 107761266884616) (lf 4228210703) (lf 4228210703)) (lf 1827015) (lf 68727329415221)) (node (node (lf 6493974569610265067656) (lf 116560447045686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 792711605111881742) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 1711436586065690716)) (node (node (lf 88521357582479) (lf 950340894362599432) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 1062953976402378814) (lf 1646665) (lf 1646665)) (lf 16577847527) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1728592) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1062952877964492848) (lf 53331750395977) (lf 53331750395977)) (lf 8523735143)) (node (node (lf 918813498284261508) (lf 139648580960286) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695639569) (lf 882793497290637324) (lf 62125695639569) (lf 62125695639569)) (lf 14564368585) (lf 136905641205973)) (node (node (lf 5704425491) (lf 123158724870216) (lf 5704425491) (lf 5704425491)) (node (lf 16711606441) (lf 90169885884436) (lf 16711606441) (lf 16711606441)) (lf 123709890961569) (lf 14093884496544902529118)) (node (node (lf 10773132750418941878276) (lf 950340894765252622) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 128106595131529) (lf 747687703466000420) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915945) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 81372987424776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 13154877508) (lf 1728659) (lf 1728659)) (lf 62129856946281)) (node (node (lf 113810124955783) (lf 109962437656616) (lf 113810124955783) (lf 113810124955783)) (node (lf 1378164161628233746) (lf 8707628891700623392780) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 1007643) (lf 16712130803)) (node (node (lf 3691241495) (lf 123158993305676) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 747687708834709540) (lf 140200551833759) (lf 140200551833759)) (lf 133056612319460) (lf 3326211)) (node (node (lf 6912663591) (lf 1098994317488193556) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 1044938478649671716) (lf 1679437) (lf 1679437)) (lf 9150666052578913616040) (lf 3424585))) (node (node (node (lf 756683911430455428) (lf 86871082516496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709976289488486540) (lf 8560036922513145774088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974937) (lf 1062957271447371844) (lf 974937) (lf 974937)) (lf 132507192074417)) (node (node (lf 44533509398537) (lf 112162266251316) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170901) (lf 129751768203276) (lf 12148170901) (lf 12148170901)) (lf 9224371956932425629850) (lf 16712130793)) (node (node (lf 10671579283) (lf 131956428636256) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 1062942981286101034) (lf 125908377247941) (lf 125908377247941)) (lf 16443613413) (lf 3358995)) (node (node (lf 57727649128485) (lf 1098994318561935396) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 8560081975002093977638) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930605) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 15637815465) (lf 127557510332520) (lf 15637815465) (lf 15637815465)) (node (lf 1071978770998050958) (lf 12617859114) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104127393965)) (node (node (lf 3020038157) (lf 7600977371862391160848) (lf 3020038157) (lf 3020038157)) (node (lf 7449600039) (lf 720654015100207116) (lf 7449600039) (lf 7449600039)) (lf 9076798002143725928598) (lf 68727329300533)) (node (node (lf 792721505079378056) (lf 138550679928886) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12819292339) (lf 1044938477173276686) (lf 12819292339) (lf 12819292339)) (lf 778319) (lf 139105067180221)) (node (node (lf 105014031999119) (lf 950367282642059272) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874309) (lf 13154648132) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 15973638254) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 1044931877553176624) (lf 53331750395921) (lf 53331750395921)) (lf 132507192090831)) (node (node (lf 918828891648401540) (lf 116558836432926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 1071944681640542220) (lf 132503030833297) (lf 132503030833297)) (lf 16711885001) (lf 139104664461493)) (node (node (lf 5704687637) (lf 123159127523406) (lf 5704687637) (lf 5704687637)) (node (lf 16644489396) (lf 97866467393556) (lf 16644489396) (lf 16644489396)) (lf 123709958095008) (lf 115457101795695841518534718)) (node (node (lf 99517413531813) (lf 855762000096509966) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044945627757707400) (lf 846770199440212004) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132506789388457) (lf 3424567))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 792721504474628104) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 1540176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856913457)) (node (node (lf 927828394321764486) (lf 123156577386536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100067639189650) (lf 96766418878476) (lf 100067639189650) (lf 100067639189650)) (lf 1810635) (lf 17114783987)) (node (node (lf 12282224791) (lf 139651667968076) (lf 12282224791) (lf 12282224791)) (node (lf 17047216286) (lf 855774099891798052) (lf 17047216286) (lf 17047216286)) (lf 7047258181) (lf 3211529)) (node (node (lf 126456052383911) (lf 14966587472) (lf 126456052383911) (lf 126456052383911)) (node (lf 59928820162573) (lf 12617809956) (lf 59928820162573) (lf 59928820162573)) (lf 16040960235) (lf 3391821))) (node (node (node (lf 900812294115631238) (lf 100065222246416) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4228259883) (lf 8560081958509419560968) (lf 4228259883) (lf 4228259883)) (node (lf 974919) (lf 130855037943876) (lf 974919) (lf 974919)) (lf 1085498367919587504)) (node (node (lf 10035389090457605750792) (lf 131953475846196) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573477) (lf 765699907113009166) (lf 134702322573477) (lf 134702322573477)) (lf 8389402717) (lf 2056315)) (node (node (lf 1279072873453092876) (lf 136355548954736) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1026932878649892996) (lf 882802294725836848) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547813) (lf 3473689)) (node (node (lf 11342766245) (lf 1062965521677123622) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 12617826342) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 110016382146554406048989228) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 3020251147) (lf 1728700) (lf 3020251147) (lf 3020251147)) (node (lf 62127843434573) (lf 127554758180906) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007368015970476)) (node (node (lf 81000834017446539126980612) (lf 8855364976076177129488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 846758103201513484) (lf 1450033) (lf 1450033)) (lf 729173) (lf 139104933028083)) (node (node (lf 10134659219) (lf 1687630) (lf 10134659219) (lf 10134659219)) (node (lf 12819292311) (lf 107761669537806) (lf 12819292311) (lf 12819292311)) (lf 1827023) (lf 139104127525053)) (node (node (lf 123705863954577) (lf 1098994316682887176) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 1310800) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66528037642281) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 7231754255613330292744) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843385361) (lf 134152230699056) (lf 62127843385361) (lf 62127843385361)) (lf 140203773485263)) (node (node (lf 5301739535) (lf 138549069316126) (lf 5301739535) (lf 5301739535)) (node (lf 1080961228892078224) (lf 846766899294666764) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1007709) (lf 9150688575524852891828)) (node (node (lf 116558232961156) (lf 113263120072776) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685050028) (lf 12617678868) (lf 12685050028) (lf 12685050028)) (lf 942187) (lf 1148555360443547838)) (node (node (lf 125906229502117) (lf 950349691261059092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 792723699739787300) (lf 1663051) (lf 1663051)) (lf 136905372803241) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 10738532360) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 1071986466303623276) (lf 134704470204565) (lf 134704470204565)) (lf 62129722499121)) (node (node (lf 26939175854093) (lf 139649252048936) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053122240658) (lf 1044938477039058956) (lf 133053122240658) (lf 133053122240658)) (lf 2056415) (lf 16577781943)) (node (node (lf 153937533648916) (lf 136353267253326) (lf 153937533648916) (lf 153937533648916)) (node (lf 11953940565910847266820) (lf 792724804620124198) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7315693605) (lf 3195149)) (node (node (lf 1384489) (lf 116011094540324) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 127554355527716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846282987) (lf 3359055))) (node (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (node (lf 3288653839) (lf 1044938476770623496) (lf 3288653839) (lf 3288653839)) (node (lf 1777875) (lf 15972810832) (lf 1777875) (lf 1777875)) (lf 7852679219)) (node (node (lf 97316511015053) (lf 7527172400960118521908) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148056213) (lf 10738581518) (lf 12148056213) (lf 12148056213)) (lf 761941) (lf 16980599027)) (node (node (lf 156136825323532) (lf 139654620758136) (lf 156136825323532) (lf 156136825323532)) (node (lf 5302198343) (lf 1098975076840013872) (lf 5302198343) (lf 5302198343)) (lf 7449944167) (lf 3391773)) (node (node (lf 97318121824393) (lf 14161362986) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 11140726822) (lf 1695823) (lf 1695823)) (lf 132507057873069) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p25429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc26fac4ff026605246b94dcd9b9a1b9264ecc9d030937ce36e8ddb8a42376a6f8c4451bdf1a4422c4d918a0a12ac3488d9090c3136c26988609bdb147429b47f188b21fc43fb885910222124432885d0dca1cbc32787089bd732ec4244d658a2a128c27b8d649bd311141ad84548f6b218c3da4de790921b9a6f2cd8d108d1fee43187fb08f9378e36b86db0a9d378628e84b30a61377e43487e5907a1f926eec1330d2235ca6edc6fd0e7d376602e81629baf1ae428787249bab04cc0af4d878a360d2c6c34c8f868e323a6c7c7311b1e14aa6e9c4a70b3a1baa6c0c519069a36026e8c0cb1961373e2c685c89b9b11dc1d14dcb826205e26e4c05d02b9371e2b681c29b0f1be46c38c8e9b8b128421e852888cb143c2324dc389f2360a699c44b1a6537066c18149102606143c9c7bd0f2536fe28485329b7b13b43924dbb909a1eda6dcc4f9094a360c0af8db7901636d642687749b671b4c367854e9b0f326c6c34db18e0a1c0c2a74daf805e04f400680b49b5b1134381868a9b570a4c6184da9819610526d3c44b0a1a11926d2c44b08c9368e1b184609b43112c2304d9f9022203a3d3c5d70cd61e9a6cec12305ad366e0bc8d998efe1dca6cbc169029235640c24ca19942057a6cac15500f30e1c24b407780ee000c03c4d938a161c926b1c5b31ac534662c385671a311ac619683508d471a8c358854e9b2304cc6b4c4451ad135be31a86390a9d1e2628c878890c3055c0cd47898a56201c431878910c235ba6b9c49f088a35ca3dcc7bd0f7135d66ba87f09b1f201c6c6c86310c1362e06e81769b13144430587269b0f1464366834b0e6136162de867a9b0712942954d818c521cca6b5c51d1ad535fe1c183ba9afb2ddc3864d7b90b2215a6bcc85b0fe611621d2c3a51aef1fc43e6c8590f991fce42687f29aeb21644324d7388b2057c6b8c7f110b21dca6b7c18508f61cc26b6c7f110b21e2a6b5c4b50a6935a622c87f3109a1e040bc4d678b0e1cf26b2c70d0a562dde5bb88569ac71b4429085a90a9e1c1431a873c9ac3112c3578cbd0a9d1aa634f86a90a9d1e4640887908eff21643bf45358a1614d26afc6e71abb203c408884e9ab71484368873e9ab305e43c488630ef9188e28e86229aaf00940d94d558a1a0d8c2314d53879632aa2cbc08519c116562cb8595092d35462f186429a9f1b7439f4cbf8b2e32fa6a6c5491a9701240ec4d49805e02d26a3c84f0ef320443bc4d45810a02b26a1c77b0f2935062b385c68f4f159c30e425381fe02b2115c5dd010a094c11547978f4e1e5a05bc08f09dd02ce0598005016d34fe25b84969a7b17741134d3b8aea1aea69cc5d704e134de2c682011a05333e2418485199d34d62c386429a67141c2324d31811608a2697c3d906c134b62778a6707ce02d2695c00301a11f1e40287c69a530fa41f884ee9a4f0e141dd4d258246348e017813c9a4317542fc4d1f848e08aa412c64f10493476229835e9a3712bc24b4d198cd6172265fc05503b5210e01b8cbe8ea31d444214d178bae186a3afc8550ebd34562a686428e8f1d1c0004d13832e0342688c5e509dd343e1f7837a9a1b158422983609a1700d418281c89a1312bc23247ab87d60f94277477b90a61eaa3aac7550ef5341e27483f8904b174c2bf85f50a82209442988148e471c8c26c872a9083161c2e448338b0e171a34ec3610d3a1f163e288331081341601882610381340e02781d88f4f21543d3482d8ea220b23cfc8530f3d340601c8579038d33fe2ad801f07b20d8434c85f8903715043a8881a99fb16441c64cfb8c3233e62ec85db09dd33de34186ba87fb07d467b81c50a8615141fe4cf7800600140ec854904511ebe2ee82288593046c164474b8e961eba67ac0390af20dda679c03919e315e41bc47a190a61e821fec1d9001208a21fbc3fd09ae0fda677c3c707f133b64158763900a1d8a3e1c8450f8533ae01c8579038933a64148799908a1e62673c55f004206d2672c5e7012208aa671c68305b933862f1822899bf1e8442988248c47141c25685328c3f187c2a2862299bb1d9c66dc8630f1133662c385c499af15ac2e240d78ae21c8206ac0d50012035a66ac54f0c761872669c08b19a317741164ccf8a3a1cf427484128fa320f43e845cf8a3a12cc29945cd8b9e150c2e64ccd8a3a112c256849694d307a40f08a689997147425a8534995f14746574cad8a3e32b2664c085048e02b2663c3ad074e125a662c5e30c89330e2f28228998332640ce8171001d0ef61c2838703b90ede1de8483076d32fe22f857506f532f62f085df09dd32ee42c87f0997313fc22b8177196f1fcc4268780996b1dfc5bbc85910110f761e083dc96b32d641048b768fcf2a8c1048aa88ea71d4c3f34cb38966147465584d70a6132c628f8383195f0f0c20a4cad87061062655c3830a3a1052654c51d0a1214c2653c3c307e5329634482dc8c93178c11646478c9215243234ca382c632863c488630ee1327e36e8356993b1cc464dc791102221aa64cc15102de067264bc6010c26153a64ac4ab0dcd12ee32a865118b111ae222846b09761162649c515093213cc2954c91833605bc09e4c8f829e0612646c4f5086e0f72560c4f50a2a10dc293c4a50a4d299e041808709dd28fe533801d002e28fa533cac10026299a645c02f015d) (q (ReplayFast.packedGroup 6 0x32ec40482f0901f13ec1ad880f08ad3b1620286630ea71d4c41f4ec382a2003a760c6c71d7f1be43984ebd9c361c3275dc5ed0ccd3ae616881289d6f15d41bb4eb5812a3ace05c81109d630f0c2094de78a1637b2361c62b08151af636185470d7935ce24f869109fa11646b98cbb08f6379a757c4b50a711e5e0d9879705613ab61e084069d5705440944d779aee0e82754ccbd0c89388e71181629d4f0d140ce4ea59a860b323c8ce610f2221ac751c6290e693a8636e873e9d3f0e543fd4e9d8c9e101271acdb50ffe12ac71a8dd49d3712ac0998def1d3335c40ae4e959d2a1b92744c507095a14c2734c6c70df239a2721c7ff1c863a241ac868d08d13a5e01c857903913a5623b839e9d1316743764e438f9e1ffc2ce839f08ee1baa71fc6fd0e7938861e084049b971dfc40c4dc59b42369409d83769b7300dc1bb4d97878610526cac62906921cd26b0c56b06e5355e014802d08c534be0ac8cd58096125a660c6b31b4132e61b78da099231a34095846694d3054c0074863883e17b43eac3db080a1f7c3ea48598d42358242ac5171d11214e2eb8cd4909b38fc721484b8a2a36e228dc51b1b2d1a762b0869c908b148c660483d888a32e2413c5231921208e3668e20903314146e548178a2a371240ac5651aad20462918d94900b1574697480383ce29a20c3c51b030d14b628a852c88b7111422d44078a2e101a22cc44508b1115622284548e63146439841838a36060a0c4c51b03111cce28c87328e5f146439747378a321cda206c5170819102e28b840a880b145c20244098a2e10223a7c8110e9d1e1640887848fa720443e94749908a1d223acc8450eb11f0642a87c09003215441347db907a1f6a3b5c83d0ed51ffe426884a8edf21643b747d790b21f5a08ec86302391eee3dd88228f931eec3e44381900a0e023f6c8050fd91d6e402875a8ffb214c3fe474790a61d1a2a0c8170a811ff640a85408f9720642a044d1900613423b7c80109a111f63fe847c8e9f1ffc23e43818f960e0208ec76f023900063a780008e931d240004529829e061628d818486371294178c5150a5104961788683024a0c6c16d4da3895e14346d147358a321cd264ac6c919290da628783689acf14846b345358a4214d2686c0231a191a2e226868a8253113c09445338a3a14ca234c44b08d1118e225846288cf112c23344158a3e105229cc51d0a71105e28f84168827147c20944198a3e10623a2c5210e891cf6290873c8e8314843a041998a4606620cdc52303351cfe290873e8e8714843a14e93896636fa748c6fd1ab536b636b8dac87fb09141fe4e8f896632a264cc52319313a3604a80f8833b148c0ce4e8b870a125a744c183099a101a743c00b0285149e0a684a50a2a058c6db85269d0b0f0c1fc4e83896e3a062de86f49cff015c0b04e7d829a0c521b4c44b0d6a0da26b3c6db1acd39ee35a86a51add39e637e8d4e9cef17ec6f1472b8c0a1adc3954e758a3e0e0c24b4e738692363a738c3ab092d28162298a049af31a646bc4dbf8a3a36fa708c5151c2138c634c8e309b0f05a46c347dd90ba20443ee4d79888a14146bc4d838fee21723e6c37f07ba0e843e687d69af31c3409b8d78901f35dc1cf47758a2a360c407880b1022213442787751ca1370e28a8dc29cdf12ac3488def1bd737ac3744def895614146f74e51895601842d18e509c631414718452b8a2a14aa736c169191d39ae6cd815a9cd30d3464e4e67895601842d181631a8e1baa732c3c30a120fca6fbc6c70df214143498df70e19398e17d83329cc3146c0a481849cbf10ec3344e5d8256056a72dc12b1b49396638086ff0a9d1f3e42687ce9caf36dc0ad4e4f8a9e1aa436786f48f7b181472747878f7a1e1a72ac50b0a61394e28585369ca338d40b14e4f8bf6153a726c50b1bc1392e17d833e9c931a9c35b8d6e8f5b21143d64e479aba1baa3c4c78908e239162378c9c8a6f14740cf85369c87148431e873d0e821b741a84da98a460e0c6d44e418d921baa6a7c523069e353a71fc5230c7a032c39e8491083138f6054800e88af111422b4e3b813205ea298c51d0a6138e627f8e37826635ca71ac47b0dd51ede3c6884d0f6e382a719c7df0ecd119625884649ad313fc6b44e31826e35a2717c35b073d1d3600088050e9938b627c81691b83146c6e04e2b8ace153a714c14902bd389e02d81629c4b04ac0bc4c8f8a36323a711c3a30fa21dda3fbc8110fed1db63de876c8fbf218c3ef4165804e02b20adc16508e2056a710c3491c15387e6c688349c3b1bd46d68d629c37133c25f817888cb112c2324e19888a127409b869509fe11626d1c44b1b45385e04c842101e935562258d54907720f441d4e158a22182c3904e138da616a437a4e11829a36e2707c5110e4111862cf86ea86d30da42304d098896143c35c8d0888cb1aac2324dd5893e3752706c5110e4d1e963de87a49c17073418a4e09829a0c4c0f581629c0f04cc0bc4df78dce215e6fb88569c0b14140988dcb1b32057a64ec519193937e62558df89c0712ac282844502661a4422c8e019bd61b9a6f7c445026637ba6ffc13b0272003a6fec6931ac937ee28787289abf0f0c2774c938946324c34a8d5e9b1f145427b86f91b1d1fc627e87f09bf3057c6a386e69bef216442447f18df21b1c222849d0d22) (ReplayFast.packedGroup 6 0x20405750438d1a368a820c085015d40fe252843d00ba14b46db8ee8a07b20842d2503b806a11a281cc0350072118a81bc5450c8940d60ee86db0b261d12819c73f20570d147164df98ffe36d48154d55895e368c6aa868d025637e2818c4af1afd40be26284069e7b3cf43c5415f8956057a6a3c4ab1a8d40ae255902b192940b62658404a057396c0af4df98d9237e2813cda1204e3692814cda51b42048c813c0370279379637c86e71bca1cba812c003015d326664c9025033a2114275838b082940962498155082a408e1e5800ea043106420b849309d6067280fc4af1aa9407625783baa03715242e25019805e00cc23150178452339468850159bc61d0a7e8c0311fa1404e04080d2a0231294295500f8b4a400e3dd879c9dbb400c76e500d89d20fca805c08b0c9140261f984e91c29357664a8d5d1b8503261c580c908293f5e0368fd6a00f1b346c74ecd89e63b32802cf8106b93aae0b78eaaa007183433e4529868e14a2800c5110c2e1c9a7ffc5a500c61d6c4104ffd9012370a7fdc16f09dd3fe60428ff7804e02ba7fac3c108113fce1358ff184e63fbe042822c9fdb12ac78d4e01895604c434a84ff1c013fae30687269d9702ec15480f49d8705547614e9d88620f0474e8eca8a5304cc24f81690a511d3e3a786ea9fd304c45954fe7890a1cfa7f2c5091bd939be3648e6e9fc701b425983ba9bd712746f584589c6f13fc0a68e369fc305a47304e03895601747744ca18d8e380a294c14f194214a27efc7050e893f763cc87609fb717cc3874fd984d2334c1394fd78b820eda457c8af1fb23f5c6014fd9846208f45664fd7846e2b4a457cbbd115e2eda7eac231047e304a743c239185d22be1198abe914f000c74346e9806a11ae2bb81c888b70d344534395868e0d244574391888a0e443f787f919761fec3aa884902c20e543744393829232847304391888a11ac22d839302c21dc43aa87fb10a20e421c9c39307361fec42386e88b13162c2c484969d9313ec1f08ec908b13ebe2b48fae9fa7319462182e517ad3f462b9826503913f3e0a6815e9f9b0d6c22b4e018d8e38027e5c4ab0ffe36d4375847b02bd3f2600282289eef0d6c7bb4f91810a3e423dcc7b910d937e60a68df89f8f2a5c52180e915f13f16220831a9f3f3e7c1d94fc38d6e1c8a7e0c13102bd3c56726850b0c163c546c44fbf8c16329a7cac14902d23e543c68fbd9b6a37527ddc05b02b5051e288860b07e505060a3800702813d267a4840a9cd305240b48e688f230d343c84ef5800a01c26c5c14902d2127c09984ff1dea11643f787f919b61e1c6c581829f73126c7654fb78a163b627dac13110953ece01880ac9f63022c0074faf8ace1c8a6b9c1331ae53eb63fe87be9f5704cc7084fa98266212a7d3c169191e336c4038dc29f4b135c2984fa3810a08a27d0c7b50ee13e7e016837a9f3b03040c14f9b8c7a104a739c6cd1ce53e662cd86689f2f161c6d84d4780ba16746a34f95869a39827c9c03103913e462a282289f1f15bc7c6c5d70a9d3e2e3e587c706b93e262cf86ec9f0f02f40c14f85838a000c0ec4f8380b6149a7c0c7c90f393dfe61a845316653df6320863f0a9d3dee2b883769ef31b24374418582d206127bbc4fb07ba3b2422a484f9bd611523a7c74f109d3d1e7a381829eeb15d41b94f738b820eea7b8cf65196a14aa7b7c08101593db624883ba9ed70e0c2094f6990123af63bf8d7b1d793d9e26583e09ecb05a40bc4e778c0a39da7b1c60b0cf93d8601983749ebf00cc7aec57506f13b1e1bf8e20885f13cc24c842f06b63b1a7adc0c9001d3b3676684589eb30de42b883f89eaf013c0ee4f55817e101a7a9c6fd1ea31b4439e4ebf8d9a3afa7a7c5bb0a9d3b863e787ff1dc11b0e1bf86c29e9b15e41bd4f4b8c4a1d0a7a4c7e510193d1e23c84069e8b10747104f438b361b927a0c4b30a713cfe1ac868d1b413cf63bf81769e5305240b48f289e7705346ea4f39869e066a1d2c35b09f60e9422b4e019c02116279bc68d08b13cd601983769e6714640a686cd0e9e21ac3974f31880a377c39748559b6a2152797c08101613bd674c8458874312a4346846906b23bd41d041d383a61b7c2cc4f2d805a01c2795c6dd069e1d12794c0bb03053bf677e8dd49e4f170c2dd83769e4b01140384f2380e23c86005813c9e3f1f943c74079809a01e278ec6f90e5d3c6e0af8f1988f61b9a78bc02d004e0fda78ac4e907f23c4e1f9803306f13c4601780ac9e1f35c40ad4f0d878a153a784c7df1b1a3c22785c3c507e50b4e36c82d30d153c262028f0789961cba782c3c90c6e104a6fbc4ab1bed3c0e37c8f018d8e1cba1c8c3910dc9351e7748d471c813bfe006813c9dfb1d544364efb804e0fd275cc1531d713be60458ce090ab1e343f188549def3ba46a38c949deb11e40b14ef388f20e82778c6c70e613bbe31887349cb71a3472d4eed997a103c1e64eeb87061052774c14d02c53b9e3638d8e9dcb0dfc2034ee3805a0dd2770c6911b9b16746e64edf855203da76ec2b900da170408c8117076e00cc76dc081016929a60ac8a689db312d42984ed7890614c276ac14902d2060a769c6f90e111c5e38b84ee9da313e42958169100e336c0c14ecf80da12dc2e18d7e9d9b32ec404852a9d970d6c22b83db1d931f6c3fa4ec788ae))) (q (q (ReplayFast.packedGroup 6 0x1f942685155806216128a9c08122a301140684f4d80723d328a7c2ff229b00d40e3514b806a3d6a8a4c08101a1451e09182dca28b1b7c36c8c96a28707540eb80530b2945062568d331d6e3d3a89fc8471b1a365225ec09104590f8e1c38d1a87bf0f7c25e83e298f3167463c4df1893a37c230cc5710bb6186289ec573038d44ee0308a84a2731b1c0a48e66a26f011403743278aee095c87142df864e0b7a89ac24701613e1e0a48f86a2671b743a14481890213ba35dc6830d751d162428744a2630f0420e863120fa1cd2897c38707754136257904ca25b1a4c78d504b883a412a895c057076d3d6e2b981c88163021405840c5818a3d6a6e0c6c7069a37022c2c577038d15061888315059e16142a051298dfa1c9a893c26b0e023fc2892c51f0706346a81ec6c71ccd0e061c0903c8bff17fc2a74ed38d2217cc7695123883a257278dc4a30a56202c3ff8db51e3544861c190f0a2030e0c88347099af632ec280849d0d22115438491008d7715dc35d470987a21c226e0cdc10e61447e2bb8728a23b1a4c386511b887218ac88c87531d7544663158ff4a22f000c00280d098f712cc6bf4c6f98f62d1c2298c6e9ecf3d9c3874837906a20dc6c687d70e623d9e25f8f66a22b1b7c1c48ccc90af1b9442b8708a22716ac2db8db0a2231b24363891891f723ec349869111e523ee47d869512d5443e290844b0a1e1bf4533510d8142029c007510b95e60b9456c51098a8a15242e5510787760ed4882c56b06f5440e022802700e5227621c8435083e2272880c44509f61dba3a5cff50ea619a22a0c74b0a8143fe218859d074943f6363862721f71cd487ccddf1fe943de2f6859d08620f041bf8ec4a1eb14646c687fb098e3bc284dc5330906121c20a84eb03313f3627d8fcc9f83090c84d4de58d8e379271dc5031c753e260a68fc09def12ac77b4f7989563e22046c4d701190e9624d83a4901f126c4074f6589563de26cac6cd1b293a1e1188e8688b7116c39683949c8312ac7204ee989563ba2224c4f91ec90476224811c9a83161c6a05075810a41d282ac02b20a941c604582249e73055c79c5023849234f2402c01f10091fc628c87f09e9f12b47a746e986161ba21b4c4af06d137762828ddc9ee3189c81687329b0704dc6c14eed8832105c1c590228db71b6c36b8db11ade1d0268dc44b1a351016211837f080902360468eec8fab0f043ea4863878214044314e319c62133c6bc4edf80ba3b7a6c1c4f309323dc25f7c6ad0e452ec64328d7b0e1129de25685071b411c2e6c1870a94df082c0e24a618172015c087480394c229dc4018bb103da29ba5e0d071181d29de5308a771782078c5f750f3841a439268fc0851a3d324e3638c92a1e303141e58414a1df423430c85d90e793a761bf850309520d6c0998457101e1fbc3ef8e9c9d7710e475d50ed8c4a166c33a4f4f8a0e118a388c5af1e9d1c2e38584bf0e211e260b487889ddf1e4c4368eee9b8312fc2678dc0a1d70de41f94d0f806615c46874907872a241a7c2c58d03ea15b47c250e9844a089c00290e89a87350c1675069806241a2874c5450389439e0428224a1cb15b4871c031038943860248110a1bf16340eb50dd8cfe0b3a86dc58d063a075a86bc56d21ad43663af809ea1af084c865c02b0389081e10390caa1ab018c869c75b0f3543462a4861ca19f22dc1ad88b0a19b19fc08d82cca197163402481da9d4b19fc08d8ea50369430e00e81b493a7430c4e950c9930218c44b050c78b26075a862c04f03a9430e2908523218322ac1a6892aa17f174c2fb50bd8092075285dc049217316340ec50b78a3a42d64ec8523034542ce28e852303491e2637c8788a16307fc024859303b142be02081d0a15b15fc2d250ab8a3e148433586468c07180c2a750a78bc6429a854c16909f205da853c5930c9542962c98d02a147022c02780d8a14312dc03a509f802e06ca84ec5dd049234c284dc55f212a426667485f6a12f15fc2ac900f212b00740d950938f921d72848c6310e65423e01380fb208942362eb8618a11712c428786ab1b41422631d83890825421e1d7856b005a0de2842c5670ade1bd2841c4a108460bc2412c5531049420615b86769e1312841bf84230c6214b47848806a0ff013c81a507d90d221ac3f28d9f080a11b4178507b95a62ef41218c2e9fe33fc41135079805a15ac1d78376a0ef17742b9824f0c3941d61268031016929ae287851106f5298e2b885750e45298653181ef03d207cc5304a6394c607c40f28a6a975741d46194a639756298a83acbd7047a2b92695cd2b015d41ce00380aea0cf419c5eb5071979a08dc56e5063a0e2418c5668239157d418e11d9062a0e32b845e88237182541be11d8c52a0db000c005813e9a8319ac6a0506b805641a62b981c49fdf178c7f748138eda204a07cc09901f1419e5728237182d41962bb81c290f7027404b887aa0c7090c5db50618062070206bc50f0d6a035c6d0505f8ee61dfc0ba505d996a05ea5a6c2e51699416e5e28ac504822f8282cc5e3044d415e1518b80975707ac5d54e478946167c723852aa0ab082c0e04f578ae6070a260c02f028905fe2c98f5682eb05d4260817ea0a7128c29550518a1e181435a8720a09f102425e82f0a09b17046bf504b89ea0bc2824c0cf019a003a823c033208b) (ReplayFast.packedGroup 6 0x10ec4058fcb1c853e6e65885c49e6f16941ae8edf8f82207a6e6c05d1b993b7605d8ede9d6b0f0c7b54ea1900e0c6a73dc78f19b61f94403904e9cc30f0c7cd4e4987121062548ca9117b6078c5fe4e15884a46c206cc3c701b1382e01b83b49b8313d48984a67996a112249cc4352245244e3648e0a918b1bf46c4484b8dfa46dc724873c869723147f289230696370a294c13308b10d2e4058db5069612ac0a489210266057402b8a66869714a41a5884b1f7a23d2425c1491b863ed44038dc111f90d2e46289390d72368c48d89230a5238b41a584f906564692294c84b1d42244c2948964922739844258ea11b862024405877f0ffe36d470a89130b3a390448781330891244e4898f3b12cd38566e18809197613e449c884b0dfa12ac4628e7b1c2a04cc79b4ea192721b7481989229097248c49c884b1cc114a629489109cf725947d3890e94cf04cc27f814902d2201c4048cdb0efe060c75a8176918b23146f38938909b1bf442648c5918a248c6e191af100d298653380b4918b2314255814902d239ec81e8ea1129e2594099835b1f9a20f43f787f9012a027466d875511c2060c0ae82b314c13a8625581690292370c4038cdb030602e44058db510121dfc7508edca07b248c0b481491b86201c66d81830172202c6da88090efe3ed449c84ab1dba23a4716834520793b760a4815d00ae3b7281ec6b90a1e1bf40958fe71b49212e6e1880b0292212c09591cf23b939ee4628e7b124605240b48dc3100e202466d877f030602e448d806d1d423b768548095021e0acc470809d12393a8609989209cf7248c7de814902d224e46e188071012336c3bf8183123623a403680b91a1204ac8548095022123160a488c51cc20e3c89c85031cf6235c81e89749cf738b43ba834d11bd398649c8fbd123623a4730812b0266399e68489209cc3052442589229c4704cc21748c592721bf47de88c51c4639ec7304e2389560524750859d1dba235c4a78e6700c210c423b8e229dbb13e48d24ea19d4225ba73dce7b23bd3a8637e8ea11c5923167de89391dba23148d689229f7b05247da8922918b248c0a48dc310161ffc48d88c50256212a462c4af0a1e34246d2916511893b7649c86fd1dba39867308ea1868a3a848ef4e61829205a47308e2d0f1a3ef44b24edd829224e476e896f128a212c7da812b1a1223da76ec9390dfa1b8c82891db23be39ec1708edca3bf1b8c19c4e7b8dfa414436e873f0e7a0d1471688f51cf60b4c6b751dba3b6250a8eec6fd124a248c82891db9c5a0d1436d51d99b4a11a42578cf48db71b6c39f51af9b1a46ba8d8c2a3236113ce27981350d2a3c6a8ebc3c3019124f621d8435127947562b8837aa273255c49e913911a10d2e1a5892a9b8336346e051d384722d9a8e8c035028906c62af81b0a0671bf481951cf8876129c2878e428a5b10ec29651cd8906105272fc59d1cbd472e01a81c0a3930a2c5b951c794be2d6c0f18b609c4b38946d251c58d7234ca8e1c535090a376a8e0c68d1a6546fe195817ea37b05a40988392a37709fc5b051b9817232c27b1ca6306f53b7619d82b90b823d8c76e4dfb8d7237ea8dbc6fd1c2946d630782b704e546ce1a681869c17053c1a38e0a991f15c42b78da08f6f053c1a387b7191d46c61bf80c10ea53776017813e927324e44944d999b3238a242bc6f90d8e215a49cc9390292377431189209273248c49c8928a35f370449551ad82923ea44904ff5883a03047fa49398946455c4058db510121dfc4038cdb09ee24e28d5c68d08cd24e60b48939012a05ea759c59d0b46236249cc1690292058c0c180571d6524c62a4861a925b24b421d8423127124b64968429126146a67608d751be1367e6cf9082994705246518182a34f0d8c1fa51a58eea23328d1c045001d46863488e949eb33d641fa519f8a0602740bd4ced99da17da1b7c36f08d146762ac81b49f9704ac7e5453d859e14f40da519b81aa2bfa3a9c62b0ea546660368118a32f013c068445586b611547634f67a03202ba01dc36b1aae406481c803a999f333c31e84d709b2104c248873c8fb717b42828099087205ec3c187870fb6217c7b351958dee1c3a763c41b1d8d464e25191569be313f46f8519181560fda8c7c0ab023146361078d04a2af13dc29547538cd21d4c2054f1988e23c6269dc4631a7636921edc5010e1e132c1ed4dd39702297c0f68b5a8ddb167425387ff0dda11dc6e94e9588623a52723c6c71c8d3ab620e8eac86970d2c4814455a2ae11528c5c35b08a946263b687f89d2b13ec1ad859d1d2945fe1e0917e88ab127427d845494f32b5c53c80dd16211b7e36f8e8a8163093405851878ae20dca74ac4a71d29461637e83510e7d460e1aa8b90a3031adc353854e909f12744274e2f886238ba74ac4550fea32ec3e888491d290f362f383cca2ff1084203517d8b3a3902699c4ad1a6545ee23b8e20a2f312cc1c183b4a2ef06dc19c5175895a40648a051599cb245627cfc38309663e7c63d4f3f8ebe1d5a376c7ff0f9e1bb479f839e999f18f46678530a2e735bc39e51718dba1cf28b7c05d148145b62e08676a2d708c45eb51698df224aa8b3c5670b8945963468f78a2c71a443865161869a3b028afc06d0225457637e8feaa2b7107c0609118a2b31c9c39286a5192d455e3f287f489a3)) (q (ReplayFast.packedGroup 6 0x19742d25055802a08bc9418b510bd62dbc55a803116ce49bc5b8855b1a3a0e6c1088b6c95ef4a0c5a885eb045e00ac82a8b6f16c62ad45b3929103f22d7413f8af7252703ec7b75291845e00ac942c2f9038141569418b51045e00ac2f5905504164a14947c2f924e54a160849284a51b085415d528b808e01ba944c071250f00240565285966a02b26e7c2011b9d437608d90dc84a70204129528384722dca940c22f20ca15dc7c9928104122dba940c209156949ce9398aaaa3a7474c5c5527f842a0cea537c02b14dd49f60168f7aa4f72dcc11b8b5aa4f32d9c11b8b54a4ef15343605275860208247ab5273971608ec5b35271845e02ca937c30708d52dbe5b7824104762d8a5b7cb6f04662df255acaa9156a08d45534cdf8442157c66f92169bf305346fc526d89663e947b54f819f02205292fd25f1f9940ee01c903aa4d7017421380f0a4d33b0c24b526786fe109c2054e1d8da238723d2c7a50fd10b4e37f82d29fb714147ed4f07a10618c440387df1b1a3c1c20252658266115a931c50f08961194355908b0e4200dc3d58f7aa4c3068c1a5525f8fde1f7c76347dd8fba1c3a896c505026244b2294c4ff0a514976267817aa4b71acc8ca5259804e01c492bc009015d05de27f813302ed49562e191e29cbb109c77243a19cba0e82929cdff1b49494628784eea49f0e3c1ad843315623d845c94f77894e1a447bb524d817646ca925c4d5092d492604b817aa48f15ac37a52458a86161c36086f4a48712dc73a51e3896e0eea8a6c57722990bd617a8d9ca07b155c8f14fd5842e1722548cfd5175e07ac5484fd5835607c45484a3f803228fa6c0cc63182e0a345fb4185869a360464d8184853b0a9c315829c9f8722bc13488e09caf395c2954753817e1d4a5dac88f055225da498caa901ba295a47dc23b176923e62a189308d3323ec4be89690d3223e265ec497197a40f269fd1eb20b21cf22e3c5c90b8e1b5469f44bb9f8612ec628864f18a53f0e62a8c5b0cb6317a743c10b01fe06625e8cbd11faa3a1c6014bd1977a2f4411a8bb6826f127c0b481370725371e1068dc68c0b18147e152418c6e3daa91fc25520a942560148215020644da73bc55f04864252395c6fd0a1647b4393872b0d4e39dc8b94e218fbe363471084770e5d363e2528d8ea34b14148d2523d8052051291dce770cda38fa91cc60d23cd3b9e2518ee6a46f01540ec4e7f825639fa91acc6117ae459611c8c169e2b182c28587270e463c5427491648c0f181c2a74f0f8a0e355c8a04135826a3c3a6a1c6d10e8514ee29d853f1a8606d2919c58d1a0548c62b58378a45f0f4c1cc835ca45b08bc30e47c588a634743e2869aa4571944221c40108852f5611782248f5b121c1918bd48a7b1e8c3cc87ad0a7932fe2a485c89883183c1fb4bd5997e076c0298496978f0ba46734b3d875e487259ac009000a01ca596cb35165a2f541738bc6966b310459a82e51679310617482e3188148a60708aa8a44f0024002806ea44b194485f4b45804200945a242cd8cfe0b32911d047211e0ed2910c4ed0339487e0cf8f40a43b15ac2e54dd98952376290dc045202548660b781989e1f3c3c7e652178472348290ac4530d3b19fc34e521396560b8c5c1521197ae2cfc1718c42a41f2a141cd8c4ea41b002c00680d2a1fb107c87e4173824205ca3dbc6c90f6d0c6e3bf88090635482e2518ed0a413067c2e748139582204c07a5093a1260d7289ed13d04de0702903c02b240b15b40e347178e3e1c5a901c68305b14536185914ca40300fc00980dd00c547fe2a98581073a196c2d251fd842a01ba8fdc08b045941ee3c38174a06b00140694abfa0f62afa1d1c47108f20e8a4ebd03520fe05540ce403b895e00ea4eac9d513ae13ba8fcc7df1b1a1cda8fbc4fd2205470609591c0a26336343ef863122621cba8fac413082e0e2c06851f3860216128f8c07b013d47be02481f900e941ee8f7907b047a2b828f7c243047e2b4a55fcbd1157e41ea8f6c6fd1b2547ae2f28226a3d304c428d51e7867a2fba70bc3c1084202fc2048e331c2d377e28786fd0e411dbe090813c88e7112c22686c0880711cc201876e8e6f102c20484771e0d186636e822d0bca1cf20c4c0cb0c32067c26b84db082a124c0cc41878312061c23c847b099a133c2068ddf0e6d4796009855307b2478e1cd835ca3c3093c7ad51dd83ee07527dec0db1f7a250c21f896e953f04dc54f51db8bba34c288cc4f90a55440e099851a9cf71e3c73d87e508da102a65cc6af096232e284dc41f223118660cf909a811b13ac04643e587ca18627e6c49b1f99179e07d9102897b179c25e439189520e42770c49b1dc11f3620d87cc9d3b107c74e51cf8b5a1bd22f4c3c50bd146c617b86830d81465e0459196957f090455f436f88d60dbc0e44b0f8df21c3a54dca9b01d22c3a8d7c44f089a0b6a7b8c4771ee146b61c484149f0711047c151a58bde1c3a8cac4b11b4d45ee2de83b68a4f018429351658aea0fca89cc34d212144c620e917a8dc3163c37040b1806202c2854c3c70125414630783f8a09f17ac8ca4fbd9f7a22142208944a07b164432250338b3a198a7e5cbbb17c208ec5624fbd887a10ec4464fa78c2e1ca25bbcb770e1d3d1e1e184169abf147c6af4e438fbe336c26784cb1e8d14b6251859d0a5a) (ReplayFast.packedGroup 6 0x2f6a5fec1e503c230da5d7cbfd17da07bc5d747c58ac21f125a6c54524ed2cbe5a68b2e913f107444f4f97838607042a28fc897272e6c1ec8b929f17157c84f4f69a21219d2112c17104493d565758c7d04862f727a7c8bf116e1a4445e4f238c46142474990ea96cb13e45b241858292061242ac49d088a145c1bf88549d9b142c750c1a11bd937963488de49d3f3d3c1818a7695531f8c4338aa88ff71b240a687fa88c7368418584629d33114c5504e3b82663b32648cc9519223f3a714c05701e1389e3188f029c4302fc5924e0789b214c227ad1f91d4111be27a83c120fa3884397880708de0bc261dcaeb01be30ea702c83b1f31372e06091b295ef0d2457b4dc99b9620226e3c14902d23e726dbc09922dd366627c8e0682ef02640bb4d7797c22bbc11b8c209aaf067c7f24d49982e30cc11a8c60988302ac6204d4388360f041bf8f549a5f067c3114d2d9e9e1ba453b4d1d869e353c0ab92209a171acc6d14d05896a32a2678c1691b3638a2674c49f1af104de1a68136970b084c9034b55a3a62d523c4c34d0f112dee27284df092d134e26984d50b112dd62e9855f0bea33a484f4b718c56258a5b7cd9902e90c1e12a83068bff18242ff4b6d8ad2171a5b5c55507360dba5b3c4b50de9218e1bf835b10c52d966e181311ed12d8e2bb91b096bf09145374b5d841e47ca5acc49b1d323f3251dc0df14752d4e8f986f496a302048129012969f000c81a4b27829a057c6db905295ef12948034af594ca079c5d64ab7805601d255ac5111abd2ace2df867c955f21a43f28ec6955b34bc6ab806e95530dfc2128627205a3c02169c6a705a52a9e27583f2954b05343648e411d3e3ba240ec81d15812a8e04c8ac1196a05d252ac0bb1da1294e3598d328fe304cc3f84a5189fe12a46bb92649203067c75748c989523722463c34f226521563fd87ef231502f605e842706fe052442a8dd8904713fc7034821826601747e6918901f1207e2278ffa903b32d471d47fd8a223efa183c30720c91f9e0a688228f9b00a4791479f803240f2205c6b91bbd03de02e837f017e109c07b8e3308151b2e3688d431f2e1cfa362cbeb161a0a2c601461d86b61f322d3c31d218d130e2528f8888fb053471344478a0a47a21d2c06102660e921e8cf5720ca1c8a1c9c4af1b4236941b58826870313fc881430587ae3f0216dc1690292381216cc16907250b1e318925e843f0bac16c41db8bae19b430e41d1a3ea03520a2c0331a5904be2b58f34802300440a2823b046a4a0c117812f16aa2e145ba820919d504be5ad812f155e1f9c675412f85f23e4c682857916b100460a2823b046a4a0c1178b8d00222d6c17c812f15524a545bd412f85f208246e38d05156503d603f803f0e8d00465c68145047608d4941822f00220e6c1cb80f505f204bc68281c1005628ea097c209041e295a07acb5315462944946810914b500465c68145047608d4941801101ea2d4c08e8aa881eb00445c6814505b6087c11d85d5046a08bc08e812f05760744552858105160a3454b8103147600640f580f483a304bc55681d1152e0a4c55b859321c207620e8c31d218904be1448291051e2a9455b90a5152d047617c8d048023051411d9283045e04bc008801903a2076c08e8aa314a204247b7828b15e904760e881db047608d4105828b0239074611d823516a6295c0fc81d105162d7a097c145046a4a0c0978581058e0824941812f0b0207f45a7412f828a08d4941812f058e082416dd28316b50b1e5a981f716bd076e0ed8a5303ea29420edc1ff04162d3a0e8c22f16a62aa457c802b252504be0ef81450476175411a9283043e0a2c146828901ea04745c0820b16b504761178a5114ae28ec521803104a503d62ae804103a2207440f88210f3e1ff43a387c10eb642bc223922f207a0d7c031814d058e1b2c2f883d1093e04bc07a87670ed61f7c08e840909860e0423e41d1808215742d385a523fe17c481e8f8b0f7e1f24362879f0e8e1d748578063029a0b1c07a83111b761da20a2cb67060a2dac2ae82db25062d442f5822f05f24a040e8820f0412084452a8b6f16c62db482a8ab5028a4a420e8cb7105f215741c781c11a0a070c0018007006a00ac55385430a8e15b45938a5507b22db4229836f0f7e1e7c3bd81d116e2231c0f58b5d03b60c3c18c90cd16c9231e4638da31191051640f8b27006205121b7c0231a390c169418b51007208bc2bc836f03910b6e9418b51060a082416d41458f82051216dc30525062d442f5822f05b62db46e390e5251d0b6e9418b51045e0b6c47fc03505fe070216dcaf714aa4a0c5a8822f19d62dac1cd85eb164e33c49398aa707b247943df879f250a001c17c906503862dc42a3845311fe07461738b6505b60c3c18c8b5d008216040f581d091ff240447f850d207533c601881c106df0be45b34305a5062d442f5822f16de2ad40188b67250a08bc9418b510bd62dbc55a803116c62d9c9378b710ab62bdc52a836f1a160c142b6857916da2dac94b814580320e6c1af903d08a20f3c0a2800d1a910dbe117928316a217ac5b78ab500622d9c57b8a55164e41545b58cf519e20fb417c836ea0ab08bc9418b510bd62dbc55a803116c62d9c9378b710ab6415494bc7c710424a4294ac56d1f254a460ef81f704222d745b685810736)))) (q (q (ReplayFast.packedGroup 6 0x159c2ee809509c613544f282ad203a1c1c1fa862083df41ac3d041d7803627ea024c6530ba60f642fb401b83be07740d589ff05c2112c4c7801b0092075c0f792330b1a0b348a9844303da14f41039087061e1a6c673853f0f3626ec514876300f6037c1ec809e8d370b8451382eb05fa15945058ea5146514fe225908705c2157c67386530ba61e7441685f707b214fc512453d931a2672221c1df246627b41b7c28713610b36226853c855b0f544f341ef83ae01244c781df03ba06ac4ff82e10e8e07bc117823d22a60aac1568d3113da27a44d882eb05fa27744f787a3023619fc34d82cd0f621ecc3e387ed0ea20dbc4f2857108851a6e0ef899486df0dbc22985a30d35110e225802d06f247541c783cf0886279a0f7c0490e8e075c4c7801b03be077417088e303de0bac17e8a09139e28c408d87950ef60b344cac30f2179238e3a381df13da42f418e828513c5075e02481d70b1a277c0f78a168e8f1d1c0f781ed13311d1e4c881f313d1075e02481df03ba352c0eb88e3063a1d1a471c8e3050a27b2471c1ed050a26723a3c9e303da2652024c0490a7606ac4ff8049135e077c18087471326266c4cf824b048233ac47189968e8f0c040d589ff009226bc4c781df03e60be400d80951432287450b82ed246626cc50389b51422046c03d803f08a61d1c3df8804931b0a1c4c649b389c6112c26a91b0935f11342ee85730a9d01262c6804903e60be450b40498f42077c0d589ff0a8600ac0e2844f0092003c045824b136a077c0d589ff0a8600ac0e2824b03ba0a1c50d498f83ba06ac4ff82e1089e27344d989bd0b1a27240f9898f00560124007808b135d26f617081ab13fe26cc0ee89cd03be14ec4c781f3139248cc4d7c287135d26ce0ef844d089627044df823d03de07b44e4898f2466163484389af138e01ec06f8565036a1e6c3b1809f144614f62ee8e2a83bb27440d589ff20160772110c1e1044107764de8a0f045e440c4e081ab13fe0a7c04a853d04a20bf40ee89db13f226cc4fb807b178e1e6c3b182f313e907762c98649001207740ec453d845e178c170844d13be27cc13985931f1a153c29e8a17139e15c41868a1d0f36284418c87c716d6075c1018992937b09fc4de51b187f23d32881c2f9035627fc8059103236226d2881c5e3089a440a8d8c27f13e546761179058a207164c2a781bf20b13e3e2c981d900121922511c9cb07b2271a507c1ab20b227fa16fc23d13bd06ae0d5827504ee288c16f89fa939f46740da85631461270600e801b137d1d26225848908fe1d223d1c5590aaa27ba3a4d1d5230e00b41dd453f87aa440a0d5c1ab14190b7e226844f05bd14f62268f8e8a7707e46a542c98326068a110c1e913d106ae16481ab04420be4165c27513e5088613a89da835708cc03e82e103560074110811b05950b26164823300fa0b84165801b0236088413c89b10a7609ec4f6453b8b2646fc68142218a7614f411042cb846601f417089c5137e0bf400e89cf0ac606d43ca82cb23610b2616482f913890b2603e801b02360b243d882770e9a00f48ee82f9063a283a164c11b003608cc03e82e1059e0b2429f82210f461d240fb830f007a07523d0c2f913250b2e3d0877b044209e429f827505960b3c187811b135e05fc4e048e3812a13541ac84e307f6112c4cd88e3131d46c613d89cca34f040489b51a3842248128c5c48908fe0eea8c4c44b089e0bfc0a15175805a47522d2c55903ca16042d24f8d8b0e3e32471c45307b2238a8b8c44b089e0bec91e516f889a112c2b486f10d7d077619581dc9f1b11342b38f8ca17719b4617c5d70c892ee60ff90ba959f009c22780812345120623f84808fd703941e987ea958730bc569823b18052aee55d823d048208cc5dc4abb95762b0c1188ace957708d411f8abaa2a708f412089eaa29b33d48a68da0a237150c2a28642a2070f5c51350f5832604140d04de9893637a263ec4d7082531c663e8ae918e20f5c63a4c7da1ea31f41ea8aeea1eb0f4c1ec8aeaa1e7022c0684e518ffe36d47284a8d88662a32875c35122e20d5a870c94906b625aa86ececd034934e63218d511a71436e41685f8993f327c1a850cd8a12142c84650c7802603ac03147eba0fa0e643e187eb24553dd61b98f75248d1eb6348918a86bf0e6c1af4475892a1eb2201c4750805407617392149c770aa480e4815804a20525dfc24b177d126624c8e3a9f9f12ac7e750af893e4992787c4ad1e1d34fe36e8d3ea0fb15749175069821a47f282ac55f242d3f762b28fdc96cf1b445b3505385ce437210fc317043d28fe02b8a3ea07b03ec8a94529893e14a22b0c3c924810dbe2b0836ea07700ac8f75035840a436a046c4e301192d760158b5ca05b095c87943cd84ca41a2048c091079932e62868cb8a04b0a844704d319a061524698454188f215026e6c4a71b993b4e2808ed2a03b02fc88d474b883e1d2a807c6c721e93ee627d8fb8a00f02ac8da4f7380da3dca802c50d234d3fae2858fea9ff7141c8ba4fdd804a0d82409c43710253efe0b492489f3b009c7b74f998ab2008480781ae902b159480288149eff00cc68783ef203a3dea61bc55f03652ff61798fdd1ced0bce00e83d701c2027a093c2f3024e338a5f2c2e305ce2f925edcf7f187d2efe17c8f96975f2ebc5fe8bbf03d2) (q (ReplayFast.packedGroup 6 0x365a37dc3811159199e21a86668aab18242db867c8a83145c2558e03084e0dfc3b887df205e1fea261cdc3101636d43ff88071b1a1ed436384ab069205346ae84c31c823f3c7788311201e19fc2aa812d0df61502740d0f91e05081e2828131040d396e05f926693db0aa44f64e57a2b63c7c6e34e4986560b0a71ed04104d538ae3be8cdb069a3f8254ecad7153a039c57545b58c1216d433e4e238006495a41bc2a90c520d2441b8666998f10e404c80bb198e3b2a70fc6d1210a43ba409c0991025386677382851e05385e6bd877f233e133c7ed4dfd89ae13a43924de988fa3e843f34a5b8ffa298c52d484b959619e43d983c310951e460b4879093f705a49268c9b22c11ece33e83f313f60fe236dc7b30db536e621290329b4341648f58f508ea716741bf82a90ea534c66988f389adf13e47e24c9f89b213a41fa484b878a192a353c60f1882421c33e45e9869e1ecc6a74225918a0cf48db86a70d6e1bf4290860b0a22212c36d8d6f0916378c64f83c50bd208942774d9f835e3d42361c0c10d85181e2fe86069adb178c2c8864a9a772eac69ac22b173534c62768d4e8f1313e43c44d15814638f2435cd9f10d5337621f80bb1dba331e66e8ed488c7118c6634d1398b22f3c1218ade88c733d423144c59e6213147994cc7a07245342c291d8996f18ac87b4cb59f023f72134c8af04d2230a652c63b1c9123be018920491db23bc47a88ed1c4623ca60cca8517ae07c462e4c1595ca318411d8c1697ff03241e18bfe9827129472b4ba197422f32603cba905d22caa235cf5b08d61c8a5ffc003001202d25fec0410b023ffa5fccb1d04f230541438b08846730cc1198c1697872f0c5fc827717d12f0e13a827d18312e86607823118552e6e60b916b18652e56042822b19861c9a5c9c54b0b521afa5b7c4131df2339420a4b6b9f920712577c6f10b952b8627d8de8920f116c4834ad5800a47ca566c4ab23792b2e33c85870cf92b0e63f828d17fd2af62ad800d000a143c8138a29095e3dea55dc5291ada3f8254dc11314ef402c33c423384662b9252dc4e92112396252bcac314ae296c1198ae094b7304c52bc241046a2b32521c27f17cd28de2a18a318a8a192a36cc44b24a10b5636c800f05aa1a2a155c2ab14ad28be065841691f72aec47d4a298a1e11a211ec231047a2b42512ca251789273e2eb866b1a6923ee4e78a29048623ea514cabd04722b2a2c4c5890b95289e8cf8cb5209500ee287803a944b302411b8ad6944730f41218ad694332b145e28233177504f6014813c941f16a43544a098aee3e4a4fdc033246127e609884ab16dd27de14f80ef01c62a6a4fac29f20b608fc11e8aee93e72e845ca8397173527be323911b1f3d27b63158e1693d7003483949e98a9634524f3c5111f4d279636881af0e7d278e28684b11b411f2e21c85ed0f95277670f866293b714146cd815e939f2aec5e18c07046e2b524e6c24317f9272648183471155271e25b86d11d0127062828ebc937f29dc6dc8d32937b32dc7e649bb8c9e42fa4d9c55d003e0d724d8c08b01a526be4d78a9315fa038c5bc49af935e039c0778a42935f295c0728af893432de452d80e91561267e25b833305fa1bd24cec66f077526662b9825914de09646798ceb041a0eea0d9c55903e206ca4cbc23713bd26562a190d08d3f1a7c34549918a220fe24c7c0ff20251cee37a8197866211ca0cac4b1092d01362c385d70c861cec39c90ab0ad606540cb804d222e022427787ab14d642320cac56b198e125c2e284b106f2461c88b81950f5526361bc850d1d0917262b6820d0b9101360268d1291c714441fa4817896e0ed23f6cb9315611f760fd90a48f97133426787dd07c11ece38187051ade40523d1cc33163a09fc5fb47a180063c823a8c60f01560fe23a3c5cd18b91a6e13d8ba68ab7001477f453f896214fa0d7c1af11d107760eb8ffc835f06bc0ee89228a7f14f435786f483bb0b340ee41af83ba1bf41a08b8d0a4a370c4058db50986240c19781ae88870a245b041dd8886141437b892711d21a4c386885d10b61de43fb87ff1c3224840ee8dfd1245077649387030dfa13640ee812b1fd906be37e83410e0a13b40d181a9069e055c0d7819d194a03f48fd8105000e44f47e145278876149a29ec56b0ad23682221c6fd12510dbe003807285bf13e440b42cd89b23b62156c1a3171908866318b1d05322fda103c693223a217442d87790ffe3fb20eec4ad1a7506be2768157033a1b740d7417f82fe2fda0ebc5050dee13643bf8d7b02f2396c38641af8652429489941ab9d120502024c3c31e263a1200dca1f035627fc00d82511a79006e0ee82e1003601244e081d7040e06bc3ce882d146e28d42af86530ba617dc1eb8a2e840f01244f841d7847a01240d589ff22a608bc0ee89ed23b60dba024c2f9143d006e0ee81ab13fe1224245801b03ae079c0248207135e093c2cc90d71341081e0eb81e113e1012610381d703ce07840ee844b055a26fc11089ed132227ac84389e50aba0f6402488290f8634344f782fd13bd0ab60eb81dd012a0be44e28a1914360bb418085d30b0626cc5038a1d142219fc2ad84530f961f1c40242078482081c8a982f91431081e11781d703ce07840ef81ab13fe112c0f789c1137e08844c882df05d60bf44ee89ef210e) (ReplayFast.packedGroup 6 0x287c34988750f0a05042ad87a108a2143c16c8daf005e0f3c68a846b0ede048c5eb8c4310fe0fbc6948c4f0e26009434e8c6490ff08bc6308b9522c91e1634989f90f0921d634989f902be08bc3c281410ab63c4457280971d1221d23c2cb3f02662ca447a4693835a27e40af822f02622cfc0a0855b0a1e1a4c16c802f08d62e545cd810b17190b661178ae50f0a08bc630872304860b62349c131167e05042ad822f1e222b9404b869310fd1e168a58bd7046e1e12349cae5045e1a4c4b84b8b80222e2a67cc22f058132e60139288835b06b44fc88f503562cfc0998b299d1223ca4b8cbd7048608dc63087858f5e305a0d6c15f13f204c459f81ab0282287c510822f12e625d42828df70df225c40d6896f0bde4694630885d2296187c3c28bd70a1a32e430d8cf90bba059c60b823702f906b60988b3f035a2ca42ad822f057216fc6198c5d1ab22f5c5cd823f0f5e31826acce97041e3f5c9078942835b08bc46b81ad11fe2f5a594c22f111606a404b8b291556156c78849f9897e057a2f8c34d1dde372a28dc51b0bde17c44aa451b92f217cc4a844bf845e0cfa16cc6e917ad057e0af88e0855f356476a415f855e057c4fc88f502620d3416c4137826e25aa16cc14902d2146c16c84bf1c8927e64748e89026e248247ec34d029205a428d8fe1097e1e4c64e886d0d8e1ccc314897682bf0abc4ba88fd02be25fc4fc8fb7130127e647e8e311d1225b20afc131029205a410389f902be260404a87710ee6142c66d877f02f2140c4ab86171d0a371c4b151039d1e246a87dd01f12353806284825d04b63a126dbc27916390abe47482af124622ac6db8fb71c0143e6787887100c22212787c05d00b6233a700c921125638044934db78c46067c43c850b20663784311819f1e1e33bc48d8db7123943de0c58caaa19b18a4318895ca04f026448e4fdd8d5605021d1c3a311913bce8058c629dbb3bcc4644ce982663d1a3c1c3831966488c57542afa19a0abc49144c5884a1312157c2af1155180e08f9026855f0abc47444c589521b3426242af9fba33a4157890111210abe7ee8ce912d6127c09890f7122e34144aa80991e8e05d44a487810f061fcc3b585290d1a0cbc76e88dd12f20abc02d8602a1ef04c47c487730efe05d404c8d0512a933a649586f919d22482877cdb51f111316313837f098943467c489029c63127c71850cd91d2249c8668df71251433647e8981040e25fa85fc8671b2942be3188421017e43ea855cb85150920de36685ed0872026441b4aa581322342509caa5073a284a7cec369095e1b7c7ce508783c22f5a6d5c157069e1b746d55085836e0ad410e4fe79fce38920bfcc6302fe2c72168c2d11d5541f67bd82729ff700147fd50738c1619da835c2b7231d412e42386eaa083446c024501999760d647bb5013a3021ef43904e5d817e3972770c43f1dc13fee1e38f588ea710b43a94fc78c0e0fca7cece5920253c3e3e68f0e99df12b42839019015e156c7fd446f883a11ba3e2c0230f892e4e0518cee8c2b0ae430a49cd8a862e4a4ddc55313751fae00c87ea86bf155c1af448d80f62732179c24305e511d62468474936707ac8ff41b3802e06ca367c3d913651a7e367869e8d7703ec7ce42f785ee1aea7dfc25924e93dde27f90ae9ecf006483e408d89ba0232354cf530c6a18e43544aa589562a92648c4ab19213c66228924e9b9b10fc6e64c3b8cda30ea3fdc4ab0ff50bce03d82f29523015c5484d3388363dda51dc5051f7d24c67e3893101c628ea523c507095a09cc13580851ecd0c2680f83091b45276e06f8a4693832c7413f8c329093353c19b46939d2e34b2103c693040e04c426789c113b6212478c45c585f634ca29ec53d0b8934ce17e8d32a07338cc9355033895a32a272dc6311cb540be1ff80bf23353b961e08ee4a03b2c7480ac279182d0c6e21a831b233d404e19e8c971bf5403e36885b30d661a8436881af22e5402636884b5210a43326cec4650d56143c25886d11ea61bf46ef853f0dea175c6b38d9d0d3e153a357c465025638422d9c4b10d5e16cc37a4ee588363b927ffc6b30962496c79a8466955b112c5564ffd895237a27eec5071db1207625886b324a51c365608aa3103a3234404812b099e0d646bd91ab0e19323604c8ac1103a202426687d719191f6e31e8f508f9702643e587da9c4b136c0b38e248b5316a41c64da79b4e0bfc8034aaf8c622abc8484cfb8896323c67d4fcd8516305a7e4c28b17ed24de20f89369f8b17b43334cf999f2186a7d3c48703313e863068feb056a449a410c43310410efe1df83f29b7b136c6de4f8d8c4a19e27c0c6d30d9e17fa7a3c099137b26f40ba4edd826612d427f85bd0dea12448f183b300ae0d6476e815a9e7302541ac83f69e431a348044f0d99e60fda301c43901f10d9630183f707f20d9478640498a1201222cac4970b2a48da30ac5c10cf9180e30a8602901f0dfc20d880e95930a245644f1f835e353a194c157069e1b7417783289e27067c69846c3884a1b0a2aac2b50aa93bfe0d48d309dbb35c48574dab85d60ca2601cb0d1b56300a59ac027166a02ba765c26b22aa09ba6becd7d22ad15362a5854c925f36c47a8492d925a24ec496892f125a109449b4ebd896e1bd22a6c54d0c893a9630b8e0e9b2f032c7a348ad8196))) (q (q (ReplayFast.packedGroup 6 0x2c740818a8518ae004c3e083d721b21d5a15fc8e1057e17bc46e475b803a39dc3cd875b11b2235c3e08a8502062d7e58e88db891a315a3e0c0db0082018c21d8c568e8f04f40e08ae517ee31840f18edf058623643a38a8516be1d7e3dd8c5c8e8f004c06d88d911ae236c3a38eb30eae1d7c3e086cf189e33ac1178245182e01f484fc09f086a315a76fc1e3027a07045728bf718c22f5c73b879b0eb62e1c06d88db0e8e3b7c759c04123791d1e1c78eb30e8d2e1e16181e3827a07045728c6103c62f5c2e382b711c233ac04e83f711a1078e12188c3056e171a09ecbf7170e078c84f4123824604f20f1c1e303d62f5c62e856d171a0b0c0828b1d0532318c8cd8fcca13f2a1489385c69dbf449c5424d078f4201ba5afc56d23de2d7a5c3c1c115ca31845c385c7056e238411d90e9182d2d7e5af8d80970f2fdc5eb81e303ca2a1462e866f18c60a6458e81030b8d296652c8aab01d62e1a625cce50c8e354477c8c4a8fd7136468343d19b1213a44c842bf8e461ab41e841c183823b7c8b98bf718c61fac12382be9dbf3b7c5fb8c1701fe427a76fc1c1058534360f18a848b8f06a45c641c1838245cc5fb8c630b8e1fae07f915a8b8f45cc6318c61010a091c0568033004e313c5428c570fd63b7a0e0c5c704ae00c412981c117ed171e6c0866f18c22fdc60b8bd718ba315c11c81e500423434461828b189e0adc8238b1c80a7014c2e35205896e01da62cc56d1081312e2c8841497e33164625839d14f50a261448bf098b30e5c1cc8a7e9823304462c4be7821201da144cbe7160a0a245844be7852a0a3c5f34bf196262fc41458c0aa287481462951338bca3d4258ccb191532090c5804741a3d61d02608cbcf047230420cac44b03291d0e8df852122661d0c2429142a40b303c11c8bcc88c712b423151ff83c629ca8fec0e516191a2e6d986a305da1a2a8f1c009000a01d25cac091172946ae8f191aaa3f3152c2c78331248947d646c82a5111947ce2a59244844f08bc11351ef8ada20ca8f4c52324d14796761819c9487290c58482751609290e13c8a42a3c703bc0748adc948b161c2b685ca8d0b1a145bd479f8f3e29f40738a449d633ac48eec4831951474e37a86d5066546fe24584e50e79229e453806ea37b004c03151b592a2259c4a2842f12dd46ce00d89a6a3633a247a651ab947a03b45494af5943a284422989c494db08fc62c41ed95ea07b40f08a6c9a1b0e5c1e94aef8abe42647c5479f81de038c58a46bb81de1e5a2c0c56915dd07067e68b1c807b0a3c62440218aa60f3c8b98c170baa00845eb803104ae00f40ef8327038233ac6328c4f0d762a148588bf70b02343235dc1df19d6313c3cf87bf11fe0bb43bd8b3f20a6310a01ec02117ae095c8b98c17007a2a148588bf705161aea01ec02117ae095c01883cf007a2fdc8b98c170516094c58e403d80ae164c0fa90a503b233ac58e803d189e483c3cf80190f921d747228062804345cc60b85d5079e08e48d28a8521622fdc0f290b117ee45cc60b82390baa154c1458b1d18ae196c2fb88290f3230dc0109095167d46962a983cf03661e7441687bb0bed466e12285e316d51d661c78759218e315a8c7d173182e427c8b98c17171a43d41448c48a2e7178c68f516b82060b0a686c8ff05da343459f4fad875a456c0198252875b2a141d68c4e9a1b310c686867f1f59459669b8201163a437c18e829b1891456e14c8b1ca2af04045c646bb8d762c728a9c24d0b2d44d61408c631df2226a856c27f20162c7276fd07116390eb6907879f1dbe0eb27e9c275182d3cd67a68dd71d2d3bbe2b0822c96db04145c6489f845e08240e2489b84fe2c720dac0b304ae08bc0da8c568f8f175c33d4325864a125a1e9c3d310291eee32d8c5688eb227c44d43ad8c9e42b20dacbd7150a287c51081b5189e00cc3dd81df1832078c09783ad074e2fdc883858d08ea346c19291428f7700cc2af8a85002e3e2c3cd879d0eb620b43dd87c716da150c2b58c5d073a196c4d9806317ee00f42d281d896db00cc5428f3506f60e3c2578063007a00fc0208b1d17ee34dc6bf898e8f8f036c21b8441226a3bbc2fb41b597ae157c5428017143e28841cc83d31ece20543e381df1832078c415879b17ee48940da858d18c611d433790df03b20c6402a8b6d1fa545362b9825914dd3bbe2ea8c1680f701f403d8eef182d225662b80eb07ae226c21d8894a29715c479a513d81fa2e32893c10d171921d643a8c16a23b050490850cf83ca3172855cc17041607fc1388bf7211e427e1458b1c9ddf427458e4edd929e25941ad89429c8b039462b4e318532318a6fbd20f18b937c628591289b8f34f463045e58bca47ea2d2c1df042e085410481fd18ba2a145eb8bf70ab2427c80185a49113371c05d80c11111371e43780bf116936be6318b1d0526305a6acc1e903c2079c62e90ab17ad34a60988b3e9a2343d458e427b846e2b920bfc27504f209ec0bf4b95816e08b2594c501161d25c645985ed117d21fe25e8d1090eb09ec6314785924e0d2c455476f8a0614144aa469d92fa0d2c45f4693a19e22ca1d1c9251236017421f859d074505f627f8df10ff21fcc3c3885b02fa133c8b142d980ba12a43e78db51db9057e49089270d2224a2017c86f013222ca012c15f045e27e40d687071442) (ReplayFast.packedGroup 6 0x4f60718c33150a2c743d1813d18ba07cc46c865718c63e3c80a413d81c600842b387a3143e288402940e398662a141d880e303be30cc542802118ae04f462e8661049e081462b8c33027a317433081df150a07dc5eb8b9b0eb104f60718021040a07ec6698c33182e3f0c13b813d189108160718c3317ee09f462482c91719038e6198a8500422c74071820518ba315c330839d12de22344a28113076e0fbc7bf89510706448a102c9c1040a2fda439c149094a3b42127d1db049e08bc3ac8bd6902f0084863806315ca005c1e68bd68f8b38c458e47c18042408c7e643258ace076c2c38f9b2175093e12791da86470c8c19247bb88ea22823d4c5dd049e15cc5b54739961208dc58045a58b4a28f21afc01906bd1c0e22687030e721cfa3cfc0fb24351e762eb85871a32191420888168e73148439c808e8f2f1b4475e43fd87fa46d230cc077226e12dc01683b28b4b29c411b8a648803169420086188ebf00ac0e347598ab2005c3cb46ef82a248622d2c5a5153107fe2b381fe8c332c340708c2a8b4b2b4c0738adc8a93002477a440181da037c58a43fd826223b21e9c02b07a50a468d98a00850b46ac5398ad301d630aa0ffcde30eb107b64ff8997134d070693c8aaa80ab00a4453403d838207b45f5402180aa00840fb8021007a3e3c0108055007a318c0ff8b1d1a0615248fd41ff87fa0a1c61941f98bc63fc202acbd718c20154619823f007a238413980850c9201545eb8c61186608fc47082730042318c142828718922c7409ec1f9171901565eb805518c200f409e917315ca077c8058b5e827b00841008c5d18c2318c32785d303fe2a140ef803d052225bc09e8ae504863f0484b88e1079e0e3c1598894827b318c3278247027a339407f8b1d18ae105c200895c8523077c15c82b5027a06d44704055804200f47c78054836b090c572405598c6008401e8c61036a0154327862918ba237c85c90df0012186202ac8d90ce6318c69b90b9163a015462b84190802234a0dac02118c6459460c8673224e0b0a01ec1b518c200f43778c32807b06d46308021007a08043af41f981fa1692029c05321bd06d60108291036a07d40fd81f91866352454288e10f8209bc58e867d18ae03bc89e888c836b0a446308c170baa00845eb823911c209c4135820103fe0ad41598c5d150a25bc8d281b48523305c010803d18660a448528db6852300f443a8c32807b305c0108291214a2c742d3803c8523305c6318b8d05220a4c6888c488eaf093487346bb97f2300a2d2c04f032645222c6c79f0eae29ca029c58d2172015402943d3a1422d4a1d6c003250d08a61178228827b154c2cb80b31992318c1e78033004e0eb2010cbf718c20084619813d15ca090447086bb04dd04f609e802118662fdc13f8b1d01f6171a09ec3d3004230cc5fb813d043a1f141269134804304f4104802115ca0f4c62e8c61027a077c5eb82431cee23843ce82b5056609c441688db163a402c631864f13760264446402187a63174630813d0b4a0424105802719922f5c60b823911c242ac0108d808b4b2fdc2d282570062094c3d445a598ba2fdc5eb87bb10e6169460b9173048e318c14c8b1d01fe0b022d2ca850472175414588e10b4a469458e82b3208e483a439c55303be0ae415a80b3079e00847d68c628f83405461943d38f8230cc63083d315ca090409e88e1042209ca1e9c7c118662fdc13f8b1d07a61f1489e875a8f8b3f4c61943d398c22fdc619827f163a2f5c11f88e104d6402c1e947a98f522c723e0c21702791ea68c78e308eb702141268fb28eb3444c39e408f89de023c3244757a3fa30aa2e6cc0f20de2b72158c6fd200107a67c590031365078612b8fb2827b04f45fb82b103c231742e687590eae30cc0f48ae518c2197462b80ed04fe21cc8ab8b1c8eaf30cc62e81e911861f043ab4759827a2fdc0f08c5d0b9a30cc6308757005608bc6a48241038a3e445724757986607a46308bd7047e230c13586bb84fe0a047798b1c8b9b30cc0f486bb0eae230c1408c630eb207a42e64757986631841178d4904822b947c890e28d772a146308553186619745eb823f002e1aec62b41e1827a2fdc1588c3318c2078446c86ef8cbe315a2e6c7c111850f4e1408c62876303bc62b41e183c2079c6ac8bd7150a0b842b68b5d229e0bb46328b3f188619fc1d886e30dde0e3c1d787c5189d0ec659f8c650b9a0ebc1d842b187a619f46198c610b7a1d6c37788c305622a1433c87570eb342b413747579866179c44d42b18b7a1bbc3ad864d18ae03bc15887a90f321f0c7c58f6717ae313c67a8cf31a021acc17f91948ddf288450f81e103ce2f5c542802b0de61bbc03a804719a90f4e33e8c3318c21d5c3ac8a850cf209fc58e915718c230cc3ad8c570b0e2cf462783d3005644da1e9c8c318c22f5c13983d3071e179a3acc75b11861934020828118c6315c07782b10f521e647c58bd7148a1d6457287c1849a3f4a3adc22f048208fc57290e517ad1d5e61981e103ce35645eb8a8505fe15b45ae8b3f18ca2b2c59e85cb0763313c1d8845308ce2482362ca430d891d1e37786f3251639c403b42bf845e02b2122c89100be25220f1c4db154d07060f691ff177904f60e08bf715ca04f43a381e3170e31843ad8bd701b6236446b82bf045e091460b807d0516)) (q (ReplayFast.packedGroup 6 0x187206bce8912421d0413d80d7097e1d6632b88bc8e83026c06b81af1a9e0cdc06b84bf9f6e0d0213dc27b059f3a24490427b8cae02b404d80d70fea1b8c0b08451028204cc66788b50682393413d88b082c306bc42440d7859e249c06b8e890cae248206bc8db0fea22ac099849d01ae238419e809b199e12fc29b819f1e2614e415b921f09b2121439e86250e8237bc3fc87550eb2053473781610b36015c33e826702311d66486925f12111d064b0925f129112fe06b88e1067a0bee22880ad02be1dca06bc4bf0fea08bc04d80ad06861bf472682fb01ae394c49088790e2f33a448d4619845e0d0a167c09b059e1c5a2b1c37d1ee502ce1ad84fb0165140682c874088b72d8413a8b8087630534364885485f71bf42858531090a38fc8c286390c6a0b4c80942f98e2e3d4c35687a70e41035e25686b901ad0b3e6b182fd05d636b2157c169055d026e04d8fb706820b3c2e2896d0eb20b3c2e2896d059e0be44bd80ad12ae0bec0c4921f12c63a744a542fb859e026c056895711260264196861d12310be605682cf12ae026c48085c5112625b40998f4712960cb430c42cf8a4a27e440b82cf05f2171445b896b1b0e243a17cc817059e116c3c042cf81360b3c48080ad0ede0be42e2893312d621f43e5896685f3205c3fa82f9013221e217cc13302ea14043c3814d10be245c1d88904859f205c04d86190b8a2404167887d121e25047fe833111a90b3e056876f05fa04cc17080ad066201dc87c82fb05d60be45258a49149a19fc2b182ce8ee714a43fc87870266229c0ba42cf9cd6056c0b58773059e1dfc3bd81750f2a21ec86146198136171448084b5015a16f419882fd133e384c24883b3077600b48ba861906f619cc6598a30902f0cb404d47f78a5237d409987f9005e41ea127c49b049d0b1e4ed8a408137026c493427b88360d6c228925f168618946b091870ce5026e292802501360cf447080ad123a236c2858de1013a04cc4de891a813724ac29280250136328446d409b81363a244b5409b813602b44aa813304f6062490f8961058e252204dc09b11061494012809b0fee328404d88808fef171443e40b386fe1f5204dc9270fee149404d833d13f1026e19f87f50b8a2484470809b015a036c05981331c962a823fbc7f712511fd6056891c81af035c4df47d1995212d449347b39bea22aa1d1c517072102b63d980ad195212147f2819f1d1224841d18ddb068a1e061c088aa874704cc27f8fe5195212d40cf8509115605a40bc8781112a1fcc1d147b3815a32a425a8fe5033e3a243d9887511791ece74489211ae602b47f2819f195212d47448921102e22fa38bc2fd16cd03de8ee8cae819f0aa431580f6815b34142848e8f0a3a033c05687b31d620f0c6548ded1d12437423f8483090a32bc0c9818b1bb61c5c82047b390f2249c0569103124a1d4c48f40ad819e14247478ca90c163f9424184ad21ba1f441e187fd1d0a32bc3d98033019a096c05647d1819e32a425685091d1e2484305813307461fe43c38175012a246c48f83f706b221e4266c37f00ba109c52843a38c163ddc29483591e41033e2848e8f11a6133466783c3195237b474484830342248465780cf0686380445083591e5a0e8c4478977128e2ed421f805d14e90e8e0998f770fea1fe43e88755074621e246dc5c5124113367478e89124e248449488791bde36443f784cd1236247c3ef8e5c91b3353c48b48d39252249c3fbce890fed230e7968efa90bb012c65741fb89fa07ea3fbd1691242079c42e87f71bdd229e81388788e171a44385415d893e04cc0ae48a187e6099c1fa48958266225244dcd1507ed225647e892a90eb248440bc15f1be920560b488aa881f25a44a3895f081e254a3e0c54520351e8e8668b708f3b01845ac479b8cae22fa3acc65711811c2e3858dee8caf05240b484ff0266366c6ea461d829a1406099905f1ba910463648e7c881f18ac43143b18bda2ca213dcca11f2a22fa127c4fb0c3908165ce8b7f01de29720fdc501126505f6099817c83e7385c48541e789fa458a0d9c4ad0a0e37e2071c0e3083104f644789470866254a071c4170906135c299407b916a18c4460404d873a43540d9402181c600840268b6d0585008602680e3057a2a1462b807b18ba0e740718b1d1c8a00fc0268021045e09645eb8c190366434c40b407b81c6013415e80210ace2c745108a1f0492305c0298fc8809b2a14010804d01b6391458e807b18ae3ef407583b715ca0fbc823407b842e038a026c0e3150a008409e909d182e013410081f518ba2f5c00b81e7111a222c160822f04be06cc572879b00f61d8c84f404d81c6008409e909d17ee360462b8a85008204f40ef80e30042013462e839d16da223444582c1086a08bc12f8ae500f6004c04f8f3f2379013601085d7213a305c0ef8a1f0ace08342c389cf17ae1914208840f03ce223444582c11bc636c421d8435045e1cfc40a804d189d079e15980ff04f6238209ec0e3027a07f45fb413d963a1f04071c0e318662a1409e81e717ee429463181fb18ba07cc32b88d883f704f407181e724662fda0f3c0e318662a140f388d903f631743308c5683f7038c5428c3303ce235c46c813d0042159c62b8281086a10a463188d111a6175c2c38d410786153c3ce8db304ea273c1f58703182d) (ReplayFast.packedGroup 6 0x132600a8dfa89430054302444981363c5221dc09b1fd5102e00a8dd6861b0054186433f802a0cfa1a0c01506810d0e1f7914a867b1bfc34f431b802a48fa184c09b23d90bee00a8da681af035c7d042df83d62ff2168c47f0e7507be0f78f5685830f3c78c4225856e1a9a0bdc44b05a63e7200ac09b002a248a0b0cd3f06a2140200ac015067a238427c8161115605a41128879012e05ec3be877f19b6202416f891b02d22b047c38ed5123a46e448f422582c20054455816905a20cf447084a50582213448f8a27044a2472160c01502c222ac0b4833d11c224ac160891d1c56467a168c16109f2005419e88e105a222ac492887902d2025c82e8d6e85a3058427c8015067a2384455892502d20b0418d891c8583058445584f90136068c224878482eb13dc21d891a82c3148c00a833d11c20b046e1880910161dfc6da84a1124e058449586fd1cf2240c1128fcf1aba3cec48e812b0d1a24848cf8a290896143c20591d902ce051469e923b0479058600a84a1124e370c404877f09f20cf4470809b0d8e0b440d48879012e05ec0ba816102ce04ac099834512420bec0cd42d185a20b0217dc6b90a1e121c6d242d1802a128449386c71b8620243bf880709f20cf447084c31206055c168891d013a467c0b08167099e0d14898834303390b4600a84a1124e130c48186c71b86202465d877f0a22182c30e89210612246c784891f05f604e416844a1802a0cb448186af05f90b0600a8dc3101a20ec40587ff094224ac49282c1067a2384151852b0992246a295c927124a45f472f89030c4a231a264cdb5002a0cf426489211c963422264c0150dfa3cec6a7890289430b0400a833d11c2370c4038809101a36343bf883b124a249c31482a31e02397c2678e1b123636640958e668583005404d84a103520cf447082c120ae2492250c4f90a6a0e3c00a84a1124a24ac748834f06620baa250c4f90a6a128429588071b1a13244924535802a1ab419e88e1123614d4492892b09ee0a8c6e18f530f2e20343128e048a6b24946e188071b1a132619684c889ef10a421a891f1ba22472264cd9512050d0e065891e85f70f0c74280c91a29058640388091b1a1dfc92e8730802b24a40eb801502c21e24455416182c2005213dc1050cf105862e289270d8e14d437c84f702c2363c1a291931aca2024405877f0f9e36d4346887901360bec0d4890310c2055c0cd8e25095e09ec48d41618b8a249c37c84f709920d0c6e182b702c2201c2f58d8d1f1a3c0a2e2c4a5065a39cc48145358a6a1324490834310f204cc6e18aa3101224743bf8cbb0c1e171229ac5350991187609985c59eee3ce40ba453589ee24841a181331b8620243bf8cbb1af605d47bb8b0f07b20d64620891c8a5b08bc11e8d3d13ea288c82d423d944a08f450c452795a2090c5dd44c983ae24a449284c9065a005437c84f7124e05846b285ed0d22248448e83090a1a14b448d4015802a24aa264c0150a4d11260b4901110121dfc41184c90891149e4958af712051326095925b124112fe0d18b9089333ec442241dd89ee35f200ac1dd002a0cb449341dd81360774491430f9b52448426b881c83bb077418786d105fa103e35983db89621bd217ec9031f562482175c903119a149c48d41dd861e07743798e6305d60bf448189291b86384470e8809026624943eb8d7b1242496c233891d06b210d42f683da87471264490430f802a249a0eec0150662249a096c4af0259005600a81d78136248a096c06d1ee617041de9084802b24a400a9193100e336c371809b034622ac3c28f2910f100562908d731242005448181571b561b741958043889613dc46685950eea12bc48d40158c3223846e1880b1b6a1ffc40387b51ae6248428a830f0d9235747208ee9029a3f3c346859b00ae005409682fb10f20e8c0db82b3043a072c2088313068a414c3d881d7099205b43fd80430e99075e0db82b3043a370c4048d7b0efe13dc0ee81d7209e41fa1d1c30f23bd0bee6e1880b1b6a3f3c09587ff1c06246c257901f19220d64646891c83bb13dc17d819d090e12540ee873e85f713b47f341d78efe05ec04a81b70566087413682fb13ae075c24385e503390bee27681711c4a19243a242f98302498213dc05d087a0e820b0cb77232502b60088ba481370be47db82f9013609ec056816105f6188c0cf88e9123a140c49384ab026233c445542fb92420bec3ac84ab066e04cc6f9834507461a5440a8d6887470e0445242fb9e260cda0b0c2f9013602b40b081a10c46470c490834507020bea0b0c27b02c2026a17cc34104f709ec1d18927067a026c37e850b015a0be21d1c8db0cae0e8c13d840f097e171448088b6897f22f46978920881f0e8c13d80d7013602b4228840f096a1b4470f84bf1eea240445d869312e231d225fc3a3243e22aa207c977117a25f490f8189081d0e8e43c83a30fea24a4056876f0f950e8e06b892484f7236c32b88db04f622ac90f809b1e26067c0c480d7015a379c48e83a3097e17b438544bf92c23a744a443a392f224144ae89450d2204cc364814d074509ee13d88aa85f721bc459845103421fdc6748f4f116212cc29a427b813602b417d833d1cf2238443d827b0c3a21da13dc2fb04f6393438b42fb8dc60bea13dc09b015a1dcc3488955067a39e4470890b10f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2382138c27120c62382369d21316b51abe26c8de0830f44e464d81868d4f0004491469f81460f1c4c8469795222a4a347c0010049199e00889f28caf022c80b462f9d2e0fdc33e85b71f2518b611d8c088bd32afc6a28bd08b6705a479e8fe0874b10c42d083a48a2b1acc4f1429d853a3f82224ce89089113ce287915889873ebc6e7446189561182163ca7913ee0b1a23dc87f0459119e32d8c2c88b328e4515845313a1019e033912e885f015c77b440f9ae22322021c4b700850a760a4878d1b6a05720e6c1cd21361e9414e440b96c2472457f43d19aa63fda1d1c601192e36cc8e74393829a1e721b7cecb045a2b547f84369882a105c1c48d5086530bfc8ec430f893a379217ec4b3220d0bee54a8a8f08a6293a175ce8f0c1e142442540f1893e116202dc05b01e10a7e3f383490f723afa14dc6311d0107ce1f9822b07e90776252814914a9058e00a90070c1e31040b181b70cfa2b2c1b1921c833b12940ee41799b92370a0bac00b06dd05b627c870c82cf497c876880e829738f413940438da63a2a000c4a50002052c0ce4001808614940008efe8087059c0218525000206a40ce816d02ea055c09884a509f2370c495880b124e21e43ff8db509e63fb43638c130dd62484346805700ba166c287891b0726368c8188345123a370448f417586822e320b6c167000206740988dc3101621e46da8fbb02f105ae01880ae8003059c0218f1f0002059e02188e9094a052e6e1880b21de240a02cd043124100066e188090efe201c6c687df02ae05d427c892b000206740988059124e324c3638fb51e36248423c868d02ce052c48f41678196059c3129021068a386c778416789f2059a0a5c6311e123d1448d8da31239016609884f90daa01641978e83119a246c0308c1280b31a3435583a2800324ac6e188090efe201c6c684f9033a04c4494912d16ca1be440c89270d1e1a5c0b6816b065e23347da8c1308f6052c02c872f000218b4317881a833b010c4744175894a010c6e1880b1b6a05d40ce81bf91ee3e24482419d82ea010c6e1880b1b6a129486881be82eb2494495804311d218a40ba813102ae370c404877f100e36343ef84f9033a247c065816682f30cbc466416782f2386c0b38ea70e650676314815709f213d405c81f3068a06740b3817883e73dc475141bf9b86201c6c688e51b2a23aa0bbc60d01560f420b1c4b10d660bea021c04302c605dc4818927094a370c0a686c91aba201c4058e111f521a343da87ff1b6a04ac4908e411dd2166c02b817b058a0c441898e090396233484281b7124a08748be829f0566246c43c8d55052a204c48e417ba2ee0c320bbc1f3037e0bac6e188090efe201c6c68163124e14940ab80430a4624ac14d860d02f606a40bb887885d71a3435c83a282ef24ac49380151b7a066c1a28ef1099e1bdc4f384c9123a05dc490417b8c1a370c40582b705fa0054264817b0e02246c7f98e5105d50bf63638dc3101232ec40584f9124204cc7bb8359085e246c357859b1c690a6e493892b09f22494723832b119907ce73c81bf8086149414d81f3037e3bfa175c1b7119907ce00a852503e50a6e0b189271252370c4038d8d00860054292892b1dce3c0c7138e190c520a6c48f89250b8e0adc0658b10837f0adc0df85e883e700846988d1d020206a20b1c04302c60cb44819239124a370c4038d8d0d5a00546ca892b0dfa18744f391e7124217ac09981f284d333d483e41f39ea618946e1880d10760cc470888cb120a242c153866682c7370c4058db503e60cb449482fd0d66240c0a684a5066239cc466892b138e058c030891a83e70cb4492892903e61b446e1880d10760bf419884b10d66112c48184f905d623346d18811054e3e0c48e88791f8a0c3c315891e83e7240c6e188071b1a3654495404386d2010c37e8e7908160bf2021c8e103e6370c4048015008609a4194892884d309a46e1880b1b6a1ffc4038515124e240c7208ee91aaa284c48d404383e60da46e18809008624a447083299c2e2472021c92904d21b740ab852309f2249c1958043119a0ca43ba90fa84d3057c1d141f386d2195c00a852303e61ab437e8e7905fa271c6de926283e70054470865706d236846e1880b1b6a202425286d1065a130c49086b309620cc420785b3138e246c34f81f31b8a053470884d902c604ac7a8806108ce3ffc3378ceb04d11a7e25886b324b60bbc70e44c388a20bf20f9c1f3122d0da634f83691256249c261832b120510be783842f123e1ff448e43699b86202c3ff86a70d3e129432b852309f224ac49388cd0d8e130c3ba86eb1206246c2cd815705a61abc490844b06d212bc36f8e590f7a1322357c80b1b6a202465d81331eee056c1ac912a8d4f1a7c32b88e1002a14945c681a90d4e0ae461986af15ca439c07e901c8d5f30cc04a82411b8e08ca353cdc3100e363427c892b1252249c4668e271e061dd448f86251236032c656469f9b86201c3da8331065a233448187e712551a5679d890a8caf249400a852511c200845c681a9020e04342968c57186608cc86b86590cc24164642461d8dfa102a0dfc0150a8a06fc3048ff28c0b19343d145c5893638ba245ca5b1b110b4624582d08a6b005439540b3883602ca231c50708c514ae11790248a0300544fc43ad97fe0eb227bc015066d) (q (ReplayFast.packedGroup 6 0x4e474383cd03c504e606180070c320ae43fb83f7229a19c408883b7033e000446b894300c21e7208bc0c305721fdc249849502aa05440ab889b03aa15cc2fe81bb0ce219b4406898b0b32153c34583388187001c30c80c3233a000436285930a76045c0cf89228233028c0b890a88187001c08c80a3018504660038113103619ea063c0310056044a061cbd50c321aea049c06d19e5001e06180930c1e1ebc0038511018e186408283f10465031e06180930c1e1ebc00383f10ae6031c15c81190056072400a8232818f001c04983eb07e2183c2b985090386251400a81190ce2064a049c0070a1a024c2888619018e03f408283f704de1fdc679881722d9031e04980070a1a031c1f687f719e60ae48cc40c7800e1444049861907ee03fc33c88171715024e003850d110233cc30a80c3018e220401c800f0afe3402003c0930272001c0dd81bd056e1d4444080ab078a340400a91fb04dd06f60498139000e06ec3fb81c507ee15b407f867c837715cc0e2860e8273024c06180c7001e345401c802b11020fdc4068015027219c4082853703270edc0008c4f1712250c1cb8c568273024c0638d150186003c01c888107ee203400a80c30f5e08ca049c093057204e410886768273030c0638139037a181a09cc09305722b2c049813905ee06ec15c80cb0c9619f436d8b85032623da17bc2b90c5d04e606180c70bc2177c1c640938572024c19880c30c1e1ebc30581388127030c30787af0c160ae404981399fa2207a049c60b0186031c0de800f05ee024c1f483ef01fa3f5c09c84691fca12e209cc139130d0fa606180150c1e1ebc1f442f786160bdc75549878a6e12e21f4c2b90465024e06380930186183c2fe82290572182c4c3838d07d2207a4c3c0c30c1e17f411482b90c160fc440fc61904650e36291881f001e34544c34093857217f42b984e9012636a42e08f73070a36c4325867a8127262c27482b90c1e024c335881b0b5628bc1c68ec30146030c08940938c1e15cc049468586560d4a049c98b09da13a415c86850146030c049919d0cf5262e27484d90062261e01c83f48d0b0724303c00f0aff0bfc1768eaa871b181c1c686848aaf155c1cb857f1e6d261656c8aa105ce2bca4c1cc8f0c4123860d1811487470e8c470422f845e3e8a3c0c22f0f0125ee1178d1692f308bc8304657845e195a1b7c36f11c113ce27988e086cb0d94470462f845e18ba2f4c22f0bd125de82888e092df4644470496b9fb22382175c2eb11c11d463a888e082c7058c470414b829623820bdc17b11c109a613488e092d308bc7974161845e05820bbc17711c125761178cb8825b04b447048f9845e23e2192c22f064905961178164928f08bc6254945845e432a158c2b111c11e9e11787a6921708bc79a4909845e472a47fc22f1e2123f684288e091ef41ac47048ed948e238206bc0d711c123ae7c088e091cb3b2c47045b58b6a23822aac55511c1237e75288e091b708bc53048d3845e3b6a235c22f08d50eb611783ac844b089447048cb845e2dba464c22f1329229e1178d2c914b08bc50448a1845e3eca44ec22f21cd07be11781ee913334e447047af845e1eba44bc22f1f2d225611788fe8bff17fc4704883845e476a440cc4111c1094e117825283b708bc0ed487f845e29ba0a2c22f028921de1178e9690eb08bc8324861845e34fa42fc22f23d5215680388e0887710ec4704853a2ba2382426c22f1eb5212e1178d3c909345144704845a21a2382411c22f1f09206e11790d6903308bc8724817845e3be2409c22f19c1204684088e0901f08bc7b7480d845e3d5a3fdc22f20e11ba611786e88b2f08bc2cb47f7845e33aa3fac22f19c91f6e11788528f9708bc66147bd992e2382300c60111c1098e13188e084cb0994470425984b223820dcc1b911c1072611781c884bb0974470425584aa2382133c26711c1098613088e0849b0934470425784ae238212dc25b11c1097e12f88e084a30944470424b84962382124c24911c1091e12388e08447088c47040a5814a23820dbc1b711c1070e11781c2838b08bc0e242bb845e0aea15ec22f05790ade15b88e0856b0ad4470460f8c1e238230fc22f0c3d18861178620816b08bc05a427384e62382136c26d11c1184e30988e0837706ec47046098c12238230dc22f0c350cfe117833e85670acc47040a181422382053c0a711c1185e30b88e08f77492c29843a38dfe1c4c1d147b982ae1b7a055c0ab11c1073e0e78f988747184c1d147b18a161ca23d2cc53179a08fc61545279d821ee420842399aee3f2c11c85268f3b2fc453e47978266497a3caca7d0caa29fa1c9c13307251e1e08483f68f0b2f3c5368c2c8f033384138477d8136235c4908d8311451dee5018a0513851dd65798e9915d11dce5768bdf046e307a3acc39d0aa60b7a23ac25719d506d65eb81b518c1014e100805288571d6423a8773084210ac4c347738f761d6644e8759085210b444c4759913a225c220898288eb262c23a843713091d3604d8d928e8b00a4705460d8c1a23823a0cb7316b608dc55c473b98020a3464442e596b62e0c1728ba88e672f94597426b84d62f44470472f8a8640da395c4d920191c5e3ff917c8e1b3c0c6ba87ac8e170d1439f86dd13911bce91c88e08dd70e5c54446e3835e1f6a137ca5704de) (ReplayFast.packedGroup 6 0x7861e28e89078e026c11381e11e1a1e020f0c3c701b6078491a42af8cda0fe41f98033146e0de212ec0bf123d07460e880191d1e026c06d840112ba16320ddc919122a328448b4019803206ec15a81d1995205f425682ea8377006430781bb03a109167878a8483a33a3c787809b150906ee78b91a68033036c284809b1d1209144078019234e06ec74780db101e3d647fd83c51e1e08a42d241bb8fee06ec1fb401981b60744122880f03163a24284851d04ba14c4747847f1e4a3d6432b84e901361424298847f03be0f3c326851d055e09c42d286710cda1eac00c42af9d1e077c1e7864d0136083467983f70cda2a1400cc09b012e2b745718adf00322b6a12ec2450136036c40780970a562b4a122c1d10316091406d8b4e848b3a240e880cd0786422406d85090136091412e88a111fe00cc7e3844d1abe1a24340830d165a23a212ec3c30a12026c74283f50f5e0d9c67988af0cda3ac2122c3c30a12203c7478f58840b0f0c284838883e70b840d641d19fca036c0d0417d8fa207cc0e880971d122484224817d125107460f98e89124207442848de1199e11243078ea1040a25244b084cd017e0d642a0872b11b108166f7891f12361fbc05f8427099a0dfc3ef8359077e101a0f9c87903a3112428485371d1224840e8879b0d221eca0e8ce891a0a24842848537199e11244be895f117a141409980c1055d04f6086807681bf14243fa81f301be021401982be81bf1fd428483f90f5e32a425984ad1ff502c60288ccf0d1d014602885091d4101467668ccf03423abc311892100a225f44bf888f117a254c0fd834d013204cc2d9405181620684757862312423b340288ccf03a2037c09e8ea10a7205d626b91cc827b0684311892103a2022c88b91971a56454463d837502ea1a441028249027a362c459413d827a1fb2102c9a1040a152c35e83011005037e15a80df0116465c8a888fd0d7a1a6410240df935e3fe406f8245152e03b457c424581ce48a20e8c893112221bc1a68133235102c60d087f51196120c29c405180a219bc2808ea10116135c0e840519d9a333c04d80510162091404591170296273c2f04245848a166420a42458906068429c413d827a10cc45889fb129505d64a4895521c2224446e8245151902c6286853a80a33b34667809b016201443fa881b11960e2c1c18cf5114e43cc20b82c7139e221c448825d0be63132028c0511d9a333c29285930c2a00ac3038175196629120baccad02ea3bb230ac0b11d9a333c16388871126224443785190df205a4303888f22c221943848e8910f9181e0d08eae8b2706dc0d640518116034402885928bc307442ccc4d71d41164e78291fa8aff06e41394557950229cc11f8a648a97233c21988d08a77026c55f85e924e200cc732450d8bba159c31045018832105c2418fa489ef08648b544c98102013c00740198032155a25ccab9174a09045c044958c3a3672234c0011221111e04d81a8886f220c08943fd8dfa237a1f4c1df05850e261c488c300e10e26022885c86d30434083826c85931a3409c801501360b2445c8df512ca1aac4b98447068a279428042c984ce1a3409c801502620b247ee8b2a859304e45b281311b86299c45f42778ca631fa131c3330b7e0cda12ec87d110a0d6c44342518a461ee2112c93310fa10dc210898883ff0d244954193832618341a041c38cd607fa0c9c19306d2098c1a081390e3606f20c9c4690a460da4131825d0272005404d84950352089418b8191043e063416491af09ee0ccc2a586870d061a241a0835307121c7c30b84651ea23aa492181930436070c128866107f909465ef8b4b05d2321a112c3e906d20944131825d02720e24112827703372eec0cd8b30892b11a41b482630272049c0ea419b85d23092093c1250d06049c10f819a88d30da413181390136068c5958b5b05d22ea41f4c71b06810e265e28b3305d230fa1b4c36904a2097400a8389071b3c7c34743898136068c5b98b81034609d413b8b61063a12fa1b4c01502820cdc19984b106821c6c30b86130c02422c6d980371e4e1bd217bc28d1765099e04d81a2837b1ccc5e481bd188908966368bd905d22d020f1c13903ab301c5ad41c397ba32041748b48837b0ba459b40df96f22ac406f8afc8333066444584391275066621b8435111906563268939085225320c9c25d04ce044a0b3c6d30271058e383834082ab17ec727415187823ee42f58166827300544744119988e302c11a8c26818f001c0008501018e04e406583c3115a03246d4849307120da432181190bae177c1c684db0a1a066467983f70156042c6a44139818e001c32340c79aae001c492800112ea031c2808c62818f18943138d9712b5024e2ae8d20800f001c04982b70c1e02ac08980c301260adc4408d01018e058c67941179b660652063c09301560adc440800702260d8c11240c3842619f2049c0070186182c08b80c702260fdc3f588770fee132404940c78186045c305869f000e031c09c815510ee0054462815109da1a148f241518186055443b80150c1614440a8872882ab030c3058007022e031c28887fd07e61cac1e281510e5246dc00a81c90a8615b4325907282a30c0445241398a221fdc0e2811d0e56447a08bc5110c160ae43fb83f70e560c9c08e87288187030c15c87f7022e))) (q (q (ReplayFast.packedGroup 6 0x3c424f87f90eaa21e415481be83f3073476c84d903f23d42108c9e5032206820fcc09b014107be04d8df0839b3b64094c0f509b240247a8406191e638dc473400f9d1212d407a8ca91f6e387c030811b0136003c0cf8189199613647a8854d0e5e1b04064c3010143094c1c4400f896a03d46548fb71c3e018408d809b039a07bc29884d709b2136c0648f510c8218fc351814106a20e245b181f904de00c445280a1001e29a409441f987121d5c805919d0226083c1b741ef839a07bc35881ae83df12d407a8ca91f6e387c030811b0d1a026c7a8854d0e5e1b040f788b3117622d445b89710782107c099849f1d922d1c04a830b01ed07be0e68345096a32a408d868d03f207bc55d893283f303d40fc41ef839a0d1414841cd896a03d46548fb71c3e018408d809b1ab62794382830107110476197835080c312d465480f500c23edc70f4061813637c408d80f5096a3a247578531020a067c26b84d91ab63d440308eeb0a9a1cbc35886c080c312d429884d91ab60d147a88eaf033e04347448ca902361a3407a811d041208440e68a9300c2052410b88b680c3246c71c806111a9047604d8eaf02161bc41a284b5033e04347448ca9023a169c10881cd0d2e23320e6c217126610c44a0411d836a0aca08dc4b50a723b6426c8f5103de356c1a28b671ace141c26b809b023612d407a83091952387c08e810d020a042c0cf823b0b72073477582711e9a453c10882cb0df624ca165c291116e22d44b8841f18dd0a461c08e5712b109363f2840c8477084410b88d52276250210bc381116622c41d288a283df12d40f7823a842322ec0fcc38112cd07be04d8b67023612d407a83091952387c08e81f904d609bc62c856d03de487c35886ca83f32d9c2c3809b096a03d41848ca91c3e04740fc81cd18b107e604d84b501ea0c246548e1f03f1047610882170b5e16ec07b826b1fde24ba08dcb67061203d425a809b049a047419882110b5e16ec197892f04a61c446d682d7001a192408d42538bc6175c135411d849a04745b382cd01ea026c7a888411a3231642a28388849b2d9c07a81d1842e0b0a08ecb6701ea170c16180f516ce16e42d6892f039a12d41848e8f1c3e026c08e826e839b3314324808b1aa5047607a8b670b8616e436582c30b5a24bc1a284b506123a3c70f809b0a423fbc13591b103de00c400d832d03a245e44928879119a2474481891f04ba073208dc26b1952387a07ac11d01ea026c08d8019023a03d41968331123a248448188cd0726246a11dce071ea107be8aa88ef16cd04764e38de11d1213647a886390c6a1a8c04d811b91d2050469440f580321b44283853f201e26fa077c5e30ce9039e10682bc8047039c12b803104a6039c12b8209006207142a2811d12f20bb411789ff112a0c9c816844b003633cc57a8a07138a285c4da811b1422008c5f389928047008c1af80f50f7d039e10480ef03de039c12a8307121204e4226844f05ba2efc2d982e7047627fa073c20901de07bc225844f049a4744073424d89ca13542bb847281cf082407780e703df203412c40ef8412112c00d8cf3002a0bfc18080e704b22bd40f788d500c22502073c4d50896006c67984e307f6116200dc01b04120fca00dc01b01ce1fdc10782112315039e1dc8015003600e42258f4d09c6113c26a80e712ee280412689ff04f226d426482ca81cf006c1dc8015036e112c7a682911a1e02ac50083f9145a21e407780e713362b3c4dc43f9802a285432f91f485230ee41fc82908773006c01c848908fe34048d183b888a721f4154896687f3006c01c918887e7006c2258f4d09c6122426a847f133211d41fc43b9841e0eea132c1a11fc6068a00dc3f305fe0fcc180845300360994244847f205a095c1dc810924e1114e1f98453002a2802229c01b07e6005457a85db089e122423f83b50766206c22945db87e60054225848908fe21f41da8a15159e039c4da445380ca211200dc48908fe0ed41f985db229a00542258a1d00362482148c0150521006e3bd801b08a5176e1f98265002a11662258459126628d44d383d91421114e4d1845313550fce1f98a1f08fe12241dc833f032645bc27284d50e420d02173c9a3135a0b9c4d245b3939628cc1738a0a88e71c9c23943f3891211fc5c283b284cb138c24484d508fe0fcc1fa83b50766206c1324599800a1eba2c9c7130db10bbe17791468adf196c32a8c5e8a97113c09087aa8a771ce454c442b8856275229bc573006a0712295c1b5113a48d2286c61f0bb637f42b7922c899b159c33d44818a16120472a40b78fea217c05b8bd4889302140b243c58f5e00148f043bf803249c21c4cff104d50c9604d87b0861b23ec13642638dfa356c3548e1d1ea21b4437a866b0e46005418b826285d7141c45b42af8a8e1a2a139c09b11d90916336832483c31b5c38141d184361d1a0c3c58f23e505f60608631030d03de55f8272803303dc00c887881ef112449480f70fa239a40be89211a5e22aa0bec449125203dc65087d081ef05f468281d101ee25fa0e8c17d0892260207bc01902fa224c0be8d57118205a46c882ce803300647f240df80ba24fa00cc1d101ee006406d809b01be36ba0e8c1d11d1e036c04d824481ef1424744801903a203dc747817d01b6026c33682af03c2091615a80770489) (ReplayFast.packedGroup 6 0x1cc0c9826d042a007c223927f13b2011a00fc055001a02540398193019209b410a801f003a04e400a809b034a2dcc3698683043e0b5c5c8833501270c642214055801a02540398193019209b410a801d002a01540148d0680ab007c04d801d0352049c0648166803f003404a807303260324136801f003a005410a8055067501ce064800d012a08f400e82ca803f00740648095001a007c11e82190575007e00e80c9012a00340c9826d0432007c33782c2803f003404a8193019209b410c801d0126011400f802d075e01ca00fc00d012a064c064826d038e19340498d37043204e400a8c71003e30846118c1d1836157491288290f861b3c4029095071e11440cd89cd0b01007e0c9809518e20fdc56181930136085c39d807d0baa007a10bcc77051a2fea00fc55d003e17dc414882b0f861d8c3678805013e0e3c21e84511db9071e0068095032603241368219003a0b0a049c00d012a064c064826d01262ee410b81c718460a645f44217801a2c2c592828d160d071e0068095032603241368219003a0b0c32681c7052631fa0e3c5d507ae0a4c5f1855f19da0bca049c193001a308464482931645007604980c9012a003400e823d046e04345ad401d812600740648095001a064c136810316460a4c64490b1051630020b9c19304d9024e00e80c9012a00346108193047a04343a0401d8192025400685eb061a08e408182b7012600745dd8b0b183a157c24683d705e61d944169225184642c45f481e5183e15ac1d785871fa90076064800d012a17ac11c8369003a058e1eb8b9e803b01f4064800d012a17ac1868103003a1d94416817302c641520b9cb0305260a2c5f190b117650076064800d012a17ac11c836901b6027c00e8b5a8127032400680950bd60c34081823906d2036c6388173003e024c8f8809f00fa2c2a049c00d012a17ac11c8b730eca20b40b1809282e7032400680950bd60c3460d8b1f05260a2c63b90b117f5015690280548193085c18d802b002a083c0e380c90a86352c22d40c9888e085c0158015041e071c2a88d010b0a025418d817303262e1406d824b18e201f40c98139013609f41af801f013e1d843b287c3105a0d741b0845105a2320c2d080c90ef90b4609c85d50cba33fc643427d80fa064c61e8c350baa007c04f83410eca1c1c86d424b812a0c6c00a8b85005605cc0c9820f1a0219f41fb8c7112a1085e0158015041e340404a831b02e62e1410b800d1812307c0c98c210cba025433e83f712a1085e0068095063600ac0b9819318420f5c60e4173802a21340b941bd841e1d7a0b9c00d042e30f43168ad6811f2f6c17d80e90ee900361a0801502e60b4437e8f1f001a3d4419b400d867e0d040b9801505a23c7c0068523049604e4324855b04fa023c0de42d185a205ce1a080150136068c1ec855b028205cc225850f07260d5c4e9847a87270d04287839287b3026c0d18fe90271003619f824b002a480c00683368727148423d8649237d0b8e10d807485af00544f28258801b04e400a8259035e3d441a085e3092a08b40a0800d05ae06f2164c13915b22b141718aa080ab00548e9404780520054037807700aa011c1f186d104b109f609c8a0d13e20b8c4e8425985a207de09c80150136068c0fb81411fd107de12c81f70136068c09c827d0592075213ec09b03462d6c0ef84b108a204e400a8393172e422c30c8193059232d45d282e507b2349455c41f78136068c1048b81065e07dc5b0827d2305096604d81a3068212c409c80150d56143c84590291a020b92026c0170099039e073825887e712147b643db8412225a09bc8bf026e2602077c0ef04dd0ee64259066874b177430d43a3842e30ca1cdc0151fba0d021c9c45f08ba40a4172437d8a2e45fc1e084d083af00040eb435f98ea197463943278c7217fa185c3071526319c1cd8c6a860f0c1c543839d18d10c1e1cc86ea85ff1a9435a854e85db0bb432f846685db314432e8c2a85cf3d347498cf285bb08b43248fde85a3005434742cda1160cbc68042cb842a0aea148c0310ada0722129c8b9086a22ca120c0a70afd050e01a91a307b6050a10bc2170477090419f8c60842f0cfc5724211954a21c2047c71d0e2a12f404741f98116020418641cd8e460e8c39241bf9d1e39947448f5e832f2584212894883230df43a7417d869a05f2094c9dd0e69047616987bc82372bfc0708ab881eb258c449842112ad03c63fb83f68193000446b408597c6308c11b8af080c314e408592708087021405a400f8192003c08d868d01ea0b0c02181971ea218fc32086a3065e04740788060823b046c36885070a7e1a847be40f18086032400780f50586046c1978209032e3d4431f86410d46026c901911c80873edc07a84b5001e032416181971ea215343978d5b19f2046c368809b0a4206fc08e80f10322010c26a85090a0e04a424b91f90d8233f466281b71c4609c208ec11d058506fe31183310d81065e19881ae81e312d408d80f50da214846ad8f510322063439781971979010e00781a1019203d4161811b0a42170c19889e5035e08440c68f510e5e153416886c10086141c42c40c98236026c0e68ed909b23d440648ed909b23d440e6811b013607e407888750b0a2394002864881e33b64283811b09e2003c34680f501360cbc61984530266)) (q (ReplayFast.packedGroup 6 0x345394221801a2c5a10fc00d160108660068b12842f003454c4211801a302a101c00d181d07e60068a7083ef003457241f1801a31720f6c00d163907960068c4883c708fc0a141c7801a30520e0c84b001506fe000895a80ff12dc2d68d2680430f0c8d6400b801a01fc005923520ce2e6c305810b1fca008203fc00d00fe002c91a860b19f106d600681ec80ff03740054021801a01fc01041a5801a419a03fc109021a0702005c00d0c2e0ac403f801904e21c8c0df8e8f00163a247af892501560f3c006826b0c8e1c1c05281a3034a2d140a1905510521e641f48c36834b00345f0864f17be130c17b41a3801a318a052c00d182d01fe006861704e202ac2e3400b801a01fc30b82710016348a03fc00d0c2e0c0c391400b801a185c138807f001606fc391400b801a01fc30b81ef001609c405280ab01a600644928647123e21e43028e2080ff0034158800d0016185c13880a501560f3c383807f0346034c0d486ee8347003430b8271015609ac24582c3042a0346006802080ff0694068835721822da45ab8b8f15f6175403f8cde8327003437887228193003469d40a1801a0ee2027c00d0746454c6a4404d801a2a12023c00d186500f60068047007a064c326814317ae2c74542804f0576013463180a1183203245fb90350e85028600685d305762bbc1e78293182e091c1088ae4809b0034542803f17ae19bc60c8c5d18ae0394026404f801a00f458e819318660a1c13f828318c62fdc2d38c48808f011c0c9804f001a2fdc85890bd063a1d0a027c00d008e00f40c981b5009e2c140508bea809f003402740a1801a0a1c5fa804f9a9a0e22023c00d007a011c02781b501420a6413f8c308143003458d82811619013e00681cb007a050c5eb8b1d0346315c2468ae522e63f32023c047009e0282064c00d009e00f406481e516020a645e940c9801a2c5c14c8c5a814300340e3404f801a00f433787c4808f00348438c32807b00340c98047009e072c05080f704d607e40f1803c8143011c02780c90e5a19340a1807d03ee02841ff800d17ae318c2af81e50ba607c484a8c5d106220bc59f879910022f1c67385f518ca0b8490887070ad21bc467b41f7801a34345eb40a1801a0282064c00d039618f4064866f038f433c5eb40c9801a0322027c00d0326071c02740c981ee1e7c01e404f8326013a023c193019201f4023804f801a2fdc862804f118e45248798270808f0324023864d028600345eb8c6318ae174c1468305182e091c57241f18ba607c20cdc00d150629f451e85d30609032600680470326050c31e866f214a2f5c0648c5d18ae2fdc0f48a8501431e7c02289b104e1011e00680a1001a03dc02380d522920e2c7308e22808f00340fc826b045a17442f28f2b0286064c07b8047036244cc32681f7066a0b840cd83cf16a107de2b08f6883e3160c31941e38f3e3bbc2f341d7801a2fda0e3d0a517ed06d600680a0836300345eb403d801a00f20d1c00d0441064e00681930142064c33c419b8abe42640d84047801a011a0c9c193056a227400692350569064e00680f7036a0ad20b9c03312d1059e1cc83d5212648020b1ce8f1d62341488d8cd8828700346304123801a142c89486fd0e9a048c462887b24e22a7c29a88e88273187c2668620824f205c4704123801a1ba45d5800d0dd234d208fd0b70db103a60068c5681bb00345cd40c9801a48d42cb81b4813f00346a4409b801a1c8a049c00d171901f6006852a80e7003491a4055801a2d52023c89d04d5007e00681b4803b00341d1401587323072006c1d706820cfc04d800d034607dc0c98139002a04c4595839b1bbe0502006c8ab124e026c17c84470682007c55c801d14be0cfc0068aff01ba21e2006c707001a2dcc00f8ab9008e09545c0869b003a297c12a8b8101d2064c5d28707002600345b981630baa01f404f8765105a09d42fc8b610aa61f745d1404783262e9400e8a5f001a2dcc00f8ab9008e2d6c02a8ba700e60f3c82a88290f3239dc0ef90a5238d01ce00e8a5f003e2ae45cf80eb07ae221a02ac28d16c234dc5d181f10c9e2dd200fc00d002a026c0d4801f00aa09847e880ac80ab00345b98139002a026c0ea86d30d06049c10f84bf05ae024c19b401f813606a400e8139002a156c0a08d2511fe322c228825b04c20f3c6e98b5b05ca32d422f8b96803b04e400e80c9003e015403981070da501ce0398683043e00740648107021203ec00a82d715fe2e0419d820323750326039800d002a111c0648683043e0b5c19d821504062f0c5c040c9803a111c02a801f02cd01ce03984470272007c00e805503a901ce00e8055003e041c0f14055802a463200ec01f003a04e400a805500e606f45ae8547130a087c16b833a80e7007400f82c9154204e456282e915e60154341821f15ce0034568801506660c645644047801a011a00fc015003e01cc02a833a80e7007c00a8337019201cc691811f028200a4377882701f61e7c19091250f990326083844680e7005400f833b0406003481e82670815007e1cd91710052005400f80731a461e840a08259023e12c436886f5092e0eac1714073803a0e6c09c801500aa0ccc36a807322162b145c283d30016050a039c015024501560068215041e011e11e8172803f148412c401d801a005404a80c9003a) (ReplayFast.packedGroup 6 0x3a6a0bac3451235049e09380fb020e14e40ba8dec824f3a2400c8f9f24b1022e74480190cfa19cc045857b1f3e049c138810924e20ad459a4127824201f415a807682430adc15c91e31025022e74480191dc600b47a08cb3008a41a202ac1211bb9004e00985fd07de001c11382328027001c009801c809f165c1354013800e004c13585970cf1004e003804f0cf1001e003808b0066020c02a80130fed0156045803300aa14d41d0408b80aa001c27084e709b60f2202ac3ef0bfa19b411380550fee07d41e94055844e0692009c2b9057d001e009800700aa006c85b87aa80ab0ebc003c01300aa02841b780550032102c15c8007024e19ec10982330226022c3e541278572049c119440b803214fa1e4c0b7038d0ec635c809a802701541d8857906de193400e81f5041a21fc0fb81d7009a07c40a180e9002603ac3ac43b180aa007a1b7c36f0fee0ebe02a90b704b7007c12d87aa86df1fdc02a81a500aa212c3f5405587da0fbc1b783af17260ec43fb83c902161f2c02a43d9892616521e4c7cb04d50ec61f783af07da2e4c1b782b90f96027a1d7c3af0eb60fbc04f83af04121fda1d7c3ef0066102c1f7803307433324039436f87de0dbc03e801b8896006c679436f87ce0fb485b84ee81df03bc7db853e81df183415b8ab3056e183404d86f3032603bc1b741558b7a12dc35684c30942384c0aa439f90d642421c8c00112e90db61db891a86cf135c27482fa868b2e8c5cf8397172d0c6e36e81571ce901a60348cb285e306dc35f424d836e23320bec17d099e0932160ce931235060e0b484f91cf6060c23884791e920bc2126c0c102fa372c2f884cb0f1e11dc12641518226428c1c941238a120f0c7f28ca90906105405c80fd1daa0fd480c878a80d301a4080910080d312cc1c18069076a00e4019836706da35fc89084d70a163dac419908d09e603da01dc383096632ac6568d5309c60f24321858f0b0e47a44f78745007502f605f90391a8502760af8de109b2353a017ce8902be00bc0d0815f12362484455801902d202f448e813306b6106c24d883d02a2027415b40bd999e247a017cccf0032003c0af891b005e379c29c8921090a37b426c873d0e7e18941a280bd024647dc4b041238032003c091834b12a5048e29c84851bda136439e86250f2d02f645e88b3116a3d3c22a402f999e0064007815f123602f445e88b3005e22d445b81231a6622fa05ec879199e006448d80bd129a256404c82c0817b246c05e8878847b10941bf859d094e1b0c70a862b0fc61f7c3e78835073e36e41ac85eb12dd0816102823c849f0adc33c415f82be246c127887912520004491800f033e062473c8309124e188c7f2891f12061a3449083b11239093e0af891b12520004491800f1cf20c2449389030d1a093c70189250eaa16744288f6482bf246c000815f10f2248c0078927049e24946a38903069e1b747a5831a849f017400c8ccf123a247c04c824f059d0c6e02e843f0b3a0aa4334883f10721de43e987ff1dc2373449085070741099e21f8c7882bf000448d89230e0e062448f8517001e249c0cf8d2f1a6224840af8903026605343648390807b0cb401e42638d1a0c920f3cd7b03cd048e28583d908b248ec09141af84b208e41cc830482ff338c1d740a5863601341cc80e8807b279413386d1007a1bd470e85bf062e0cca01ecd9f0c6a06bc371803d04ce098c007852111d2403c258825b008e15340a082ad24060ebc003817f0a262e54052454d801e14fe0d48092807b00f4258c00f1e3e0ab201ec333056a0ae410481fd007a19b442583d284cf23a425881410262099a29dc001129d14d608580928a57072c47e450d8466212c00e44f388a20aca272c0c903c5119e42f822b08ce49c2268c545197d078e02381e303611336938801e85db212c119400d801a0bb2077c00d01dd09060068240855b003415644c9801a14ea261c00d17dd12ee00685cc892f00347b141cd801a073224ac00d16311236006856e891700342c6447f801a169223dc00d0aad11d60068c1088e700348a1446b801a1432233c00d1c19117e006846a88bb00346fb445b801a1e9208cc00d02311166006885288a7003442a4451801a1e02223c00d0f09110e0068c2c886b00343ca436f801a0dba206c00d09e5102e00685e8880300344b5414b801a052a134c00d04d105de0068176850b003414243fb801a1002144c00d05110fe60068a588563003415843e9801a242a0bfc00d02fd08ce006823287c7003468943d9801a44a21ebc00d113109be006826e87ab00345d043d3801a36021dcc00d09750ebe006921081ef003407b43a3801a298a1cdc00d17810e260068388872700347e14369801a2b1a1b0c00d17590d7e00689e086bb00344d44341801a269a19fc00d15bd0cd60068bf286430034392431d801a2b6a18dc00d189d0c660068a7a861b00346064305801a30a2181c00d0e510bee006872685ef003458a42f3801a286a174c00d18a90b8e0068c3085c3003454142d7801a316a168c00d15c50b2600689de852700345e9428d801a2eda143c00d179509c6006827084ff0034532426b801a09aa13ec00d13f909d60068a1484db003459c4267801a2cfa130c00d1675096e0068a1e84b300346154255801a2b72125c00d155508f60068a7c8473)))) (q (q (ReplayFast.packedGroup 6 0x642ee80910f5e04e415c91e28123177412491fb0229017e004810d00be361433c867b0bba16fc8f1822c80bf0024028c19f021a015c74486790cf617ac2ee859b0ace0144306805f03861b6c11691e30d5e43aa02fc927004e248414e805f0d22432202fc019004e249c0488921053a12741a284fb10ae4322028c6790bba00641a68138801301440cf805f02c2017c028819f021a3fbc0044091926622cc15f8954801318e42f18027003202441168009019a1b6c2a78de306a20784297831f0115033630485550b6a2adc07b405f80a2178c013864b045a089c00285870a86067c086862500ae00647448acb06f617ac306805f0a5e0ecc8f191f90539022e28e87ba80bf3a2476c829c80a33fbc7a0812120160452018c1e710c9009e00c8ccf004e00c402f808b10f2014415b80f701f6038c08386251d5e379c49380cd082a135c09e40cd924e188c0c4838312361a741a588b3118222dc7a7811315c1030e259838324460f42045c0c31236036c02f8031004e006406692271fee03dc045866f24d9022e01380310032017c74480c3123612cc1c183b31f3e15d404540cd8186246c06d805f0062009c00c806b00fa0332061c38f01b6017c03b8031004e00640619259056a03da066c2b50295030e0188027077e007a057c921124e02bc06181fb0d220186363807480bf03340308e8900be00c4013801901fa45cc3378119056e0ad41d04119923611441f18f55000a0e741cb8375063103f60308027006218dc1c440cd80c23a24018802700320e0c2599179220e267401980f680c3017c030891b0ac247ec65640c399d22552057cce91269018603088791d1200640ba4075826637aa030c02700c2135c20b827b00c2135c7b5891b0a1613c40c48e89004e333c00c8eaf124e0d2c34e88b311820bac3498f4f0f5a1b1c3f9884f10b6166c769881080c3009c02f803100c21fd412740618826105c2418533020a03f407b405f9d1200c401382710032017c7b0803307060bf202fd179123600c4013826b009a014415b805d10f10146018802700f900c6018801900a2141c7a68061123601d405780c3056a21e4466805f0099030e15d820d08b900c6057887900ea00c401382c714ee09ba057c0750062009c0578a9b04dd02be02884d700ea018448d80190a0e3d340618105015e105a061c07500c2246c00c80510a0e3d3409b80af8cde117203ac05109ae02bc20a838b00e902be02280758056018401380750426082c33e40618062006402885071e9a135c013838309663bac7b583b30cde0332018c01900a2141c7a684d700623bac84791788063006402884d70a16333c48d8031211e105c31280610312041c7578927069622cc46088bf0e1a0baa030c0190062009c9388b3504ae030a018c91b00a20064018850b09e2333c29280af0312018446980fd1d5e249c1a588b3118222fc175835b0d8e1a4442781ad0b460932030c0af00a2006483a84d7082a120c08c8061056d046602884d7082e105424984830c6e062484484d909aa009c667851d0cfa0d5c860811902d623a40d5813104d905ae2b6816b0a9d02be00c803110f249c405782570102122a0b5c2af036e162209ec1890c46173c1a5891b1166230445f870d116d044e6ba8f028163117448d405180a200640588de1123633d40898257077e042422e4113803202c46f08cf51236008c0288027199e147408980b7097637b409e82bb0416117209ec189021a0d5c8608306822700640588de1056e0ad443c846302ea246a058c051004e19f2028ced90032378402880b10796044c43c813d042608340b582c6827b15b42e58a450b161062089c0510032378467a891b0ada3b646678189194a172c15c8213022641d41ab90c1035e084413c821881633b5c20a4051804e01443378ded016203f4066d00b04dd02c60288ded003219bc01381a1019a402c0b5826e80a337b409e821b1bc23b6428e80510162062c25e856d2112104c2e584890cae06da09ec23904363784013826f041a37b409e83a1a1f2013211cc21b003200c4822421b804e19e40828dec83f308e413f823103f1009e0138e89043619ac936891b00320e8210dc0270436009c3358501026e040493680768743461c0524175924233a448e41378a7237b42418c7c804f009c63d891b00323a248c3845c826b121c0c78538824f200c10e88cc81c703ec08380e2804f04d40938027003218241df81070a7202d424190f0826b006409a81370c123a247cf81750a9201dc15a867b0c920e4a0bac1370c1200647448f9f026a453401588791e4a0fea09bc01902ea04dc8a6802b0cf6175c31d87db0742188209bc17500320ebc33685d7026e0e4a0bac57302ea0ebe280867b213a06920bac57302e90d161a288c0826b04d42b9860902ea1404081867a82eb19b406441358bd604d48a6802b0cf6175c31d854f074219ec31d8625031205d21d0c60d08be1bfc2859181064105d62a78e8900ae333c14e8ed909b20abc0de4137869a188209ace8900323e7c48d818922ea015c2f58ccf02ea04040868501194a0e4c31285d7069a188414e88eb096a1bd435188e9026e04d425482da826b22cc09a88b6869b212c306429d9242249c14e88c106de22fa14ec345069a0a721b7c6c70d2213f437c8bb11e390d164c082bf8292) (q (ReplayFast.packedGroup 6 0x33e41b481df01b60104031408782863d9c3e4875d0732090c0758087092a34dc15e836103be3aca043c55d002a059a041c31d04860a1a027c013003e0014041800c802700140068013009e020e33880b0809f0014058801301ce003200ac1df0579004e00280b1038e004c006856d041a0aec8cd81d703460a640cc81ec8027003400288230161001600a800d000a0aec0098209003d010e07280eb042d0056002800d002a001c67c4015a4e20016009800d000a001c15c87f7002a00cc0218072802b003400282b90fee004c00f40058026003449280050066042c0688623026e00542b5910507ce3c8a00ac143077245cc239865b08e90016009804f0136004c0a189250a36020413881431eaa196c32883e3002a15ac2c38451198a0014890898c809f004c00f80130286013c28d808181a23a3c8198cf2809f15d4027887700721ae453581731eb9013e009804f03de0342027c01304e224944a381431eaa194400ac2d104860a4a009c0870ae2013c041922d0102212c00a8013124a028c01b836b08ca246c3e089270b3a1dca051c04f010602040d581731ef5021e0408571009e020c4648e5907d1020e040884b002a15c40068371113e002a040c0811096005402780130ae2003430f88f907ca25ec30d836306e2176448d80870152029405185c901060e6c2a580b51d1224b205ac0c5082d028e00680a90412028a054c0a90019021e00a804f0c3e0dc42b8897b1096004c0068087015311fc17081c5041a10d44924087802a013c30f836312360dc42b8861b12f623e4040884b0026003405280a90b92021a054c00d014607240fa925b01a2188c4928927020a167416b833505320882052c91b0fee1344051c39b073a1dca00ac04f002615c400a8cf306f20dcc00287af010f246c006839b001611fc1ce88f91faa1dca041c35d04fa08dc1af4015809e00541f581728103013c67c800c802b0054027c013001a001c3388749009e06cc7a681a4809f19c400b81f103ee42dc074804d073a03ac48d887907e612bc15c83d90775004e00683ef0686004c00a86711efd005630f81ab02e5004e687844b06860fbc0198571001a123c1c38385074e0e0c009861f0356396446d4013931e005c0ec81ed01d2013415c80e510f10036069800d002600cc1f783430ae2343c25780b50106021c0278015091e0e141d3818f0db2066a027c61f1192396408f401581a6003400983ef24e20d0c68784af1ee63dfc40c80c88027004c00a80d0808f065449b894e802b004c00680d3008e02c42b3804f0c3e0e941f8801501d9013e0238013001a034c02788c90456002a027cfb7001a004c0d580b11bc2459a023c0d3001a0f3400989250162011c2d88587123604f40d740478162004c0068047096612d48b34047801a004c6548e550c3d00560d781f907aa00541cc8231050d004e009815b01a5004e00680d310f2122c04088a10191003600688790542011a006c14301a6004c0d8892502d600342c3812f0152028c052856b24620fb466b81970522013a0cbc143001a05ac2c385ef103a1acc1d681e1032e0a8c12c40a58362029448d412f802624940d8891b0286034c09781c319ea197c0d741b1802606c40a141e19cb2383a0e1c14304b2116c11a9075040506c60688e8f0966395428d401381a606c4009815b814a139448d80b11fae2062097c91b01a611ec22d815b073a04bc22341b181a6139483a809e82b711ec0a1815b035d005600a830c81a7034c00e41ab8a1603420cdc7c70c41063e26c85d91cb2260a069c233086e034a0b9cde101a104f607486590345034e142887880fb14443e5830280cf0c04194401780ce005c48d81f1009a0e74074406783e201340f581d6802f0e3c058864d00ce036c15b82b90fee07c40d8804d002e075a033c003057621e40f8804d03ae03a407581f704ae04f40d881e90285000e058864d056a001c001891b19ea019c002803300fa1ebc0d2407d82863d5422883e3073a066a033ccf51ef601f2001c0b1056a001c43c81ab02e60fe487a8003209a12bc1b580d5241a019c0c7849901a619b41e940d3841209c2001c1c30006001406980270351070e7a691d500f906ce2cc91d4835721e402680e901ca07b200bc559002e0b7a0cdc19b04fd05d60ba81d68333041404941758cde068c14c81ed012643d414b81e4821f043c498887882d705ac32f865105c505ae13b825882c30d2c459415b88b608fc1cc8286827b0aec12f40b1876e02c2034cde11d1e12cc0138068827324744948903013210e42f68d73124237e43ec83df06b23a7a02ccf791ae6016209bc62305cd048648f8927124a247487e892a82330ce40db833682271fec16e822323f503f637285eb04c503ee0db821c81db378448d40e38332253c443844112a103863ef841d01823fd47568e430805033629282f8812306cc49d405fa412057a028c88d08662542025ca9d009603840768b10809730ec5904009804e0024241804b0a720434048805100be33f41d5867c8123009c0078d6d0cf636142d4405f8012120c29884d90a723a24025849100ae009c0288cfd1ada01b439f8339062e21841938dad0d1a248429487f90eaa04cc0ad40098012017c11581090cf1017e004805f1d5e3d0404886790ce60ae415b91e3221208a2048cf411bce) (ReplayFast.packedGroup 6 0x2340448592805b443c86084be80173d3401c857914d6019c67a84af0036001c421855b0f42002c36f8e5905aa008e3de830280431e8c492401d84de3ec40874015805a125c00a801d0042026c355833a803b001c00a802d003a008c10a814a8047008400e802d000e01b415983771d6e09a42a3810711d20b9417781d4804300b424b83b1002b007483c802d000e184c306917524fa29ac25783a9002a0084011853301c62e7a011ce8903510086010806d06721ae425780070399008668484af216e112c003860d065a0b4c1958323124e23340218065124a167c3de8dff04a2008c5d78e550041008e032906900462e62021c00710922ab2011c023124a04342e780208047068429980e2802b49f41d4802d000e184c5359175003a41e401188431d12001c30082ff0afa1aac1c784af0896183419d833703be01b410a884904a200540d38d1b16b62cac0218ba3024a484c7cc4023895e008c03691d30675008e0038023095e3694003860d0c26180419b833300da005430181168047212430680151a362af4534401d805a15e47a68a6b00ce06f200ac51d09ba137c270851f216610aa005c60323b1001e003800b003a008c023400b801608ac00a8004808f001c286402385f61c04117809e8043020c8908046802b013400380dc80170bb4003c0e900160084003801919f1001e01080151236002c43c8427087e10f400e893b0c16001c653895a8043005448d800b10f2028400a891b001621e42138433087e0144013894c8017002c0068015123624942188425010625347db80050312249c086816080170034010869f0046002c409804b00e60f8c24689248097008434f800b00fa005400e804b07ee3c2c68f400b8046008400a891b0016020410580870216199c00a804b0135021e005891b003a11743f5804b0605020600587f70f0e02c2011c0210d3e008c005820d205a03c2011c01d0f960bea010c611001a005400e80231cb2020408580ff1bda008449640818046327c00681c1229a0202011c08f004613ac039801511c60704025ccf30d7221da011c08f010e147c55a91d70786113c0118d150096238a043c00d002a023c4968481078e3efc043408f803a0c82043c7af0015005600a800d057a01b40024015802a33e415d860b000e17040a383f7076e0f1c0b2404b8e26096a00ac01524e221ec0fb4015803a37840068925003a011c00a81051dd611ac1b34015801a012c15e8925008e3bac27584e909c60e0c28f806d1d9e04444938145002a3e9c1da404b801a249402380cb057a00547678926803b135c288850b01d20074025800d124a011c0418eeb1b520e0c0828103002a0af492a89268097012c2878511010e3d34074808f0126028c48d80a5072e0c7411d8304814b110c11d833e81471444074804b011e001400e84d70a16024c25c81011dd6011c33e89248127012c2888087000a007483a81070159023e043881b00090076025850f0a22021c7a680e90a1621e493880a11236007415d820b011d012e2878511010e3d34074850b09ae1c64049887924e2028448d804b05764534047c20d076d012e43c8f4d046641dc025867b1ed6206c2e08537011e0892025c233102e012a050c43d0866253a049c0870a2203a428584d70126028c1078573014210dc11940a38a161444043809309ae03a42b980a10f5208ca050c00d03b624940238f6b0105024e04383cd041e0012043c0e90a16144426b8093010e0284051810b0191028e0d2852d213a003449280471dd6020a050d2710141021e074850b0a22135c04381e281271394074850b0a22135c04980a3001a249402380831ed63bac0ed87a702060e8c1db40a390f249c40d2909d0235024e074850b0a22135c043c4cd001a249402380831ed63bac89080ff08a1020e48d893d0862253a039c109000901c60c085250559018e4f6887880a738a48bd404f89661e0a022ce5b123500fe254840f08ad007e022802b1d1e01c200bccf506ee3dec01f4003802e000c0c9867c802f007c07780170d5a23a4355800d048e095c00589eb098205fa00fc003002e1ab4027800d00a6071c1ed801e80a722942338072809f1394452801c8007005c356860d0006013c27283c50465013e006853e8007005c2fd8a0f0c1a014c064800d0576077c0fe82cb0005005e04d860d0c16018c93880630136183402782bb0ce208540fe8016809f018c04d860d09ca08cc1e2833102aa013a031c09b0c1a0034272805304660d3404d40539fa20cc41e6404f80ee0aec43c88cd035243e4155404d841e0f32021cb81173e19845d140418b7e19ea01fc54507110056492834b04a5004e185836c801b0adc049810d000b0014058800d00260aec100817519f1004e00985350019004e0098043002a087c020828d007e0a2c1b0403f8026001400a803f0162159c164835f009e014c0064015802a0106425803e802b013c0068015008201340218013099208dc002830d0aca28fc0b3839a808700fc006909d0082013c0098cf9020a49ea020c00d0082085c0278cf9020a092a020c04d000a0c7401f804f001a02c412a83991236159c05c834106ba0af402985c306d2091414c82d0807f013c0268005002628fc0068143010602c47aa8f6707321f243ae80870082010c24a803f002a018a020cd37057a))) (q (q (ReplayFast.packedGroup 6 0x39fc0bd404b8a0a3f6c387853b0bd6031c0f140118012011423483490002036c0d4804b0a0a1be475f88651af6013404b80050e1e092c2248010809b0a7c466801d0e5a1c1c0f988e9066223a414f88cd036e0d2475f88671b6a1ffc49385271c063f3c72081cf16b5012e02280db0352002423483490d9a0534000801d124a24a400380030c1a249c02684ab0ee21d546f487b51b1a2144466841106221cd43738e41056a19fc140882516f90116009801d0e5a24940048019004e24344a68349008a24a47298e4d10f20d4c06f8099151649645734045802600743968925004e24341a4800900021c1c0f98ebf053e23a443388cd007f1ffc6da8331124e00fc64a91c11f9d00e64808d2f0063249c6b989208027004c48140258062389a009c631003a249400486cd06921cd443388690ffe1f940098929000e18340128003124e012c64a40259ca63934022887880270d2431886cd0e6a219c6dd87e7119a1cb400480010e0e07cc4748013004a0cc428384ad1bf2249a012c009003a1cb449283490c621b3439a88690fca009448d8ec71cb614ec43c80c7001a1394229402580120074396892500261c1c00081f311d21be41a486310d9a1cd44338dbb0fce23344328d7b004a14ec8578fdb025a21e2012c5c106c6368c68583b70d1a10bc49340138e0e1cb400081f311d20d2431886cd0e6a219c6dd87e7119a0cc4493830f1241002600e80090072003c25a89250032009c74485310a1624a400988a9118201ec45988b5116e0e5436686f9053e2abc8578445093e3ccc466891b0ac621e2009c0131232243400bc63102f9004e1a38d8723ee25b2004c9270012004c00b82f910f202ec012892705f221e405d814f1cda482c3c68db5009b0134701891a802f004c0048007124e007445488bb117218340258d5c802722ac004850b000e249c00e81690026241421d845902921bdc4839111193a2462009c009000e249c00e8e6d0f1a36ec48988cd124a183421d80d701361bfc2aa8e8905e10026493801d1252002443c8013120a22ec0a78e6d1ae602ec905878d0122259a009c0090342004c01380d511122bfa009c00910f2004c05d8017004b21cc4884017801221e400980bb02d224a449386c9029e0d1c73687b70f161e34466877f0ffe36ec25582db194628ec720831511d2015c15a81b70b36072c093401390f224a449388a91172357481f868d1e9e246c6d184af02da22ca004c9290a0a249c00e892500120be410388a9117212940a68b2711d21b246e18d5d0256201c405868d0f6a1ffc6da8e411dd2166c02b800502f60b1470483130a562332004c929124e00246b98e89116d0026494892702d2002446687b71ae63a244874009924e0d2c00e8925003214944948025123600bc253911103e623a4004859b0b6e004c42386e50d1a1a444df89208027249c66d8d8d1cda458448c4009803a2494012802f06aa009c0068009009e00140db801302a2006400680a7002d004e74f801312420d1c0dd404f801a40ec027400980a2001408080090511014600681b711fa013e0838009072500962e0806d04ca00141de88fd066d00764818043003a01440278927124200946b98928804b248427f89270d92393448d859d004a0c243468074804b0094493405d9ae6249a027c043001e014400e890300ba22dc460804f1b290176481801d0086003c02883951fc21e4c4368d95070225b2028ce89008500960128e6d118244fc8be40258e2e1e3200ec0431d12010c00e892900a20094481403f9e762482012c8791c9a246c0af843f055205340678dd90ee236346ca896d09fe00fa00ec05110f20aa402189030a0a0534033801d004a246c02e843f019e00fc6ca886710d236d43b5815d01f225641028932807f01744b68963026620840ae803f12ae1ddc1ac850907861dac74683f4804b0074033805110f2010c03980250552240c6ca862910ce21a46da883b1d761a5449940739d1e010a027c14d1df9009643c89571c7610e404c804f12c50076021852500ce014443c89030c9a07fc0128073003a246c6a3843f124e294c28a812b06b224ac16c90be803b14940128d0b003901ce4958837123900764938d55003a0974090406780a221e438380431206057c00784b3124e081c6b989210a0e355409c88e880cb0d4c64c401d89663784659926d09aa04d400e40518086487c0218d570312067c29289031236057c3028051124e35ac25a89290ede019c2d088cd00e60dfc2128065035a255c2f688630faa25b41ac8507198101ce021852503e60cc44784067925218140338963129a1b341a484310bda04a2033c067106a1f7c6c68ec71b2a255a033c929084a198c2f6895700cb1be42624051808606246ab891b02be240c028859d094e1b2482540518c0a1f7c6c68d95126a3b1c4b1404d89563f3c79d8f890256259468488f480971a3404d4047856603ea021c6a70073240c45583471c5a248a016c68d0d2224a400383fc8047001c158401d93d21b8473a401b885218ac06081828017005401c85791e9a33d4535806700161aac23282cd05ea0cf403f80071cb2008a005d1b1216a46c400381191e9a15e42068f4d007215e4535800b23b2019c6808209234633d4257801b002a0e140e982510dbe0994534831f02b2054c016810f003a) (ReplayFast.packedGroup 6 0x34008800900363ae402b86a71242009c73c8015123604cc0094015802a001c0c4802709660e0c061803b0766412427b802b0801006e00486a7002206248368029065601ba009c925124e248487f891c801b1a9c0138013124a246c0b78171031221e4004800d003a015409f8035006e0084011827101ee08b4161832f124e1f0400d40238d4e003400e805502de04fc01a8189004e05c4008800919a239241c9402189d6136c1fa401d8d4e004c0b884db0312009c008800902ae12b488a813b003a36fc0c6818b193100762568925123621e4645832d124e14f400dc59d204e2bb2006c6a70026009c0068924802713ac26d90f70b9d003635380110012057c009892b065a0032009c15f12361a9c0c48879055213b40088009000e0cb48e289271242004c30b801790422472009c4ff12361674192868d0d6e3a54024806112ad00461c68008801b009c4928929124e1fc41674003923e0006008800100061a9c0d34003800600443534003800240bc43c4001804200040018925003622aa001c0111246000c00088aa8007000c004803d019a249a001c0210002000c03888c08007008427c80031236420c4038d8d0fbe108c00683ff0c621cdc20284cb00460e7a001c0210022004c4948003124e005c363800d003a13e431883ff083a370427a802385060a3c14a8c39180a429c5f6401d800200fc0038176802f00440018927000e0e444ba88c109f2128c0b49119100e2024070817712ad004e0088013072225d446080c110e5004e0088013003a005c010c0111245005e37c863100221e2423780171b461a340ce401d92ca25b40008789116d004e4958013093e1be40048d7900330cb447440178a7622ca009c631001a249c24e86910d8e389c1b788670bd61ffc7a1867c80230064009891b0022007443c40118032004c48d841b06fe00b400b8023004224a449383c1001a009405c80c10022067c6978115012a34cc490401187fe230403d80110d8e3cc2012c019083600b400b80231252249c772829b0fc21fa465d87930f5a25b46978ed51181004e00c83cf07fe00940098878804b00640168017004600847448f411252249c0cf89210d2200bc0088024805f37d4460402187fe249401086470071008e004809d002e24a401689270032008c48d802f196e2492011c0171252378474488ab09b2248438591f6802f00b449380190a16005c466802303de01042f5862b083e0a9c2cf8665106a1f7c76380ec8047001c00c850307fe008c0218e4d0c1a10ec860881506ae246c37b803106fe21e444480d5136e0df2021c023002e2334016892700320ffc4928021083e0a9c2cf86690e9620e406087ff11821b1c2304023802e233400c8e4d1ca621e405f8099054a008a00bc007005a00641e783ff002e2494726860d08760ad42aa80d701361bfc72c8031036e06e42d586bf19de450433a826f0ab61922020c50b000e116449240178a16001c00c83ff0012193431580170dba1bf40f78df31cf217ac30090eb0c8a16440208921016603b2020c31f1999005e00c841f0c56142c0168927002e010448d837f1d8e16743f187cf0b8a248425686ec8083006403180192412395c4604017805a006420f862b0a16249c1e080411236018c904801711550106363837f0b3a129c5548f311d8a1ffc37b80fc805b003c016862b07fe193432380190073107c174402d8082002400784b500320ffc4928fb71d1200e448d841b005900e600686d50b7a0cb46c286f5169a00e2020c019001221e4210802d865a3a24474814102620982011c879084243e448d80f31c663b9200cc91d0032008c49283ff0c0a191c7478c7f084a246a011c019124a0ffc28e8019123a1424011862b0082002436e802d02ae057c02f84b31d2621e421680bf04ea0ba417b818b1979010649482a30bde00140a188f9185e0bcc17180b719f20af41058109010900b6455800f124e24741ff80c1005a246c3a9823d10f100b676a8e93034202ac259800f124e008c494851d0f161e3465d87ff005a010402c88cc80830acc8af402d924e002436e802d1242112c802807901b100b60168528807f005c4594039830e192a018c00d0cf22b2c26c85df1bc200bc32540198032247200ec0990179004637b86f91252001c21d4009803a249400480430022057c0078e4d1d1200c44944013817e108404c8aeb16a22c82008c043004e00640048011007221e400980011232255c07a89630a06026405f83c1008a233415a8041124e150448d8e4d125200fc0d64041878201043f087e90fae1db41ee926b06b2014c48d404188121894020404580b61d9c3b487df1b6a101c236847c807f00644ab802712c60f0443c80990a0603d402285eb07c200fc3ec4045836e0ad400c827312da0cc402e40399ca600e449440138086002400e8007125200e44928879012e006493881f68023002400e8519124a004c0228469037e05343668349002221e406580471252001c001860d124e12ac02588670e6a1cc431284c7102210642cd8190809700743968925000e1834065800d1b761f9c466824100c9011e0048045002221e400e872d124a003423483490d9a0534000870703e61be475f829f11d2219443388cd1af61ffc6da8dbb00960cc4493852709563254720831103961a342cd82c5008e)) (q (ReplayFast.packedGroup 4 0x240b481790031000600280010012000c003800b001e1bf46f981ef124e22ac48f90eb0e16190408e8acd11d1002e495800d0006000448f8027124a3edc49386c70f21000e00288ab0016000c008800f1252009c492892706963a24034892112364684091891c8023000c0138925125224ac8b48184801b0014455400b800a22ac001802710f200140d08925198e3374160891c800b000448f80110d4e0024002800b05a6001c0ab91150f7a0ec2005c009000a1a9c0068011206624a401384ad124a055c88a85070a4633ec19689271bc2246c29e859d0016320a002c00500120cb4008400b8bda2472002c0090d4e0624002850900161b740af834f003612cc6588eb50636044c00f8641089a2b3c0da836480171a9c0028927004e2494747818910f2009c48d816304cd001600486a71242062443c802702ae004c00d89250552001400580171235002e0038189004e12cc63d91792202002c019803b03a21002002c027124a21e40028015123612cc63d91791bc232cc93691b1208e134c1eb401b82ae1b740af84b3070631ec8bc831b16f615ac2268f7d1e55004e00486a7002200340c4815700363ae4195807709660e0c009801d0dba022a00ec18910f2009c4928015123632cc9369049223627bc0358832802b249c2ce80ae8027) (ReplayFast.packedGroup 1 0xd0002000c49382f910f2077400340038002248c0018005218238b2001c003000f00044914003800624a48158e908007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25429 : (runProg 6 (evenMask 217) (s25429,get4 s25429 0) p25429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4513 u29 29) u32 32) u93 93) u96 96)
  have u81 := (R (R (R (R Z4514 u29 29) u32 32) u93 93) u96 96)
  have u33 := (R (R (R (R Z4515 u29 29) u32 32) u93 93) u96 96)
  have u97 := (R (R (R (R Z4516 u29 29) u32 32) u93 93) u96 96)
  have u14 := (R (R (R (R (R Z5138 u29 29) u32 32) u78 78) u93 93) u96 96)
  have good : Claims4 f s25429 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3735,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1022,(R Z6458 u30 30),Z1022,Z1022⟩,⟨Z2006,(R (R Z7563 u64 64) u128 128),Z2006,Z2006⟩,Z2769⟩,⟨⟨(R u65 Z221 65),(R (R Z4857 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1155 23),(R Z6852 u30 30),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2227 107),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z384,Z5619,Z384,Z384⟩,⟨(R u92 Z1348 92),(R Z7073 u30 30),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2337 45),(R u109 Z3139 109)⟩,⟨⟨Z724,(R (R Z5788 u32 32) u96 96),Z724,Z724⟩,⟨(R Z1807 u33 33),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u49 Z2579 49),Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1067 u17 17) u29 29),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2053,(R (R Z7629 u64 64) u128 128),Z2053,Z2053⟩,Z2785⟩,⟨⟨Z276,Z4894,Z276,Z276⟩,⟨(R u23 Z1204 23),(R (R Z6916 u64 64) u128 128),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u43 Z2247 43),Z2975⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5711 u29 29) u32 32) u93 93) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1393 92),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u109 (R u107 Z2420 107) 109),(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z6026 u64 64) u128 128),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1859,(R Z7388 u16 16),Z1859,Z1859⟩,Z2647,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R (R Z6730 u64 64) u128 128),Z1111,Z1111⟩,⟨Z2069,(R Z7703 u30 30),Z2069,Z2069⟩,Z2830⟩,⟨⟨(R u23 Z320 23),(R (R Z5276 u32 32) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1251 u87 87) u96 96),Z6939,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u45 Z2301 45),Z2997⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5755 u32 32) u96 96),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z7271 u64 64) u128 128),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z3261 u128 128)⟩,⟨⟨(R Z930 u81 81),Z6178,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u45 Z1892 45),Z7429,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2673,Z3633⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3880,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1138,Z6779,Z1138,Z1138⟩,⟨Z2202,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2202,Z2202⟩,Z2859⟩,⟨⟨Z357,(R (R (R (R Z5454 u29 29) u32 32) u93 93) u96 96),Z357,Z357⟩,⟨Z1307,(R Z7005 u30 30),Z1307,Z1307⟩,(R u109 Z2321 109),Z3047⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5772 u32 32) u96 96),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R Z1756 u33 33),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2530 49),Z3375⟩,⟨⟨Z990,(R Z6316 u30 30),Z990,Z990⟩,⟨Z1967,(R (R Z7485 u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2719 113),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1026 92),Z6514,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2020,(R (R Z7577 u64 64) u128 128),Z2020,Z2020⟩,Z2773⟩,⟨⟨(R u65 Z231 65),(R (R Z4861 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1159 23),Z6858,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2232 107),(R (R Z7850 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z391,(R (R Z5663 u32 32) u96 96),Z391,Z391⟩,⟨Z1352,(R Z7098 u30 30),Z1352,Z1352⟩,(R u109 Z2357 109),(R Z3179 u64 64)⟩,⟨⟨(R Z749 u16 16),Z5838,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z7365 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2603 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6642,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2057,(R Z7653 u30 30),Z2057,Z2057⟩,(R u23 Z2796 23)⟩,⟨⟨Z286,(R (R Z5248 u32 32) u96 96),Z286,Z286⟩,⟨(R u23 Z1211 23),(R Z6920 u16 16),(R u23 Z1211 23),(R u23 Z1211 23)⟩,(R u43 (R u12 Z2251 12) 43),Z2983⟩,⟨⟨Z455,(R (R (R (R Z5715 u29 29) u32 32) u93 93) u96 96),Z455,Z455⟩,⟨Z1412,(R (R Z7179 u16 16) u30 30),Z1412,Z1412⟩,(R Z2457 u16 16),Z3209⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z6068 u30 30),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1867,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1867,Z1867⟩,Z2659,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,Z6749,Z1125,Z1125⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2838 u87 87)⟩,⟨⟨Z333,Z5346,Z333,Z333⟩,⟨(R (R Z1275 u17 17) u29 29),(R (R Z6958 u64 64) u128 128),(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,(R u45 Z2308 45),(R u43 Z3009 43)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5759 u32 32) u96 96),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u23 Z1590 23),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2511 113),Z3321⟩,⟨⟨(R Z934 u81 81),Z6214,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1930 109),(R (R Z7443 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2677,Z3641⟩⟩,⟨⟨⟨Z180,Z3884,Z180,Z180⟩,⟨Z1142,Z6788,Z1142,Z1142⟩,⟨Z2206,Z7798,Z2206,Z2206⟩,(R Z2865 u64 64)⟩,⟨⟨Z365,(R (R (R (R Z5598 u29 29) u32 32) u93 93) u96 96),Z365,Z365⟩,⟨Z1327,(R (R Z7021 u64 64) u128 128),Z1327,Z1327⟩,(R u109 Z2325 109),(R Z3076 u28 28)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5776 u32 32) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1771,(R Z7324 u16 16),Z1771,Z1771⟩,(R u113 Z2550 113),Z3394⟩,⟨⟨Z996,Z6330,Z996,Z996⟩,⟨Z1979,(R (R Z7500 u64 64) u128 128),Z1979,Z1979⟩,Z2731,Z3688⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u92 Z1030 92),(R Z6574 u30 30),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2041,(R Z7600 u30 30),Z2041,Z2041⟩,Z2777⟩,⟨⟨(R u65 Z239 65),(R (R Z4866 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1163 23),(R Z6869 u104 104),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u107 Z2238 107),Z2958⟩,⟨⟨(R Z401 u104 104),(R (R Z5667 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1383 u28 28),(R (R Z7117 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2363 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z756,Z5970,Z756,Z756⟩,⟨Z1840,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1840,Z1840⟩,(R u113 Z2613 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,Z6682,Z1096,Z1096⟩,⟨Z2061,(R Z7657 u30 30),Z2061,Z2061⟩,(R u23 Z2807 23)⟩,⟨⟨Z296,(R (R Z5268 u32 32) u96 96),Z296,Z296⟩,⟨(R Z1227 u32 32),(R (R Z6926 u16 16) u104 104),(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u107 Z2271 107),Z2987⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5721 u29 29) u93 93),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u92 Z1454 92),(R (R Z7226 u64 64) u128 128),(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R (R Z2482 u104 104) u128 128),(R Z3234 u64 64)⟩,⟨⟨(R Z905 u17 17),Z6110,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1883,Z7406,Z1883,Z1883⟩,Z2664,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R Z6764 u16 16),Z1130,Z1130⟩,⟨Z2155,(R (R Z7782 u30 30) u104 104),Z2155,Z2155⟩,Z2843⟩,⟨⟨(R Z347 u87 87),(R (R Z5374 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1283,(R (R Z6970 u64 64) u128 128),Z1283,Z1283⟩,(R u45 Z2312 45),(R u107 Z3031 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z5764 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z7294 u16 16),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,Z2522,Z3328⟩,⟨⟨(R Z960 u17 17),(R (R Z6230 u64 64) u128 128),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1949,(R Z7457 u30 30),Z1949,Z1949⟩,Z2681,Z3656⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4789 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1146,(R Z6809 u30 30),Z1146,Z1146⟩,⟨(R u43 Z2214 43),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2879⟩,⟨⟨(R Z375 u16 16),(R (R Z5610 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1337 92),(R (R Z7035 u64 64) u128 128),(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2329,(R u92 Z3093 92)⟩,⟨⟨(R u109 Z659 109),(R (R Z5780 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1775,(R Z7330 u16 16),Z1775,Z1775⟩,(R u113 Z2554 113),Z3432⟩,⟨⟨Z1005,(R (R Z6346 u64 64) u128 128),Z1005,Z1005⟩,⟨Z1989,(R Z7531 u30 30),Z1989,Z1989⟩,Z2750,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R Z6586 u30 30),Z1034,Z1034⟩,⟨(R Z2047 u104 104),(R (R Z7611 u64 64) u128 128),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2781⟩,⟨⟨(R u14 Z262 14),Z4878,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1167 23),(R Z6892 u30 30),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u43 Z2243 43),Z2965⟩,⟨⟨(R Z405 u104 104),(R (R Z5671 u32 32) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u92 Z1388 92),(R Z7141 u30 30),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3201⟩,⟨⟨Z772,Z6010,Z772,Z772⟩,⟨Z1850,(R (R Z7383 u16 16) u104 104),Z1850,Z1850⟩,Z2626,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z6710 u64 64) u128 128),Z1102,Z1102⟩,⟨Z2065,(R Z7675 u104 104),Z2065,Z2065⟩,Z2818⟩,⟨⟨Z300,(R (R Z5272 u32 32) u96 96),Z300,Z300⟩,⟨Z1246,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1246,Z1246⟩,(R Z2294 u76 76),Z2991⟩,⟨⟨Z495,(R (R Z5734 u29 29) u93 93),Z495,Z495⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R Z7257 u30 30),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,(R (R Z2486 u104 104) u128 128),Z3252⟩,⟨⟨Z921,Z6154,Z921,Z921⟩,⟨Z1887,Z7419,Z1887,Z1887⟩,Z2668,Z3579⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3875,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1134,(R (R Z6770 u16 16) u30 30),Z1134,Z1134⟩,⟨Z2178,(R Z7787 u30 30),Z2178,Z2178⟩,Z2850⟩,⟨⟨(R Z352 u87 87),(R (R Z5378 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z6991 u64 64) u128 128),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u109 Z2316 109),(R u107 Z3041 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z5768 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1731,(R Z7300 u16 16),Z1731,Z1731⟩,(R u49 Z2526 49),Z3353⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1962,(R (R Z7467 u64 64) u128 128),Z1962,Z1962⟩,(R u113 Z2712 113),Z3674⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R (R (R Z4849 u29 29) u32 32) u93 93) u96 96),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1151 23),(R (R Z6828 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2223 43),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R Z379 u16 16),(R (R Z5614 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1344 92),(R Z7056 u16 16),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u45 (R u14 Z2333 14) 45),(R u45 Z3108 45)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5784 u32 32) u96 96),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1781 u97 97),(R (R Z7337 u16 16) u104 104),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2558 113),Z3437⟩,⟨⟨Z1018,Z6394,Z1018,Z1018⟩,⟨(R Z1993 u104 104),(R (R Z7545 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2759,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1023 92),Z6466,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2008,(R Z7569 u30 30),Z2008,Z2008⟩,Z2770⟩,⟨⟨(R u65 Z225 65),(R (R Z4858 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1156 23),(R Z6853 u30 30),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2228 107),(R (R Z7845 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z385,(R (R (R (R Z5653 u29 29) u32 32) u93 93) u96 96),Z385,Z385⟩,⟨(R u92 Z1349 92),(R (R Z7081 u64 64) u128 128),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 (R u14 Z2338 14) 45),(R u109 Z3143 109)⟩,⟨⟨(R Z746 u16 16),Z5818,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2588 49),Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1078,(R (R Z6626 u64 64) u128 128),Z1078,Z1078⟩,⟨Z2054,(R (R Z7631 u64 64) u128 128),Z2054,Z2054⟩,Z2786⟩,⟨⟨Z277,(R (R Z5198 u32 32) u96 96),Z277,Z277⟩,⟨(R u23 Z1205 23),(R Z6917 u16 16),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u43 Z2248 43),Z2976⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5712 u29 29) u32 32) u93 93) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1394 92),(R (R Z7169 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 (R u107 Z2421 107) 109),(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z6034,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1862,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1862,Z1862⟩,Z2648,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z6732 u16 16),Z1114,Z1114⟩,⟨Z2072,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2072,Z2072⟩,(R Z2835 u87 87)⟩,⟨⟨Z328,(R (R Z5316 u29 29) u93 93),Z328,Z328⟩,⟨(R (R Z1252 u87 87) u96 96),Z6942,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,(R u45 Z2305 45),Z2998⟩,⟨⟨(R Z509 u76 76),(R (R Z5756 u32 32) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z7272 u104 104),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,(R u113 Z2506 113),(R Z3262 u128 128)⟩,⟨⟨(R Z931 u81 81),Z6186,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u109 Z1918 109),Z7430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2674,Z3635⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z1139,Z6781,Z1139,Z1139⟩,⟨Z2203,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2203,Z2203⟩,(R Z2861 u64 64)⟩,⟨⟨Z359,Z5482,Z359,Z359⟩,⟨Z1315,(R Z7006 u30 30),Z1315,Z1315⟩,(R u109 Z2322 109),Z3052⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5773 u32 32) u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1768,(R Z7320 u16 16),Z1768,Z1768⟩,(R u49 Z2531 49),Z3378⟩,⟨⟨Z992,Z6318,Z992,Z992⟩,⟨Z1969,(R (R Z7487 u64 64) u128 128),Z1969,Z1969⟩,(R u113 Z2720 113),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z6518,Z1027,Z1027⟩,⟨Z2021,(R Z7597 u30 30),Z2021,Z2021⟩,Z2774⟩,⟨⟨(R u65 Z232 65),(R (R Z4863 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1160 23),(R (R Z6862 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2233 107),Z2942⟩,⟨⟨Z393,(R (R Z5664 u32 32) u96 96),Z393,Z393⟩,⟨Z1353,(R (R Z7106 u64 64) u128 128),Z1353,Z1353⟩,(R u109 Z2358 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z752,Z5843,Z752,Z752⟩,⟨(R u107 Z1828 107),(R (R Z7366 u16 16) u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2604 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z6650 u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2058,(R (R Z7654 u30 30) u104 104),Z2058,Z2058⟩,(R u23 Z2797 23)⟩,⟨⟨Z289,(R (R (R (R Z5258 u29 29) u32 32) u93 93) u96 96),Z289,Z289⟩,⟨Z1213,(R (R Z6923 u16 16) u30 30),Z1213,Z1213⟩,(R u43 (R u12 Z2252 12) 43),Z2984⟩,⟨⟨Z459,(R (R (R (R Z5716 u29 29) u32 32) u93 93) u96 96),Z459,Z459⟩,⟨(R u92 Z1441 92),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R (R Z2458 u16 16) u64 64),(R Z3210 u128 128)⟩,⟨⟨Z883,Z6074,Z883,Z883⟩,⟨Z1873,Z7399,Z1873,Z1873⟩,Z2661,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,Z6753,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7777 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2839 u87 87)⟩,⟨⟨Z335,(R (R Z5353 u32 32) u96 96),Z335,Z335⟩,⟨(R (R Z1276 u17 17) u29 29),Z6959,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,(R u45 Z2309 45),(R u43 Z3015 43)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z5760 u32 32) u96 96),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1591,(R (R Z7286 u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2512 113),Z3324⟩,⟨⟨Z936,Z6218,Z936,Z936⟩,⟨(R u109 Z1931 109),(R Z7454 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2678,Z3649⟩⟩,⟨⟨⟨Z183,Z3885,Z183,Z183⟩,⟨Z1143,Z6794,Z1143,Z1143⟩,⟨(R u43 Z2211 43),(R Z7803 u104 104),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2867⟩,⟨⟨Z366,(R (R Z5607 u29 29) u93 93),Z366,Z366⟩,⟨(R u92 Z1334 92),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u109 Z2326 109),(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5777 u32 32) u96 96),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1772,(R Z7325 u16 16),Z1772,Z1772⟩,(R u113 Z2551 113),Z3395⟩,⟨⟨Z999,Z6334,Z999,Z999⟩,⟨Z1986,(R Z7503 u30 30),Z1986,Z1986⟩,Z2734,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R (R Z6577 u30 30) u104 104),Z1031,Z1031⟩,⟨(R Z2043 u104 104),(R Z7601 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2778⟩,⟨⟨Z244,(R (R Z4867 u32 32) u96 96),Z244,Z244⟩,⟨(R u23 Z1164 23),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u107 Z2239 107),Z2959⟩,⟨⟨(R Z402 u104 104),(R (R Z5668 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1384 u28 28),(R Z7137 u30 30),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2381 u78 78),Z3189⟩,⟨⟨Z758,(R Z5994 u30 30),Z758,Z758⟩,⟨Z1841,(R (R Z7377 u16 16) u104 104),Z1841,Z1841⟩,(R u113 Z2614 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,Z6694,Z1098,Z1098⟩,⟨Z2062,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2062,Z2062⟩,Z2808⟩,⟨⟨(R Z297 u78 78),(R (R Z5269 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1239,(R Z6927 u16 16),Z1239,Z1239⟩,(R u107 Z2273 107),Z2988⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z5726 u29 29) u93 93),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R Z7237 u64 64) u128 128),(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,(R Z2483 u104 104),(R Z3235 u64 64)⟩,⟨⟨(R Z906 u17 17),Z6114,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1884 u104 104),(R (R Z7410 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2665,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z6765 u16 16),Z1131,Z1131⟩,⟨Z2175,(R (R Z7783 u30 30) u104 104),Z2175,Z2175⟩,Z2844⟩,⟨⟨(R Z349 u87 87),(R (R Z5375 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1284,(R Z6973 u30 30),Z1284,Z1284⟩,(R u109 Z2313 109),(R u107 Z3033 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5765 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z7295 u16 16),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,(R u49 Z2523 49),Z3337⟩,⟨⟨Z971,(R Z6264 u16 16),Z971,Z971⟩,⟨Z1955,(R Z7458 u30 30),Z1955,Z1955⟩,(R u49 Z2682 49),Z3658⟩⟩,⟨⟨⟨Z190,Z4795,Z190,Z190⟩,⟨Z1147,(R Z6820 u30 30),Z1147,Z1147⟩,⟨(R u43 Z2216 43),(R (R Z7826 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z376,(R (R Z5611 u32 32) u96 96),Z376,Z376⟩,⟨Z1340,(R (R Z7036 u64 64) u128 128),Z1340,Z1340⟩,(R u45 Z2330 45),(R u92 Z3098 92)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5781 u32 32) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1778 u97 97),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2555 113),Z3433⟩,⟨⟨Z1008,(R Z6366 u30 30),Z1008,Z1008⟩,⟨(R Z1990 u104 104),(R Z7534 u30 30),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2754,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1035 92),(R Z6590 u30 30),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2050,(R (R Z7617 u64 64) u128 128),Z2050,Z2050⟩,Z2782⟩,⟨⟨Z263,Z4879,Z263,Z263⟩,⟨(R u23 Z1168 23),(R Z6895 u104 104),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u43 Z2244 43),Z2970⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5708 u29 29) u32 32) u93 93) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1389 92),(R Z7142 u30 30),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3202⟩,⟨⟨Z773,Z6014,Z773,Z773⟩,⟨Z1853,(R (R Z7384 u16 16) u104 104),Z1853,Z1853⟩,Z2628,Z3495⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨Z1105,(R Z6715 u16 16),Z1105,Z1105⟩,⟨Z2066,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2066,Z2066⟩,Z2819⟩,⟨⟨(R u23 Z308 23),(R (R Z5273 u32 32) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1248 u87 87) u96 96),Z6933,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u45 Z2297 45),Z2994⟩,⟨⟨Z505,(R (R Z5743 u29 29) u93 93),Z505,Z505⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R Z7259 u30 30) u104 104),(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,(R u49 Z2491 49),Z3255⟩,⟨⟨Z922,Z6158,Z922,Z922⟩,⟨(R Z1888 u104 104),(R (R Z7422 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2669,Z3613⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3876,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1135,(R (R Z6773 u16 16) u104 104),Z1135,Z1135⟩,⟨Z2179,(R Z7788 u30 30),Z2179,Z2179⟩,Z2852⟩,⟨⟨Z353,(R (R Z5379 u32 32) u96 96),Z353,Z353⟩,⟨(R Z1304 u81 81),(R Z7002 u30 30),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2317 109),(R u107 Z3042 107)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5769 u32 32) u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1742,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2527 49),Z3357⟩,⟨⟨(R Z986 u81 81),Z6294,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1964,(R Z7474 u104 104),Z1964,Z1964⟩,(R u113 Z2713 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4851 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1152 23),(R Z6849 u30 30),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2224 43),(R Z7838 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨Z380,(R (R Z5615 u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1345 92),(R Z7060 u16 16),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u45 Z2334 45),(R u45 Z3119 45)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5785 u32 32) u96 96),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1782 u97 97),(R Z7338 u16 16),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2574,Z3439⟩,⟨⟨Z1019,(R (R Z6398 u64 64) u128 128),Z1019,Z1019⟩,⟨Z1994,(R (R Z7551 u64 64) u128 128),Z1994,Z1994⟩,Z2762,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1024 92),Z6486,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2017,(R Z7572 u104 104),Z2017,Z2017⟩,Z2771⟩,⟨⟨(R u65 Z226 65),(R (R Z4859 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1157 23),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2229 107),(R (R Z7847 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2930 113)⟩,⟨⟨Z387,(R (R Z5659 u29 29) u93 93),Z387,Z387⟩,⟨Z1350,(R Z7086 u30 30),Z1350,Z1350⟩,(R u45 (R u14 Z2339 14) 45),(R u109 Z3145 109)⟩,⟨⟨(R Z747 u16 16),Z5819,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z7363 u16 16) u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2591 49),Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R Z6630 u104 104),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2055,(R (R Z7632 u64 64) u128 128),Z2055,Z2055⟩,Z2787⟩,⟨⟨Z283,(R (R Z5237 u32 32) u96 96),Z283,Z283⟩,⟨(R u23 Z1207 23),(R Z6918 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u43 (R u12 Z2249 12) 43),Z2978⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5713 u29 29) u32 32) u93 93) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1395 92),(R (R Z7171 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2435,(R Z3207 u128 128)⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z6058,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1863,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1863,Z1863⟩,Z2651,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R Z6739 u30 30),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2836 u87 87)⟩,⟨⟨Z330,(R (R Z5342 u32 32) u96 96),Z330,Z330⟩,⟨Z1254,(R (R Z6945 u64 64) u128 128),Z1254,Z1254⟩,(R u45 Z2306 45),(R u43 Z3002 43)⟩,⟨⟨(R Z510 u78 78),(R (R Z5757 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,(R (R Z7277 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2507 113),Z3263⟩,⟨⟨(R Z932 u81 81),(R Z6198 u30 30),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1924 109),(R (R Z7433 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2675,Z3637⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,⟨Z1140,(R Z6784 u30 30),Z1140,Z1140⟩,⟨Z2204,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2204,Z2204⟩,Z2863⟩,⟨⟨Z360,(R (R Z5587 u29 29) u93 93),Z360,Z360⟩,⟨Z1316,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1316,Z1316⟩,(R u109 Z2323 109),(R Z3073 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5774 u32 32) u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1769,(R Z7321 u16 16),Z1769,Z1769⟩,(R u49 Z2532 49),Z3380⟩,⟨⟨Z993,Z6322,Z993,Z993⟩,⟨Z1975,(R (R Z7488 u64 64) u128 128),Z1975,Z1975⟩,(R u113 Z2725 113),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,(R (R Z6530 u64 64) u128 128),Z1028,Z1028⟩,⟨Z2022,(R Z7598 u30 30),Z2022,Z2022⟩,Z2775⟩,⟨⟨(R u65 Z233 65),(R (R Z4864 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1161 23),(R Z6863 u104 104),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2234 107),Z2946⟩,⟨⟨Z396,(R (R Z5665 u32 32) u96 96),Z396,Z396⟩,⟨Z1358,(R Z7109 u30 30),Z1358,Z1358⟩,(R u109 Z2360 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z753,Z5958,Z753,Z753⟩,⟨(R Z1833 u97 97),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2605 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z6658 u104 104),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2059,(R Z7655 u30 30),Z2059,Z2059⟩,(R u23 Z2802 23)⟩,⟨⟨(R Z294 u78 78),(R (R Z5260 u29 29) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1214,(R Z6924 u16 16),Z1214,Z1214⟩,(R u107 Z2269 107),Z2985⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z5718 u29 29) u93 93),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u92 Z1443 92),(R Z7193 u30 30),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R (R Z2460 u16 16) u64 64),Z3211⟩,⟨⟨Z894,Z6094,Z894,Z894⟩,⟨Z1877,(R Z7402 u30 30),Z1877,Z1877⟩,Z2662,Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z6762,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7778 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2840⟩,⟨⟨Z341,(R (R (R (R Z5363 u29 29) u32 32) u93 93) u96 96),Z341,Z341⟩,⟨(R Z1278 u17 17),(R Z6962 u30 30),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u45 Z2310 45),(R u43 Z3018 43)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z5761 u32 32) u96 96),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u23 Z1592 23),(R (R Z7292 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2515 113),Z3325⟩,⟨⟨(R u23 Z941 23),Z6222,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1939 u97 97),(R (R Z7455 u30 30) u104 104),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2679,Z3653⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨Z1144,(R Z6797 u30 30),Z1144,Z1144⟩,⟨(R u43 Z2212 43),(R (R Z7817 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2870⟩,⟨⟨Z369,(R (R Z5608 u32 32) u96 96),Z369,Z369⟩,⟨(R u92 Z1335 92),(R (R Z7030 u64 64) u128 128),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u109 Z2327 109),(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5778 u32 32) u96 96),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1773,(R Z7327 u16 16),Z1773,Z1773⟩,(R u113 Z2552 113),Z3399⟩,⟨⟨Z1001,Z6338,Z1001,Z1001⟩,⟨Z1987,(R Z7506 u104 104),Z1987,Z1987⟩,Z2748,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1032 92),(R (R Z6578 u30 30) u104 104),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z2044 u104 104),(R Z7602 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2779⟩,⟨⟨Z247,Z4868,Z247,Z247⟩,⟨(R u23 Z1165 23),(R (R Z6883 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u107 Z2240 107),Z2962⟩,⟨⟨(R Z403 u104 104),(R (R Z5669 u32 32) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1385 u28 28),(R (R Z7139 u30 30) u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 (R u43 Z2383 43) 45),Z3191⟩,⟨⟨Z764,Z5998,Z764,Z764⟩,⟨Z1847,(R Z7379 u16 16),Z1847,Z1847⟩,(R u113 Z2616 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,(R (R Z6698 u64 64) u128 128),Z1099,Z1099⟩,⟨Z2063,(R (R Z7672 u64 64) u128 128),Z2063,Z2063⟩,Z2815⟩,⟨⟨(R Z298 u78 78),(R (R Z5270 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1240,(R Z6928 u16 16),Z1240,Z1240⟩,(R u107 Z2274 107),Z2989⟩,⟨⟨(R u12 Z475 12),(R (R Z5731 u29 29) u93 93),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z7239 u30 30),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,(R Z2484 u128 128),(R Z3236 u64 64)⟩,⟨⟨(R Z908 u17 17),(R Z6134 u30 30),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1885 u104 104),Z7411,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2666,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z6766 u16 16),Z1132,Z1132⟩,⟨Z2176,(R (R Z7784 u30 30) u104 104),Z2176,Z2176⟩,Z2846⟩,⟨⟨(R Z350 u87 87),(R (R Z5376 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1296,Z6978,Z1296,Z1296⟩,(R u109 Z2314 109),(R u107 Z3035 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z5766 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z7298 u16 16) u30 30),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,(R u49 Z2524 49),Z3339⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z6270 u16 16) u104 104),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1956,(R Z7459 u30 30),Z1956,Z1956⟩,(R u49 Z2688 49),Z3671⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4833,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1149 23),(R Z6823 u104 104),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2219 43),(R (R Z7829 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z5612 u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1341,(R Z7053 u16 16),Z1341,Z1341⟩,(R u45 Z2331 45),(R Z3099 u128 128)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5782 u32 32) u96 96),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R Z1779 u97 97),(R (R Z7334 u16 16) u30 30),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2556 113),Z3434⟩,⟨⟨Z1016,(R Z6378 u104 104),Z1016,Z1016⟩,⟨(R Z1991 u104 104),(R Z7536 u30 30),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2756,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z6594 u30 30),Z1038,Z1038⟩,⟨Z2051,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2051,Z2051⟩,Z2783⟩,⟨⟨(R u14 Z267 14),Z4884,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1173 23),(R (R Z6900 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u43 Z2245 43),Z2971⟩,⟨⟨Z429,(R (R (R (R Z5709 u29 29) u32 32) u93 93) u96 96),Z429,Z429⟩,⟨(R u92 Z1391 92),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3203⟩,⟨⟨Z776,Z6018,Z776,Z776⟩,⟨Z1856,(R (R Z7386 u16 16) u104 104),Z1856,Z1856⟩,Z2645,Z3496⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1107,(R Z6722 u30 30),Z1107,Z1107⟩,⟨Z2067,(R (R Z7684 u64 64) u128 128),Z2067,Z2067⟩,Z2821⟩,⟨⟨Z309,(R (R Z5274 u32 32) u96 96),Z309,Z309⟩,⟨(R (R Z1249 u87 87) u96 96),Z6934,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R u45 Z2299 45),Z2995⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5753 u32 32) u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1563,(R Z7263 u30 30),Z1563,Z1563⟩,(R u49 Z2492 49),(R Z3258 u128 128)⟩,⟨⟨Z923,(R (R Z6166 u64 64) u128 128),Z923,Z923⟩,⟨(R Z1889 u104 104),(R Z7425 u30 30),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2671,Z3620⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1136,(R Z6777 u16 16),Z1136,Z1136⟩,⟨Z2199,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2199,Z2199⟩,Z2853⟩,⟨⟨Z354,(R (R Z5380 u32 32) u96 96),Z354,Z354⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z7003 u30 30) u104 104),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u109 Z2319 109),(R u107 Z3044 107)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5770 u32 32) u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1754 u33 33),(R Z7307 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2528 49),Z3359⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6306,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1965,(R (R (R Z7478 u64 64) u104 104) u128 128),Z1965,Z1965⟩,(R u113 Z2714 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4853 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1153 23),(R (R Z6850 u30 30) u104 104),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2225 43),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨Z381,(R (R Z5616 u32 32) u96 96),Z381,Z381⟩,⟨(R u92 Z1346 92),(R (R Z7062 u16 16) u104 104),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u45 Z2335 45),(R u109 Z3134 109)⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5786 u32 32) u96 96),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1784,(R Z7339 u16 16),Z1784,Z1784⟩,Z2575,Z3451⟩,⟨⟨(R u92 Z1020 92),(R Z6416 u30 30),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1995 u104 104),(R Z7552 u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2763,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z6498 u30 30),Z1025,Z1025⟩,⟨Z2018,Z7574,Z2018,Z2018⟩,Z2772⟩,⟨⟨(R u65 Z227 65),(R (R Z4860 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1158 23),Z6856,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2230 107),(R (R Z7848 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z390,(R (R Z5662 u29 29) u93 93),Z390,Z390⟩,⟨Z1351,(R (R Z7094 u64 64) u128 128),Z1351,Z1351⟩,(R u109 Z2356 109),Z3158⟩,⟨⟨(R Z748 u16 16),Z5828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2602 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z6638,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2056,(R Z7652 u30 30),Z2056,Z2056⟩,Z2795⟩,⟨⟨Z285,(R (R Z5247 u29 29) u93 93),Z285,Z285⟩,⟨(R u23 Z1208 23),(R Z6919 u16 16),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u43 Z2250 43),Z2979⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5714 u29 29) u32 32) u93 93) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z7175 u16 16),Z1397,Z1397⟩,(R Z2456 u64 64),(R Z3208 u128 128)⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z6066 u30 30),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1866,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1866,Z1866⟩,Z2652,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,(R (R Z6747 u64 64) u128 128),Z1124,Z1124⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7772 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2837 u87 87)⟩,⟨⟨Z331,Z5344,Z331,Z331⟩,⟨Z1270,(R Z6950 u30 30),Z1270,Z1270⟩,(R u45 Z2307 45),(R u43 Z3005 43)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5758 u32 32) u96 96),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u23 Z1589 23),(R Z7279 u104 104),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2508 113),Z3317⟩,⟨⟨(R Z933 u81 81),Z6206,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u109 Z1925 109),(R Z7435 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2676,Z3639⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z1141,Z6786,Z1141,Z1141⟩,⟨Z2205,(R Z7797 u104 104),Z2205,Z2205⟩,(R Z2864 u64 64)⟩,⟨⟨Z363,(R (R Z5588 u32 32) u96 96),Z363,Z363⟩,⟨Z1317,(R (R Z7015 u64 64) u128 128),Z1317,Z1317⟩,(R u109 Z2324 109),(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z618,(R (R Z5775 u32 32) u96 96),Z618,Z618⟩,⟨Z1770,(R (R Z7323 u16 16) u30 30),Z1770,Z1770⟩,(R u113 Z2549 113),Z3392⟩,⟨⟨Z995,(R Z6326 u104 104),Z995,Z995⟩,⟨Z1976,(R Z7492 u30 30),Z1976,Z1976⟩,(R u113 Z2726 113),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3762,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1029 92),(R Z6570 u30 30),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2038,(R (R Z7599 u30 30) u104 104),Z2038,Z2038⟩,Z2776⟩,⟨⟨(R u65 Z237 65),(R (R Z4865 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1162 23),(R (R Z6868 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u107 Z2235 107),Z2953⟩,⟨⟨Z400,(R (R Z5666 u32 32) u96 96),Z400,Z400⟩,⟨Z1360,(R Z7112 u104 104),Z1360,Z1360⟩,(R u109 Z2361 109),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z755,Z5962,Z755,Z755⟩,⟨Z1837,(R Z7373 u16 16),Z1837,Z1837⟩,(R u113 Z2612 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1095,Z1095⟩,⟨Z2060,(R Z7656 u30 30),Z2060,Z2060⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z295 u78 78),(R (R Z5267 u29 29) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1220,(R Z6925 u16 16),Z1220,Z1220⟩,(R u107 Z2270 107),Z2986⟩,⟨⟨(R u12 Z463 12),(R (R Z5720 u29 29) u93 93),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u92 Z1448 92),(R (R Z7201 u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,Z2474,(R Z3232 u64 64)⟩,⟨⟨(R Z904 u17 17),Z6102,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1879,(R Z7405 u104 104),Z1879,Z1879⟩,Z2663,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z6763 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2841⟩,⟨⟨Z344,(R (R Z5373 u32 32) u96 96),Z344,Z344⟩,⟨(R (R Z1279 u17 17) u29 29),Z6967,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,(R u45 Z2311 45),(R u107 Z3028 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z5763 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,(R Z7293 u16 16),Z1617,Z1617⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3327⟩,⟨⟨(R u23 Z954 23),Z6226,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1943,(R Z7456 u30 30),Z1943,Z1943⟩,Z2680,Z3654⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4774 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1145,Z6801,Z1145,Z1145⟩,⟨(R u43 Z2213 43),(R Z7819 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2873⟩,⟨⟨Z372,(R (R Z5609 u32 32) u96 96),Z372,Z372⟩,⟨(R u92 Z1336 92),(R (R Z7033 u64 64) u128 128),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u109 Z2328 109),(R u92 Z3087 92)⟩,⟨⟨(R u109 Z657 109),(R (R Z5779 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1774,(R Z7328 u16 16),Z1774,Z1774⟩,(R u113 Z2553 113),Z3401⟩,⟨⟨Z1002,Z6342,Z1002,Z1002⟩,⟨Z1988,Z7507,Z1988,Z1988⟩,Z2749,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1033 92),(R Z6582 u30 30),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z2046 u104 104),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2780⟩,⟨⟨(R u14 Z261 14),Z4876,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1166 23),(R Z6885 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2241 107),Z2964⟩,⟨⟨(R Z404 u104 104),(R (R Z5670 u32 32) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u92 Z1387 92),(R Z7140 u30 30),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3193⟩,⟨⟨Z767,Z6002,Z767,Z767⟩,⟨Z1849,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1849,Z1849⟩,(R u113 Z2617 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R (R Z6706 u64 64) u128 128),Z1101,Z1101⟩,⟨Z2064,(R Z7673 u104 104),Z2064,Z2064⟩,Z2816⟩,⟨⟨(R Z299 u78 78),(R (R Z5271 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1243,(R Z6929 u16 16),Z1243,Z1243⟩,(R u107 Z2276 107),Z2990⟩,⟨⟨(R u14 Z478 14),(R (R Z5733 u29 29) u93 93),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R Z7247 u64 64) u128 128),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,(R (R Z2485 u104 104) u128 128),Z3237⟩,⟨⟨Z920,Z6137,Z920,Z920⟩,⟨(R Z1886 u104 104),(R Z7414 u30 30),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2667,Z3575⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1133,(R Z6767 u16 16),Z1133,Z1133⟩,⟨Z2177,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z2177,Z2177⟩,Z2847⟩,⟨⟨(R Z351 u87 87),(R (R Z5377 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z6981 u64 64) u128 128),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u109 Z2315 109),(R u107 Z3037 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z5767 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z7299 u16 16),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u49 Z2525 49),Z3352⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z6272 u16 16) u104 104),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1959,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1959,Z1959⟩,(R u113 Z2708 113),Z3672⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4839 u32 32) u96 96),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1150 23),Z6824,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2222 43),(R (R Z7831 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z378 u16 16),(R (R Z5613 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1342,(R Z7055 u16 16),Z1342,Z1342⟩,(R u45 Z2332 45),Z3105⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5783 u32 32) u96 96),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1780 u97 97),(R Z7336 u16 16),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2557 113),Z3436⟩,⟨⟨(R u92 Z1017 92),Z6386,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1992 u104 104),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2757,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1045 23),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z2052,(R (R Z7626 u64 64) u128 128),Z2052,Z2052⟩,Z2784⟩,⟨⟨Z270,Z4885,Z270,Z270⟩,⟨Z1201,(R Z6908 u30 30),Z1201,Z1201⟩,(R u43 (R u12 Z2246 12) 43),Z2973⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5710 u29 29) u32 32) u93 93) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1392 92),(R (R Z7157 u64 64) u128 128),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3204⟩,⟨⟨Z812,Z6022,Z812,Z812⟩,⟨Z1858,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z1858,Z1858⟩,Z2646,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z6724,Z1108,Z1108⟩,⟨Z2068,(R (R Z7687 u64 64) u128 128),Z2068,Z2068⟩,Z2827⟩,⟨⟨(R u23 Z310 23),(R (R Z5275 u32 32) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1250 u87 87),(R Z6937 u30 30),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u45 Z2300 45),Z2996⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5754 u32 32) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,(R u49 Z2499 49),(R Z3260 u128 128)⟩,⟨⟨Z927,Z6174,Z927,Z927⟩,⟨Z1890,(R Z7428 u104 104),Z1890,Z1890⟩,Z2672,Z3632⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z1137,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1137,Z1137⟩,⟨Z2201,(R Z7791 u30 30),Z2201,Z2201⟩,Z2856⟩,⟨⟨Z356,(R (R Z5381 u32 32) u96 96),Z356,Z356⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7004 u30 30),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u109 Z2320 109),(R u107 Z3045 107)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5771 u32 32) u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1755 u33 33),(R Z7308 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2529 49),Z3373⟩,⟨⟨Z989,(R Z6314 u30 30),Z989,Z989⟩,⟨Z1966,(R (R Z7482 u64 64) u128 128),Z1966,Z1966⟩,(R u113 Z2718 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4854 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1154 23),(R Z6851 u30 30),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2226 107),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z382,Z5617,Z382,Z382⟩,⟨(R u92 Z1347 92),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 (R u14 Z2336 14) 45),(R u109 Z3137 109)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5787 u32 32) u96 96),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z7341 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2576 49),Z3452⟩,⟨⟨Z1021,(R (R Z6446 u64 64) u128 128),Z1021,Z1021⟩,⟨Z1996,(R (R (R Z7556 u64 64) u104 104) u128 128),Z1996,Z1996⟩,Z2764,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25429 ok25429)
