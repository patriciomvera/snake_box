import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s14275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792723698129174564) (lf 57349) (lf 57349)) (lf 11511056563710617616424) (lf 136905372803301) (lf 3178857)) (node (lf 113260302033030) (lf 128107132035269) (lf 62129722695761) (lf 112162266251316)) (node (lf 1324114369164148775) (lf 7584096337) (lf 13872496543863466164312) (lf 131953475846196)) (node (lf 1062952877562298508) (lf 2089183) (lf 3195173) (lf 6125057697579801018376))) (node (node (node (lf 11074084997) (lf 12617826342) (lf 11074084997) (lf 11074084997)) (lf 4228309023) (lf 16846266603) (lf 3424633)) (node (lf 1220629) (lf 15772262603) (lf 1085498367919587536) (lf 123158187999296)) (node (lf 57727649128487) (lf 186924762071108) (lf 17114833147) (lf 131956428636256)) (node (lf 133602945179827) (lf 1594336947366314084) (lf 3162419) (lf 846754804666581004))) (node (node (node (lf 13355835527) (lf 15570108472) (lf 13355835527) (lf 13355835527)) (lf 175926222979120) (lf 132507057823949) (lf 1294366)) (node (lf 10671579283) (lf 8707854109071898132676) (lf 8389566565) (lf 139651802185806)) (node (lf 128104447402149) (lf 2023623) (lf 1139548160517701820) (lf 9150593966940080570422)) (node (lf 134702322573477) (lf 16443580645) (lf 3522881) (lf 936852086116188174))) (node (node (lf 5033517067) (lf 15503843527) (lf 132507192090831) (lf 123156577386536)) (node (lf 8191210140627843104918) (lf 8781650092566125265038) (lf 8121147447) (lf 98967321215016)) (node (lf 11879669901) (lf 1810587) (lf 3408145) (lf 1827004)) (node (lf 100617327796375) (lf 15638257831) (lf 3424597) (lf 104463537258516)))) (node (node (node (node (lf 1138821) (lf 103365099323428) (lf 1138821) (lf 1138821)) (lf 12953559221) (lf 136904835670185) (lf 3178861)) (node (lf 3288457225) (lf 128107668971721) (lf 111225344864161882050265136) (lf 136351522422836)) (node (lf 100066833784966) (lf 132505178595529) (lf 1121531563521933528) (lf 131953610063926)) (node (lf 7583703081) (lf 193520556818520) (lf 3162407) (lf 6494001586253917896712))) (node (node (node (lf 13221601413) (lf 104465013653546) (lf 13221601413) (lf 13221601413)) (lf 106115691372703) (lf 16040943787) (lf 3187075)) (node (lf 10000416900) (lf 59928820162629) (lf 1085497268139327664) (lf 112163608428616)) (node (lf 31339370061861) (lf 729111) (lf 17114816747) (lf 7600878312461798129716)) (node (lf 133053122240658) (lf 1925351) (lf 3506487) (lf 936836692819181580))) (node (node (node (lf 4899282953) (lf 13960183888) (lf 4899282953) (lf 4899282953)) (lf 869299194305052832) (lf 16175177933) (lf 112160789856286)) (node (lf 2326548) (lf 8707854109071898083468) (lf 139104664576181) (lf 138555109113976)) (node (lf 128104984289445) (lf 729161) (lf 140204578824383) (lf 8855355999663247949896)) (node (lf 1098981675319574692) (lf 15906676901) (lf 3293509) (lf 103364831641620))) (node (node (lf 13624500363) (lf 57729259987013) (lf 140203773485263) (lf 1572928)) (node (lf 15033704606) (lf 53331750412365) (lf 8523800631) (lf 123156577386536)) (node (lf 11879620749) (lf 2056395) (lf 3391773) (lf 15973638254)) (node (lf 1107989974220161174) (lf 15503777959) (lf 3359067) (lf 11007164452)))) (node (node (node (node (lf 1204363) (lf 12617809956) (lf 1204363) (lf 1204363)) (lf 138551351550132) (lf 9150634525732254580904) (lf 3162479)) (node (lf 5435924489) (lf 8560226109437932765320) (lf 132507192107217) (lf 109963377180726)) (node (lf 126456052375686) (lf 132506252353737) (lf 136905574121688) (lf 131954281152576)) (node (lf 16174686377) (lf 8302034753247350751392) (lf 3162411) (lf 1044909887320424456))) (node (node (node (lf 2617368583) (lf 12617908272) (lf 2617368583) (lf 2617368583)) (lf 1144019871287656606) (lf 68727060930637) (lf 3416479)) (node (lf 2080563219) (lf 12248998395249496195084) (lf 16846315699) (lf 138551887888456)) (node (lf 57728185999397) (lf 12618104422856315682838) (lf 208915598884980) (lf 9298023803242437673012)) (node (lf 29140480991253) (lf 7315726437) (lf 3506491) (lf 12617613324))) (node (node (node (lf 109960357789828) (lf 16376103028) (lf 109960357789828) (lf 109960357789828)) (lf 5167980613) (lf 9298240007368016167116) (lf 136350046027806)) (node (lf 1288081174635470870) (lf 100948774286038799349235726) (lf 139104664461493) (lf 100066161770526)) (node (lf 1044931881915957412) (lf 15101272265) (lf 1148555359906676926) (lf 950357387842568212)) (node (lf 31339772796967) (lf 1892455) (lf 3244363) (lf 96766955749396))) (node (node (lf 630797) (lf 57729259970569) (lf 1144046262788374734) (lf 1835104)) (node (lf 1315106070263562277) (lf 6510223439) (lf 16712130743) (lf 8855446054063609479208)) (node (lf 15906250893) (lf 16980386013) (lf 3522845) (lf 720654014831771656)) (node (lf 66524279136309) (lf 66527500509225) (lf 3375457) (lf 13154648132)))) (node (node (node (node (lf 2483134469) (lf 8560081975002093977638) (lf 2483134469) (lf 2483134469)) (lf 8523358271) (lf 7315742795) (lf 3482023)) (node (lf 1225023082331209736) (lf 1663051) (lf 132507191877809) (lf 138550679928886)) (node (lf 22542605918217) (lf 1080987069898670280) (lf 8389615723) (lf 113263388508236)) (node (lf 1466419) (lf 843877) (lf 3178801) (lf 104462731952136))) (node (node (node (lf 11208302727) (lf 12617924658) (lf 11208302727) (lf 11208302727)) (lf 1441187619047669808) (lf 139104396091627) (lf 3383707)) (node (lf 12282159251) (lf 114912724033677) (lf 8389566579) (lf 139651667968076)) (node (lf 57727649128457) (lf 2023641) (lf 139104664527069) (lf 9150593965840568942644)) (node (lf 64325255864357) (lf 7315693637) (lf 3408193) (lf 129751768203276))) (node (node (node (lf 109962438189188) (lf 127557308317776) (lf 109962438189188) (lf 109962438189188)) (lf 125357748953220) (lf 69826572574799) (lf 98967321215016)) (node (lf 105014166282383) (lf 131405532717199) (lf 1135041812513980596) (lf 8264952079822667284510)) (node (lf 163834346430474) (lf 190223699656778) (lf 3293443) (lf 14161412144)) (node (lf 93696104730989123407757334) (lf 6912794663) (lf 3359055) (lf 1098959680723943444))) (node (node (lf 113810124955783) (lf 99135754527527676485877768) (lf 62129856946281) (lf 2080894)) (node (lf 12148056197) (lf 6510223437) (lf 17114783927) (lf 109963242962996)) (node (lf 846773498378748044) (lf 1040479) (lf 3473695) (lf 792721504474628104)) (node (lf 35737953542185) (lf 108807751488355205353373736) (lf 3539297) (lf 6494001601647080685604))))) (node (node (node (node (node (lf 90119) (lf 8560081973902582349860) (lf 90119) (lf 90119)) (lf 4228276267) (lf 136905372803273) (lf 3211625)) (node (lf 1006739465) (lf 114912455598217) (lf 62129722695729) (lf 113261777895476)) (node (lf 1324114368224616454) (lf 114912858317001) (lf 13872496543863466033208) (lf 136351522422836)) (node (lf 1062952877964951692) (lf 1826975) (lf 3227941) (lf 6493992579054663139336))) (node (node (node (lf 13221568645) (lf 104464745218086) (lf 13221568645) (lf 13221568645)) (lf 8523341879) (lf 15906726059) (lf 3449251)) (node (lf 172051) (lf 15772278987) (lf 1085498367919587504) (lf 131954281152576)) (node (lf 31338833174537) (lf 186922882859028) (lf 16980599027) (lf 139653010145376)) (node (lf 100067639189650) (lf 1892581) (lf 3227955) (lf 78074720927756))) (node (node (node (lf 11208417415) (lf 15838576696) (lf 11208417415) (lf 11208417415)) (lf 106115691421873) (lf 16175177957) (lf 98966650126366)) (node (lf 10671579275) (lf 8117504253868195217548) (lf 8389566517) (lf 131956428636256)) (node (lf 97318121824393) (lf 2023575) (lf 1139544861982818492) (lf 8855446067257749012544)) (node (lf 134702859460773) (lf 15638241477) (lf 3547567) (lf 12617629710))) (node (node (lf 9597722763) (lf 13893165191) (lf 140203907735783) (lf 138549740404776)) (node (lf 8191210140077751713934) (lf 8781650092016033906830) (lf 8523800691) (lf 100066832859176)) (node (lf 15906250923) (lf 2056415) (lf 3457297) (lf 14161526846)) (node (lf 105015642742935) (lf 16040911047) (lf 3473749) (lf 107762072190996)))) (node (node (node (node (lf 1204357) (lf 1044925280483213348) (lf 1204357) (lf 1204357)) (lf 139101174472885) (lf 9150666052579048063176) (lf 3195245)) (node (lf 5435940873) (lf 128107132035209) (lf 13577312605488242360368) (lf 138550545711156)) (node (lf 126456052383911) (lf 132506252353743) (lf 136905708437736) (lf 112163071557696)) (node (lf 7583834161) (lf 193520556818512) (lf 3211559) (lf 8560036922513145774088))) (node (node (node (lf 11074183301) (lf 114360618450986) (lf 11074183301) (lf 11074183301)) (lf 140200686117047) (lf 16846250155) (lf 3219847)) (node (lf 12080816274) (lf 44535388872717) (lf 7852679219) (lf 113263120072776)) (node (lf 26940786647049) (lf 778263) (lf 1144052860663513322) (lf 9371765743541136310324)) (node (lf 1482805) (lf 1990887) (lf 3178809) (lf 10738565132))) (node (node (node (lf 9740205152082650513412) (lf 15570796648) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 106115624304816) (lf 16980484325) (lf 113260301500446)) (node (lf 2326540) (lf 1695823) (lf 139104933028069) (lf 139654620758136)) (node (lf 128104447385737) (lf 991321) (lf 140204310388927) (lf 8855365006862502707272)) (node (lf 1098981675319574676) (lf 16443547845) (lf 3342661) (lf 846766899831537684))) (node (node (lf 1155085) (lf 57729796874309) (lf 140203773452495) (lf 1638472)) (node (lf 123158188531870) (lf 5436465229) (lf 16712130803) (lf 131952670539816)) (node (lf 15906250917) (lf 2056347) (lf 3440925) (lf 720652915320127496)) (node (lf 1107986125593821334) (lf 1908841) (lf 3391835) (lf 11141382182)))) (node (node (node (node (lf 80273610948740) (lf 104464611000356) (lf 80273610948740) (lf 80273610948740)) (lf 1564735) (lf 9150666052579047833768) (lf 3342703)) (node (lf 5436219405) (lf 8560262138234951729288) (lf 132507192107185) (lf 112162400469046)) (node (lf 1384489) (lf 1008921229322191048) (lf 2056315) (lf 136352327729216)) (node (lf 16174817457) (lf 1013431976714764448) (lf 3195179) (lf 9127264264))) (node (node (node (lf 2617434119) (lf 114361021104176) (lf 2617434119) (lf 2617434119)) (lf 139650863194270) (lf 13429788193594314408036) (lf 3506557)) (node (lf 2080563207) (lf 12249124497688531386380) (lf 9224480056519836713138) (lf 139651399532616)) (node (lf 57727112224777) (lf 1777875) (lf 208915598884972) (lf 7527172400960118521908)) (node (lf 64324987412517) (lf 7047258181) (lf 3522875) (lf 104463000387596))) (node (node (node (lf 900812293645844612) (lf 130854635290686) (lf 900812293645844612) (lf 900812293645844612)) (lf 11953940561512800755716) (lf 1957999) (lf 138549069316126)) (node (lf 1288081174635470862) (lf 100949364644900102929432590) (lf 1135043461982863588) (lf 136350046027806)) (node (lf 1044931881915957384) (lf 16711950553) (lf 1148553160883421374) (lf 1728672)) (node (lf 31339772698647) (lf 7449944167) (lf 3375437) (lf 97866467393556))) (node (node (lf 112159649513604) (lf 57729796874249) (lf 1144046262788341966) (lf 1966192)) (node (lf 1315106069458231300) (lf 7583965263) (lf 17114783987) (lf 9298239969427482083368)) (node (lf 12684927117) (lf 16980353229) (lf 3359007) (lf 846754804398145544)) (node (lf 35737953558569) (lf 108807751488355205487820840) (lf 3408225) (lf 1062963872007028816)))) (node (node (node (node (lf 4630814725) (lf 96768163708966) (lf 4630814725) (lf 4630814725)) (lf 35738356211743) (lf 7315742763) (lf 3539313)) (node (lf 3422724115) (lf 5302231115) (lf 132507057856721) (lf 139650191573046)) (node (lf 57727112241189) (lf 1080987069898653896) (lf 1024123) (lf 131955086458956)) (node (lf 3691421747) (lf 876645) (lf 3211569) (lf 107761266884616))) (node (node (node (lf 13355786375) (lf 134153036005432) (lf 13355786375) (lf 13355786375)) (lf 175926223028280) (lf 132507057873101) (lf 3408255)) (node (lf 12282224791) (lf 130306155323533) (lf 8389599349) (lf 131955220676686)) (node (lf 57728185999369) (lf 1777815) (lf 1139548161054703836) (lf 9372026952319524274228)) (node (lf 64325255864341) (lf 7315693605) (lf 3440961) (lf 792721504877281294))) (node (node (node (lf 2885787659) (lf 129756331606096) (lf 2885787659) (lf 2885787659)) (lf 125358017388676) (lf 13503584177088541573222) (lf 109962437656616)) (node (lf 105014032031887) (lf 131405532684431) (lf 1135043461982748852) (lf 8855247890182446678046)) (node (lf 15704875146) (lf 1810643) (lf 3326211) (lf 14966718512)) (node (lf 105015642841255) (lf 16040927463) (lf 3539279) (lf 9932570644))) (node (node (lf 86871016292486) (lf 99135754527527676485861384) (lf 62129856946257) (lf 100067638165556)) (node (lf 15369412773) (lf 7583965261) (lf 16577781943) (lf 112162266251316)) (node (lf 1062952877965000868) (lf 778271) (lf 3490079) (lf 801728703729385480)) (node (lf 66524816023605) (lf 136905372803303) (lf 3162467) (lf 747687701855387684))))) (node (node (node (node (node (lf 1161938600137375748) (lf 96768029491236) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 172631513350194) (lf 136905372803241) (lf 3228009)) (node (lf 3288457229) (lf 128107668906181) (lf 62129722499121) (lf 123157382692916)) (node (lf 10847144912192706764806) (lf 123709085573325) (lf 113643491687329514818043960) (lf 138550545711156)) (node (lf 1450033) (lf 1843297) (lf 3309861) (lf 8560027915313891016712))) (node (node (node (lf 10000375941) (lf 114360350015526) (lf 10000375941) (lf 10000375941)) (lf 8523341855) (lf 16846282987) (lf 3506553)) (node (lf 172037) (lf 1679437) (lf 1085498367919390896) (lf 136352327729216)) (node (lf 57728185999399) (lf 186924762071060) (lf 16980599019) (lf 139654083887216)) (node (lf 133053122248883) (lf 1925349) (lf 3309875) (lf 81373255860236))) (node (node (node (lf 13356032135) (lf 12752224318) (lf 13356032135) (lf 13356032135)) (lf 106115691421857) (lf 139104396091597) (lf 100066161770526)) (node (lf 86871821664394) (lf 8707800064226900869260) (lf 139104933028083) (lf 138553498501216)) (node (lf 128104984289447) (lf 9076798002143725928598) (lf 14093884496544902398014) (lf 9298276011418640646208)) (node (lf 134702322458773) (lf 15638241445) (lf 3195205) (lf 114358739402766))) (node (node (lf 11476770955) (lf 1035941177416278150) (lf 132507192058063) (lf 1474612)) (node (lf 123708011454623) (lf 1712209) (lf 7986896951) (lf 105564391079976)) (node (lf 11476967565) (lf 2056403) (lf 3522833) (lf 14966833214)) (node (lf 855784546461073558) (lf 16040911015) (lf 3490133) (lf 129752305074196)))) (node (node (node (node (lf 1138823) (lf 11006312484) (lf 1138823) (lf 1138823)) (lf 16980123837) (lf 9150666052579048063144) (lf 3244397)) (node (lf 5436219407) (lf 8560262142083443769540) (lf 13577312604388730732592) (lf 139650057355316)) (node (lf 126455112851590) (lf 123709085556937) (lf 136905708437720) (lf 113262583201856)) (node (lf 1369155863667154984) (lf 123709622460577) (lf 3227943) (lf 8560081958509419560968))) (node (node (node (lf 13221798021) (lf 1044931877552980016) (lf 13221798021) (lf 13221798021)) (lf 140200686117023) (lf 15772246187) (lf 3375485)) (node (lf 12080816260) (lf 59928820162573) (lf 16443662515) (lf 123158724870216)) (node (lf 57727649128485) (lf 581655) (lf 2072701) (lf 7600923348458071916596)) (node (lf 31339638579237) (lf 1990891) (lf 3359035) (lf 96766418878476))) (node (node (node (lf 110512261111943) (lf 15839232108) (lf 110512261111943) (lf 110512261111943)) (lf 106115489988768) (lf 15906676941) (lf 123155906297886)) (node (lf 1302559) (lf 61028331806735) (lf 139104933028021) (lf 139654889193596)) (node (lf 128104984289417) (lf 6510288969) (lf 1148555360443678942) (lf 8855365009061525962828)) (node (lf 1098981675319459988) (lf 16443547813) (lf 3375433) (lf 90169885884436))) (node (node (lf 106507) (lf 44535120437257) (lf 1144046262788374758) (lf 1671244)) (node (lf 123158188531870) (lf 5436465225) (lf 17114800375) (lf 8265006128515753967656)) (node (lf 12685025421) (lf 9224371956932425629850) (lf 3473693) (lf 846753704886501384)) (node (lf 1107989974220062870) (lf 66528037642313) (lf 3440987) (lf 1540256)))) (node (node (node (node (lf 2483101701) (lf 114360215797796) (lf 2483101701) (lf 2483101701)) (lf 4362592311) (lf 9150666052578913616040) (lf 3375473)) (node (lf 5436219401) (lf 8560262142083443769480) (lf 132507192074449) (lf 123157516910646)) (node (lf 26940786663461) (lf 1080978823360118984) (lf 8523849851) (lf 138551351017536)) (node (lf 132504104607913) (lf 1013431976714698912) (lf 3244331) (lf 936852085713534984))) (node (node (node (lf 4765048839) (lf 127555160834096) (lf 4765048839) (lf 4765048839)) (lf 139650796011678) (lf 13429734148749317144652) (lf 3539325)) (node (lf 3691241495) (lf 12249124497688531337228) (lf 2007157) (lf 123158993305676)) (node (lf 31339370061833) (lf 1827033) (lf 1711436586065756268) (lf 7600977391653600460852)) (node (lf 64324987412501) (lf 7047258149) (lf 3350935) (lf 107761535320076))) (node (node (node (lf 900812293645844612) (lf 114362363281476) (lf 900812293645844612) (lf 900812293645844612)) (lf 125358017413317) (lf 69826572574827) (lf 139648580960286)) (node (lf 105014166282395) (lf 131405666967755) (lf 1135043461982863540) (lf 6715425577628246376478)) (node (lf 1044931881915941000) (lf 16711885001) (lf 3187075) (lf 1826976)) (node (lf 65424767508519) (lf 7047274535) (lf 3391821) (lf 103364025581588))) (node (node (lf 1171471) (lf 99135754527527676485877828) (lf 1144045712696983758) (lf 2031736)) (node (lf 12148088997) (lf 5436448841) (lf 16577880247) (lf 100067638165556)) (node (lf 15906349221) (lf 794719) (lf 3408159) (lf 78074452492296)) (node (lf 66524816023607) (lf 108807456308923179341512744) (lf 3490145) (lf 13959954512)))) (node (node (node (node (lf 9463472261) (lf 1044926379994841126) (lf 9463472261) (lf 9463472261)) (lf 69823350956087) (lf 7449960491) (lf 3252619)) (node (lf 10403094675) (lf 12175328513094859710474) (lf 132507057856689) (lf 109964048269376)) (node (lf 31339370061863) (lf 1990867) (lf 8523833459) (lf 139651667968076)) (node (lf 11289920813158069854226) (lf 876647) (lf 3244337) (lf 114358336749576))) (node (node (node (lf 10134610055) (lf 1540152) (lf 10134610055) (lf 10134610055)) (lf 175926223028272) (lf 16980484331) (lf 3441023)) (node (lf 12282159239) (lf 121509793800333) (lf 68727597867061) (lf 136353267253326)) (node (lf 97318121824421) (lf 2023635) (lf 1139548161054703804) (lf 7527172402059630149686)) (node (lf 64324987297813) (lf 6778560549) (lf 3473729) (lf 96766553096206))) (node (node (lf 5033271307) (lf 5302198343) (lf 13503521126143666995278) (lf 112161460944936)) (node (lf 105014031999119) (lf 8781650092566125297862) (lf 2023543) (lf 9150395795362336374814)) (node (lf 11879669925) (lf 1810635) (lf 3350935) (lf 1728700)) (node (lf 105015642841239) (lf 16577798375) (lf 3375445) (lf 1098981673104474132))) (node (node (lf 113259295359110) (lf 128106595147973) (lf 62129856946225) (lf 105565196386356)) (node (lf 1026919682362613892) (lf 6510223433) (lf 2039929) (lf 113261777895476)) (node (lf 1062946280492531852) (lf 1843423) (lf 3522847) (lf 87970057486344)) (node (lf 66524279119913) (lf 136904835915977) (lf 3228003) (lf 8560036937906308562980))))) (node (node (node (node (node (lf 1106053) (lf 97867541135396) (lf 1106053) (lf 1106053)) (lf 172631513350186) (lf 132506789159081) (lf 3342697)) (node (lf 5435940877) (lf 128106595131529) (lf 13577312605488510992432) (lf 131953475846196)) (node (lf 127005875314855) (lf 123709085573321) (lf 13872496543862660726840) (lf 105565330604086)) (node (lf 4362477609) (lf 1585320401457315920) (lf 3326245) (lf 90169080578056))) (node (node (node (lf 11074117765) (lf 12617859114) (lf 11074117765) (lf 11074117765)) (lf 69823216672799) (lf 16040943819) (lf 3539321)) (node (lf 434197) (lf 59928551710733) (lf 1085498367650955440) (lf 138551351017536)) (node (lf 57727112241161) (lf 974937) (lf 17114816755) (lf 7527091336166825705524)) (node (lf 133052988022930) (lf 1990885) (lf 3424567) (lf 792721504743063564))) (node (node (node (lf 1122313) (lf 13154877508) (lf 1122313) (lf 1122313)) (lf 106115691323553) (lf 16980517101) (lf 109961766567966)) (node (lf 19059081228) (lf 8707854109071898132620) (lf 136905641320629) (lf 139653010145376)) (node (lf 128104447402121) (lf 794713) (lf 14093884496544365527102) (lf 7600977402648716738632)) (node (lf 846776247694688404) (lf 16443613413) (lf 3227973) (lf 87970862792724))) (node (node (lf 11476787339) (lf 1646665) (lf 140203907735759) (lf 1490998)) (node (lf 12886220958) (lf 44535523156041) (lf 8523800679) (lf 112161460944936)) (node (lf 12685025445) (lf 1728667) (lf 3375389) (lf 15839420524)) (node (lf 1107989974220161190) (lf 16577781927) (lf 3424599) (lf 134150351650836)))) (node (node (node (node (lf 1204359) (lf 1098981674178215972) (lf 1204359) (lf 1204359)) (lf 16980091061) (lf 8855486620552901755048) (lf 3342701)) (node (lf 3288440841) (lf 7969930299079227113608) (lf 132507192107241) (lf 105565330604086)) (node (lf 1035927981128999046) (lf 132506252353741) (lf 136905708339416) (lf 123158187999296)) (node (lf 12953460905) (lf 1013431976714764496) (lf 3326247) (lf 96766150443016))) (node (node (node (lf 2617319431) (lf 11811618864) (lf 2617319431) (lf 2617319431)) (lf 140200551833759) (lf 1941613) (lf 3391869)) (node (lf 1237015) (lf 59928551661581) (lf 16577880243) (lf 136352864600136)) (node (lf 31338833158153) (lf 974871) (lf 1711436586065756268) (lf 9150449850652492824628)) (node (lf 31339638579221) (lf 133056612319460) (lf 3391803) (lf 936852085981970444))) (node (node (node (lf 92368171745412) (lf 15973449838) (lf 92368171745412) (lf 92368171745412)) (lf 1613893) (lf 16980484301) (lf 131951999451166)) (node (lf 1288081172555022350) (lf 100949364644900102929465414) (lf 136905641205941) (lf 6641584558137745408030)) (node (lf 792726454291169416) (lf 8120967257) (lf 1148555360443547838) (lf 14161133582)) (node (lf 1499191) (lf 15369543845) (lf 3408201) (lf 93468420816916))) (node (node (lf 106501) (lf 57730333745221) (lf 1080995317913796814) (lf 1687630)) (node (lf 15033958561) (lf 62128917192783) (lf 16712130791) (lf 8855301938875533361192)) (node (lf 15906349233) (lf 15101305037) (lf 3490077) (lf 76974940848136)) (node (lf 35737953558581) (lf 66528037642281) (lf 3318163) (lf 936856485370658884)))) (node (node (node (node (lf 4630585349) (lf 792724797640802342) (lf 4630585349) (lf 4630585349)) (lf 4362592287) (lf 7449976939) (lf 3457393)) (node (lf 1225023080049508360) (lf 8560262142083443753096) (lf 132507192074417) (lf 136351656640566)) (node (lf 31338833174565) (lf 1080987069898670284) (lf 8389615731) (lf 139650862661696)) (node (lf 131954281685160) (lf 1013431976446263456) (lf 3326251) (lf 12617580552))) (node (node (node (lf 9597689991) (lf 11945836594) (lf 9597689991) (lf 9597689991)) (lf 1581121) (lf 13429788191944845590604) (lf 3359103)) (node (lf 10671546515) (lf 130306155323589) (lf 68727597867123) (lf 138552156323916)) (node (lf 57728186064937) (lf 1777863) (lf 208915598835820) (lf 9371864822732938641460)) (node (lf 31339638464533) (lf 7852630117) (lf 3375425) (lf 114358605185036))) (node (node (node (lf 109962438189190) (lf 129755526299716) (lf 109962438189190) (lf 109962438189190)) (lf 1026932878649892996) (lf 69826572574823) (lf 1376296)) (node (lf 105014166282391) (lf 131405666967695) (lf 1117027414004498612) (lf 7084360459103108497438)) (node (lf 1400875) (lf 1007691) (lf 3252619) (lf 14161330214)) (node (lf 93696104730989123407855638) (lf 7449927719) (lf 3457357) (lf 882786895388934164))) (node (node (lf 5301854223) (lf 99135164195684672269221896) (lf 1974385) (lf 2064508)) (node (lf 15369314469) (lf 62128917192781) (lf 17114783975) (lf 105565196386356)) (node (lf 15906152589) (lf 778319) (lf 3440927) (lf 747685508200841224)) (node (lf 66524279136297) (lf 108807751488355205487591464) (lf 3514795) (lf 15570567272)))) (node (node (node (node (lf 10000343173) (lf 11140530214) (lf 10000343173) (lf 10000343173)) (lf 69823350956063) (lf 16040960235) (lf 3408249)) (node (lf 12013707411) (lf 13893214411) (lf 132506789224625) (lf 113262583201856)) (node (lf 26940786663433) (lf 1728659) (lf 1040507) (lf 123159127523406)) (node (lf 100617462112403) (lf 942183) (lf 3326257) (lf 720654015100207116))) (node (node (node (lf 11208351879) (lf 13959299128) (lf 11208351879) (lf 11208351879)) (lf 1441187619047669808) (lf 15906726093) (lf 3506559)) (node (lf 819742003734659206) (lf 130305886822541) (lf 8121131061) (lf 138552290541646)) (node (lf 92919941079177) (lf 1728663) (lf 1139548161054572732) (lf 7600977392753112088630)) (node (lf 99517816152213) (lf 15906709733) (lf 3506497) (lf 9529917454))) (node (node (lf 2885804043) (lf 13893181639) (lf 140203907735787) (lf 113260972589096)) (node (lf 8191075032088930599054) (lf 8191291231262545068174) (lf 8523817079) (lf 9150404802561591132190)) (node (lf 12685025451) (lf 2056413) (lf 3326217) (lf 1540191)) (node (lf 135802505322675) (lf 15638257863) (lf 3391829) (lf 12617678868))) (node (node (lf 113260302033034) (lf 128107132035271) (lf 62129856913457) (lf 109963242962996)) (node (lf 1324087979945549830) (lf 7583965257) (lf 66528306077753) (lf 123157382692916)) (node (lf 1062952877965000844) (lf 1827023) (lf 3178789) (lf 10738532360)) (node (lf 66524816023593) (lf 136904835915945) (lf 3342691) (lf 91270471270436))))))
set_option maxRecDepth 524288 in
private def p14275 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa762e8829c800b156c002490389be147c481492987aa0412493c0b501a30dec068438786ea0e1a45ac381116922b61c088ac8e970f343a544b3863a12ca1cac37d07290e4e1be839287230df41c8438f86fa0e3a16fc37f05bd0e5e1be839685bb0dfc16e42e386fe0b8a2a6c3810a9915461c0855081bf0e0c06f40e1870603822a7c3810a9d154e1c085528c5f14843174925845623ea468c4f311a11dee1a8877a816f0e0c05b44398a1a142c48384eb0871038e1c180e2908710c442148b589ee22d2404c521113906f60dd81bd1011171e0c4848a8b47168c2e34923898615aa45bc5e50c65175625a850a8b9f0df445b427784ba0ac413b85cf0ba924861e2840e923f13b4286850f098e22c247ac8f50a090e261ba8388923b07dc27085029167146c45944898a1214ec1f5842f0911246e2928523075d24662fc80c90ae3170c2b8463786e223ba312c63906f218dc2a245078c4a141a48bc4f1099a143246ac51f06f2088c2748544864f147c11288d506520c9c43649158a3e088c471489d870608bc44e491380e2032a488c37d01ce0e4a487c5690b71243628783df068915ae053856a8bdf13b428645a5814e03222acc5a5000a17bc2ac45618ad215822f2c5f70bc915962e185648bb318e42ec490b8696029c25f83248c2f186430b490986760d0c286444586e6111429d490789de0fec284462f870213b42a741e783ce18ba482c8bf0b71240e112886d86f221b2480c29f06d923361ba85151199187e05384bf0ad5079e318861e83cb07941a181e691ff15bc2fb863291fb146c25e853090db21b406848fb89f2217e1c0885e91f30b5c03f48a9915208f247bc085047923d61fc861e9173137c45c48b386ea0d3c45945af8c6216ba479c251064123c627984f7075d23be1be831106a20e3a2e0c5c30b81217e290854e844f0dec113885e83af13840f881d691db0d3c1c448eb86ea138428f8223119b151446683888477085411d48e383360812464c4f10a1922de1b7830f071d10e620083af0872149429d48a18a2a089406488a1116d21ae450863690bf1454435885e8beb18e431b88c88ae716dc2df86390bee15cc2fa88e301a115f62e1857c8b4f188c2d348c789de13ac1d7486b90d6231a462c21d118a2322454c8a90c6d23a61c0822d01c20dac2a748d991b215ca473c5290a4e0eba468c31d0a4e12ca2bdc57b11a208f202cc5f70be9015e02b800700b123961b8853e9163100445848e386520e22470c4c7099e0eba46ec4ed07021314265852111b9237e28d853091bb153446dc45f08c60eba46ac37911a9236631c85f0916f0de445b48d7870608a405d80e091ab0e242f88639116f15cc31b88b691a7218411d85f511a317dc2df48cf86aa100c28748cd8be2232e31c863691930de4274821d0a89231e1bc84e9044e1512462c6370c7216dc11d48c389d2087445c45e186fa1782460c32b0a6122fe318862e917b0dec10b80d0917717942fb86330a61177e2ef85cf8c62173a45cc3790a2a229c2a2862f0c6218ea45bc0d1065e15122f0c353115915ae19285e10c4615ac06448b587b61532459c53107120cae195862e916313b41c083fb075e14a422f854c915f17dc2bd45698c6215a2456c371072518962fa85f70c4922ae10d8863047615cc454c6390b6d229e28a8530914b218c06488a38ae6228631c8566913f006c07943e987d20f9c1a2489d89f2153a44dc3bf081918761aa83448b27107436a458987c20514443439b80620e6c0818399073a03c430e86d4873716242c586290c5615fc2c980f107361b5243dc337067221ea44cc3db08d91b5602f81588c3b0b242bf45c98bde1722307c217042a1b52288c5810c1e0632285c50b06721442302c61d0c09225e2ca85570e99225606e807a8b47187430645a18c5216822a1c5a30c3a165229ec53d06be150a449c045068922461ed840e911f0f6c206443388660634307860a910f00fc086460f8c56166a2aac555110d15762ae860e8bff18a42c4458d8c1210d22abc5570b190f8e1d0855d0bfd010602082db07c60992446c18d0b1218a42cc488b8b1618ac2c94591805a0f3c12b42c98c521642162c2c906ba0b12444c61d0b8d221e2c88158910b18342c1c61d0b05220e25681a68bfb155c2fe83a09103164431486088e9b00c408140818c7215ca03fc07f001a02023a5c4ad0382135a3a3c74d0e8e1d24175874a8e8f0bec17987468e9b0bfc17a82ed0e9921fe017887d87aa040a2ddc4ad0782134a11fc23f0c42188c2dd487b86fa0e342a6836905b91056323864f07da1942209c4150746104a43cc18b0ce51e1609081150f090b861be835307250a161bf82e084fb0a1413e834490ef10a423742978a9611c2061c0b701c6030c0094291852e0cdc1484875884e10941b648738be60fe631885de87ef0fe41cc83f690e31784311856a865718c42f942b185360ac2181c32f0656151212fc37f04be0a7c18182de85c3097c170477b86fa0c341b7838e8eef1df43bb81d10ef511ce214815a88e311cc1d4847090df0dec28f80d310db1514435c57b0bee18fa434c3d3083a117205bc0b70182038a433c3c10815218e1bd886290cb10f422583ae83af066c0eb48638436217a430c375068e0e2234bc6a50d2e07bc344485f816a034242ec02500e5) (ReplayFast.packedGroup 6 0xbc3a0480f883613da3e2c1430f1300e43aac3e5021903b6104837d070603b43aa4105805e04123c1c2bb13011e0623f874b87a60fd23a3c0310e830f5c081443f887e0eba39cc03110f91bd603384728dbf17a42c746dd87ca221a36dc1b7101d01561aa80548db3005407946cf877600642c8c885086915e61e983b51306006600c80f28aa30a0c2c8439987320e7421a44f780b605620f1c3430a9a153c1f281e3022113ce00e899284af107c2284221869208820fec3bf078e1422011c02307860a1c12b413983fa04b409081390f0107f60fe813302361e220fec6df0f05030e106885f09ee13cc0fe88650a7a134410680c3124a261c41c4429839a027c0d441fd8186083442f84f30a421544317892511e2107c21485410a7a0dcc2bc88390352004400581fc8af31d2c41c4563801200440544539800e003c0544507891e226a061c85f09e613dc106852101862622101c18f0495030e061820d10be13dc2798341067214842a8862f06e20dcc10180f501f203ec12d88db08d61b4418b828d0e8e2122101c0c30332083410185390391080e10681990186217c29085510a7a134410188f10852060401281c6840708342908551040605ec1cdc183052710a447a42038186083429e84d10a42154442f818f0326080c0c0842911e1080e492885f09ee042c317820d0da2030c29e84d106e6096c1b881ab09e60d0419c85210aa20584039806308d60c5c1468747062e20fc42c882b102a20943e28131073507f603981808187030c1068844818708340618203104d030e106824b041a1d041b9837106ba14842a8885f09ee13cc1a08343067218bc0c78163032611cc43b86d10a7a00340048067096a135c1e580c305be0b9418d8293008e18bc42f8925030a1d041b9837109ba141c0cd83710c5e07f439c83470ad5141e37a85630dba1b6c36c85070d9d158e49785790ac61bec03880988a0f07dc2834997860a0e3a474c3ed10951b464b1840c83fb1b8c38481fd07de12fc05386d08e83083431788e88c4b18942ba46df824e1fe2283c34f07de141c1c446dd8dba066c36f47398e72066c3a049958052264e031807293230194039498f8626263625482d70945262e2bb837b04ba0cc24c4c8650a81261e0d284b1896212bc2a7498580c601f24c1c3f50bd2161a4aec95d124d15f62be825280df0dcc2278540800b01bc002498185ae0c5a4bfc01d00e5254e0bd8915830623d6032815a8c3f111c2a042b58696187a0ebc1d7056a24ba474c85f0a4213cc29f89530a8122ee48a85af0c76235227ac4f507260ce419d88e889eb0d841af822d09ea08b42a747bb86de1eea368c34b11ea0c922d4c35106220e5a0ebc0b503ad0ad645785a88443094415a41d78442075a144c8bb0649088e11182250da109fe144827f068925f61a383490d59258e1e089628367214441c81b3102102b618080ad070d25ee128832292f30c2c1ca4977831e060a3ddc30f07291e7e1a883928ee31e7c3b8808f0f7525d62ae84348c4b15a406540ad8c4a17c2055c0ad001602aa4b9c91910c125c625d850292df0f84088496d917e15d24b5c00900a11efe03b87be92d30d4c4644967853617442b34965917e14c2002c07100da094c2e58004853b17f414e4963877e14f24b0c3bf0a1522ce25d88b292bf008c12d495d91b221824a8c4cb098a0f6c4a8495b8986237a4acc4f10bde08ac287854f0aa6133c4abc3db11cd25562a785530bde143c294852707b60f041d74953878e135a4a8c41f075d253e204850e929b0334074494b8456239c2a74949825620ba2bec5cb0b0d11ae2358469075d0b4e2a6854f08a6084c2be82d2928f029c3ef4623816a188a15ac3210bc60ad24a2c2b10bc60c822e9c5d10ba5176e28d85d08afb176c2be80d285a30cc431e40cf8ace02042ec82d1019d250e1e582548b6708142d986348c4f15f4313435780b20e22159c3570565250602c838a927f0a6c2e842cf84ba0b3a49ec4050a1d24ee202850a92730d0c287458d8742163249bc4190ba124d6276850e891b10bc24649338a4224c6276854c879f0f3c12d45bb838e16ec0e642d1865a0b42497c221124d24b6169832d019d24ae01c815081c308bc07048ed87b611ba475c0770c1513d61a180e088c313d40d084b285470ebc151846105b9227e20b83b107ea21fe21a85ed0c0521ce00f805090df0eac269427b84f6177e2ef832090db147c3c2c4df0a8918e61a983968c630d4c1c7462b8976218443983208bc7175c2f1462989be136e28a854489ab136c1d384d48c47147c110886c8c4313e42a746198786095a309c5210a990b3e14d82ce837f06fc0a081ea85231024148403b817a00ec1a2452f896a10bc297457386ea15ca061c383018518461a788ea8c1708944374607877a227a2fdc37511d917de08f87848b87049c43f40d386f6034a168c37705a10e2e1ba838a8a8b0de42a240cf86f6033a2a3c3790a8d0b4e1bb82d2859f0ddc16745b38b8616ca2b7c5f70add171631585c48b0318ac2c045ed8c56182a2ebc6190bad158e30c85628663188c19845eb8c4618822adc6310ab5174631c85d08b5b18e42d645b58b6a184a2f4c5b50c0d172e2da85ca874318a41d045e78c5218421d0c5fb07410d662f683588ba317a41ac455b8bd60d62198c5e70661)) (q (ReplayFast.packedGroup 6 0x171a0d3c31d034d1cc63d380830ef11cbe398874509861cba30ec27d04b11036207840d09e21872436c83d1022045c410441989be1064436499f845206a241dc243048e1fb20dec7d5037a20ea49fc381045613e41a283650a9d09ee17a825104f5208e24a896080330eec00c43dd80e2277c4e7420b86a60dc4105899f099a24fc1ee404f8042013a3b1c7630212208a4fcc51b040927de223878a86af0d5c11e49d1841e27424fac045021925864588527126116ce28d85b287bb14fc285850d07ba246a220c441075d24fe267896085d30ba41c3893f0be127ce0c6859d0aae1d1a44bc8970da927c6276855293df0f8444349ed878609624f5c41b0da927a62da845c9137127444d41b7850e06da004c00d0012014a41bc00d0012013a3edc47d107d12ae23d883e833b12ac0ce410583a204122c7c58f0b2e1f4e081800302b106de1e18410836300dc4c241ad835a06dc0d88836835b1f6c0d687d28b431e5c13888468793003c008807c873f00241cf409d813a03121d4c3a911350e7e03383c8820b17fc2d08105073e06724f3c021078a03f20e2c4ad034900ae0e2802a8b8b0ecc2e182530b8a162a405c03700a20cb6004807c84f30ca419682788f3b012417a879c9003200440581210ff5239629088e48f17083c3c5493f86ee24fa4dfc9bf0d71279618e84d891ef23dc2f849e184e2094a4ebc21b016a15324d2c0bd03d1034e10b80d292f72374222492d80ee02042ec89a50426154c229892c885b0d244bd4069885a01a213dc34904f5252e27c894a84ef0b9c13b432b86560e22197c8cb0102147c197457b80ce15ea4b2c9650b7127561e684d8879305fc1e4817893a713bc28743fd87fa143a4e7c5150a65098e14f8262934b020403b80d28d1f19f40f8868e93331124163490186fe240225bc22b0ccd0f8e25b83e292e313e4115855292db083c0bf426184c20d12468c8d111b5243e11e85b711ef232c4574867916a274c433853a8fd707d434a41bf82a606fc0a745bf8b6a163a1abc3570b7d18f63bf87e902321faa2d5c11f0e81111629084448a030d7c2a742018b560802012c0250151106631e85eb0a010d761a58970866f0d2c25d89d503cf079c46f421f847a02c648780ca80bf19dc4f0805f043e06ac11b84bb139e02c446f862d0c6a02042e0835c80bf27840d588ab069e0e242f988bf0be216b4040805e816315c431a85670b5a0204455805f842e146c46f8999117a081c06982050a6612dc20c80b100be150a10fc337043e18ec45f86bb8976237a1aec0cb11ee034a19bc35d0f760d7425d836f0d760e4419b821711be25b4316829f05be020403a80d28d7712ec18286ba92db12ec35dc6bb031622de10b89048d771aec03b821711be25b4069435d86ba19e22bdc03f00f515362bd80d086bb19b44d285a9116e0b7643d846706160d741af82dd0682153245bc9d7069622dc35549a58ce60bee218807105f6032c2b685710bae18d44d242cf85ce0b3a4f1c99b0e51241628d89050a61266e0c580771335150e0ce854302b1278611b82110fd9277e47f80ca819f01dc14d80cf019507ee0fa81fb0cf527763d6878f01061ef24edc4d109920eba281c351060e0e3a11fc23f0a0509060c582408c530bac158421f843e18a24ebc07705360dec10b851b13ae034a43dc467061625e443d838e93b313e42a649d78ab615d24eac4e103ea140a4e9c3bf08150f1e0e683c70f192746290861e939f085c387417d82b605f24e6c027136d16ce2d988de87530e8c1d449cb80c60f3e01b807a805b00b41e7479b80921e6a1acc33106b100ae01580fc93930a2c209442988520722495c06300f50136495804d02a90426084810b00860fa2034c06902b5271e0aa814f07c2219a4e2c0f512ed1866140861887930f2407e43a9875211424e1c339067607a24e0c037009d26fe12886b28c4308ac31044d3874a0eb426940b983ca07b405c81a6935305444d4815484b700a412d49b5937626d24dec4f90aa50cd619a836c93770e9c1d6845093730ba41c349b7879a03f24dac3c709a5098e13182e2922b14842a0452582f6149448a492b92560552195c32b11bd26ce26a87d8936312fc34549af8326092a4d6c22b049524ae495805090db089443649ab8072014a4d4c03902212416482823c934f001c004807a934b0acc2994537886214da398c4bb097e1cc24d1c0f5029d177e01b801d00a509d62ef8274934307340e384ad035122de25d825111be22dc19042038412080a36dc1bb0db518ae1a3862a933f082c3c5450787b6141a4cbc36f132d078e02181e28bdf0d4c2f740e18176038227ac0e509e926761b88630915f147c10c8784915707d445545b1840a16c42d788af0c760cba4cdc57b01a526661bd85da8f1b07340e384ad09a51e2e266853c8513130c14445f78412093209cc35306de0e4a095c1390f1a17dc3fe812b0f150cbe1128545065e03424c9c447041e14f23c6c1390f1a200c08c8818930f02ec0f648a5814e22924c1c22b035110860c780fc84af095c22884210a9925561a984ed12a923661c588d901a523d601c804e910b0f84085410f828e043a43ec28b00a5043e1f08039021d217e20d815890b30f94085483f882e10d2415c0390219209601c881587c20432076c0ed0ec1188e27486228e83) (q (ReplayFast.packedGroup 6 0x20ec24b86db032e05340d9412b878611c414b807f0702037413e812b04b106ce3fa877f01221eaa0a4c1bd05e6125c14883db092e0b0c23681490c7a0bcc17782db0db605b416c80ad051e08ac00883a70782260c21481b30cc90bf601e88948587052431e82f305de0b6c24b83db0db60e94161828f05b3065c089814d0fea0be41cb428f815a063c4e5828f081d0b0e0de82f3092e0a4616284510db60dca0a4c63d05de0b6c24b83db078a052414841bd82d60f6c24b83bf0c7a0bbc16d81bd0523065c20780ad051e269c4e041bd892e18f417982ef05b21b6c089814d02e20a440de83970fe90a4614882c305fa1fd231ec6db0fea1c6c05682f30b12125c36d84510e3e0b140b489cb031e18f442d471f8e360f6c0c7889a8e370bcc24b86db032e044c0a4814d0fea1144152839686e71ddc1b9445186020be438d43978efe1fc43f4826d07790bf617c82fc86e71c6c18087f485870dcc16141bd854a06f420f845085e7125c1ed86db0f520bcc1df83970ce10bce16281bd0cd90bbe24b83db0db611bc1d2839705de1c8438f82f30fe90a3e1aa828e85df0f6c24b87470db61ea416281bd0e361c6417787f48f531b6c0b687ec881715041b98072872f18e41cb835108151dde3bb87a890b70c04375485793be237a2e9c5670652174a42ac68511661a22403c80d035e201a416c3471245200640088c89033234c34245718ae21992401c4ed06a617bc400c3c10a1d1ff641c883d0ff706bc3ef4635842e19022b8c7fb0b4a15c431a895a8483259412047fb8a4219da0d3c31f034d0cfe0558946867b0cf419f81e88e73048439c47f987ca043400684728f971f2c2bf47dd827e20aa080c3d702011f2e164885e8f730c7c05447b7876a046c1ea83f48f6b0a944bf45c584e217123a3c493083e11ba19ac1431049009618f802486670ccc19a45bf87ae1d1c2df845c8e930e8c1d2846c85fb0bf418087488db7036412380e685570d2447941bd837a1ed442a82ad10ad06f60de885b05561ee20dec2a9055e1eda0dcc1bd0db61f2c0dc87dc8023003c008807a8e8310743a0888b02b1027e04f80a884ab09544a188b88fe711ac49947ef80c60b5c500461f893226022e2c0170b890e7e031839e877b006c1de431189da0c42026c007009915f61b8861e877b0ef42be86068f770eec079412d825a1eec400811d024a200a096c7ef025a04a409888188fdf1fec3fc81370ff91eee08a811b10591dde3f982af0fdd17661dd86d88b7703d42dd45a986de0db22b2c37101ce0e52167c34d059e17642d440978bf2159404b45d5880a175211fc4e103ea085411f476b842a087a371c20f11c9184606485710c6a237a2e7c2190e8916d61aa894e8b5317c44dc4543826a048c40d44e98986230a271c3530b9d0d7620e84e30a85079e1ae84bb03cd0f2610489c48707052c4f343638692248a1a1c36506c60d12196c5b50b2d0c461a985088223092c12680d9079d02b6114822d042604444b780e5015a19c2158c0850f8502b6333867909d219cc28f8347015909ee42e8178832b02143b5412b800e0cb2088c61101ca1eec2d4822d02220dc44bc839505ca19e4335866d0cde0de428f807104a20ac2088c22d0426044433c86750e8a19da088c61101ca1eec2d482e106a618e41b0830b0622250425a8111127a04ac1f5866b04f619b2095c61101ca16a4170836106a618e41858311022224f41ad8229070604244a0850f068613ac06f83c9133e06540c9824d0256070c4ea41958eee1b8a088c353103a0394170836104521894202819502a60d0c088803f01bd250630880e505c20d842d483530c720c2c188893b0efe24f632b80490cd51846338896f045208b430880d9048e0914114822d0426199c33c84e9128219dc4fb893c9283136c41887c30c7e02344a049bd83e220f2308c6670cf2184433a496f8fda08a4116820912bf199c49ec67911761992297c50b0a5e128a49cc129103505560a7896f02a908860388220925f262c49748678a42219a48bc353122d243e25a853a905b045c41648bd899227fa2d8c51f0b6122a61a4856a901713c431243418a3e0d02314c389065222f2312c3531279178e10c890e87bb10c41ee43419152151a191c3230bc618a2188c0571016101449c80de851b0d4c1888403119e142c1a0828c85cf08bc4de429580e21894431428d851a0a541e5895e85470d0427582a284eb0d2412882e704ba09d2451c0c911460342503c3c901bd27c6145831a903b13bc1fd850e8f4f005c3d34817845607b2096c81d025a205a4abc4ed13e2255c2a7487b8082038a3bcc04904f5186643d846709ff0d7c49843f785721862139c48109fe09cc09d83f68dbf0f541fa86df0e9904162f3845c8137026c082403187aa00c43bc4a0587aa1de2181c63b0aea147c18188bc94070d54278894e940300fc03e49fd93fa10b211dc1f5047527fe291846093fb17742ec82ce93f7007402889e1801a01ca314c0710c5123fe47f88a68ba7020406842eb841e072a067c07105d6033a158c29b0ba60ac2144c349051122e61e18508852b0d5414a47d3857226521e6c2d708e100ae1e6802a8a0313b428082e08f4f0ecc4f046d587ae10743e9439d8bfe0b243a6839d0da91de608186df07e511461df84508e8b12ec45c45c787de) (ReplayFast.packedGroup 6 0x5b618582a282cf138c146415f80da057c33888610be615a44fb842682bf011c036867906f211dc338834710c217c42f98569117e19dc4538515139e12e410c80cb0ab606e446682a7037901b6339806d015608dc20787df03161f440cb816f02da059c0af8113047901b60cc806d008e08820ccc1990ce221842f98569084d0666023867900da133433888610be217cc2d685690a3e08640648205014206641754265852a1cda11ec7a50f9a1f9400c87ce8443062c1108917099a08f410c821f00e21e2c2278692847b0dc410e820f047a14fc2db85130be9088648b869b0ed601c43c5844f0d710856107884480db01b433941f98692262a0dec4e7037901b633b81f907ba062c28a837904320d04482821f047a115422b84590972130403685b7053a17420fcc0470cf107be1a283e913e903be07787ec8387029c34641a383e62312069c08101a501be107806e81fb113421f4047808e19d2070c4f9045e153c1b580ef01c1037e27c822f130d0306309843d11e1002600e800900e5013639380cf0e51011e10a8047009a01d40e0821309c618641a985ef126a12d41f5842505861a0c13a8680809b08dc03a85711262118c22f84530382138c30c835309da0e0414686250bde200c49a804d092e12544ce863913ca030406b8211068a099400380fd12a5030632186470c960bcc3244097922619b203ac353123d013624d848f09fe18c2023c215008e07e411b80ef009a0e5c228404d846e15c4498846701de11040f789090a16100446881a30182281a023c047072219c2023c21509da233c11b80ef059e10ec0238431096a133c263804d08721a640f98662809b015c49e877c808f085411b80ef059e10ec27688cf12fa24ec20284b50a1e10b419d87ed0386064402682a102aa118c0238931094e128c289836b05ca10bc22480df00ea08841c380970be601c445f852f0d6d088635682210d690b3e1cb83fa83f302ac0e08213046e033407585711262119c22984ed119e199405384250f8e1f2425a81f9042224ec22282cf0cc1114627688cf0c9a190c323882d0292194c4bd864883df12d427688cf12fa070410988dd046e0844228846108d220b40f7869888d30cac34544618d0a07bc34a445181561f540538818888302ac11b80eb0c8a190c05381ef0f8d0fee1fd84b5099a10b21fdc50b07f6100445888e708c110b6216864d0656194a21dc9f7042910e627688cf12fa236c49885130ce223041c4443189da233c285840112fa25844ab88d10426066433b8671071217c42d689f8885b0d1c32642f3814e27f20fec1fd05e510962d285d30ad50bce1b884cb0a750856212867306a608dc10a80e7115a1404170821306be0dbc498845310f219dc11e82f30cd9085643c8215133a0b9449984530c5e084c1b8852106a613b411e85b90b7a15a430b8489099a109e2d28664842b21e42138215042617bc25a89050ced085643c835309da154c2a7845306be0e3c172842d07d6122c10a861a885b0d4c49a4427845e2552212c4250ce20e443204425846e03bc1cb867110f20d1c1c485f9042b170433382150479103e0538664881719ec0a4869085e710c42dc85bd117e185c29b82f3090d10261878998879b0a94279430d842e087a176c0e70f3d0b4e25a86e2857b0e5c11780bb09f20c341c6889d05ce0dac43d83428543101407a89a8853f03d41e4899102f50a3e14780ca84fb001c4f0425789da07f412b425d816a1384497407780ee097417682d284930af4252827d053e0a82114c22904910b1e2a782090ae109f625482c104fa0b1a04cc0c70ac202621dbc831048e21121d3c08510610e8e21783c8837720f43ef82d90376220c428439781c20dac44e4391842e15cc11e83910196024c04288d88723159c2b480810be618a2150c2a108e90dce27c822b0a9e0c442b843678ae224c2199c43b08810c7e2668438862308244d742fd8be60e22179c4b507d60c42096c20912a5043e087812c85df23dc2fd42d98ff620e2087c2ef05b2043c08b882f022a207a08bc11712710bbe4068805026a04743c3810f0ffd0b6e16c880d100a04d43c342d985b21e4c094878e85b304bc4a442cf8cb6197c167865c85871a24201867e857b12941ed84a8852f0a6c28f85d08523107c24788988033016c3e58018835b06b440387cc851f0cbc2b3427d805227b212cc3a310dd07960f283e50216043427c89a48473063c32b42338ae218820e0c4ed0ae2153a0dec3b70b1906e628c89370a65025e04b838a816302c411c41b38156027c0e44149814e1694099c871085901f601b82d700f904ae0e089b681db11e441f40dd88f2227a03ec06700f9036e1da813301e502a602d81190e8101e626284b280271b6c1ed849700260b5c1e6829708de01fc1c080db01ba1d4c13f8875062a0dbc18c4013892e0f6c0a483c30366018c01482fd002611bc236837f0a9601e418e83ae80f30f0c30e4013829220ec24b801306ce036c09584690465004e36d8149078606cc0768427084a0ccc1c884971076065c03183ad02da05c40148169049e01cc0de831f002602a412c80790812135c0dc853d0dfe1c0c3158704837b240409540ed857a265203cc49700c6065c17e817102da03b42388079046503b607680290a92152c20589ed081209f43dc85ba8367)))) (q (q (ReplayFast.packedGroup 6 0x1e5a037c42b0a55013625d86a4808f029c3f384c3097e1b22016c047005a1c8c342804d0d8a0894450832f0b6218b40da88a6805b00b4020820d00bf0cfc332404991d619ba016c0470cf201240378353015602c4345833f014e017c46481f3044a13643f084ad048a06b409c817302ea00b435b87a50fca0abc3f140b181621992037c665016201ba024c04900b9025e038828e8093012404b80b1898623fc2d240af8e02116437e4097800a1c52026c0050d421a14106833e808f0134023867080ef001438840478c820104106804680df0ad4364405f8d3222ec345404d92be0134338405d800a1bda026c6650082190407288d706c2017433b80e505c219d425e804d114d017607288d706c20b8436686cb11fa013631985e5121501260028716808f03943f640418cd20016023800505de0122002c05d0092001423b8879008e0d3c31a8356800b19e40268809008e001402f80410c9a22cc3294041800a08dc33c80e10082011c00286c50fd61a5427081e680bb017402f806f0722148400286c300ee2764231845f037a1a144ed899280ef00140e7869480df00141c886c680bf011c0028237019a03ac02f405d809a19e43208005046e0382026c041009300143384041808e17ec2fc85c102d900160588005012e036a002c0490162033402083710cf2148411b8565000a062c026805d11f622f4109899b043e15341078071015e1fb43ae85410e320e340a4886480bb011c00284770372062c33c8049009a02c402089d706e201742818867061a01c410788e90e7901760c589d7042e0c344cd80710e7d013602081bd009a23ec109805d0df5013605889d7019a06f4393860f00b9012605880cd008208dc33c85650a4200140c589d7037a1dec182806f0a42012427c86fd00ee1be2024c0cd0c1e278a002c005009202c40668041046e159427c804d016a010429080b1019a08dc2b284f913b2013406988bd06e2083c47284d108d608dc176831481a701bc02040b5837a1c02026c04106e218dc16e830f13a2010429080b1037a0134036c0cf0df9013639a80770e65012639280b1019a010411b856506160c3c38e80cf0d810016058804100920dc41bd8047009a2744107870911ca0d2c27081f510c6086c05a84b50aea15dc2b483f90bd6169c1988325064214140ec803501460ecc13480050195013605880cd008208dc2b281bd00da1c24185830f009901b60588295016202d4431804709c2033402082370aca06f4343863706160c3c0364049809208dc05880cd0462085c07140498162033402081bd046e1cac39d8565061e0122058c0d3040a02c402080470a3e22bc10c80db0c7606142b485af0196081c0358157088e25b2058c04706f206f428f88af0c7615a42ad891301960a64340806b0161034e069867881c7085402040d381a606e40208371046e038c40480e705da219c20a87f681c721e4023834b008214841b881bd01c6199c023834b00820b4c11f40e383f619ec417883d047e05bc48740d380820dc44e881bd0cc9025e02384df0332182c2b480850195010633b80410b9e011a020c6770082011c25d86bb116e215c316808501a5010633b86790c82010404b867305f619b204bc23b057a01040de8673045e02ec27c804709760d2c28d86bb10ae0904319806b03fe179433280df03d2195c19081070342093c07e82c48083011c25d834b06fa08ec05d84f9113a08bc1cb82e706be0d94289836906d6149c23188ef0a62038c0208633068a15bc2f2838d0642093c04b8333058108ee02383370ccd088605589b2840b21e406d41f987ae1172076c3b101d907ce2788800835f13e440b409b835e026a06dc5e3008d005600a80da80f313ac03c41cf9156011a0dec2b5008d00a601483f6837313f402341a38eca1d8a088c0670221026e091809a8333089418140dd87a603720cac7710e6202240ca4187810a1dd20b6c23b0ccd057e241884a82930dfc27d826082670324451856906520bf2058c36f0811011e02386748133111c2be81910a4901b639981f90e690176038821e80932294132404780da011c0af835309c6012431b899d06e20c2c05884f1122e017425a816d00e202641bc8149014e031c0998567052e1aaa0b6c6a911521a02058c99d061618dc27180b100e227dc04c840b117605261bc86830a3e259c06540b186a60dc427186b90d2622ec18f868081331acc4df86c103860d24191405d920e1424200849b123614ea024c06d02be138c0238679051a026440584e306a613c40e780490356143428784b507d6017435b86b10ef2198a02ec3790a2a229c31685ad1196086430888570ba215142d982070a8e028c02e835c8133138c14684e306a602640cc81490d32198c038821d03e6061c0584149837212d4038850d09ba0864065886b09b502660b681488093095404c804900ae01c40de80a70986068a0dec67f0cb209443cd40998d6e1a043548515014e0a22024c6b10cc61a2c03882f5030e012405380988293138c1468148834723fc063414989c6068c0de86b102921a2a099c133018d06f62ea81b883471adc34084e90d25066635b86930cba14540d1416d89c60d4c202893b096a133c287881d033206e435880710692094417a894502da1afa0dcc8c3114e1a4431985e50555066635b88c30d25) (q (ReplayFast.packedGroup 6 0xa025c0ed04ce0a1c0e78846802f00c4418884d00b602544248005022a026c42781ff0502211c00b83b904ce00bc04487c305ae0c5c15282530b96157c025405b9062045402d409b88fa055a02dc831109a20440bd85d90afe17fc2d58089109e02543e183db016a2122018c831109a11dc02d84fd0136212c25484a307aa0ec4090803107e61f0c30085ff059203c4091807d019a209c40787b081e3170c3cb409b90620014201811501361e5c08c8495109203c40bf808d0dea1f0a078c849106203b62ef810081370454078405b88ee20c402d884b0952128c090809b024603343d880ed02fd033601980cc824720c4090800502f601f43e180ff911a1ce204dc47700b6212c25483d51062048408d8797031620c44258121109a0ec41ea84a908ee026c13383f502ca17a40fd8826813720c44258121109a0ec41ea80890f8606e40b282a501fd00ae015812b0fbe20f441c82d903a2026c100411b8f2e21341d88831102200542c38183011217a43e183f50fa6168202dc831000a016c078879702321254424808d0f86125442483db036e211c08d80211381046e42688110306073c13385de823320c423b8005094a213c14589f30f8604742ef8021030503c623b8157109e12540f4405b822a20c2029c88d0b85006e00d80530472065a029c01b03260014372401b8036208402d886d0f62048c3cb8021107a04944258053109227040da405b80361ec4426886d1042016c0a4884a80b711dc0028821093e125c424884f02ba064c1eb8417104e016c0ac870f0b2e0bc44f4405383ce0084071828b0632014c08e826281b7029c33e401b803605a406d401b82c205a400d84970932213441088271022212c424841b07aa046c00080f1112e211c4ca87c28037064c42688211022213c00286e50e1e046408d87971096127c00d884905f21c2a10ac04308190816287835500ad07fe1e2889083f7106c2c741e38f2a1db4043877280ab00843ee803900aa20720d8c5df061206c20a7c381029e05540f1889283f30f1444741f582a20f944d441d9804223d20abc88d0b5503c613581ce806f0eec2c885d8800300040b4881080030584413841b054a05343cb87c51042046c3e2882107aa0584413841b0762225c3e18037130a0b5c4248481086a182430685ff0b0618143dd80f107e600044de8928829b0ec415280150b0a161c2e4855d0f4e10d4423848105722122081c0830f61006e0a688110776105c1528161104e040c41083d700361f0c436889680370eec01b85df03b2099c1438849108e12ac00d85a304a5040e2c481d50f8621242c98881095503862c487c30b2616542c180e10bb1040604687c281db01f41584033909a212c15282b900660ec44188483054a055c410812107aa00d40b288268067211c426884b10621d7c42781f5104204841e984170762120c06e80ed04de09a4304860d0aba17fc2f383a10c0a167c080810308b6139428e83f3031a087401982d10f0907d6010884d106200e409f805304ce041406e411d806e014a071c28b01c5045608e883c81ff209c01ac41b12ea163a001c8110036213441883bb0ebe075441081150f760ef42bf8587069217fc164855d0fb6213c149882710be00d400180ff1079075601c814703b1074e15d818a81ff106c1dc857f0b0e17fc164855d01fe217c21b81d503a6018428d835882df0ae442383b9054a1f6c304860d0bfe0b2444485ab0f4e208442583e10282059441389eb02dd07a604a8848836b021c3e1419981221ec20c5c08f0f610526092883c8247048c41e40e3892a052200ec0e3003905d60b4881102c2209c1c28797031621240da85d90afe0b240ba89eb0f8505d60b488110bb2161c2f4857f059217fc1dd8161104e265430f8847109e066436a831b1042099c2c481a11095018e039806301121f0a079c3b507aa1edc30086030bfe1604081800101e5038e0f380e3109500760b088270776106c0f3884b003a099c141884702ea181c42785870bd2068200ec1e7109600740b088270636126442783d30322177c02987c30072225c41041e7893e27c2069c11302ca209c069816d9096041609b883c81a7106c14581d906360c4c2ef803908ee125416587c31042213c4f5832d03f10336418884d0aa2211c1dc8165104e0334133828b020a212c3e1848313d61b7c2ca88210c0a0fd41e887dc819b05944138831109a0c6c18982cb02da1f0c06989eb1096128c2ca84650aae1f7406640d388ee052c0ec84950072034c42741d9803a21f20e7c2a907790416426884b076220c42418165104e106c0de88210fde213c251878107a60c5c30082cb020906f61ea83f50bd2163a0dcc98f063506d640880e10f2d068623c874a833311dc24f84991096213c138874a831720443cb818b108e03843cb85d90b0e17a412d83c30796212c42882731079062e408879704da0aa407083bc830b020c3e1409390621ec4049884882eb187c3e287c31042046c1ce857f0c0d05be44387c2825304a441e416d804200dc4c6814b00a5055e09f878882930f6c0a589208273016c0b18826820f0e1418d8091109103ae15682af10920a0c42340e3826220f2070c12f1079036e0cb886d0471034e41084170b7d00d61ec80350205033639c8820816b0b5c43b40b1907a2044436812f0f8a) (ReplayFast.packedGroup 6 0x20c4426884f08fa002437580030002001c0ae8831002e1f0c4f7816c802f001c00081650f6205741d3400982ba20c425184a513de006c00440078002001c1cd801d002e044c408884d000e20c40008003109e008c42584a312ee01ac1e9841708fa0eec002818d0e4216742cc859b0b0618142f385ed0bb2181c0d0845d0fb60d3413b40239062051c126824b0f2e022401187c2803b001c000818300ca11cc0038005109a20c4427847d0e2221340038831109e11f400b81131022001400184a3028e1e5c28885d8802f21340038001000600740c1801710621fe4427847d0dd5005e41887f9002d007640881291061005e25184a513de0754004c02b0f85001e4088007000200240b087b10006050c3cb86f5030900260c78003028a212c426884f08f2105c0a187970226000400281910e8605843d886cf0af20a941338106800f000c00087f9109a213c00380170012212c23c81930dd5002600180010b120cd43e1879702c2040a003c005002e1b92000c84d0ec21d74001800908ee000400388310906212c0a08026800f0004004884d000604f4003884f0f8a1b743cb87c302d2040a003c13d08ee1d843ae8479004e212a000c17b0002063c40880030002050c3cb8827109a0514425841b000a06040a681750e1d00064268811000600cc0c0801d109e0f94003810d1096000413e401d8012209c426801d0005005e4088017000500ce0048477032d007623c847b109621240ea80e10f2d00260018009003a00cc09e813f005320c43cb824d049600c43e18029031500ce00e8009031e05ea00ec827000a21340018035106200cc36e87c313d60074164884b0b3204140c64033806a213441388310066106c002884f003a212c1d883d3006e1bc4219818d0b3a16642cd86050bfa179c2f683f50a2e21a43ed834d05d100de0828830803b000c00e80330ec21d740134033806a20c400e8827000a2134001817f006e1b743e189eb059216640c6808d011221243cb8495006500de0bf84a3094a0f840ea8797110e00c43e140358006002400e81930dd61d843ae883d004e212c09d81d90f2d009e1e28019110900760bd80091022000c0c986eb002f20f40978131004d00260018009002e04f40a0813f10621e5c018817f0f8600743f781e8803b128c03b401780122134413841b000a000c408818102f605140a1819110961e5c3a1814d02e900264138005109a000c00e8009106205fc00b86dd0f8627ac1648599031a022404687971092038c019c03301a5005e00e800902fe20f400288310006005c3778137026a009e42588250f2d005e42780271062213400184a3094a07543cb816f00c5002600e8003002e0f943e286dd021a042c3e18045008620f43cb80050ec21d7401b86ef001200d201bc7970932022c4244017803a209c00280170e2100d609d884a802f20f4427884d0836000c0b487b1006a13f402a8797002e212c1d883d302760fcc038887e802f162424f8016806b001441e8003006a212c0ec879702761b9201ac84f000a0f842c4849f078a10443e18849050a0b34386401d909a209c20d8003102206040bd801d07ca1f140868797016200da00ec827109a20440bd81810776106c0018035086a0a9441e801d032d00de01b82a504f90076002884d000609f440a884b094204c400e81750dd900d642786090c1a0b242c185930f8616240cb884b094206c400a8796805f0f843684029807e0364495402381b215ea00dc141051600844d54017802e078a00cc3e1102a011410a4009878a1032003c169028a16241f0849710b2205405e8007008a09f400484f9129608ac2a7893f078215c44e1809f039900263a4847104be2242001c00902262134410800501de014c418801900061ec400d884b090603fc3e18111005d006e42688310f62001408980850f86019c0c1814b0f2e026c239884e80072084001816502a1000e0328831109a006c23b847d090a213c42483db016a1f0c0b288310052211c04487970f6a000a00dc8310226008c3e1801b02221e5a00cc0531062001442680090226209c20d80350f6213dc00c82c91022023c2cc8797031a052c0af403580a6209c418800510422134004811300b6212c1ea83b10906012c07f80350f2e0f343e1405b80a605ec410883101de001442680090226052c3cb824b0062026c05687c3109e23e40f4405381de063c004404b909a20c4241800500a500c60448830805f023c3cb401b800a026c42780951092125400d40238226008c408814b005702243cb4023800a0eec0c6859d0b36160c2ab85ed0db2181c3a68797108e0e64152802280370f6c05a4017802e1ebc04187c0802f024404587a08013006c4268821106200c4004884b0242005c0158021005e1ec40bf8093010a1f0c03e811d109e099c07580dc805f20c4425812100622134241801700560ec406681651092209c076841b04ce06f2015c8310242213424180051022060c079818d04ce16742ef85570e721f0a00bc831024200141ea8797002e062c090802f109a120c1d883d5004e059401588270a7a214420d858f0de60f8c50240178f2e21344188483023607a2004c01b104200c4418884d022a005c3cb80090dd6121423e884901c6213a004c0170f2e213441881151022060c0258849051600a40048847054a))) (q (ReplayFast.packedGroup 6 0x19bc17d89970cd9007601d800101ca00740c98067003a091c4aa806a803b0394010806706a613b4287801d0026138c0b388230cda015c3ce866a80430394010823504950086072824b0c8212dc418801305ba19d403f866f03ee1efa00ec37d105e1d64084801d021e150c092878f106a015c41b83cf00420a2c3bd87bd00e620cc04387ac80d7199c33b806d0cea19cc1f7806b10821dec1d488430cd9019e33b80670ccd01c6277835507f900763ad801c808b1884294836906ca25c427c8381035e1b743aa83e503de0114237838d05bd01b60fb867480d7015c49e84130f21019e33c82270c8100ee01d8001800219c2027c91d0c4e249a006c3a501ee0032020c3f1083100ee00d87ec80571dec187844906de0922009c0130ce500a61cf807a804700ec02740018002019c03589250186084c4ae866680030104033838500021a2c015802310a900061c2800101d200a2011c1c104260d1c4ae8041004500ae1a38327038600aa011c2130456008c34c406b864e19e2033c0010c81019607a81f480c705dc4e6853c80b30eac12c806080030004020c0a712e500060008664805300a43f6400180020102029c029074a03ec006c44312a5000605683110ce60004006822d018619da000c06306020e2c2f988bf0ad200341168029070a032446f80a1096a014402980f900b2000405b84b1035100064e0800080c70c041c585f30ad222fc065851b0a6601ac1d1405981be0164000400d870a0032030c0290851017601489a080b700a41144059827e076202ac01b0af9014e01481ca80a300a40e6404d80520722025c029038d011e29180788087006c472403f80520a7a01ec1ab037500e601485ba802b005404c403589de2432018c029078d009e014878c8027062432b400d8ce6003401480ad0cea080c180865707de004c42489c9109500360568203004e02b401480bb09e207b40068012804f199c0138678805b1d1433a402b92320e22013c8d50c7e016443040238a360dd40998389065617c42f980810b5a156c05280a301a2081c4fc8061033a02cc2ac401d8212206a00dc01b041a00ac1a9801b004e00740e0824505c20d6c27686390ae224c400a850f116a17bc40184d9075a11bc183889105ae090c310802304ae00b40a78173032900b600489fb070605f2015c01b041a007426a80ab008e199200ec2090037006c013801d0046005401585e106a615c427681fd133a24c40e0837106fa039c44e80d501ae00b416a836d063a1fca016c02d062a01740388005014e02ac17281c1042613b42b880c70ace15b42d685d70e0e066c47182b3085e14ec0e2875104fe24d2015c01d000a00ac018401d841e006e01f8015000a1a8c17d86a6802b005400d8035004e13d416e801d0da6033c35e4035802a010c013835309da070401e8366803b008c336401b804e010c00a820d003615c431084f505ba0d2c27e80ab0c820074491806c8037010c00a820d00460d2c34089230d6d005600a801b008600c41a9891106e20842018c0050d49005601f80270086008c00a8027008615c401c8210803713f401f8043004e008c00a82b50069005605580310ae2001444e801b002a0dc431b84470a76250c3eb82510d39010e1048043000a1c4c01f8005041e009c16e834b0d4e1a7c02683770536146c2ed85670bba18b41908535055e032a01ac2dd0069010e03a8026807f008c016403d848a18e424a850e80730dc422388dd0a7500de0f28970806b001439680cf0dad00ce0c3876e8063001406d402d800a1c2a015c2b50cf9008e1b7802b06a60e4c020824512aa008a015c36f008200ac1828997072a0ce40138245058d00ae020877b00561abc10686c904120d8c344402b80821dec1a5802709ea00a42b880ab0c4200ac29684bb09aa1f9c05386830c8619fc12e867a8057083400ec4d50d1626c400e80a70fb100a61048040804f0104011c385041200b200ec68b03e21a6200dc68f0d2d005e01e80be802b1cbc110401381de000600b80130f2e000400e8163104e006c36e858902d6213c4258811083a05c400a87b10afe04e42aa401d831e005a00dc023002f00a4009c7970002208400980170926127442780271095005e009847710421e5c0028831023e005c0ab884e802f1e5c0098831000212440f4401390421e5c000801b002e004c425801d109e009e0b18827004e05c43d84027824e000409c8740803b1e5c0938023004e2124093801d0dd61ba417b86e6804f000416b861f06320a9415b816b04ce211c1de88108027005c00d8797104200040138163104e004c427802b02e20002015c7b1015205ac408401380020efc28382910026255a013c01700471e5c3e1800102e2040a00bc8210f2e0014418811f002e213c2d580950b1621242c08023109611fc0ab40239062047c0118000802f005c3cb883103d2000404787830f61006e0c7801a803b0a9400085c5108e0afc0cc401b8f2e006c42480951061006e00d88210f2e054c41881130002007442785ab0b161604011c1d300020c6c1408847011e1ec40bb86071021007620f82d711d9006e0c780178f8600c43cb400d90560f9c01c881504090026006896a800f16d4028400388960302000c0030002001c0ae8831001204fc3cb81650315002600180010ff2000c003800102ba) (q (ReplayFast.packedGroup 5 0xc000803b01ca004c0c98007048e030c0c7837106a608340558045008e0054265800b003613bc038850f00ae22441ef800f002215040b1816b02e21a3411181a30f32204c429882901521eca008c36906860b8c0088016801f1a34111800e801700f40d6800b08410056003800306a60834285853d0a1a258c21e88c680270d4c0038371041a092c11a8933008624544a88934801f02bc429400d849602e40c78019034e0cf2001c675000e0834001800100760394492800d0326003a006c007041a000c000803b01ca2494009800d001f19e432084df06e2005419789030c16173430a8673001e19aa00ac503009100362238055002a003429e852301ea135a009c007041a000c000803b01ca249400984470c6e14f425a86410cae0d2c33c80410cd5004e32b8013105e007441a83ef0ce500763ac837d0da200bc20984fb022e150c1a8880500461e3a00dc91b1311000e001800100760394320400f86520bfc1f6841904f212d4044848d0a79000e33386750006188c33c40038076001c10680c30a42084c123894d06e2010c48a84b5089610f40eb866509920ebc1a58003116a013c0328656801327740198089011e1e8a003c0070002006c00e818f006e03d40048373135e202c00784d300a600ac013856302b609ea004c01d031e00040038037007203d400d824b0456003c00f8353005a238426380090096158c04e8021084603f413d4021803a03d400d837d031e0f240bd802510ba01bc03485a8801300740c780010036001c01b80f50496003c00f84c7007208ac1a9802d11c2280c1be8113046e076c0cf89a3001203141e78021079205ec4bf847300de01a41b7836d0ece1da43a787590eae11f44f940218846008200fc01d031e03d4269812d006226d429c877b003d00e6072805a803f21cc4e3400f80a201340d981df03ba076c00f81be800f007401b80f50002006c0c785f70496039401c80070a7208d40c784ed02aa16d44394007831e17dc072801b049603d402e82350016003c0c784ed000e055201cc001006e007407a8059031e26a401c853902aa21cc00f84070ef6007407a818f007e26ec4da8060808b06940e284af0a1900de000801b00bd00b61ff89d2804305e407e897e803b195c00e801b0001007600e803b000200840728641005a064c4d684e30cf2025c336402d802600b433c8225076d00b61a989590465008633b803b000203940108641044a00b2010c01d0076000407280210caa19441b9822b12e20114327803703c221b41f781f91095008633c801d0076000427c83730c4225c4022835f08a60cec1c782e50ce619d42e38615125a) (ReplayFast.packedGroup 2 0x28669000e000c01d820d00020df41a9800b09e2245c4b481f30a1e13140048193048e0032004c007000608341258001001625a4262891701560d4c278850f03e600ec072837106fa003c3fe801b00e200b41f0805703d602f4014800900c60b6c370400f83ba069c01a801a8017000400380030416)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14275 : (runProg 6 (evenMask 217) (s14275,get4 s14275 0) p14275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4065 u12 12) u23 23) u76 76) u87 87)
  have u81 := (R (R (R (R Z4066 u12 12) u23 23) u76 76) u87 87)
  have u33 := (R (R (R (R Z4067 u12 12) u23 23) u76 76) u87 87)
  have u97 := (R (R (R (R Z4068 u12 12) u23 23) u76 76) u87 87)
  have u14 := (R (R (R (R (R Z4907 u12 12) u23 23) u76 76) u78 78) u87 87)
  have u42 := (R (R (R (R (R Z4973 u12 12) u23 23) u76 76) u87 87) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have good : Claims4 f s14275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7424 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1434 u12 12),Z2665,Z3793⟩,⟨(R (R Z351 u72 72) u87 87),Z1875,Z2852,(R (R Z4983 u12 12) u76 76)⟩,⟨(R (R Z958 u17 17) u23 23),(R u8 Z2069 8),(R Z3073 u64 64),(R (R Z5517 u23 23) u87 87)⟩,⟨(R u86 Z1146 86),(R u109 (R u107 Z2420 107) 109),Z3489,Z6779⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1584 29),(R u113 Z2712 113),Z3860⟩,⟨Z459,(R u109 Z1924 109),(R Z2887 u128 128),(R (R Z5016 u12 12) u76 76)⟩,⟨Z996,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R u109 Z3134 109),(R (R Z5577 u23 23) u87 87)⟩,⟨Z1284,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3553,(R Z6892 u30 30)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2772,(R (R (R (R Z4923 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R u109 Z657 109),Z1990,(R u42 Z2963 42),(R (R Z5041 u12 12) u76 76)⟩,⟨Z1019,(R u107 Z2238 107),(R Z3208 u128 128),Z5699⟩,⟨Z1342,(R u113 Z2550 113),Z3619,(R Z7139 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),(R u107 Z1827 107),Z2816,(R (R Z4947 u12 12) u76 76)⟩,⟨Z773,Z2047,(R u43 Z3009 43),(R (R Z5327 u23 23) u87 87)⟩,⟨(R u86 Z1124 86),(R u109 Z2317 109),Z3393,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z1400,(R u113 Z2605 113),Z3710,(R (R Z7271 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7444 u30 30) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u86 Z1556 86),Z2674,Z3810⟩,⟨(R u8 Z359 8),Z1880,Z2863,(R (R Z4988 u12 12) u76 76)⟩,⟨(R (R Z983 u81 81) u87 87),Z2081,(R Z3099 u128 128),(R (R Z5528 u23 23) u87 87)⟩,⟨(R u8 Z1220 8),(R (R (R Z2458 u16 16) u46 46) u64 64),Z3498,Z6794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7611 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1604,(R u113 Z2720 113),Z3866⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1955,(R Z2892 u128 128),(R (R Z5021 u12 12) u76 76)⟩,⟨Z1000,(R u43 Z2214 43),(R u109 Z3145 109),Z5591⟩,⟨(R (R Z1306 u81 81) u93 93),(R u113 Z2511 113),Z3578,(R Z6926 u16 16)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u8 Z160 8),(R u8 Z160 8)⟩,(R Z1672 u92 92),(R u86 Z2776 86),(R (R Z4929 u12 12) u76 76)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z1995,Z2979,(R (R Z5054 u12 12) u76 76)⟩,⟨Z1028,(R u43 (R u42 Z2244 42) 43),Z3252,Z5792⟩,⟨(R Z1355 u92 92),(R u113 Z2555 113),Z3639,(R (R Z7179 u16 16) u30 30)⟩⟩,⟨⟨(R u65 Z239 65),Z1840,Z2827,(R (R (R (R Z4969 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z2051,(R u43 Z3018 43),(R (R Z5335 u23 23) u87 87)⟩,⟨(R u86 Z1133 86),(R u109 Z2325 109),Z3452,(R (R Z6706 u64 64) u128 128)⟩,⟨(R Z1409 u92 92),(R u113 Z2617 113),Z3733,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1568 u78 78) u93 93),Z2678,Z3818⟩,⟨(R u8 Z366 8),Z1886,Z2869,(R (R Z4993 u12 12) u76 76)⟩,⟨(R (R Z988 u81 81) u87 87),Z2092,(R (R Z3104 u92 92) u128 128),(R (R Z5547 u23 23) u87 87)⟩,⟨(R u86 Z1240 86),Z2483,Z3517,(R Z6843 u92 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1621 u93 93),Z2748,Z3875⟩,⟨(R u43 Z525 43),(R Z1965 u46 46),(R u113 Z2937 113),(R (R Z5027 u12 12) u76 76)⟩,⟨Z1004,(R u43 (R Z2225 u41 41) 43),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5615⟩,⟨Z1315,(R u49 Z2523 49),Z3595,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u42 Z1742 42),Z2781,(R (R Z4934 u12 12) u76 76)⟩,⟨(R (R Z747 u13 13) u16 16),Z2018,Z2990,(R (R Z5223 u23 23) u87 87)⟩,⟨(R Z1037 u92 92),(R u107 Z2273 107),(R Z3261 u128 128),Z6190⟩,⟨Z1362,Z2575,Z3665,(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z1853,(R Z2837 u87 87),(R (R (R (R Z4974 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R Z905 u17 17) u22 22),(R u8 Z2058 8),(R u107 Z3035 107),Z5408⟩,⟨(R u86 Z1137 86),(R u109 Z2358 109),Z3458,(R Z6732 u16 16)⟩,⟨Z1417,Z2648,Z3758,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7507,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1576 29),(R u49 Z2687 49),Z3830⟩,⟨(R (R u8 Z379 8) u16 16),Z1890,Z2876,(R (R Z5000 u12 12) u76 76)⟩,⟨Z992,(R Z2100 u72 72),(R u45 Z3113 45),(R (R Z5559 u23 23) u87 87)⟩,⟨Z1254,(R u49 Z2490 49),Z3545,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1646 u16 16) u30 30),Z2762,Z3881⟩,⟨(R u107 Z554 107),Z1982,(R u42 Z2952 42),(R (R Z5035 u12 12) u76 76)⟩,⟨Z1008,(R u107 Z2229 107),Z3201,Z5644⟩,⟨Z1322,(R u49 Z2528 49),Z3615,(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z7836 u64 64) u128 128),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R (R Z1781 u97 97) u106 106),Z2795,(R (R Z4939 u12 12) u76 76)⟩,⟨Z758,Z2038,(R Z2997 u106 106),Z5242⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),Z3325,(R (R Z6490 u64 64) u128 128)⟩,⟨Z1385,(R u49 Z2591 49),Z3680,(R Z7255 u92 92)⟩⟩,⟨⟨Z344,Z1862,Z2841,(R (R (R (R Z4978 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R u86 Z926 86),(R u8 Z2064 8),(R u107 Z3044 107),(R (R Z5512 u23 23) u87 87)⟩,⟨(R u86 Z1142 86),(R u45 (R u43 Z2394 43) 45),Z3464,(R Z6767 u16 16)⟩,⟨Z1424,Z2654,Z3764,Z7399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z7429,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u29 Z1477 29),Z2671,Z3794⟩,⟨(R u8 Z354 8),Z1876,Z2853,(R (R Z4984 u12 12) u76 76)⟩,⟨(R (R Z959 u17 17) u23 23),Z2076,(R Z3075 u64 64),(R (R Z5518 u23 23) u87 87)⟩,⟨(R u86 Z1147 86),(R u109 (R u107 Z2421 107) 109),Z3491,Z6781⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7545 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1585 29),(R u113 Z2714 113),Z3861⟩,⟨(R u42 (R u14 Z466 14) 42),(R u109 Z1930 109),(R Z2888 u128 128),(R (R Z5017 u12 12) u76 76)⟩,⟨Z997,(R (R u42 (R Z2177 u41 41) 42) u46 46),(R u109 Z3137 109),(R (R Z5580 u23 23) u87 87)⟩,⟨(R (R Z1301 u81 81) u93 93),(R u113 Z2506 113),Z3557,(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1653,(R u86 Z2773 86),(R (R Z4924 u12 12) u76 76)⟩,⟨(R u109 Z659 109),Z1991,(R u42 Z2965 42),(R (R Z5047 u12 12) u76 76)⟩,⟨Z1021,(R u107 Z2240 107),(R Z3210 u128 128),Z5779⟩,⟨Z1351,(R u113 Z2551 113),Z3620,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R u107 Z1828 107),Z2818,(R (R Z4950 u12 12) u76 76)⟩,⟨Z776,Z2048,(R u43 Z3011 43),(R (R Z5328 u23 23) u87 87)⟩,⟨(R u86 Z1125 86),(R u109 Z2320 109),Z3395,(R (R Z6626 u64 64) u128 128)⟩,⟨Z1403,(R u113 Z2613 113),Z3712,(R (R Z7277 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7448 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1558,Z2675,Z3811⟩,⟨(R u8 Z360 8),Z1882,(R Z2865 u64 64),(R (R Z4989 u12 12) u76 76)⟩,⟨(R (R Z984 u81 81) u87 87),Z2083,(R (R Z3100 u92 92) u128 128),(R (R Z5543 u23 23) u87 87)⟩,⟨(R u8 Z1221 8),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3500,Z6801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7622 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1605,(R u113 Z2725 113),Z3868⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z1956,(R u49 Z2902 49),(R (R Z5022 u12 12) u76 76)⟩,⟨Z1001,(R u43 Z2221 43),(R Z3153 u93 93),Z5597⟩,⟨Z1307,(R u113 Z2512 113),Z3581,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z165 u12 12),(R Z165 u12 12)⟩,(R (R Z1673 u92 92) u128 128),(R u86 Z2778 86),(R (R Z4930 u12 12) u76 76)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z1996,Z2983,(R (R Z5055 u12 12) u76 76)⟩,⟨Z1031,(R u43 (R u42 Z2245 42) 43),Z3255,Z5798⟩,⟨(R Z1356 u92 92),(R u113 Z2556 113),Z3641,(R Z7193 u30 30)⟩⟩,⟨⟨Z247,Z1849,Z2830,(R (R (R (R Z4970 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R Z826 u76 76) u78 78),(R u8 Z2053 8),(R u107 Z3028 107),(R (R Z5336 u23 23) u87 87)⟩,⟨(R u86 Z1134 86),(R u109 Z2327 109),Z3454,(R Z6715 u16 16)⟩,⟨(R Z1410 u92 92),Z2628,Z3735,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7467 u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1572,Z2679,Z3825⟩,⟨(R u8 Z369 8),Z1887,Z2870,(R (R Z4994 u12 12) u76 76)⟩,⟨Z989,(R Z2097 u72 72),Z3105,(R (R Z5548 u23 23) u87 87)⟩,⟨(R u86 Z1242 86),(R Z2484 u128 128),Z3519,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7677 u64 64) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1622 u87 87) u93 93),(R Z2756 u22 22),Z3878⟩,⟨(R u43 Z530 43),(R Z1967 u46 46),Z2942,(R (R Z5028 u12 12) u76 76)⟩,⟨Z1005,(R u107 Z2226 107),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5617⟩,⟨Z1316,(R u49 Z2525 49),Z3596,(R (R Z7015 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7816 u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R Z1754 u33 33),Z2787,(R (R Z4935 u12 12) u76 76)⟩,⟨(R (R Z748 u13 13) u16 16),Z2021,(R Z2993 u106 106),(R (R Z5232 u23 23) u87 87)⟩,⟨(R Z1040 u92 92),(R u107 Z2274 107),(R Z3262 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128)⟩,⟨Z1368,(R u49 Z2576 49),Z3671,(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z1856,(R Z2838 u87 87),(R (R (R (R Z4975 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R Z906 u17 17) u22 22),(R u8 Z2059 8),(R u107 Z3037 107),Z5413⟩,⟨(R u86 Z1138 86),(R u109 Z2363 109),Z3460,(R Z6739 u30 30)⟩,⟨Z1418,Z2650,Z3759,(R Z7384 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7511 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1578,(R u49 Z2688 49),Z3832⟩,⟨(R u1 Z414 1),(R u45 Z1892 45),Z2878,(R (R Z5001 u12 12) u76 76)⟩,⟨Z993,(R Z2101 u72 72),(R u45 (R u29 Z3115 29) 45),(R (R Z5562 u23 23) u87 87)⟩,⟨(R u29 Z1255 29),(R u49 Z2491 49),Z3546,(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7739 u30 30) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2763,Z3882⟩,⟨(R u107 Z557 107),Z1985,(R u42 Z2958 42),(R (R Z5038 u12 12) u76 76)⟩,⟨Z1009,(R u107 Z2230 107),(R Z3205 u128 128),Z5649⟩,⟨Z1323,(R u49 Z2529 49),Z3616,(R Z7056 u16 16)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7839 u64 64) u128 128),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1782 u97 97) u106 106),(R Z2809 u23 23),(R (R Z4943 u12 12) u76 76)⟩,⟨Z764,Z2041,(R Z2998 u106 106),Z5243⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u109 Z2314 109),Z3327,(R (R Z6492 u64 64) u128 128)⟩,⟨Z1397,(R u113 Z2602 113),Z3688,(R (R (R Z7256 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z1863,Z2843,(R (R Z4979 u12 12) u76 76)⟩,⟨(R u86 Z927 86),(R u8 Z2065 8),(R u107 Z3045 107),(R (R Z5513 u23 23) u87 87)⟩,⟨(R u86 Z1143 86),(R u45 (R u43 Z2395 43) 45),Z3465,(R Z6768 u16 16)⟩,⟨Z1426,Z2659,Z3765,(R Z7401 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7433 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R u29 (R Z1489 u13 13) 29) u30 30),Z2672,Z3795⟩,⟨(R u8 Z356 8),Z1877,Z2856,(R (R Z4986 u12 12) u76 76)⟩,⟨(R Z960 u17 17),Z2077,Z3076,(R (R Z5519 u23 23) u87 87)⟩,⟨Z1201,Z2435,Z3495,Z6788⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7556 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1588 29),(R u113 Z2718 113),Z3863⟩,⟨(R u42 (R u14 Z477 14) 42),Z1943,(R Z2890 u128 128),(R (R Z5018 u12 12) u76 76)⟩,⟨Z998,(R (R u42 (R Z2178 u41 41) 42) u46 46),(R u109 Z3139 109),(R (R Z5583 u23 23) u87 87)⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2507 113),Z3560,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1654,Z2774,(R (R Z4925 u12 12) u76 76)⟩,⟨(R (R Z665 u78 78) u93 93),Z1992,Z2973,(R (R Z5049 u12 12) u76 76)⟩,⟨Z1022,(R u107 Z2241 107),(R Z3234 u64 64),Z5786⟩,⟨Z1353,(R u113 Z2552 113),Z3633,(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1833 u97 97),Z2819,(R (R (R (R Z4966 u12 12) u23 23) u76 76) u87 87)⟩,⟨Z813,Z2049,(R u43 Z3015 43),(R (R Z5330 u23 23) u87 87)⟩,⟨(R u86 Z1127 86),(R u109 Z2323 109),Z3399,(R (R Z6628 u64 64) u128 128)⟩,⟨(R Z1407 u92 92),(R u113 Z2614 113),Z3713,(R (R Z7289 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 Z1560 86),Z2676,Z3813⟩,⟨(R u8 Z363 8),Z1884,(R Z2866 u64 64),(R (R Z4990 u12 12) u76 76)⟩,⟨(R (R Z985 u81 81) u87 87),Z2086,(R (R Z3101 u92 92) u128 128),(R (R Z5544 u23 23) u87 87)⟩,⟨(R (R Z1223 u22 22) u23 23),Z2479,Z3501,Z6824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7647 u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1608,(R u113 Z2726 113),Z3873⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z1959,(R u113 Z2928 113),(R (R Z5024 u12 12) u76 76)⟩,⟨Z1002,(R u43 Z2223 43),Z3158,Z5610⟩,⟨Z1309,(R u113 Z2515 113),Z3589,(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨⟨Z177,(R (R (R Z7793 u30 30) u64 64) u128 128),Z177,Z177⟩,(R (R Z1677 u92 92) u128 128),(R u86 Z2779 86),(R (R Z4932 u12 12) u76 76)⟩,⟨Z724,Z2006,Z2985,(R (R Z5056 u12 12) u76 76)⟩,⟨Z1034,(R u43 Z2247 43),(R Z3258 u128 128),Z5819⟩,⟨(R Z1359 u92 92),(R u113 Z2557 113),Z3652,(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1850,(R Z2835 u87 87),(R (R (R (R Z4971 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R Z827 u72 72) u78 78),(R u8 Z2056 8),(R u107 Z3031 107),Z5377⟩,⟨(R u86 Z1135 86),(R u109 Z2328 109),Z3455,(R Z6722 u30 30)⟩,⟨(R Z1411 u92 92),Z2645,Z3737,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7478 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1573 29),Z2680,Z3826⟩,⟨(R u8 Z372 8),Z1888,Z2872,(R (R Z4997 u12 12) u76 76)⟩,⟨Z990,(R Z2098 u72 72),(R u45 Z3108 45),(R (R Z5549 u23 23) u87 87)⟩,⟨Z1245,(R Z2485 u128 128),Z3521,(R Z6850 u30 30)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7681 u64 64) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1624 u87 87) u93 93),(R Z2757 u22 22),Z3879⟩,⟨(R u43 Z531 43),(R Z1969 u46 46),Z2946,(R (R Z5031 u12 12) u76 76)⟩,⟨Z1006,(R u107 Z2227 107),(R (R Z3183 u30 30) u46 46),Z5625⟩,⟨Z1317,(R u49 Z2526 49),Z3613,(R (R Z7021 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7822 u64 64) u128 128),(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R Z1778 u97 97) u106 106),Z2789,(R (R Z4936 u12 12) u76 76)⟩,⟨Z753,Z2025,(R Z2995 u106 106),Z5235⟩,⟨(R Z1041 u92 92),(R u107 Z2276 107),Z3318,(R (R (R Z6292 u16 16) u64 64) u128 128)⟩,⟨Z1369,(R u49 Z2579 49),Z3672,(R (R Z7248 u30 30) u92 92)⟩⟩,⟨⟨Z300,Z1858,(R Z2839 u87 87),(R (R (R (R Z4976 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R u86 Z920 86),(R u8 Z2062 8),(R u107 Z3041 107),(R (R Z5509 u23 23) u87 87)⟩,⟨(R u86 Z1139 86),(R u45 (R u43 Z2383 43) 45),Z3462,(R (R Z6747 u64 64) u128 128)⟩,⟨Z1420,Z2651,Z3762,(R (R (R Z7387 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7526 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1579,(R u49 Z2694 49),Z3854⟩,⟨(R u65 Z437 65),(R Z1913 u33 33),Z2879,(R (R Z5012 u12 12) u76 76)⟩,⟨Z994,(R u109 (R u107 Z2140 107) 109),(R u45 Z3117 45),(R (R Z5565 u23 23) u87 87)⟩,⟨(R Z1278 u17 17),(R u49 Z2495 49),Z3547,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u86 Z2769 86),Z3883⟩,⟨(R u107 Z558 107),Z1987,Z2959,(R (R Z5039 u12 12) u76 76)⟩,⟨Z1016,(R u107 Z2233 107),(R Z3206 u128 128),Z5672⟩,⟨Z1327,(R u49 Z2532 49),Z3617,(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),(R u43 Z1789 43),(R Z2810 u23 23),(R (R Z4944 u12 12) u76 76)⟩,⟨Z767,Z2043,Z2999,Z5244⟩,⟨(R u86 Z1122 86),(R u109 Z2315 109),Z3328,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨Z1398,(R u113 Z2603 113),Z3707,(R Z7263 u30 30)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z1866,Z2844,(R (R Z4981 u12 12) u76 76)⟩,⟨(R Z933 u81 81),(R u8 Z2067 8),Z3052,(R (R Z5514 u23 23) u87 87)⟩,⟨(R u86 Z1144 86),(R u109 (R u107 Z2409 107) 109),Z3467,(R (R Z6769 u16 16) u92 92)⟩,⟨Z1428,Z2662,Z3769,Z7406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7443 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u29 (R Z1490 u13 13) 29) u30 30),Z2673,Z3800⟩,⟨(R u8 Z357 8),Z1879,(R Z2862 u64 64),(R (R Z4987 u12 12) u76 76)⟩,⟨Z971,Z2080,(R Z3077 u64 64),(R (R Z5522 u23 23) u87 87)⟩,⟨(R u8 Z1218 8),(R (R Z2457 u16 16) u46 46),Z3496,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1591,(R u113 Z2719 113),Z3864⟩,⟨(R u42 (R u14 Z478 14) 42),Z1953,(R Z2891 u128 128),(R (R Z5019 u12 12) u76 76)⟩,⟨Z999,(R u43 Z2213 43),(R u109 Z3143 109),Z5590⟩,⟨(R (R Z1305 u81 81) u93 93),(R u113 Z2508 113),Z3575,(R Z6920 u16 16)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7781 u30 30) u64 64) u128 128),Z141,Z141⟩,Z1659,(R u86 Z2775 86),(R (R Z4928 u12 12) u76 76)⟩,⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z1993,Z2976,(R (R Z5050 u12 12) u76 76)⟩,⟨Z1025,(R u43 (R u42 Z2243 42) 43),(R Z3235 u64 64),Z5789⟩,⟨(R Z1354 u92 92),(R u113 Z2553 113),Z3635,(R (R Z7178 u16 16) u92 92)⟩⟩,⟨⟨(R u65 Z232 65),Z1837,Z2821,(R (R (R (R Z4967 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z2050,(R u43 Z3016 43),(R (R Z5332 u23 23) u87 87)⟩,⟨(R u86 Z1132 86),(R u109 Z2324 109),Z3451,(R (R Z6698 u64 64) u128 128)⟩,⟨(R Z1408 u92 92),(R u113 Z2616 113),Z3719,(R (R Z7292 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7459 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1563 86),Z2677,Z3817⟩,⟨(R u8 Z365 8),Z1885,Z2867,(R (R Z4992 u12 12) u76 76)⟩,⟨(R Z986 u81 81),Z2089,(R (R Z3103 u92 92) u128 128),(R (R Z5546 u23 23) u87 87)⟩,⟨(R u86 Z1238 86),(R Z2482 u128 128),Z3506,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1617,Z2734,Z3874⟩,⟨Z512,Z1962,(R u113 Z2934 113),(R (R Z5026 u12 12) u76 76)⟩,⟨Z1003,(R u43 Z2224 43),(R (R Z3179 u46 46) u64 64),Z5614⟩,⟨Z1310,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3591,(R Z7003 u30 30)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1731,(R u86 Z2780 86),(R (R Z4933 u12 12) u76 76)⟩,⟨(R (R Z746 u13 13) u16 16),Z2017,Z2987,Z5195⟩,⟨(R Z1036 u92 92),(R u43 Z2248 43),(R Z3260 u128 128),(R (R Z6166 u64 64) u128 128)⟩,⟨Z1360,(R u113 Z2558 113),Z3653,(R (R Z7226 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z1851,(R Z2836 u87 87),(R (R (R (R Z4972 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z2057,(R u107 Z3033 107),Z5378⟩,⟨(R u86 Z1136 86),(R u109 Z2357 109),Z3456,(R (R Z6730 u64 64) u128 128)⟩,⟨Z1414,Z2646,Z3756,(R Z7377 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7502 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1575 29),(R u49 Z2682 49),Z3829⟩,⟨(R (R u8 Z375 8) u16 16),Z1889,Z2873,(R (R Z4999 u12 12) u76 76)⟩,⟨Z991,(R Z2099 u72 72),(R u45 Z3111 45),(R (R Z5550 u23 23) u87 87)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z2486 u128 128),Z3525,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1625,(R Z2759 u22 22),Z3880⟩,⟨(R u107 Z551 107),Z1981,Z2947,(R (R Z5034 u12 12) u76 76)⟩,⟨Z1007,(R u107 Z2228 107),(R (R (R Z3184 u30 30) u46 46) u64 64),Z5631⟩,⟨Z1321,(R u49 Z2527 49),Z3614,(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z7829 u64 64) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R Z1780 u97 97),Z2792,(R (R (R (R Z4938 u12 12) u23 23) u76 76) u87 87)⟩,⟨Z756,Z2032,(R Z2996 u106 106),Z5237⟩,⟨Z1042,(R u45 Z2309 45),Z3322,(R (R Z6398 u64 64) u128 128)⟩,⟨Z1383,(R u49 Z2588 49),Z3675,(R Z7250 u92 92)⟩⟩,⟨⟨(R u8 Z309 8),Z1859,Z2840,(R (R (R (R Z4977 u12 12) u23 23) u76 76) u87 87)⟩,⟨(R u86 Z922 86),Z2063,(R u107 Z3042 107),(R (R Z5511 u23 23) u87 87)⟩,⟨(R u86 Z1140 86),(R u45 (R u43 Z2393 43) 45),Z3463,(R Z6765 u16 16)⟩,⟨Z1422,Z2653,Z3763,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1582,(R u113 Z2708 113),Z3859⟩,⟨(R u65 Z440 65),(R u109 Z1918 109),Z2885,(R (R Z5014 u12 12) u76 76)⟩,⟨Z995,(R u109 (R u107 Z2141 107) 109),(R u45 (R u29 Z3121 29) 45),(R (R Z5567 u23 23) u87 87)⟩,⟨Z1283,(R u49 Z2496 49),Z3551,(R Z6885 u16 16)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1650 u16 16) u64 64),(R u86 Z2770 86),Z3885⟩,⟨(R Z559 u76 76),Z1988,(R u42 Z2962 42),(R (R Z5040 u12 12) u76 76)⟩,⟨Z1018,(R u107 Z2234 107),(R Z3207 u128 128),Z5680⟩,⟨Z1341,(R u113 Z2549 113),Z3618,(R (R (R Z7136 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R u107 Z1815 107),Z2815,(R (R Z4945 u12 12) u76 76)⟩,⟨Z772,Z2044,(R u43 Z3005 43),Z5255⟩,⟨(R u86 Z1123 86),(R u109 Z2316 109),Z3359,(R (R (R Z6599 u30 30) u64 64) u128 128)⟩,⟨Z1399,(R u113 Z2604 113),Z3708,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z1869,Z2847,(R (R Z4982 u12 12) u76 76)⟩,⟨(R (R Z957 u17 17) u23 23),(R u8 Z2068 8),Z3067,(R (R Z5516 u23 23) u87 87)⟩,⟨(R u86 Z1145 86),(R u109 (R u107 Z2419 107) 109),Z3488,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1431,Z2663,Z3774,(R (R Z7410 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14275 ok14275)
