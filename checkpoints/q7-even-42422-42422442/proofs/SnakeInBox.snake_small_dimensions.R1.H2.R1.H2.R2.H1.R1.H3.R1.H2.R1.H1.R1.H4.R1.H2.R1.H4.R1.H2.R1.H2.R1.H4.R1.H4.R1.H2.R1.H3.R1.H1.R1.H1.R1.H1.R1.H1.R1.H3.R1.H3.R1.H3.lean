import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 92370185240710) (lf 9150539907251877609496) (lf 92370185240710) (lf 92370185240710)) (node (lf 62127843434573) (lf 14228652116) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 720657313769357326) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268778631) (lf 3359103) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 131954281152540) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120901717) (lf 927851487286640712) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 96767761121328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14027202701) (lf 13423370312) (lf 14027202701) (lf 14027202701)) (node (lf 12819341483) (lf 954862087652933662) (lf 12819341483) (lf 12819341483)) (node (lf 1826975) (lf 127558315409512) (lf 1826975) (lf 1826975)) (node (lf 2072827) (lf 1062952877159186468) (lf 2072827) (lf 2072827))) (node (node (lf 2080612379) (lf 1143997876691763224) (lf 2080612379) (lf 2080612379)) (node (lf 13490512007) (lf 1080969474960392232) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 936852085713534984) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 936856487249707076) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 954849988058529820) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 123159127523406) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 801728704534691860) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2885787659) (lf 954870333587488792) (lf 2885787659) (lf 2885787659)) (node (lf 167129056116776) (lf 139646433067036) (lf 167129056116776) (lf 167129056116776)) (node (lf 14564270233) (lf 1135020368680943694) (lf 14564270233) (lf 14564270233)) (node (lf 134706483601589) (lf 129753110380600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 109964049014856) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 8265042151815214858270) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 122609506680912) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 882808892198256678) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399830) (lf 7379454317788934766616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527523827993837576) (lf 9150666016837537234984) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205353373736) (lf 801728703997820940) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 129755123646526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 11543085084) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632852) (lf 12886376524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 8707800032884510294036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887652997285959254020) (lf 131954482479132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1080969475564863656) (lf 864783498035396638) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1810635) (lf 8855365006862502707272) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 1098992669026058320) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 109964249628744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115557105825) (lf 9371900839435329765406) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 1062952877561839658) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (node (lf 7181279307) (lf 1008905284121002028) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 846767998806310924) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162419) (lf 134156391448686) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 16912449564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1777863) (lf 136351522422860) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 936839992696242214) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 107215269986344) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319574676) (lf 9150359766565317345310) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369941) (lf 9298239990318203011150) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 6494019616045590200356) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 48932092846089) (lf 1117024662070427760) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 7674728336952530599984) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 900825488791502872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197523471) (lf 9372026947921477763116) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 882808890453426188) (lf 16040943787) (lf 16040943787)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9298239960631389061144) (lf 1384489) (lf 1384489)) (node (lf 53331750395977) (lf 16913006716) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399416036) (lf 87970460139534) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110511187370119) (lf 3473791) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 109956263641116) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510288921) (lf 1135017070146060360) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 1062946279820984368) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14027202721) (lf 14228414548) (lf 14027202721) (lf 14027202721)) (node (lf 16845889707) (lf 1135006072748081182) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457348696) (lf 1826976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056435) (lf 114360215797796) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 810734804546076696) (lf 10671579275) (lf 10671579275)) (node (lf 1646665) (lf 900812289551695912) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 1044949475376562256) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1144001175226662940) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079633) (lf 136353669906516) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017742) (lf 1044923084413141012) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11476770955) (lf 1144021517937393688) (lf 11476770955) (lf 11476770955)) (node (lf 167133284016168) (lf 1117005965339246620) (lf 167133284016168) (lf 167133284016168)) (node (lf 1007709) (lf 1144030866470584404) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 127555966599272) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190542357) (lf 113262583201827) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100905971885) (lf 9371846796239801221150) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 1540191) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 114360350015526) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014166282383) (lf 9297915701458217795608) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595147973) (lf 12886310956) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 936836692819181580) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227943) (lf 8781713136357328388164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957412) (lf 954857684640038940) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9003002018649834406036) (lf 131954281709680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 90170691354660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988683) (lf 774708756708950046) (lf 11610988683) (lf 11610988683)) (node (lf 16308936883) (lf 8264898036627138740254) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 9298239987019668127816) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 15570567272) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080579607) (lf 1144024269602144328) (lf 2080579607) (lf 2080579607)) (node (lf 869299194305052832) (lf 9371954882630858309662) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315726437) (lf 103364831543304) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 129753781469226) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 138548666662936) (lf 15101075617) (lf 15101075617)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 846770197829599244) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 12080218140) (lf 59926672416811) (lf 59926672416811)) (node (lf 2023635) (lf 1135020367875637326) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587536) (lf 11141382182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026924173) (lf 11543085091) (lf 14026924173) (lf 14026924173)) (node (lf 4228325427) (lf 109961766567966) (lf 4228325427) (lf 4228325427)) (node (lf 8389369885) (lf 9298276029010826690656) (lf 8389369885) (lf 8389369885)) (node (lf 136905708437736) (lf 792723698129174564) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573028832560988168) (lf 711652306021744664) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111478853765) (lf 139649252048936) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 12617924658) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 1080969473886650392) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929432590) (lf 13423247432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 1071960074803331084) (lf 62129722712141) (lf 62129722712141)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396644407632502292552) (lf 13825065036) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135037413930598572) (lf 846770197963816974) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490004101) (lf 878296495538143256) (lf 13490004101) (lf 13490004101)) (node (lf 130303739076749) (lf 1117002666804314140) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272277) (lf 123158187999308) (lf 15101272277) (lf 15101272277)) (node (lf 13724918087124272316500) (lf 103366039699506) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936845490254889100) (lf 16644595832) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1126004373065121946) (lf 927847086958428190) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 123709622460577) (lf 122608164356138) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436586065756268) (lf 130852890460196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279038238836817932) (lf 8264852997332330070040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 1008898681950797864) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 127552476479496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 13960183888) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 92364077334556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1745107) (lf 136354475212896) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 10738630676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11476885643) (lf 107213926793244) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 1135023662652096540) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007699) (lf 1144046259633373296) (lf 1007699) (lf 1007699)) (node (lf 139104664330421) (lf 12751994942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235091) (lf 131954281152547) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 1144001175227039774) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131)) (node (lf 14093884494345342271550) (lf 130853024677926) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140627843104910) (lf 8264916047727113371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035209) (lf 116559775957036) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 10738565132) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195179) (lf 9003056057440805912656) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1044931881915941000) (lf 1572892) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 974937) (lf 109963242995784) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 1062939682751217700) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1215988393071165446) (lf 105564056305694) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702322573477) (lf 9371702681051725103134) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056347) (lf 1135020364117164108) (lf 2056347) (lf 2056347)) (node (lf 17114783975) (lf 16375873652) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 139651063988300) (lf 10268893331) (lf 10268893331)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1098966279136378888) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1044931877552980016) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 98966247669784) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 8265096202707324796972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 8560081960708442816524) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941055082509) (lf 136351522422812) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826967) (lf 1135023666410520660) (lf 1826967) (lf 1826967)) (node (lf 1085498367650955440) (lf 103365502828586) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587983) (lf 1008913530458210348) (lf 11879587983) (lf 11879587983)) (node (lf 11437512784544570687510) (lf 123155906297886) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 138553499295956) (lf 9372081032898448162936) (lf 138553499295956) (lf 138553499295956)) (node (lf 136905574121688) (lf 96768029491236) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 119307817394313) (lf 105563317043224) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670170696942895236) (lf 1008905283852566568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 792708304966385672) (lf 7047274567) (lf 7047274567)) (node (lf 3391763) (lf 1540152) (lf 3391763) (lf 3391763))) (node (node (lf 6641602578041397330052) (lf 7822320290746845429784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8781650092566125297862) (lf 15033860192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 8707745985290935238668) (lf 68727060930605) (lf 68727060930605)) (lf 3440973)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 105563719712796) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595529) (lf 16643981388) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 738678309751390228) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13490266249) (lf 105564056256536) (lf 13490266249) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 116553870311452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101272265) (lf 139650862661708) (lf 15101272265) (lf 15101272265)) (node (lf 136905641320661) (lf 11946688562) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 109964250480712) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 1116998271308333086) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714698912) (lf 127550328823864) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436585663037532) (lf 8560081975002093977638) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 9371657641756916432920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259970569) (lf 8855446054063609479208) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 738678309214519308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 1071986466303623276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 1080956277062172700) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1098959680723943444) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24740957888523) (lf 109964249595932) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953460905) (lf 1135039055815114780) (lf 12953460905) (lf 12953460905)) (node (lf 1007643) (lf 927851479636213832) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618382004) (lf 1098986071956291652) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117110136316053) (lf 136352529645688) (lf 117110136316053) (lf 117110136316053)) (node (lf 139650863194270) (lf 9371873817837565493278) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892515) (lf 720654014831771656) (lf 1892515) (lf 1892515)) (node (lf 1148555359906676926) (lf 103365501976618) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 106113677910169) (lf 12080840728) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262138234951729288) (lf 138550008840236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 7231862344203410636812) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178801) (lf 129757942218856) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 14227767324) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 974871) (lf 1135017069340753992) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 792724804620124198) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13892706443) (lf 1144003926154002462) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460757) (lf 774706002426953758) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321741) (lf 1117024657037197388) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 7674593222366639472676) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 12080971816) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 846766899026231304) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1044938479454978096) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 1080962876816883736) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 9150593961442522431532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 882782497342423052) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292645) (lf 12885524508) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002143725928598) (lf 1135043457619820664) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 1062942981286101034) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879424137) (lf 1572899) (lf 11879424137) (lf 11879424137)) (node (lf 8120639529) (lf 139648580960286) (lf 8120639529) (lf 8120639529)) (node (lf 778271) (lf 116011094343692) (lf 778271) (lf 778271)) (node (lf 8523833451) (lf 11006312484) (lf 8523833451) (lf 8523833451))) (node (node (lf 972861642219094152) (lf 954846689523630104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6912811079) (lf 105564391178280) (lf 6912811079) (lf 6912811079)) (node (lf 7986798631) (lf 103363220275208) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 13959299128) (lf 3408153) (lf 3408153))) (node (node (lf 8412526040113556504708) (lf 1080947480969445400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092016033906830) (lf 17047126142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 127552744914956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408207))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 126455112851618) (lf 9150593950447406153752) (lf 126455112851618) (lf 126455112851618)) (node (lf 53331750412361) (lf 15033958496) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 747685508603494414) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 130303739125901) (lf 136352327729180) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973385241) (lf 954873085050912840) (lf 5973385241) (lf 5973385241)) (node (lf 2007157) (lf 103365905481776) (lf 2007157) (lf 2007157))) (node (node (lf 11879587977) (lf 1335372) (lf 11879587977) (lf 11879587977)) (node (lf 12685041835) (lf 1008905283181477918) (lf 12685041835) (lf 12685041835)) (node (lf 1843297) (lf 134151156957267) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 1071960076413943844) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595987) (lf 6198817661073102192664) (lf 2080595987) (lf 2080595987)) (node (lf 15503843527) (lf 1116998271979421736) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1044938476770623496) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 1044942878306795588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 1008893184392282140) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353737) (lf 131955220676686) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 87970862792724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2885804043) (lf 1080971123154092056) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660481064) (lf 954876376337989660) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16711884953) (lf 1144027567935701070) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028069) (lf 1310776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 109964250579016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557138605) (lf 8855337962174994251806) (lf 106115557138605) (lf 106115557138605)) (node (lf 942183) (lf 127557510332520) (lf 942183) (lf 942183)) (node (lf 1139548161054572732) (lf 1062952877293404198) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960982613777367054) (lf 8264898033328603856920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 9298239969427482083368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 87970325921804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 8560226106682844512324) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 900814488306286620) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 113262584037454) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695761) (lf 747687708834709540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797112474035109892) (lf 136352529055772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 9298113886230101524552) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 13959954512) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 927851487487967304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 869299194305052832) (lf 8855446048566051340318) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990819) (lf 792721504474628104) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 1098981674580869162) (lf 3260675) (lf 3260675))) (node (node (lf 12953329817) (lf 123155503644696) (lf 12953329817) (lf 12953329817)) (node (lf 15772278987) (lf 1135006073687605292) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 8560036924712169029644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 17046683676) (lf 1417261) (lf 1417261)) (node (lf 2023641) (lf 138550545711180) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 1044926383753330726) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722761) (lf 1080956280485314600) (lf 9597722761) (lf 9597722761)) (node (lf 1098977826827436180) (lf 9371720695450234617886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820701) (lf 9150593983432754987092) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 846770199440212004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428896601853558792) (lf 1135039060579942512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 131952670539816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 6494001586253917896712) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 114361021104176) (lf 3293453) (lf 3293453))) (node (node (lf 10773348921001831055364) (lf 105563317436440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 9298276000423524368428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 936852085981970444) (lf 16846250155) (lf 16846250155)) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 9372026936926361485336) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418185) (lf 17047224446) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 1098966279539032078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511117) (lf 927851479636181020) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120901705) (lf 1144024269400817736) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 1098975076840013872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 792721504878035080) (lf 14228676692) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 855787295240175770) (lf 1144013272002838558) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348688) (lf 116011094540324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 8781695104366632828964) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 864778000074522648) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 8265042157312772997160) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 1062963873886077008) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 11274616860) (lf 31339370061833) (lf 31339370061833)) (node (lf 1080987069898670280) (lf 138552693194836) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788374758) (lf 1062937482922655764) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13624254603) (lf 86863767650332) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660481064) (lf 1135020364117164060) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 761883) (lf 1080987068757049440) (lf 761883) (lf 761883)) (node (lf 136905641074869) (lf 129754989854828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10182981044251920580612) (lf 113262583201859) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1135012671898681516) (lf 954849988058906654) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 1827004) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 8781695105466144456742) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107132035269) (lf 109962706092076) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1044923083876270092) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 129755526299716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 1080958476085461020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9002984002601856041108) (lf 136352328220792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992464) (lf 103365100175396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988677) (lf 878296495940796446) (lf 11610988677) (lf 11610988677)) (node (lf 1089970077883973778) (lf 8855193846986918133790) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728715) (lf 9372062992111659581512) (lf 1728715) (lf 1728715)) (node (lf 17114800375) (lf 1099008062188847212) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910023) (lf 113262784528460) (lf 1677910023) (lf 1677910023)) (node (lf 106115624206496) (lf 9150666011339979096094) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852597349) (lf 936836692550746120) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 130853293113386) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535388872717) (lf 1008900880974053420) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 8707628891700623392780) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 113261777895452) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728663) (lf 1008922876843917396) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587504) (lf 792727003643379754) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805698697) (lf 11543273516) (lf 10805698697) (lf 10805698697)) (node (lf 3825623079) (lf 10603823134) (lf 3825623079) (lf 3825623079)) (node (lf 15101305045) (lf 9372063005305799114848) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437720) (lf 846773497975144484) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573028832560971784) (lf 774702701744455704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1026937276696404162) (lf 105565197238312) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 8781397851398063046664) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 129754318340146) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 1116998270905679896) (lf 99517145063557) (lf 99517145063557)) (node (lf 131405666967695) (lf 1474636) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 1098981672567603212) (lf 68726792478797) (lf 68726792478797)) (lf 3539273)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 756691601501437980) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716465226540220488) (lf 14227767372) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135039063399366828) (lf 1044938477173276686) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 6936768500368374268044) (lf 1135017065582231580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564368585) (lf 131954281152588) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 936846589766008882) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936845490254889096) (lf 16912769148) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1126003272882405530) (lf 954868684722700318) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1013431976714764496) (lf 116011094638640) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756252) (lf 846770199574429734) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10478164980977407000588) (lf 8855148807692109463576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259986953) (lf 1080956277062467624) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 846754804666581004) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 1062977068025610344) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 927833887449874460) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 846770198366470164) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13624500363) (lf 1597468) (lf 13624500363) (lf 13624500363)) (node (lf 12953460909) (lf 1144030862041055260) (lf 12953460909) (lf 12953460909)) (node (lf 679963) (lf 1135043458425127032) (lf 679963) (lf 679963)) (node (lf 134705544077493) (lf 936856485370658884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 131954281570416) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 7822347315643144585246) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 6493884492663606050824) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 846773498377797674) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843072142) (lf 9150359763266782461976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769540) (lf 123156845821996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 6272631652368769122316) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244331) (lf 9003074071839315427408) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 1342096881098178570) (lf 13422362652) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 729111) (lf 927851486481334344) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 1098968479770247204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1216014781350232070) (lf 107215269904414) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 1080987063388209228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 6494001601647080685604) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 614467) (lf 9372062969021915398174) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 10738532360) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 11811618864) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 927840489486008344) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 8855392013067104190508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 8707655913298387664908) (lf 7449960491) (lf 7449960491)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 138550545711132) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023623) (lf 1117024661063794800) (lf 2023623) (lf 2023623)) (node (lf 1085497268139327664) (lf 882798996190953514) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027071631) (lf 1474595) (lf 14027071631) (lf 14027071631)) (node (lf 11437512781245633052694) (lf 131951999451166) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 794719) (lf 116011094310920) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 97867541135396) (lf 2056315) (lf 2056315))) (node (node (lf 720660063086346376) (lf 900803493189877784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1026937276495052932) (lf 1080962877890625576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 846773496096096264) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 936856480001851448) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855906) (lf 8265042148516679974936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8191291231262545068174) (lf 16107602032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722466349) (lf 107761535320076) (lf 62129722466349) (lf 62129722466349)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 900806791724777500) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448521) (lf 16912449612) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735787) (lf 747685509006147604) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 110512261243017) (lf 107215269855256) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 131948912148508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950553) (lf 954876383585796174) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320629) (lf 12617777208) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82814444134824463330082835) (lf 116561320247380) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980123837) (lf 1135012669817847838) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976446263456) (lf 679992) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245805) (lf 96768163708966) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654419468) (lf 92369177608216) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729796874249) (lf 9150593959243499175976) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 747685508469276684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 15839232108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 1116985074618007580) (lf 128104984289447) (lf 128104984289447)) (node (lf 64327135043605) (lf 139654620758136) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1062952876085444628) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42333143932939) (lf 13086851100) (lf 42333143932939) (lf 42333143932939)) (node (lf 132504104607913) (lf 1144046255204073500) (lf 132504104607913) (lf 132504104607913)) (node (lf 104576584825608356753915930) (lf 1008916274136842312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150688575524852891828) (lf 13154648132) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117110136283269) (lf 138551351337084) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691421873) (lf 8265096195010743402526) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 720657313366704136) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 882808892466692138) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863954585) (lf 12886147096) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 139649520484396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 8707601870102859120652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211569) (lf 134155988795496) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 4764852231) (lf 4764852231)) (node (lf 1342130965958639626) (lf 15033171996) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 103367511432038938879508502) (lf 1144024268595511368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 801732003874881574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 7600833264370896437278) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 1144046255204073548) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 8560036937906308562980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 711652314142883974) (lf 1144030866671910996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1613893) (lf 12886278184) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7231862342004387381256) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1062952877964492848) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 1116991673835913240) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114897932) (lf 9298167914032467279916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 936825693676175372) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 113262583201820) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 1144050656874578040) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1098971778305130538) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026907785) (lf 1573027) (lf 14026907785) (lf 14026907785)) (node (lf 8120639513) (lf 105565197156382) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 122608164110348) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 882808892064038948) (lf 17114833147) (lf 17114833147))) (node (node (lf 972865490711134344) (lf 1008889885857382424) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 98531217785703672605851654) (lf 927847087629516840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1044909887320424456) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 15570108472) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 1134990677303197720) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 13423345736) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 129751768203276) (lf 139104396091627) (lf 139104396091627)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 9298167903037351002136) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 16107700336) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 765699907113009166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13490004103) (lf 3408255) (lf 13490004103) (lf 13490004103)) (node (lf 103915728511141) (lf 138551351017500) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510288969) (lf 1080973874617516104) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 936845490254381104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14027071625) (lf 1597516) (lf 14027071625) (lf 14027071625)) (node (lf 12819259563) (lf 1080962877219536926) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738600517712) (lf 1310803) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 12617809956) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595979) (lf 6346391613663047041048) (lf 2080595979) (lf 2080595979)) (node (lf 13893165191) (lf 1135012670488936488) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1062952875280138248) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1062957276816310340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1116979577059786780) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 123159530176596) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485263) (lf 103364831641620) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9597722763) (lf 1116999920173121560) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660481064) (lf 1008919572671741980) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 9150593986187708924056) (lf 1080980471687282772) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028053) (lf 107764757299268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 12886237260) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 9150485867354883948574) (lf 139101174472885) (lf 139101174472885)) (node (lf 843843) (lf 1540179) (lf 843843) (lf 843843)) (node (lf 1139548160517701820) (lf 12617826342) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572064459407374) (lf 8855193843688383250456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485861384) (lf 9298275998224501112872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 103364831576076) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 8707800059272789360708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 94563100622876) (lf 128104984289417) (lf 128104984289417)) (node (lf 9003002018649834406084) (lf 116561118920788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 765702107344224292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887797121270128132100) (lf 139651063988252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1378164161560985618) (lf 756691603917439006) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1810587) (lf 9371900862525073948744) (lf 1810587) (lf 1810587)) (node (lf 991351) (lf 1062977066146562152) (lf 991351) (lf 991351))) (node (node (lf 954862087250813060) (lf 954873085252239432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115624304816) (lf 9150593953745941037086) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 801728703729385480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 12617859114) (lf 3285391) (lf 3285391))) (node (node (lf 15100813465) (lf 131951596797976) (lf 15100813465) (lf 15100813465)) (node (lf 13893197963) (lf 8265042159511796252716) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 91268860657676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 12886376476) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777815) (lf 139650057355340) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 1062940782262845478) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805698701) (lf 1080956277062393896) (lf 10805698701) (lf 10805698701)) (node (lf 9002857884217955877012) (lf 12080889886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369933) (lf 9298240000213807661152) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238745) (lf 8707628904894762926116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330573011789929414664) (lf 1144046259834699888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 136350717116456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 747672308692598792) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 127555160834096) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 927847086555775000) (lf 99517413531813) (lf 99517413531813)) (node (lf 100948774286038799349235726) (lf 9372062976718496792620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 1044938477039058956) (lf 15772246187) (lf 15772246187)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 9298275989428408090648) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192781) (lf 13422395464) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 846766899428884494) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268778629) (lf 89620398440472) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 954873077803057180) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286937) (lf 113262583201868) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 11812470832) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 936836692953890952) (lf 15033983072) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1126004373065187498) (lf 900825489194156062) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457315920) (lf 122608164306980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 7379409281792660979736) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 8855337967672552390696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 1071971073140834384) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 105564390883356) (lf 57728186064937) (lf 57728186064937)) (node (lf 696403) (lf 139652204838996) (lf 696403) (lf 696403)) (node (lf 1080995317913796814) (lf 1071944682177413140) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 1144027563506122780) (lf 106114751766697) (lf 106114751766697)) (node (lf 778315) (lf 1117024661869101168) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 134153036365940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046450943836164) (lf 116561118781524) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1008893184392658974) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 14161674320) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 127554489745446) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191075032088930599054) (lf 774702703892070424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455598217) (lf 11543347244) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1062937482385784844) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326247) (lf 130855037943876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 1116987273641295900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002017000365523092) (lf 138551351476348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992432) (lf 936838893184614436) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 94567463469188) (lf 10940039198) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996995749) (lf 9150341752166807830558) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056395) (lf 1008919572671742028) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 15839002732) (lf 16712130791) (lf 16712130791))) (node (node (lf 204823) (lf 116561319460940) (lf 204823) (lf 204823)) (node (lf 106115489988768) (lf 9298239963929923944478) (lf 106115489988768) (lf 106115489988768)) (node (lf 7047258181) (lf 1044923083607834632) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 97868346441776) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 105565197107224) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1080958476085723180) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 93467883945996) (lf 1925227) (lf 1925227)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 123157382692892) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827015) (lf 1080980470881976404) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 801734202898137130) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879440521) (lf 107213927055404) (lf 11879440521) (lf 11879440521)) (node (lf 4228325415) (lf 113260301500446) (lf 4228325415) (lf 4228325415)) (node (lf 16980386013) (lf 9298276037806919712880) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 8560081973902582349860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929289) (lf 10200776728) (lf 88520954929289) (lf 88520954929289)) (node (lf 954873085387358340) (lf 900818892795478056) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 91268592222216) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 127555966140472) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499013) (lf 1135012669415194648) (lf 99517413499013) (lf 99517413499013)) (node (lf 131405532717199) (lf 13825900622) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722662989) (lf 12617613324) (lf 62129722662989) (lf 62129722662989)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 10603446300) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755400) (lf 15033172044) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 1062952875682791438) (lf 1957999) (lf 1957999))) (node (node (lf 11342651529) (lf 98966986489880) (lf 11342651529) (lf 11342651529)) (node (lf 8707709976289488486564) (lf 1144024264971190300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711885013) (lf 136352327729228) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 1044932980823097394) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936845490254872712) (lf 16913031292) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1126004372394033306) (lf 1008911880251244574) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8302034753247350751392) (lf 122608164405296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065690716) (lf 792724797640802342) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873654468628) (lf 9150296712871999160344) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874309) (lf 1134999473396219944) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 720657313635139596) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 1071984267280367720) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 954855485616750620) (lf 92919941079177) (lf 92919941079177)) (node (lf 1990867) (lf 139653010145376) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 846773496901402644) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 12886237212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 1080987063388209180) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007691) (lf 1144050657679884408) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 1044942876427747396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516071190661) (lf 131954281152579) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200686117023) (lf 8265069173412979130398) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 8707655929791062081578) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140077751713934) (lf 9297933715856727310360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7969930299079227113608) (lf 131952938975276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 6493992581253686394892) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309867) (lf 129756331606096) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966025822242) (lf 622620) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 974919) (lf 1080973873812209736) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 11007164452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1216014782356905990) (lf 954870333990141982) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103915996881045) (lf 810742501530239006) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 1135030259721961548) (lf 1810525) (lf 1810525)) (node (lf 66528440393785) (lf 747687701855387684) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 882808892869345328) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 954862087250280472) (lf 1351843) (lf 1351843)) (node (lf 100344827885064449117683724) (lf 9371900847131911159852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 139650057355292) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630359) (lf 1135039059573309552) (lf 1630359) (lf 1630359)) (node (lf 8255348851) (lf 936842191719497770) (lf 8255348851) (lf 8255348851))) (node (node (lf 14027202703) (lf 1474723) (lf 14027202703) (lf 14027202703)) (node (lf 11437512784544570589206) (lf 136350046027806) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 778319) (lf 950340894631034892) (lf 778319) (lf 778319)) (node (lf 8523849851) (lf 103365099323428) (lf 8523849851) (lf 8523849851))) (node (node (lf 7969714099905612644488) (lf 83567984214040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 1116991674909655080) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 8560081958509419560968) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 1062957271447273528) (lf 3293461) (lf 3293461))) (node (node (lf 8412490009117514285188) (lf 9298059816646293913624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092566125297806) (lf 16644472952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 8707800028486463782924) (lf 68726792233005) (lf 68726792233005)) (lf 3490125)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 86866519113756) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 17046683724) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 765699907515662356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 136347495530524) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 1080977173152399438) (lf 15101272217) (lf 15101272217)) (node (lf 139104664576213) (lf 114359947362360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 136352529547384) (lf 10403094675) (lf 10403094675)) (node (lf 12685058221) (lf 1144019869072605214) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 116011631607876) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 1044926379994841126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 810740302104297496) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 9298167911833444024360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 765699906978791436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 15973449838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 1134999473395925020) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726248130400632900) (lf 139654889193596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 12617678868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217674757) (lf 113254932439068) (lf 42334217674757) (lf 42334217674757)) (node (lf 16174686377) (lf 1144050653250650140) (lf 16174686377) (lf 16174686377)) (node (lf 1827037) (lf 1080973869248512072) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 1044949473497514064) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 810731505810817156) (lf 138551552901244) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115691421857) (lf 8855392005370522796062) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 738678308946083848) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 936852087995236394) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953329823) (lf 10201169944) (lf 12953329823) (lf 12953329823)) (node (lf 8560262142083443753096) (lf 98967589847084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 90169349013516) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244337) (lf 130857722298476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 16107044892) (lf 11611234443) (lf 11611234443)) (node (lf 1777875) (lf 123157382692940) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 91270202982438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892706439) (lf 11275624488) (lf 13892706439) (lf 13892706439)) (node (lf 846776247694688404) (lf 8264916051025648255006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321693) (lf 1144052852273938508) (lf 6510321693) (lf 6510321693)) (node (lf 113643491687329514818043960) (lf 8781397866791225835556) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 11274911784) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1098981674983522352) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1135006072345427992) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 9371954890327439704108) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1062926485121597452) (lf 16846282987) (lf 16846282987)) (lf 3162439))) (node (node (node (lf 9740205152083657170950) (lf 3506557) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304007577771) (lf 116561118134300) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510288981) (lf 1144052855897833596) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 11409817642) (lf 16577880243) (lf 16577880243))) (node (node (lf 11879587981) (lf 1597632) (lf 11879587981) (lf 11879587981)) (node (lf 66524279021593) (lf 98966650322974) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 14966423564) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 936852087592583204) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711117960) (lf 1116976278524887064) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13893181639) (lf 954868685393788968) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 9127264264) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 15838576696) (lf 3473689) (lf 3473689))) (node (node (lf 10847144904496058220550) (lf 8265069170114444247064) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 1572940) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 130851279847436) (lf 132507057873069) (lf 132507057873069)) (lf 3457359))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 9150666008041444212760) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192783) (lf 16644571256) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 792721504877281294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390243469) (lf 139650862661660) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967257) (lf 1117002671636545608) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 1044931881311469616) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14027202697) (lf 13826023502) (lf 14027202697) (lf 14027202697)) (node (lf 12819194011) (lf 1116991674238566430) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738600517712) (lf 1728672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 8560226089090658467876) (lf 2089211) (lf 2089211))) (node (node (lf 10671579283) (lf 86871619387416) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 1144019869743693864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 12617580552) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 13154877508) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1134993975837704220) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174948553) (lf 131955623329876) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 882793497827508244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403029131) (lf 1135014318682636312) (lf 10403029131) (lf 10403029131)) (node (lf 167133284016172) (lf 1080977167783411740) (lf 167133284016172) (lf 167133284016172)) (node (lf 761931) (lf 1135023667215827028) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 114361827065936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496403) (lf 13087801420) (lf 15944596496403) (lf 15944596496403)) (node (lf 139101174472877) (lf 9298059819944828796958) (lf 139101174472877) (lf 139101174472877)) (node (lf 106994141370981130044981282) (lf 1728700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8560226090190170095654) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357582479) (lf 9150341748868272947224) (lf 88521357582479) (lf 88521357582479)) (node (lf 114912455614661) (lf 12081004588) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 882793497290637324) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 114362363281476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 927836086473162780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117540287063797563540) (lf 123158188687456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 792723705108496420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797121271134789636) (lf 756694358199435294) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12148170899) (lf 7822176178857304195102) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 8855446071655795523656) (lf 1827019) (lf 1827019)) (node (lf 1040503) (lf 1099005863165591656) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 106115624304800) (lf 9298167906335885885470) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876069) (lf 87970057486344) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 127554758180906) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454617) (lf 136349643374616) (lf 123708011454617) (lf 123708011454617)) (node (lf 1053955576127045770) (lf 9298059827641410191404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150634525732254580904) (lf 6494019602851450667020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 109963242962972) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728711) (lf 1117005969366122574) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 1098969579281874982) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879440525) (lf 1080971124227833896) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675319459988) (lf 12886196254) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241755165) (lf 9372026976508780085344) (lf 6241755165) (lf 6241755165)) (node (lf 1121531563521933528) (lf 93469494558756) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988180) (lf 1144052856904466556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377215173) (lf 138549740404776) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 846767998537875464) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 129754184122416) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 954868684320047128) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929465358) (lf 1573044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1062952875548573708) (lf 1941613) (lf 1941613)) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 138551887888456) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135039063399415980) (lf 846767998940528654) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11342520453) (lf 107212584484888) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 1080973869248479260) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120901657) (lf 116561118134348) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250681444) (lf 97867272749106) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936845489046913160) (lf 16107724912) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1126004373065187482) (lf 105563720089630) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123709890896033) (lf 14966620196) (lf 123709890896033) (lf 123709890896033)) (node (lf 14020088513050675347548) (lf 129753378816036) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 711652309108768792) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 9298059825442386935848) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8781695088973470040072) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1098992670905106512) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 900812289282998300) (lf 57727649128457) (lf 57727649128457)) (node (lf 679955) (lf 131956428636256) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 1098966279941685268) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13624270987) (lf 92369915805724) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 1117009263874179100) (lf 11879686313) (lf 11879686313)) (node (lf 680011) (lf 1135039060378615920) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 1540256) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190675) (lf 116561320345684) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341855) (lf 1134993975838081054) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 720652915320127496) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 129753513033766) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104918) (lf 7822194189957278826520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 113261241024556) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1098966279404814348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 8707908152260916215888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957384) (lf 1474588) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 729159) (lf 139650863104126) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 1044925284241702948) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9297915704756752678942) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 1080977167783411788) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 15973220462) (lf 17114783987) (lf 17114783987))) (node (node (lf 253975) (lf 138551552344140) (lf 253975) (lf 253975)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1062937482117349384) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 103365904629808) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 900818891721736216) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 7822347323339725979692) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 846773496364531724) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 131953475846172) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023647) (lf 1117009267901005908) (lf 2023647) (lf 2023647)) (node (lf 1085498367919390896) (lf 93469226237994) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026924169) (lf 1008900885470511148) (lf 14026924169) (lf 14026924169)) (node (lf 7986470969) (lf 116558836432926) (lf 7986470969) (lf 7986470969)) (node (lf 16980353237) (lf 9372081028500401651824) (lf 16980353237) (lf 16980353237)) (node (lf 136905708339416) (lf 8707655926492527198244) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954912905) (lf 98966247276568) (lf 88520954912905) (lf 88520954912905)) (node (lf 1026930679425286276) (lf 954862088324022312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 846770197561163784) (lf 7449944167) (lf 7449944167)) (node (lf 3326223) (lf 129754989428792) (lf 3326223) (lf 3326223))) (node (node (lf 125906229502117) (lf 1144019868669952024) (lf 125906229502117) (lf 125906229502117)) (node (lf 131405532684431) (lf 14228553812) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 7674728317161321299980) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 98966649946140) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 16107044940) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 12617629710) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13490135177) (lf 107214464548888) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 113254932774940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368537) (lf 138551351017548) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 1062947379332612146) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 1080969474289303582) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764448) (lf 14966718512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050675347548) (lf 846773498109362214) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873654468620) (lf 9297870665461944008728) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535120437257) (lf 8855364989270316662824) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 846758103201513484) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 15570796648) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 1008898681950502940) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 882786895388934164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 13087801372) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1117015860944044060) (lf 16174686381) (lf 16174686381)) (node (lf 614427) (lf 1144052856703139964) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 1062957274937262148) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117108257235077) (lf 131954483134576) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325151) (lf 9298086841542593069086) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 8559919828922833928200) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 96768432144426) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10805829785) (lf 9371720692151699734552) (lf 10805829785) (lf 10805829785)) (node (lf 8560226109437932765320) (lf 136350985551916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 846766899294666764) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326251) (lf 130855843250256) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 10994736873683535806474) (lf 13825064988) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 581655) (lf 1117002670831239240) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 765703206855852070) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460773) (lf 7379472335485979164702) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 1144037459110920268) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 846768000416923684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546515) (lf 1117009268907638868) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 936852088397889584) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 1008905282778824728) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 8855446056262632734764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 103363488710668) (lf 16846266603) (lf 16846266603)) (lf 3260741))) (node (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 109964048269340) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023575) (lf 1144046258828066928) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 1044928582776586282) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805682313) (lf 1474627) (lf 10805682313) (lf 10805682313)) (node (lf 3825541145) (lf 138549069316126) (lf 3825541145) (lf 3825541145)) (node (lf 1040479) (lf 1004384090159480844) (lf 1040479) (lf 1040479)) (node (lf 8523833459) (lf 1044925280483213348) (lf 8523833459) (lf 8523833459))) (node (node (lf 972865490711134356) (lf 927825091356753944) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5302198343) (lf 900825489865244712) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 96766150443016) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 1062963868517138488) (lf 3375385) (lf 3375385))) (node (node (lf 8412526037914533249156) (lf 1008889885857775640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092566125265038) (lf 16912908412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 114358605185036) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359055)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 927828389891653660) (lf 31339370061861) (lf 31339370061861)) (node (lf 15101206735) (lf 116562057658446) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735783) (lf 792721505279934484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739467) (lf 107212584878104) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672361) (lf 138546787221532) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885001) (lf 1117005970171428942) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 127554087092280) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 138551552802940) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 7822320294045380313118) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 116012436914256) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 11140530214) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960965571011592206) (lf 864783497632743448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135164195684672269221896) (lf 9371954888128416448552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 792721504743063564) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 16376103028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 1144006672784883740) (lf 97318121808009) (lf 97318121808009)) (node (lf 102762089264516544363790356) (lf 109964049154120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 8707745989688981749780) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 116561319460892) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 92369580261406) (lf 16174817457) (lf 16174817457)) (node (lf 1810643) (lf 8265069196502723313736) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 1062963872007028816) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 954846693886673028) (lf 139651064529022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691323553) (lf 9150539910550412492830) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 747685508200841224) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1044938479052324906) (lf 3162371) (lf 3162371))) (node (node (lf 15100813471) (lf 113259898847256) (lf 15100813471) (lf 15100813471)) (node (lf 5302231115) (lf 954862088592457772) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 6494001588452941152268) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309873) (lf 134156257230956) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 16643981340) (lf 15772000427) (lf 15772000427)) (node (lf 1827033) (lf 131953475846220) (lf 1827033) (lf 1827033)) (node (lf 132507191877809) (lf 103365234393126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13892837519) (lf 13087604776) (lf 13892837519) (lf 13892837519)) (node (lf 1098981675319574692) (lf 8855211861385427648542) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820749) (lf 8855446074954330406990) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543862660726840) (lf 91270471270436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31337759285257) (lf 1144037463741677664) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926090784102505085681668) (lf 116559507521576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 8781388844198808289288) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 12617908272) (lf 3195149) (lf 3195149))) (node (node (lf 10773096719422698307588) (lf 1144013271600185368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 61028331806735) (lf 9150666019036560490540) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 9395699724) (lf 16040943819) (lf 16040943819)) (lf 3293511))) (node (node (node (lf 9740205152083657170948) (lf 3539325) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 95119232770189) (lf 123158187999260) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385289) (lf 109964048302152) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 801737501433020464) (lf 16846315699) (lf 16846315699))) (node (node (lf 14027071629) (lf 13423108168) (lf 14027071629) (lf 14027071629)) (node (lf 12819341491) (lf 927840489888661534) (lf 12819341491) (lf 12819341491)) (node (lf 2089183) (lf 14161510560) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 1044938478649671716) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1134990677302804504) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 1008911880922333224) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 882808890184990728) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 12752224318) (lf 3490073) (lf 3490073))) (node (node (lf 127004935774343) (lf 8265096191712208519192) (lf 127004935774343) (lf 127004935774343)) (node (lf 53331750412365) (lf 13825998926) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 134149814779916) (lf 139104127639725) (lf 139104127639725)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p31706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c24c8512a26722243fec8590ff944c6094868b215d44be37d8736a0cf1ac4833512d8252059a882c4f9065e4412895c48709ba1422894c72f219e1422893c4290a31449628083371f9d112609c8448a247122c2c786de8a0b12142078504a24310d4269511f8b02171288ec42107ed446e37a90caa2070c6c88151198ac207ca88ac5012229441637a91051f8d445e2378477222b0cc47e7511389de1122888c4dd219141b6218906ca21f43240a4883303421e663e787988f9321ac3e4510d89ba12248648167221720ac884c86b0ef5441e36686c90a8944160be90ca90ef21e443b8714a2071c0439151018c460fc286bc4ff066a06bc26887368f1f435c3c750ff87d618b287ec7050e06151287dc01b019943e621a87030d011dd62188774a1ef13fc38383370e7943d606f83f2a1e710c422450f1816e065a877c431088943b6418882ea1d7175432a9076a1d30654873c7850ef143960c08149211e0682871cfd902cd43862768722a13716bc84d4ff58afa156c7fa50df8d361aa42a250dd8d9613fc34b86a30df64372851c129085a428a86ec73521b7186c30f8544a1b3128c0bb50ab89ee42aa86bc883104d42ae284882711061e3c44090aaa18f13ec86350d58312035c0d650af890610b485750d3893e16e437750b1a1622022868c6f51f92432c867c827219b220c44050cb89ee1b1c197872ea193122428450c7892a13ac28b50c589f64292861c37d077543067f38712a17f21e443b50bd874a42ee40487e590f21f9285ccfe71f91202e435880aa16f10b423e84411fde3f2285ac4f70dea424439790b390ee42c643c8884a15f11040b390ad901221e43bc50ab8342116439750a98e0e1b2c853c4ff06661cda852c49b2129428e22090a1901621ac3c38194a13f054c0bb509d8afa1cd27f3cfe710ed426e36584ff0b461514382861b0e69426634b86a30a891e5e4188796a12f3fa40ca478590f21e1284ac4ed0a2d424e417883110dd424637a8712a11f06543c1c78f11061e0a846c1531f9d184e27d8612a1171b2c844c6ab210f125437541e180760782842c0a920291e9603c87a510e21d4a2c5c58b0b1211e2841c5e10c55420602280cca0ff21bc83ec8310efd41ee2ad85c2a0f315742e150778ab61832425c2a110961e7282ac58120a9406e2c385e12036081a83ac129135541ce2e98256a0e3160411d90368a2311842318510a0df15f431542578146095a836c4eb089141ae24f85bf0dd941a60568260a0cf13bc3915065869e0f3c1b250639f8603323ecc8250fb141861c08024a0bf0d3c21d8362a0bb1e7442582a2a0b7027c06050598aba17127fac6550b891bc60268ff48dd31ba423186f09083218c4205057831e0634012505580ce081a3afc8730ebd1cfe39f8006a0a7063418750518f4a21c4827c7b9054141362b3860aa0972174439883ea09340bc1545047869e155c21d8364a08b075402582d503f11f0643887c090c305a43a8c7510f011ca63a488608e431c84261872886e70d541b9504380da11e2820c57d0b8940fe2be85c2a07b1f5c42fc85110bd17de2fb82a32077212c4244745823219dc3eb87450ee6217c34882fb025540e60ea8047051e07c2423c5d103a2211a3d7c7af10e21f4281bc0670409212e43987ba8e9b1d34425503590e21e92423c0a1079e211c12c47a983aa013c2b681f68e831d043d4483b8a4e1d3441d50338bae17642695031854640be3d288710f7140b60ea856b0cf607e400682caa0571e9c3d8c8730f61407611981d5205607d4294852b203940ae004800b040a14cc13050298bb609823e2c7450f89409e810875ca04b0d54027856d06dd408e1aa804f0ada0dc23bac49508951d263a48774a04321c43d7501f8bb6183280ec2052037004c1304763904a1d8a80cc7610fab218c3ea501783aa013c2b681f48f3f218c3cf50158bc20982423c5f90f5e21c4423461389d6124428a460f8c1e14ac309501383a201640fe501191061e3a807c55f0b8140362b2871ea017116c3c9886b102d402633d82d10d753ebe205858f1f5d401e02a857303f9401612782470ac21702801c0b309a5400633d855d0d692c962a286210c192c8e2c385d50c65144627d85110e6a13341f845cb8b962b0c592859116453ffe42c87e89ffb13ec24c84250a29172e2e58acd0b1e2b2a2e5c5930b2a2d2a2e4c5cb0a5217226aec217041635727fdc4fb0936145a7f0c4fd1fc13fe62f0862c8bc7178c1304ff786261c2e38587090a890ef60c48024876f0ef423083b69feb0d54221856906e517762ef85dd09a53fce25081789fe312840bd4fef9052168643c88088b3f168428e859e9fdb138c21f81931fd7202c43587869fd31e147f3c87910511ffe1df83d28e9f1d3c3ff4fe5893213ec20b8fdf0982144a7f1c13902f13f861be83f69fbf0df427d841707e53f7638387389fb70ccc57c46319ac635c410d8d748c5f18c4299862e9fb31e3c44187769faf128c0bd430d8e5e05f63cb8831111505ce0be846502e50c2e18684d106153f562b785d30c313f4e2ae85c09fa317fc30385449f9f062c0d74fcd891e0bec36d4fcb8c7a18e47c94fc989e611f426b85089f8f053c0d04fc5891214127e1c0a70156134a6dcc11f0595356e0e681e09a6b356c019802d1a69356e6dc80291ab5) (ReplayFast.packedGroup 6 0x125c7f1450d86623f6a162c4f30a19074e0e982c483fb073c0fe425383a2094a12cc1d104b109560e8825484b7074412d4361869e0d821b1c34f06c50d7e1a7835e86cb0d3c1b243e589ea0f92220c42d088110f6216843c8a1713cc285472f89ee1cba0d2c4f90349067e27c819e834713e40d1472d89ee1cb2399c4f70e650fa627a83e887c713d41f143e789ea0f9a0f1c1cd03c5077e0e681de8fbf20c43ef478b90621e2a3abc8630ead206e439881a906b21cc42e47d390e61f4a3cec8730f39209643988488fe721643f947e190d61f8240cc86b10d1205e43c8816823721e408d47ef90f21fba3e6c88310311d2e3e6874a90471f3442948218f9a2112402c7cd10091f6e3e687da8ee320943b8476d904a1db23acc8250eb11dce428877286f721c41bd473f90e21cfa40fc87110991d9e43887668a4f20dc293481d9072149a40dc8350a4d12ee41184ba9033207c25d4817904212ea22dc81908b5205640e845a8fc3205c22d47df9036116a3eec81508b50dee3ee837a8ee31f7c1bd474b8fc20dea08dc7710235001e3a580068e871d0c003450589e614128e8c14f034313e40d0450789e6141a398c4f70e613f363628fcca13b13fc84e51cf8392449a846c5012119425627f9094a08f00e4823505583ae4152839c1d120e541a60ec9068a06f075c81b508583b24212804c56b201140b6168902ca39b161c7fc45e383b2178a7eec4ff1fb907e60ea81f883ef07540fb436b86aa0daa1b8c35506e11a0621a8680824710dc09141f383aa07ca0fac1d503e907c60ea81f0840f075c103451989f6146228bc4fb0a2d145627d85148a2713ec289420583ae0812101c1d7040508060eb8200889b10c422644478862111a225c43108950f1e1ac83c686db0d541b6436f86aa0dba1f9c4fd07e5146e27d851a870f0d5c1c3426183b209821fac4fd07e90fc627e83f087ef13f41fb43f989fa0fe239ec4ff0e791cd627f87348e7313fc39c42cb83b60b2a6dcc1db1b7106ce28081b2835b14040d64fcf8a023f3a0d7c501035d06c628081b08e6f13fc39b473b89fe1cea8b5c6fb22d543e636790f8a0e3075c838501d84f240720dac5010369472e1be841b0775472630791c78bde3b328e2c14d1f8b1224279816922163f128e1c4891f9220ce4308832a383127c2dc86e6a37f435401251bd829a0bd284ec6d12139058e2ca8162a37717ec89c51b982ee05ec0989142a1ab140486a516f85ee0534857511189e60bdc8b750c98302441284dc87d0feb20c43fa482f901e21f23f4c3770ffe0e7c3f2c7e50fdd1dfe2b085c48efb1b2c37586ef0d36426a3bdd0bb0739111627990c9105e20ac418886b10de1dec8cb43a189e644420b1c43100e6123c17e816308b211540b4877d0efe216441887e910de0e84370835b0d0611128dbc0d701b600928a6c48f09d245328cbc48f05fa01cc2ca9196a36b054c892450989e614228d9c427012e05d423a83ba90db0be436286da82c710c424782fd0b2a46cc36f845710da21bc42c88310fd21dfc1d0816306b6049422351b3891e0bf4039859502d241fc36f51b190ce1b628d7c4f90292068288cc1d5223146b609290f2a3531bfc37e85448fcf21ac3f35181a3021ba23e7c60123511e063c0839f0f9e1faa8d5d19d07391e363e7878ca32f465c0b451a98bf615128d3c4ed2269220644184f711021cba8d2c4fb21291f0e43187c2a157424c36f44538d4e1baa228d0ab08a6114418651a38d4e1ba287ac50106fa106c87a51a185f2467e36286de874b0d741d24449892e11228cec7f70fc510fe216843ea33713ec2148512a33304a485750a589f60714852519788b21b7a8cac49d09f613b40e28516a3270ddc1d15191838a3ff28c7c12522271254889518d89461baa8c5c1d505bd462636586eaa30f0d741ce517b85be45ec1704747800e20943a3518589ba0604887c4f9221d11263588448a02b076480a51838292059a8c0c6550e413f1e27c832f1f8d45fe1188d60a2fb10b40928440a2f7012c0fa510186fa44028bcc4a1012e045408980a5019a01240229177876a11d40ba4d6b9ffe1df2407c831101d357e6c78d5f042235aa3fbc8830fed40a6380831f0d4e1c8a0b5c1d92051058e0b5845302c545d625c84a90329444e218911290af216442b517388ca11dc37551718d9a168c373516f829a44328b6c5910dbd45ae27f86cb0e6d444e3529112a25b120c8964449886213bc224516982a614040db81ad02f605dc06b91688c633c641188630a2d304bc8a151678a0206dc8465165829a0bcc10e8168a2c704a40ca516188621122186c4f7061945662479158a2bf451436d515d824a05928a6c42d02524532099c13b026600928adc4ef0e4d44a627984db0dea44a2404c4e1101145660b3907f0db5455e3c5883110f9202637a86c3085a12043458808a2ab138c0948149215d0c3618681a0a2a7125c0bb512f89fe44ba8a8c4c3098a0c3a8a7c42d229b1a2c220514b89d2123c34590a2a293163c2f78ec4a28f025c7f8512789f6449a404c4411012203c43c883110ce221443e86d90e5a18dc38751458b42219a8a1c08d010200928a0c2bf069942d636190b4a27f10b41ae843c8f8f220c3e3513d90ce1b6a89dc3771027220c409845aa2731b3c3688544a26f12e4865513589f6)) (q (ReplayFast.packedGroup 6 0xcd48b549b589c626d44d88add025206048478fc721522f724dac4e31f9220a441585a1221226d44c28129029a4444220887102ca2d5c341925915ae4a1c56c49b59f92209c84b90cd202244dc96f86cb136d26b652089ad178e2ec45d489b513622f6c5ec8be382524bda4dacfc91056442497c8be313694be697c81bd13094be67e488290b4245340de8ae0978f2ec44d589ad135e29045d98ba91367138c09483a1105216842208683087e20ac884882709e610b40de814d10e205948888b57215249645718ad70d8e0e3c40949ad94822f1c5d884e325f226c44da89b30d163f2441490bf135a17bc38c52f9a12e2eca826c5db20994bde17d913c97c749545f14bc7976229044d78bc71355425e09484e30302425c1d04bc7975242a45e38181220a0cbc8c28bda978f052409484e3085a13e40ce8bdd230a0e84438911105de209c414882b16ae204c2d09109088210fc0b28683071e49645e351818982144a86ec6fb21ba1b2c8b58735067a460297ac68310323f32979c0a904c14bc691a8826a5df010c1b952ed86b2134a975c2bb06894ba61968344a3b34764973d0931f914b9626b8506a1a3188c1f84bc98f1e3f225e3cad7178e43445e452e38afa43f2970c47703691c1639b873b23121bbc38287030afa15742a252dfa26e26dc199912ea5bb17940598260a5b71f2c3e4879725b3221c89b52d7808e07e296ac52b04c14b4e2d685b70a891d2e3a58006949b3f3452652d18ac617542a252cfa1263f32966c707061d4b2e80c8360a59316fc377525980de057c92c91f6a58f20ac88488270f8e05340b38169024a01bc170824f058607ec17952c58bde2912961c1f5001208125e8c2211ea526be96189af09122f42961c48308fa26c2960c7db0f454afe31386250a894af62b2836ea577163c24586c309ee0efc1bb861707c61fec3fe92a1111212c439652b983023f1a95bc7f707c94ad60c081a0870f0e1c23c52b386ba3eaa958c43d240a0f6a957c4df0ffe481421e47f58fea222a956c43d228b451436c52398ff6221c91c52a18fce1f841d1814725411f7e3ef886ea557053c88d86c70fc2221a954c56906d54a9e0ca92a59fd21422951c47307754a86037817aa53f0df41f8529da1aa220a94dc4b507ad06560c08194a533021c0aa9268a37718048dd47cd877e1f3294bc6c90d014a56231847702e94a4e024836ca52311dc0bb528f8b76468a946c56906e14a2e1bb91b2a51316ec377528789ae11f4204835d24054a162dd86e8a4134824220528380ce081a940c6d71d4149fe2ca91a0a4fb1c0418f8726a4f71b2c377527981ca0fca93bc78f0a0d49d604a8172a4e71bec938c6cb0e6949be04a817aa4db118423a8178a3f71b1c8fd526b8b6a1512934c4a302f1499e2b68372a0030b7480082e6a4cb11dc0bd52638ffa20b2930c15302f5497e1ff91b2a4bb16e41dd83b708e61bc48e0525b8b1a1b6292cc35b087d495e2ea860ca4ab053417d912ca4a71ff44448730a17b0d7426f90bd087d49468af8440a49f01241b7524d8cfe36e2925c4f7029a1b1c3ef888b0e5949261f191330e59491e23b81aea48b106491150ada15a1102921c7e7073d49063f98788a47f0cdc91ec7070e6d45f6341917ca4771bd4396523987c648de25a872ca46b40448669137a26e3f1a7f1c4911fc50f0e2a283c30c3a0fc2919c6f524631b0c396522f871a1b62916c42d07760edc1ba835b0fba168421e507fa43e41fc8cf522b831606d2914c01b027942ee85d843ca44f02b480a52258d861cba8d6c683235917762ee83ed078d467e17d919ea4470df41f95171a2e246a4391522186ba483a90fc14d05f605a290ec6c32251486e021836ca433158c3055217814a033290ac49b0a35484e24d8512a4231bd4387520f89ae1a2c7e48fef9fde10f2906c4dd0a120604905c8272022067a8e5c099093e16fc8e552098b4220a4284520786ba10fc1e892058fe62032901c43f0b4220a4283477b89be0d743bd843ea4030f8c325874f8e9e216a3f2c39d0fca0f428ffc157004947f636191fb8dea1cba8fcc18b035947de24f85bf22560ee28fac56906dd1afe8a2843c8d731afc29686b8a27b120c34584e1088242bc2d08459227947ce82e8d5aa3e3135c34591ef8a0e3fbc22051ed82ae048a8f5c813100d47a62c38206a3cf113481282e6a3cb1bec39c510189ce04a4896835d22011b5636a8814a3c70e4c40951e18abe0dba8efc63707c547762478129229a42b68568164a3b702a406651d5a3aa1b628e9c5ef0c95471640c91c523a60d6c341844ca3b31a2c7e651d7809e15b40fc51d588aa0e728e9c58f0dc147163f388190b1e0e7422a86dea3731bec39a51b3877e0f8a8b2c58d04a144ae23986eca23b43bc879813b06dd4436026836ea20342b421f50e58c2e0f8a85bc5bf076d428e2af836aa0cb21e4338501b85ee4712803c03f0086111a032c06508f13fb6341812508953f8e27585129fb710042f78d5d87a20f8c3fb87ec964b0bdc8b24883892e46e243cc5d5164921ce251877c90e313cc886486b89f24392434c4e32145218e2168fec90bb12848d9485989ae42da423c26f108d214e20c910090a313f488e41e18ab20782426c4f32255095e0e782569093154c832484583b2406a41cc2151ab920de10e90069063) (ReplayFast.packedGroup 6 0x4e060e391a4a6ff15ac0f9500d84ee3b8a356c4ef0d5a403487747798ef21e140c8537d9de236f413a8f0ea54b4a9436f537b810e00929bcc229045e4dde10e8ed2a157121c2c890ab0a113d3611f81f09de73d3477982731ed54dd600d8142a6e7159c0f95283808a050a0ccc4e7017e06620cdc587250506460c884ab03354dc609e802506aa111a9b7c04d00494db62438508a6d713642834771866a1dc29b4c04b009e111a9b3c5370a7a18b29b2c52b0c594d8e10386d10b0e1cf25eec14f0d8a121c1978bdd26c34bc4284535f9ec603fc6ea51ad865a46125e1c819221246b25decbc30be217bc5de4bc398c617cc5e1535d86160c3c0c78260a6b7136c2835359891e059a9abc49109d6145a8d6c48f235a3f329aac4b507c546b68d681668feb0efc30b83d70fea1cb29a9d0c913114d467e88724a69f130c2628310a69b109c2de83baa697124c1dd534984c217842ed866ea68f14cc2e052f9808a01242234771a66a1dc2926d1a90e4946de3fe845a9f8b0c44926830a903b156c1254771a36e0ef699a81b3036205641de4749811e020c01245eb808e4be21e0c4af077e0f04409881d00ae1dc205dc4890a1101c620484db091213cc7e2816700560e4c0388399102612bc21783d307a217ac40e87490175429e38390a6a68b166c41087a2a68716f43385341831606c299fc46508ea0ee25e4cbc923a14cf67e6909307414cee1c280dd07e54ce62b483b8a61b026498653378d8e44a299ac18702ae06ba904c4d724114b069608360a3db061c8f65333866206c2998c2cb00360982997c59b265b01e4995c759108521c60a68870a6530ffc993c3bf07cd481e3028724a3ff05648ff50e588160efc1bb90e4a3bf102c1df91df240d4c960948483264706048715247883e14624f8c481091627c286bd2470a2e118c23290d68fbf1f7c36f5321893210941dd5247898a130c19a9247066a1cda89dc4f52275457e345915ea63f1264212851aa63b1a2c768519989c605348cc531b830246ba98cc4990846146a8afd15f087947ae1bb91eaa62f14ec3065315878e134a958c4df06ba4ac2989c6b91da14c463cf8760a61f17d438a530d8b7a109c1db530b8c0a0a6a982d305261a4c2c799530d84ca09c46e4530b84d6373a982ceeb260a3b8a984c26504e63d02983c26d1eb54c161338db6a607012c980c56b03f14bee24392faa5ff181414a50e38292438c8d752fd8e62433e8678506a5f7120424789fe940328042448ce2a40b137c1eb920508814b7e2ae92de9103220428352f98ace0a440fc52f786ba10fa96ac82f21214abe36d92a5a126141a92cc48f1032442436f845902cd178e18785e3061549460058260a27b0d7495750dd8146094a857c41d0a312f96141816a97c302a496a4bdd895612a41864bdb855a0a6a5ecc25f0a892f36240868b09c249425e3c3991d7504b63d887ba817704b405d8746978b0df420c83ba95bf121c952419589ba065256ec4dd17b621320a2c14517612b6e230851295b316e486986e908e61aa41dd89b3a5de0eca4d7c6af0e4126161979184828b2ea40e4814491df43a40b24145828a26aa440c881104d23262d186e88f1f1e3c9724145936626bc52088c9130a23ba0a0c145001a05024c2cba9130a2b645ec92550eee404495c8adc95b3053456c82f717824a3c5ab4ad98252138c85786830dd216e45e29101179526165d481bd13092b5e1988344930b2ea44c2814d25ed2b560948870930b06f40a689850d061a9c5f28ad4930b1ba42dd8b5705ee44b43bb901125722b4a477c9851769232652089b3135e26145d48adf119204a42718ad711e223bc5ec8bdd029a0bec36292550df642bc3bb86830f8e2f0419287210c0246ec8978735065a436c17882c321f12b5e0de812909c6053484b8ae315c213fc37d82fb24aa42bc3bc91090d0616844158ad5087e141c56c832506ba0ffc3918ad715b6130442948c9975229044c289af13662b7c46488f111de43745ee48c9975206f45d48a41135e26cc4c28adf212e2b8c46488cb21b92b7e09484e317ae2f845e38bdf24aa1de488487850b4220ac21f8507179a0f2c0c981bd03022b7a5e3cbc724b22b7c3418be4936729045d489b3135544de34586da936f127c2dc83b2936726dc4d789b295bb06f456e5075857e0d124d9cbb3212e26ca7ecc581040d2f960c08868936706f44d98adc97b720a43c28194936f2edc0a682fb025244f44388bda930b2ea40e48984936b11fc90349b18252138c197886a935b49547ec92b8930b26145d840078fb6001a4c2c9b5135a26bc5208985136226aa045c08b004926c65d48bb313620bec5db49b19f9220ac88481290636138c41485a108821a0c0b381470e02062c1988311036a41a42ed8720930b138c31a8ba9130a26c456e8bd90252053417d9255215e1ddc3419011219a44dc97c8bdc930b138c7e488290b42261483a8440930b3f2441390cd202218d45d4868317ca261489b92f9136d2f963418fc9105644245d4814d25ee2f9497cc6fb0636440c1998345098213148978fdd021203c418884730da20fcc7fc52f79f9204a44388827219a404417d913715c12f9692a8be4a5bf156c3905259a2d60cf437487210ab61c8437d86cb24ae1cd24dacba9135a29044d781bd1369423e2ad86e8978f))) (q (q (ReplayFast.packedGroup 6 0xc7c83350f9859243e2898c4e9226143f6282840f105a215c32950db838e4d5a0dcc1b922291ce636886cf21fa436c39c548788060ddc1f145dd89a602be05785dc9abb0efc6ae4fdb877e13947ed548585ce0b7433d86b48dbb1b1417d86dca90706dc0a9817b21aa450aa40c3bf199d51fe35387209237246c345891ea8fb02542e2547b910a42fc38747f588021fd2a3cc49109d643baa39c3590a7a0d5c29b841f28e551de1aa83570a6e14bc24c842507660ed404c85c2a5630acc76ec3230699363e05f92b09abf363c6af821d04523b72a3ac82f0e2151ce31583f088e311c40bd54718c560fe2a33c23f03e9134626887249e57243c785c617122d363e6c78f2b041e3c2a6aac42728d520e66aa946710723b6c1108d68a67f4cfc7f853a5a74a3cf2a37c32705660d32a36c30709a5252e3808724923b0d5448e93c71235250e4a583ff0812250a4a5c94b08062502a35c35506ae025c25083b4a8d31084868c35906ae4342a33cd551aea3bb41078f18936f0d541ab89b6a8cb0904a23478f8f1e0682a31c27d0c1951860f282ad04a1517e09f82e0a8bb249c1ae892ea8b725444a4835d12b55166385830ea8af0c740f282dea8ab03641e283f2a4d74f2430485d70e69477e1bb84e7091a0d74094843f0ef6201c3fb91de888713ac223437188860dc2434c5ab24d51c6624188688e0b126c36587048e231c442548718a8a7127484a51f1890e47c268ac4a90972443a688c48f0d8a05348cf82fb10ca1f1c1794d0d9a2a343468854518092513e2b28372a587002400580e09227244c48a854497cb16041198561258523c60ed81d90625232e0548be4912322c444888cb230a23c2817c059205d20de0e78836a89b14cc1304d0d84ca3432a25c00f01994e2e023938aa89314ac0fa54478ac2511602381f4a8871604101543f8cee074a67dccfb287e3432a20c01304c150fe1388d14a87b1584121943b808207d2a1cc23d240d50de3d0875900e950d63ac87a0a86714cc30654318ece034a9eec26727b950be589835d161950b63cd902120e5211e2a98846a857174412c5429863a34aaa13c587040550960338200a847173c2fc4fd587be3f52a10c0630409507e0318200a83b04b4153520780c6160410244c9899212f4903541b820a19c2a0cc05300e905f60be8732a82f1ef43cf93eaa82b40d4a015413890a320aa08d3110181503e37a8450a7ff01549ff540d8472018c2c38204a817028c12c54098ba60962a03c63f280b15bc2cd540380b24ffaa00c05903f94ffe2bb81fca7fb174c9ea53fb8ba64fba9fcc0590ae607f29fbc18109ba064a9fac6ef0dd6168c86f52e588fa4b929f9c59b27e320843d653ef81464f569ea82a0a7db161c81b53eb8066077a9f4c49d0a2d4f9e25186eea7cb00d41b0901901854f8e13293e1805a356a9efc5db04fa41a29a2c56f26894f7605093d6a68b153c9a293daa1ff17542c3865721fd4f6e0198d5aa7b340941b7804304a14f5e2e982a527ab04b412c53d380b215cc817c2a5205e07f29e8c51d0a4217e29e7c079279b1f6c3ad53cb81420962667c37708060f920d5c47723d21cd20d3c1ab034e0d2a660ccc1197a100c6674cb9881a32e265dc401080a32ea65cc407081e32e2660c3ff081233029e4c5d50c114f1e24a84ef0d4a43ba9e2c35d08163e929e1c62107060fc2958c47f25614f062ad85630dcd4efe24284030a0d4d6e242935aa77b121416253bb88420adc33653b980ce4d8a9dbc88911161ff487683e3089e141a9dac61721ca1b1c92953b3890a103c44053b19b9e3bac13b8f5aa75f16d437653ad8086157c1d7836ea753176c2b382810c194e8e2c8858f17154e1613f8047019946ee140937292c30c6c4b093a323761bec3928345056614f400f8261269d25864b093a3237614bc29e93a90c1a0c6c9c28344a75704a4888538584fa4d3a9b8c31b068d25864b0831b03860d1a4b0d3a323760044011801f00320c6c89784630df62584833937092c31bec18d872327521a0c9d191bb22d64e144518960a7530c6c37d87390cb20d12451c8a305f623029c2c31b274646ec29e852f0c6a4e1430648c192aa228c8cc88c0a74f13bc1b953a383b20c6c0ed830aa7430e242e0539f8aca15a43904d63951e16445174d579472163c5174b6d96e6163c5b64d559aae088c10b822f1aa9355e6ab82290422358a9bbd39f1ebd355e9bb8d56a73f3c141388deca3770c6c8dd8344a7373cfc77f82651eb14cc677f8de504e23d628ddd39b23761bec89784630d5a0c6c9cf8346a3774e6c295831b225e1b4423986fb0e724cc48dd85630e4613049d0831b2662158c295856727464e0e9c18f04a74b3bf41358de2a7471bec18d87230982098c89786d108e61ce4834862d07e64d760848eaea663098c295831b225e1b3c37d87250e421abc9a7933126b94e869cb862ca7370c6c89786fb0e724e6c89c500da74240346e4826d1b6d4036137900ca743379c780826b1e814e7e15981c302894e766f18f3d04de3e2a9cdc5d50bc24d3c3925399a69e1c8a9cbc0e702020fca9cac00b003604fa9c9c009002a04fa9c8d1510e494e3e32a907aa71b007c00880cca717159c0fa5389855a0d128f7c47d23dd4e1e15983488f1f11f43c750ab85f242aa9c2c2b306894e0e6f6826b1e89) (ReplayFast.packedGroup 6 0x163c76695311d914bde76694ef1d91488621383baa1e3109c878810ca2ef29f49108a76a2bf0abc5d4510f8da617247648bcd8b1e16545c0474f8942136c2438bcd22be1d3c092835b07f645da433c40919051afe5de8ecc86f3136c88742f189b652da03fc4df090210b40a786c509f2165435f927f0fbe219443383790f8e43342d082f1244a4bdc37c807ea26f120489b55618d16203293fc48b24fd2ac60c08862831b2ac4549835d153d048e0c68122aabf024c09a8172aabb552c766555b89ce02fc0cb5449808e02a413f944904c149660929258aab33b4476486d71d45555e24e954caa6b17bc3458ecd276e3b4252bc40114ad1fce1ae87f325151c3e1e895350e1d14462888623083a130426183f108e61cd2945c3fd25150f4e1df924107a5554e4139553061953e624392ae997b1384a7c4b89971232f42ca8b92971316442c78b88aaab127428a5243a48620aa052c0a50229554e2558508a55f136c284474f890e4aba328c6510e9e0fa2aa8c4e50e2a12d41e8554f884e19ca989d31317dd5536214851a901b102c4065523825226e2989cbf70d161b4c98947f3aa461fca03fc11900fd54661ae87f2a90b0be45bb533985f22e027ffc3770fbd203626f835d0b1e3ffa3f9c48109be10f2397c807101a43343f995190e5d49b6250809b03ca49b4a4282e720024ce27d1cfa32a9715941b54fff89163ffa7f9c09b1fe55526272930e8d5f1abc34f8544aa8f10747f152ad89024ab28c3c40b230d55168fe89e6a3ab17cc5d44fff887a20342d08fff10ce4752aa1c70720060c442f2c5e5078d47f61ae8ebca1371a2c8fe43d9a1360f62aa0c58f233d54fe3458beea0db12448364c6d98da31d2a9ec49906fa105c1da506186ae4182a9dc165024a110aa9cc49125f254124d9c41706fa12644d9929aaa6f1d7c3aa4ebd9d66428c75e45118c46107485785110a2554d61ad868328f154ce1328f04aa63156c2e0552f877e205aa96c83700aa1e92a95c68b0e2554a619c8310aa4f1b4439e45eda02243342f6552588363f82a91c7fd1019548603981688d6f14bc2a086b6aa3f161c12754ed8a5253b2a8ec52f0a6e1702a8dc24720aa0942a38c53706ae14f41ac9470aa3312d41e95517855a0d32933c04f24cd3ad62c7835d1d6946de8728377236d54561b6836b204a010c2af8250aa270efc1bb87e10975544602581f6aa1f158ca31550d87621722a85c04b29bd54260f282e6aa0f14c429f860c80d70804101806b0b155416248906d23ea110a98bc52d262d540e0ea81d905250f6e2f98ecc87ab0f5425383daaa031ac48f354ff84a2091c2c08fd2a9fb0ccca628516a9f718d42c88b6ca3c30eac8f0430f823e0c3aa7cc481229d53de17d89dea9eb159c0fb54f38c1e3b32a78c5db0c1153be2ad85c129db14cc30454e7856a0d328fec6f523f93a86a738ea0a9d70a4430754e98ad60a1ca2254e79c56057c6a754e58512183aa71c1e5028952fe12494bf04a14ede9db81d2a3fb51ec8fe445f88be134a9dbc52d0a761822398d3b70e6153861ff936aa9bf159c0fc51598d8a0bec0a79158a9bb0afc1a554db84ba0c42a6cc56b03ed074e2b186b480fb0bc417a81d30af601f296cc79325b1535e17d86c510321f247e682f10d060b0c17054d58df61c92a69c16907363a7235fc59509be0d7435f54d186663f7288dc875219a446a71cc6b91c71533e15a83448bfb17f42a254cd86660d1a908c68b0bea4842a65c529040d53261998344a98f1bd444054c588c648f2a61c37d28a953062048fef86ba3fbc283500389fe1c1c801831096e70bf45b94c6d8d1631b28f3d0f30926479aa5fc063040d52f60ea82dca977123c0b486df00de163412754b9824a5252a5bd183221602eaa5ac6830e4d52ce2c792a0a537126420b90c29f673ecc720843b1f49206e254929a8117126420b837d07660eec021808a8bdb489425c91ae8bd317b42f4881aa96331343458c449ac70d5c2198478954b2a941ff8a8a9aaf358c2ca8d56a95f136428254ad8192032c0124aa587fa102455246bf89021afaa55d07b0ab650ca091c2c7024552a629585330b8d048e0a88122a523118c94854a79eaa3d7421d8e34a94b0eec1da93278abe0dca40bc42d09be205a899d3270e9e194285dd0bb0739149e09c927480ff1a3434381d300fb1f14293400180fa000403f46e18c2e1cc489993268d7f1afc37054a3813605caa50c41b2445527e36782caa93b126420b8514a93713941ae915e836706cc0d88465098a1452a4cc4f7219a204c2589224a92f107c28a846108ca0fcc26781aca92b137c97b5493842e4f4aa48c4dd26c142ae36290aaa4431214910507f891e41fa057c4c1015d42f623f90bc8ef711fc3bd46dd891e1b72a31c5db28c54f8e13393ca998332e46604cbb880e32ea8f7c4d723dd4c1e11093e2a43f09949834a01a5f62802907c47d241d467e247919e885f123c90f411b885e046a1bdc35106f5523e192947e86e315a41b8538f8afa4e3a0d5c06b03554e1605493849e9b01047a649f1891e27c2429c49b2311078627f8852839b07340f04849806a212233fc67d0a7614d4316867f0e79202627b8808a40711f426b92028373054c0dc44438922110a9c0c49d2701435e0e090d6a6070b6c981548d89da484aa45c7012913)) (q (ReplayFast.packedGroup 6 0x139c0c086c5221e122c293807f0b1e24a484e809512564aec64d927506ba053c1978125292a201c3979011016e02fc0d28ba9019e53ba495cca91946449c93a49298b1e24c495d8c9b125224ac75a49318d8a122c27c8ca9194610b40a782f91ffd01fe0cf839109da1b5424e8515083e514c362910f0f2a122c29384f9194a32c449a8931193a0cbc0a7837700fe52645bd8807297249d2893c377024a1dea3cac3910f2a449a84ec48b09f2053c5bd4a7b8daa427454392bb14f5494e281819f833e2f9a8eac61724a646ca893cc030daa449c04b8bfaa24f2ff436a8173024a136424392a714a13ad6197807f85f201fa53fc46324c9067e601819f09160e2436a839108921b4c89384dd0a1220ac40c927f23aa29fc046809506da2de45be85c91d6a2e0253fc6d50722112453f9275024a30049fbd28717f929fe5bc8b7d14fe4a1a8eac389089230045fe8b5b06ba5452893c19f09161b541c88449224e49d453c840926d620ac40c927f1459449e0928a79250e29f20cfc19f18051cf62c6864a833f29440cf84872922302a0cfca5117f6300c89386d50942025c1c886fb0302112424384dd0a12209c414882d20221e1442b8c05029e42ac8e8819f065a033c5ad92752abe451c092847508ee4fdca52873d016e0fec30a810b053a0abc32791d517f94a562c891a0a24f1b5404b83910892109c893923d065a300c0c0848709ba1424920c82720224742893c4a108e64a5409a94a4a1e304a42204ebd82520652682c0b7224d1e66007802102791b561c8950109da443c7fe86d513c627a44f0840b0b1e1e644f78d0513ca107c30995449a0b1b0c245858f08160efc1bb861721ca480492487fb0bce17cc379881917521b6419094b48f3313b47fe89e1221e27a42c7840b0df642549ab851908c6279c20f8735101a279430a8683077e0ddc38f85e724011b565fe8a510722540488784ed1ffa1b543cc8bfb180a163c682924125b134162058ca906ba477c75e841f19451e66a80839109da3ff4248879921e231023ccc7992a02124452886d5072213b47fe8d0521e31ac4a3c927d0aca4472682c613083e310c27c8391221e05242478c491a0a313a5bdcb8717022dec682c6c329091e66a8083910f2b13b47fe8bfa8dab123c0a4839109da3ff40c084f90df6425487893570a323414231832d083e1cd48d786150f221e4c3ca87990b4244243fe956718fe323c64684e3025244b41bb86d50881559e2478bfb2516326c0949494aacb0ca4a845515857a545475d55358336093aa80c9bb0a4e300c52883a11056442492a8c00a96f2ea405f8bfc8a4f149c5f3549b8fc220aaa42c40b21ca185c1df83770ff6492425887e0a76f43cc226849320491ce639c8736a673103c2068c7ea643100c64e526d84da39c284ec391221e2a027e9d09d2a623f4c38f4371809a0dc292fc2771d1148be20782c4a45b11841f951f590461eb28e3c44723ea43ca8bbc377277a209c3fb925ea2b7012c0f84d539aa639541078e68824704bc09151278216045406783fb07c9443e2769126a1e34254231912e9b1308549ff430b83b607641854b6b8d62456a42ec4ef2a01149ea45839187223022033c06700490e4e240842d0db24ab4432886f102643b41c5850687232ff45b5852709f21394ab2910f22ee10b4345848110ba471c406835d189210f40a786c5100e526c956881326720ddc1c98391012a557c64e836d083e362242ec68b09ca025c2128481085a127427c814f0d8a48b4878858d10b9471e8bb84810d16443cab284e516d632142f791c724ea0494a3a914ea38f321434586d30b922ddc2c88ec7276e3b128bbcb6b1801443e29395572ac943c604b86d90b1a451c23a9320873f0ddc1fe839e96d74d5c293c52718052176956886506b6204c3a7c3750769149e2939563090e136c3a7885d16d6324c64792af105216848a7812524ea42ac5bc4b6baac6149c3a7885d0da6136c24392af105220ac2d0881916d643c476893b70d723b342f785f5194a2ea48a7886d063a04949368b80a1e31a2c6004b6b89b6121c3698b6b0d1653047688c85276e471a5b5cca5296e320a53fc12502e5217636989e313d254d44f3474f890e149c27c95650e9e29e4647814f0d8a10b4345920f255e209c4158a7f102620649178c7e8e9f121c3a792af10ba29fe4148785104e40440c084db012e43c4067814f033d217624392af1056206441485a109b6300434594c1229e0494436927516ed1d3e26d848709f229f48bb868b084e025c250814f0d8a48b43a785bd05f228b2293c85d2ace149c62384e90302558c24392af104e40444e684972922474475190ab05da313c7348b6b0e0e06ac9374527aac629fc75189bb0a4e04e40b98097221e5212ab4c5650ac643baab3cc0514ff2f9c53f95650a4e0be45ad5565aac626ea53fcc032ac621740c08487255e209c414882b20221e1440c814f0d8a067c36f80cf14fe2fec2ca89bb0a4e2d6a53fc4e921e2025c4dd485daac629fc4b8848709b64abc415881910ba2a045328527215628b242ec48714ca149c09c8a2d234249fc2c6885d14ed35ae6b59192a48320648cf47df891e0bec36287de9037455caad92411035455e27485f52ab6455c38a556385f63a8aa77c2af021552de2f794b729da3b32a5bc6d30bde) (q (ReplayFast.packedGroup 6 0xddc39755758d52423a3e6c3ff26d61f34413557385461ef43a09402aae31b2c39d556f8b0240da34ac5570d29502e2e8940aaadb0f241cb8360aad7127428d503d84c6183234ac43b20be40f434a46918876417c81e8690aacf18e41ef8412aabf198c83d5553875e5402aa2cd950256368233ec281287919e631d942285cb19e433e82e4a92b00bca4a80788f6b034c3b687b483c708340f147b78f5a1edc0fe800504b154567578eb106763a32a88c1bf263d54062af85c6a9f7109424c8512a76b07149f450e5894241840128089076923a619793b490ef03bc0c3c18703591dce2f784e90dea439443b87f887a7139c8369479024a0d6c1e981908e53107c47446e182aa06dc06d81ac8d271004370428f851e511a095c119087619dc09587290d250d96095877306c953d66c383991f0d53ce31f86451f7953bea76907aa98b135c26c84dd1531482e0c0920b0a15530e5678acb0bde2b12a51c3ff1f1d525e0ea81d7048d5256a1a81cca54b121c9525483890e4832a3fc1c328dd4ee60e1809702e506d619b818b247a3f7423b922703694ec62a6839900024d669e68360a5c353d414b81f0a127121c2c7850521261b6291bc04103ef15840fb4437886e10c40a14b6da9f62db42ca8c54a3fb0b6ca8851d580a647160148078a35715242b9839b0c86166a8b4c54d106e0d843e987a6974f15643ce81e296f72e9c5bd45dd8bba4b828b0d363277205640da50e3892e45827fed1a508ca4452038cbb3176e01c456942c5890e0b121f3c7f7219a0f9a77bc4e110d53ba636686c90a8a42648e24db784464f6a5d7c09f01892eae7748ef7042e3b525d3cba7276209c46f34ba784ee09cc6e74b7b9e0236dc9d843878b160e1a42dc6fb21c1113e194947e87c7215442d87f721da142c16284a7089e0f8a3e6c4f509b21f32592c11d027923ae0dd815323f10f9e1f483e708aa48da474c0df292a06fc26084c507e611d40d6480d8e0e1cd2404c0290a920f3c344c39906c11a1614094de8bd313bc352910286e32eb4214910f0c262ee45d8868b26323b445208bab02520d7471883711d7513e65da85e9177613e427584ed17622ee45208809175204a4a4b89aa89f32ed42f48bbb175a3ff45d5840b0b1e1a144d58689175e107c27c46898916102c36184f706ee52148ea814702920cb47e78ad28d0b3ff45d5849d2576145420f8bae8bd32ed45d685e91772514c84a86fb09da4d5c98f89f108c614645d88bab0e6a0fec20f858f06ba18545d7928b06ee46aa2f4cbb50bd24d5c5d845e9975a1a2c406931f175513e65d58bad0c2647f45d8439388524852192d169030e520a0f0c5db20d101c65208bdd177606042438ba700e22ee419289610df60cb41c9906713562ec417d812921c501c65ee8bbb0666531452094f9105216845d381e1135645345d8882b2212053c17d9359024a4cf434486850d0610bc40c919f062e2f745dd83330fde209c3e384dd090e1b1447488eb1786112c8a88bad06b60b0c59282f316ae15cc41b92eb00e21e9c5da83c10bd210341e841e1948253e418b8bdd17760ccc415881903c22ec424b813916f61a0c173844b204a13e480b4b7b8272121c362886d0db22d5c9758bb50b1e2eac27cc1c329450e4e0dc8ad306662f745dd41e189f21204271868b029e1b140e194c3175607845d994c10726163c5bd41e1975612740f084f9090210b40a786c50a362eb4a8c880710260ddc5d7841d101a2ed2a61c1e129864c7c5d954c389023f24904882b024a2064a51886d16ad07860c086830d162ee45d39381064a2ecc0a78bdd1776258437d832d0e461e3c2608bad081a10241ff8bb5175607845d754bd89ba1422a5ccbad0bde18d438694f2a92f18d49c08bb923922eb2435c12910d552560df9496815f133c0574d8b88fa362a256c47f29290f0625683c0a543122c9504bc385f62f0a95dc40125752b6624f8ad8a4bb127c92e52ab89ee4aaa880c483220142b624190ac8fd30ff43f451df8802477a2d4c5a90dcd52d616894b38cf61af2917c14f245d526691a92a6a90f0ddc9a1c6c71f8e12cc40953218ad61af2976c59321f936de13a8db6a54f209c28552658ac2496602581f8a4a716a4377510ba2160592921c6f50e2948e61868cf08a4f01bc8fb419f833e149c642419f881e067a255c2f717010c362448149065e1b1c9b08d1509560c32917c6c706190bc624482f0a03701cc80d51c58b5e1ba28a7c1490345451617d89cc8bdb34540a484870d8617b4aa951278ace079430651218836530a7ffc5b11ffd42760f282dc9fff16942a2443388664bb27f3c79f27b53c9e2c7864a9e0f076ca5e4eb59fce1c523b9c7730fad362e26b843c994717c438a4b7b890e4abc415881910521684413868b10da2dec36c4c8f890e163c917840f105649648e24b7b89b6121c216914f241e204c01c854d0ae20e342cd836114f71f4c41f483b8d0a20ea49ac2bb268524c627e93c30a8a1c2c890492b8b7a405a494c38310a11e56a438c9c8e5f100c92193be8a4f103c99043919b163c1c1078f26834b4514220419f880e320203fc6d5072213e492985270f2a122c03f8c91191e13b424e9453221e14542168c9919260fec20f86c3191a0ddc30b94b3247101fe36a819f093a1e541c8945309da14541fd841f14f6) (ReplayFast.packedGroup 6 0x391473a828f1c56391440482411cee08cc72b85731092152410485e71ce235041cc802f06b639bc13187451a9e39ec94086d700963b142ce8d9d107e38163e983628e8b0b5416b8e1d1cf61d1482f4809851e21246a08e2b1c8a179c13190171ce6154c01788091cee1584ac2944703ea571c6ce804b05ae0f3c70e8e7b0e8a411a404ce2b1c8a098c404804b03e20b547384809909235047158e4504c6405c7398399005e154c14785e71c3a3814ae38d9d10121d14940ce1d1a8239bc0b9815f139d1d1616b8e7b08761d12702d0171ce6154c02394e903e239ec21d905f1ce21d161668e6d0e8a39ba147c8491a8238ac72285e704c64b947359225008e39c4702828f202e07c473b8e7305aa0e641178e1d1cde05cc0af89a09c0b098c7158e450bce4b9491280471cd639c4acb8e7b0aa221246a082091c0a411416a85610ada39dc73983990c8a0d8c3ec88432502167a1b1c02f07320d8c21c814300364202702ce2b1c8a21246a08e1d1c0a39d68128e729c0b00ac10482631c5639142f392e5244a011c73895971cf6154421d8e050fb61d6c737815f0e8a00047368399059a39dc2b092d69c0b00ac1318e2b1c8a179c9729225008e39c4acb8e7b0aa2417c82383990bea39dc2b081f91cde0b340af812b1cd921267158e450bce098c020943d1cee152442492e51cd648943228e712b2e39ec73a8209046a395c73785730dae166441e90352802038c7024e7584c60104acb8e7b25ca4894a1e8e77202e07c473982cd05aa39b470e8e6f0cee00e436b8691072a03ec73a48499c563914131943d1cee15242f38f4d28ce15ac2b68e7b1ce603e4ae38d9d059a0b54424511f8ae60164a5c4e978476447a732c119287d38ae1368e7c9b4f39241368e6e9a9f098c9bf93030ad64c0496b8209004e013c0208da725ca353cac282332bae39e47158eb72b8a3a8473281d101420d3c02a807b0ea61cfc08c902d1d2d575e1378e1d1ce639dc7378e57073220240af80550fb61d6c03d4da78412098c6ca92251b5a369c69795850466154c6d58d9b1b460e642b9805502be01ec3aa875b2bab1f4c41083610be6166aae3d5c71b49574e21d8ebaa4db49b475550778cc641daae8c5732971212670e8e6d1cde10ec01a87451091353e6a7826f1a81519e0209466ab9f010c95e55cd9cfa09ac72a55cb80520f2c344532d9ce209ac7254ec584c64c0c82282d50a8e159c7624ecba7e21672762c2632b0a00a40258ecb03e208241198a7b04de3b14ae28e650ae60154996859c94f739e473b8e731cae20241cc857314f557268168312ab8b3b141cc8eb69d97098c02595c51d96571c2b381f504823a6c75486d71d593b2e82285610ace3b2aae2c26304de571473d90450ac239dc940c6d71cdd3b2e76592811d89571e75595c584de39c2ae1c15f13715706ae08d9d04ca3662ae0c27104ce3912adfcdb11d1a099c73e55b78a761842acbc2d726014b96972827504de39aa972ce7904ce3a22912cd9f1b5a09a46ce4fd7812a3f5a7f8c1c500fd341680b844a978705345e144178932105c8c0929e999f071cacb49abab6e12b23ffc377077e34143ff488993562fd2254cff125c9129e2438403094e333c3fb87fd104e222428384a92449129e24386c3096a129c44052cfa59e4db2adec1c324e94c3e274930eab7704a421f46d583961b520a5c05302960592adcc68b241156de40387f7251556d6365923cab6707247fd55b189d6124435594792b224472ad7c2b3037a0d0aad6d55b09725522ad5c2b315ad56a627190f0a05313b481455a789c604a40c955a58b7e549aad1c6cb247d568609990f2ab3f13bc269559d82a606dc8fc513d89161a2c89e559b812605e2871c6ab21c521de0a981b721aa21dc8a15599897e11e2acbc31729994d8e0f29362ab2b02540bc43c78bbe0f1aac9c49f0b8956462af86e6ab1f11cc1da52e983024ba48d75527893e0eea8fec3eb0c5d3b662b591fc8d131534344439183161c1c19b831084af40d481090130a42095a0eec1dd1db208741c841dd83ba08a41c854b983fa4fc42cc4d35805e34d2a58c203284e549a9f4c60506414c2619b916aa43f156c30450d982a204bc86c51c9a60a0a4c5d44fcb83b6076418a4f998b9209140b94f9596121a2c5804c6d98da391a770c26f1dc131b6735826b1b3d2edea588c4a976731b463949abaa7e2fda27ccbb306e32ea40e484f906e20e4c5db437189f23e541b889aa89f33e6427c8bb69f332ed45d690c523922ee27cad557176a4fa427694b917713e367c68fcb1f1218dc7c54f8d9f1a3e543218f989dc73b8c984921f1e653b8e7758f0104d23b8aac6c82f1979562e7b88f05041a3c920c4c189035956267cf86d71f2d561e19d833f1d5d5616120911892c30ccc4b05363855a5184124806326c5536e012905729b526be30089aea36b06dc8da5297837655aa385c5450b861c2c34d82c9252d560e015854b073210ec1b18a7b94f61672ac0c2851e994f6e2aa827727b54cce0e09332aaff1fdc86691b308aa1cb2651c4e9194555f605f85f51bcd448e17d9122889f1814227521d890e4872036c06d04093fc61f388268aff1c8c37486eb0afe46a2044c15501123fc2abdc14d05f6059aabccf9b1e0a09b47a243218e020c84392557788d611740bc472f890a))))) (q (q (q (ReplayFast.packedGroup 6 0x35161d995270ad24bba1e1c4730d920f0a1c3d043070d1e0e23f835d07fa0ddc85d471983021c620d0c181032a1e0c0d04d419cc6089c7214d3f8d9a168c3774d3d85ae4dfa3ccc6cd0d9219cc96886708b3b439c0b2446f89de10c49e386a522261ba484383550abe01343cc846f0d9a1b2459285452352167269dc2bf037a0d2a69cc1c3228134be04b9147011205cc0a8936e94f70bec8cc4689805e1a224eac1c324dd268600c802302b6358a435cf1d04463c52424c1c329b9208e365957125c61cda404c04d06d91f660e283928faf4f1c35284ef273e45c23e8c203284e1b448dc47c184065094100853700120ef220cc419253d1ed6039812921791ec69b9937f0e411dd60e492468e8b0714ab5469589c621aa348c79f039919de2148fe28b3b40cc38f45978ab6195430543658baa196490c42cd8baa1964306428f8092418a11cc55f249d04ae32186d7073608c42cf403981460f7c3da825a800f38ac72a80071d76165c14782691c563a3402782630ada07e4166901704de08cc01c812b0202368c6d082eb1b3504ae74e8e9305d6398201cc263202e08cc120856d009e07e4166812b04c6405c119856d28ce013c0fc82cd0412565c822826f0c8600e411c87d91c36399c72d839b0b3e20f43e08e64807308241b28d47007235121b2c3652355165e003828f04d2179c13195c71d4a3a0c74d856d202e519c96b8209048208cc6a48ea91cbe01540808ea7073646ac421875905d63a441678e2500f7057c015807a823315cc08c4365907a0d8e81a8836869f15cc10e81198b364fc480940278c7215dc1ef80d30c32208c3b740079c5639541a780071d5e0a3c137826904c604647438dab004e411416a852d207208cc6dc812b9cc63a7c1758e94804f098c02395971d8e3a7c017806f06b638a40b9815f087604ac74a82cd2ab2009a095c43b0aa604aa08cc34f005e3abc2a9828f04de09a42f382630ac241141b292251b463654ac2815f05ae0b346d78da10876551408c836286cb098c2b09045005e154c023944725ae565c12082cd1d02387c7458e7f02be10ec095c11902560d8e2fa8364869f001c147826f04d2098c404834f1a8634bca328d4c869f098ca1e8e8701f236aa0e8c7b104b500e61758238804f276c3ba89d4800f001c1ca8399051e09bc01380391a5e041c6d4403981f204046a54027800e0e541cc828f04de09a46cf8d4301f63a12003ceaf051e09bc1348e2b04c6009c0038e471b3e011c81c959705aa3a2c70f85971d01001e0138eaf051e20241378263000e00e40f8958103e600246978529040a045c6cd403985aa0b5c6ca8daf0b2e368a003c58d0aa60d6c1a781d1207253a416a82cd01f2039c08081730b3a0edc01c80a31a8e3a747118e8f005e014cab68119000d00e601c8e2f1aa2057c11889a080731b5c01c8d3b1c4219dc1b1459d9c16380470485978dae00e208bc21d0b2d009e757828f04de38ac08b8027005e16743488d9901f234f2348c59d047215cc104855304de09a4131823f2b2e351c3488d5120261b5c765459d8412154c137826904c6391c6a19597046a1a547458e591d021b5c2b98ecb2025045e757828f04de09a471582630b3a148c2b981171c8e367c72c8047046a565c74087451a85045e2ce85730a463abc147826f1c56098c11c8117046639746cd80472b2e0d8c73341179c560a3c134826f1d5e16743eb85730472014c05185230412154c0e88d991b4e045cab681011c99045e1a787d10fb61cfc3ad811700f605740af8e19008a04f416c83631ca51f5e3eb8e550ae621223ebc52304c6391c6cf8695008e1a44acb8e810e8b0d8c745459d84123abc2a9828f04de09a471582630fae1d147238d9f0d2a011c34895971d023a2c36b95830b3a387c41f82d51c091d163eb8745051e09bc40488498466366c0738e02901338ac72a47d784121f5c757828f04de09a471590131012210c3ac88490472217e029807890930a3c1348e8c901308242a982630b3a20247238d9f008e565c74086d71d15202672a87d9846639746cd86d7008e565c7334239847234fc1198d3c847308e411f8e428faf154c3d395d50f591d161048597051e09bc1348e2b0d221a5411f80f91b311a566cf80e31c0d1a466a18d2f01ce34e22cbc573073200bc2a99169106e17cc9f940398072154c42486950d221f642f885231086165a1b1c6d70aa600bc118836306c217d42f9868f2096167a1b1c7d70fb2217c421868f0be2167a147ce6f101239cc2a9828f071238ac722826306c639c43a281f103e6012c02085611c3a350499f8e770462057c4ce43639ce208244048e730aa60a3c1c48e2b1c8a179c131874506c6353cac29581046639ec73b8d411cae1b5c2b98a7b0b3a560c6ce883f1c3a011c70243639c5639144048e730aa60a3c1c487450412179c13192e51cd6489402395971cf64b5c2b08e770c8a1b5c2cf883f0fa6212470e836301323502424c03920bd1d163a282d500723872404ce2b1c8a098c2b6804f202e07e473788491a8208d44048e56909339bc7158e45009e098c4248e7b2b2e39c2424ce2b1c8a098c2b6901704120a3c1c488491cae08cc11b8e6b1cee191436b8e710b3e41144218e1d0eb2057c00048499c56391402782630ada07e4404c2eb1cda0b34738428f9c56) (ReplayFast.packedGroup 6 0xddc6a846298c5224341dc82d311fa22a64b08940914704a46cb46298c52241c27691a711360dc49c691cf085222dc4938923017e0ff46f7489b89da4fa2314c62912c2237c6aa82d28c530ee4169862912822432314c8df0772241c29e853712ca18a4451889b1c56231244dc2d30772241c44d938100fd226e008802320be04fc454893f113624bc30b81291c5922a682f84ed22061a0c71588a912b6357e17d9154914713b449b938122064d5c34188a29aab01fc1dc4965a08a237e47e82d30772241c29e853712c218a44b288b30386258436980110a6e14bc6aa82b3057239ac08181f50b863cac6af88de9aab121ca5e882720220c6c974889292cb0724486494197ba245a48dc4652a991fee23b923e880b1fec443840485a7233c47e81b905a5178e362814d10250b4e0de911707721b4c16985e31c0a250448d8331120e14f429b923f1a7618cc7958fc092830cc435bc317068d178e2a0852f1c0a1ad2169c18b222a119419883550a7a007c21986b7062e0b4a223c94d0d16253a169c96505a6250422342d3862e0b4c9c385e292cb0c5c1aa853d003e43bc4a0d34f270e098235bc3550022008c09e86b70895205e99e88be8ff304a4904443389de10ca39ed0bb12891cc67e68fed2af512ee0e4931887730ee446789110e62126c27d84bb0ff224fc365873d12811fe63988911102e1fe44a8c1c90725205e0e490c48ff3244485484bb0e6256cc4b3896506aa14f429784eb12a218242f781c9263e516c75b44bb8e62244425d872b120e14f429b81c9072618a48f18ece8a2f072498f44bb8e6224444838927097610041fe89371d22248a25dc7310a2e13ac497842d09aa22dc0c0890709ea13b449e86f5124e0efc25d880b102e22143fc89111aaa24dc74889230fb2517423f95bb1135355630b91b308aa48ea28bcd5512221cc424d89070a26145c6ca892f276a10a4212889b126e22dc49191df124d36564888731038a39fa6aac9112b661cc24d0c48309c61e442d08e8121e12506488853d0a6e1b2c316880c8e7b1f644d0417d865e1b1c0be92b887730ee4488890d0e7a250490c81bf218a14bc29e8d630c12241c1aa853721ae18a44b28967263e412c78585ef1f5125064a890d7124d1cf66b189070a7a14dc3958629120a358c0df90c50a5e14f430491e3121e365448a4731921a0ee648883b90e62568c48b473192220ee4482890707fe13641df873d0d8e1cc4363873d07fe136427a86171aaa12240a685071102209c258881306ee25026aac943090a0ffc26c8507104e1fdca4080cf2b3a224a4a1c893121e3554480473d865a1cf41ff84d92682423444980cf0912141c41387f707ce520430b8941a33a240239ec1bd11f90f8e1f392a6877324144888941077242a447e43b9921e14f429b8629122e241c30b8503120e0ffc1aa835707c63b3c7d68fb7020a03fc2158dfd093e0f3c39e83b89283233c488917724da245c4888e8b128649bc4a084d9293149be745894325e24ef28bbc9051d16250c483861522ee3a2c4804ec5890a4a2c3fb8ec4a4db1b2c4065237920a0d744805231862e0d1290cd5a3127d478e30b890ea373185c363872ca3630cb495a519d9d16243a8c5c593232545ee18b8e08a2e3062c999516985960c528b1c1c926ad454e26e9162922714f42a085370a5e244a87dc68b038e3b42873c68b12a542f685987149c4f04a4713496391421a2c453495592aa1a2c4b150bb8d16251a843c1b702a6451a3efc14d0fbd417e1aa80110046110ca3c86b10279412e0df935728b5411682291a4a08f3d147af82691f354116231936723713fa621481bf0c253f6e221930328f13f6628181ca8e271c4c85f91b09bdf0d547f1945d1bdd3f5e24f92c89fa711f4a604fbd8a7a14dca6e862c9d9714dc00c82069d8f0cd469d4ec5904e538274ed27725693a6e30b8e529d2b07244934e93838a49d2703c1b71c0d3a4621189b69d1f126c8cd4e8b884e26da5e3cbc71d913a160398d7a9d031a0c4294e7f86aa0044011844328f21aac09e44338e0210ca4d0d23f134139ee3558da69cef125c22344338a02062c2194e75890e56e26d3c4971b4d39ce0e085169cd714dc00c8e6a9cdf090c91b4e6da4da392a735c2b9040938160de8e0489a313142684e678e024e42731c31b0632183a2fec6030bf939862b185449cb713b428940278b9e009a72bc04b05aa07c2729c37706ba3f6a726cf87079e37b2722c56b2969390e075834c90c709e4a3343e594a629541ae8a58873f0ddc1ae83bf073e46741f247ff8252218a3fec13922a51f5e3eb8355278d116e27a83fd06ee10b426f835d0fba204c22d87ef0fc61ff43ff4e2b8c2e3b3a3ebc4950fad38a619693369c4706f47574e21a31645ea70fc2f71d45387610f8f1a9c33091c7ec82509c17081c8024e0985720d0a703c1531fad381619893708953101c30b84a89c070af42dd86729c031bec7e9440586ee101430b9355246136be1068f509b570534362919f23c610ba6d4cfe90321369e09c844a9b47126c9444da18d5641b26ced57f10e9366e02290fb027d36562f78fbc8fff0e7c03787fe9ac706fc1c94d45893644d421185b921a613ac37484731a89354640988072a312026404921b02e5353e20f87449a9b4da49804d4b89c6458a6a3c32d0d29)) (q (ReplayFast.packedGroup 6 0x305c60884071d850a2e078828b1d5d389e90a851b09321702328cc171822101c3284df3846e4fb23d2c055106e0e6c01587a4825b09a44da812d054937c635990f29403280497d847d0906280a19ece8d067a3d7a5b9cc7316e627626f7c03b23e537762e48f969bb7002c91446e18dc246fa6ecd2e1239115762af855d21dd373e0e58eae9b97562c5ab4bd58d96126c429855d0ddd2f4e8a18174903b159c40e4bcf97a62f3c30b8bd496d32da41978abe8bf318ec2e783cf0bf136ee10b93f89b6f09244358b5688cf0c745d440438862119c22e944f2a96010c1dd4db384ce028481082529b5f1d643df82a09b33010ca274d758a9e08442b9859a9ad319642ea862c98db1b5c5fa445f88ba117a0f1c20f005a057ca1b81e290070f2440149438aee500c8fa8618922f3d6c6e7826f1e65245648a827104ea099c7724915922a36ec1328dca922b09a41398db2922314a4295862a921f11fc89f490d8942026c861490b89820fc2482c9051be63e9c1e68faa920b24147da83cb1bf524161e483cf1bed23f66ed88fd1bb92406644835d194d23f61e48dd8919f31c41ae8c589167174c9ff902b04b122a6184946c804f0164013480397560e5c3ea88032acd009e04f80269127047c09f472dab8231b2299c18b259914be1b592a92b211166169890f084223f44878533122e0b4c1ab835907e21854297890d1286224c48a84db08b2244424390cf246511664878533122e224c48a86f50a5e24344a182d306b20d5c1f980df119e0fc430a80cf136e24049ad8827219a1cb422c8d5f1165224e4a1852f121a243c1aa8905115224449e389b7121624041ae8eb32406070c4498129116522a6297890d05a60d641ab83f301be22a4467494385a60d641ab83f301be233c48780cf0a5e243431a8905081224044a189b702922444a4188b28a5f14bc0e488fc9acb1a2ca8c452f85a60d5c1ac890f083a0fc430a8511122e14bc90a895d0c26244448a890b0d8648cc240868b09c2221444385a1103210f436c858d136648da487c9051aca35a41698d751202243c4858d95883e3f8a6bac2d306aa0d647ef80eb2a79243e4878d75122a17bc297853d0c120d549594d759aea258447e4d659ad20b4c6b284ed248d35966ca890f122a17bc6b482d3083e35926cacd6905a6107c90a4d7b86ba37c26bac9591ad323f448682d306b235d44678d6908365284a3580cf112612240a4920d116535a66ba88cf121a24042428d69122e241426c93609ad32404297853d121e0b4c1ac8357120a258448a86091ad217bc1f883f901e63b326b4c615121e243448294af105a215c20789150bde3c9c6b44d7585a635c606f81bd06624d026b4d0a912213596488890f05a60d5c1ac83f10a6e14bc9e4890528ee17047d789008ee306f43b84ba7805e4ec201bc037174d357e26e920a914f00ec4534d55805250623fcc47d0ff13546247957a9a6b06747ec478389be1e0a681c4832b752eae2a9956c954b09c46db49f189b23f4a4dac2692815259e140904c92cb07047fe45978baa165a4b1c06f1a69257e24195a892bb13b4857495ba8e20b4a4acd47305a502be26580ae92ab0a1ca32495385224e2a2f2c0b30bc914ce86882d288af51a416943c1a06e14cc834407d88ae01f21a9c3530781253624694d292930534a6b494789ee52124a2c4c12a85069624081a492831394908493f880244ca493c18f2005248e2818aa4923f137c4da491981324d32489c4eb2a71241e26e8e9c8343053c0d048df93be04a453a48c19a7a3412453c55925820732450c04928a24d2c95e489f913e4c449ed489f80660f34062489d84e609d46cc488386d213c2318c883113a18c4116822b1ad122764418d651e2a08bc78e48839106227410a82171af522764418d71043a3d42441c213043608646ba486b90d6220c5d5821304363bb2435c89d10d6087c1138f18913b3b54769822d1db5220e10582111b5d205e6be820f1df10ef60ec800b003e02b41de473d8aaa4f82314cdf71f6a09dc78445e396362c4c3458b188977449423b90f6888f0714aab43b9828600940aa888285a723f431483b905a622cc0c08913220a245a1dcd4d106660ee40e18fbc87730ee416986291166111c0c084bb12822574882895e89770ee416986291166111c449848f09760d548538463121a2134415881922121cc225dc5e30976224a2f1c9630bc62134415910924aa242a2f1d0e712b912ee6af84ba8a83079480044bb902e254a223c62907721b4c2a0852f088e458c35a444787721b4c22384bb28ed111e1aa947905a622cc0c086290772241c0088023088e071c2f18959220a256c66790a702864a422f1c8b3120e0ee41698629088e13d421684810bc60ddc39e86c5029e1f843c992b9123e333c4b3473d877218a4459890721f6111a2f1c181128e246466791051291111e1aa94790022008c09f8447113a1cf44a28129039238ba223c35528f2178c22388a100220d54a3c8023027e227c0948e951c5d22861aa94791299178e1bb835528f227c427a83fd114e237c45081c91a063b0421486c505f6178c46088652245237e1aa835d03923ae2453c011004604fc1aa88df0d160d7445381c91c4d237e1fe86d30a7a14bc4ac81c911be18244aa951d2291237e0e484291d8522de240842d09ea) (ReplayFast.packedGroup 6 0x122415f8683114a1784337866b07f6163428388291056168440c895f1a761b74580948f167d22960ec88c50636137415f8ad71149231615f8683025247bc1fd866f0992489c26e86e382520534856806f25e6043a264c1d9057e181419387210d061c0456b889b12c20c8412f84c109aa13bc511838b09921b8c452812912be46648b791ef100e204417d83fb0f1a0d14337832d0c2a23145688e0316a5231686681290d8e45d439948a58d060afc59588d5259e2cfc77686730cd6553c2108615163e3b1459946e3864e18143908683057e18cc61692cf065e3b041fd86731e661b8c227891d1dd91b8e4ab86af18dd18ce0a4895f100e0d1480891b08993181419387210716053434182bf09922acc55088c514ea523c3578abd1e661b142138421152a22dc55644c9864e1814390868309924b3c3198a25089e285a319c7210d064b3c0a682bf114a19bc3398f330c664cec79c83570046230c0ad86e29e733bb43578a70914b0cbc34192cf0d8e122427982bf07f6108428382d3104e40448668fc7229e12cc25c88130e6618541f0866b1dda2aa21c5c96d1382272c15f89870d8e11f421684f30d062f740a792b903020cbc3c887930f1e16843f083fb1b1619cc799838b1e72523c45286ae9e73276c2dc89ce944730d44e186831e722cec511919905f62c0ca478b449e731a0c52d92b90f2216844af8c249e6f137c4874f35a59e2cfa799c66f0afa19ca34ec4ef0dfa1a743914f139e26099478b40398ba600e243cce79084221e41fa4e7986ae39e41694021801e008409f8f069e574c6c0c087910f0a569c6354f27803a512a6e8c4f52a5d241e20489069b87108483248c98d4e23226dfcf5d1bd6099c7a14d378b4e46a2698cd31042e085469b4d319a6208bc6e14d339a6636fc10e8dd09e33041473786729e2b178432d951f0c65245e48b8f0b84ce37b26e4c4cd278646a248bcd6f1e72570c7194269922e09a46e482671bcd37267a0826984ea09a46e44e898bd63a24a6f4f09803600340664eef807a03322f6c96f142e29d42f68a709dcf10c4acf4e898082042a73cc42107e5394621391789c8f3fac0cc4d9f9b3e02a444e4dad83e2395c3e243d588160d741ea4d9f800e36b46cf8e889b6b19ac21394a89b5b001c73c4d9f84ca394244ecd9f113a39441388dac9b3f391c92f8d9e922b24546da444d89de11326a6cd4d21dd2b7e26e8ade9dc317b44b74dcd84ca09c46e64dd39dce3bc26e3c5d50caa41ba6dacdd31b6a09dc7704db59b6a09b46e34ee79e6e09ac6ea4adf95be065a6dec00b26e905be6de8ef104ce3b9a01fc16f007e04f2776c5a321313b962b592d69db708dc88c4ed5808207c2758c29d26fa09cc1388dfa9d3f376c59293149cbb3b341a08f668b8742a419985c3207e1b4439d4e4f86663ac26a0d587068d086e10d8d411cb939262be95928437086c74f820d1c9d086e108821b1c913b4e17e9324874b164c1d24ec1829212244834e65a562399275cc13902e53ace2c594209d3b2e8c2c78b8e9ccb0ab45ac47c5838602340b9474785921a023a1c6c5267a0bec8cf8127085e014c3a187470f8a1eac179ce65106e0bca39cc7070e713a4e20d862c8d6f070c35b49d5838a127404a89d505723a4c0aa81511c32012c9ab814305aa0d3274ac009057207ac70c4d3b866234ea68dc2fb1a3636aa748c40d23a53a2e04c91f69abf033c6af4e7f8e0e0c526e9c9151dde3cd41358dd2929344244a48e6b824a3542717c14111260b7a0c7c26125ba063c2694e2da5ca489244fc277113d177623485dc90d321a43744d53a8f244348364c1b883a4852606cfeb095914ce19b853285a30b44a6c4bad8c6e508a49fc553006a0d82484c99f05f62e0a482c65d0cbe0eea481c54f0452356a47fc757238922ce02a820f00f11d3e29494328dcb087414546518142083c13588b287db1a5c340433b9d863aec1e58db0851700a4a96428581ea039cac3865d01e20a2c160833b050a3aba19dc0f120e2561c076828b1aa62d6a145d5870516157c0788241055e0b349138ba9000e36b473c826b1ca10a2e32e857d05160fb41f786510a0603b49cb80df0dca0cec15c82b3244e1d3c7158e270b8a156c8068c1a8e9f0cec32e857d127e41ec80680708dcb0a2c1f783ed272e1b942be8bfd120a156caaf82af05991b96078907105160fbc32880ed07da4e5c71588ff0afa1974713874f0dca0abc6a98b5c8dcb165c37248ff85162eb431283ef01da38ac328857d08b24f1c60686832132242447f89f11205303614583ef0afa19740768e2b1c4e2eb43128c0c9c4f158412085c4981b11645f3831f21f20b7c96f81db0a892eb614580df06711b963a78c17181a2eb420786288dc71c8439286e30dca566260dc905175924fe2b082410b851946ac3828b07de0fb432e857d01e20cb4076939701be1944601474f920a175490f4651a6ae4854ab5953d0a3254c4276874f120a19423a7caef15d22bcc5758af52ac22bda328cc13137a306c77b8a54851719742be858d0c2a03c4067829d0c5a14ac713828b185e308449f8c14851715f432e862d0a5635a430a828b0ca20b040738241120a305c6088bad080e18a2328c58d019e0a7407682b901ce170c2e28905093e1d3c3284e2b893e0ed2145c57d0cba35a4078828b120a))) (q (q (ReplayFast.packedGroup 6 0x2f63808725099217ec6938d2b031d016e0c282bf12ea016c37f85fb0bc2068c3358427084216344b9897706361c84392868309de1e0c4bc405b93e20d4c30085e7030a13244b089810d8e25d4447896b03b20afc18d81bd12d2053c1978bdd12fa1f5c4bc847d017a016c34b8eed07fe370c4bb4353830a13244ba888f12d60afc0d18427084225cc4bb92f306363b143908b7b0c2a19ac5268ae086930c6c1a641a389920afc337922703460444089830781523bba0d1c31b1161061626481d909120d2418d89f1037a053436e86010bf625841838683034622ec1d98a9d220e47045458a97084206120d1c4c906920c6c4f881bd0dba0c1c34185fb12c218042f3814d071a05141a98a630bce122415f832f0d8e2f740d18aaf00b610241ff8a9109662aa20d1cbdd09b217ec300848903b202f445f910723822a8c2048b2b0dd102f6363832f0bf618042f381d9057e016c1fd8409017a12cc45c9107030b372439184c103061184375418391860fc205ec2d31246441c8e0405b885a136427985070f1e209c41484b70972060c0c29011219a204c3f783d703461ccc1ba835107a202f4067805b0c2a15d41f0835d10a222f43a5435389b21a0c4b081d9057e22b45148a2106a6289488391c11436102480d928514250d4e21686c71156136424484f30d1a0bec9b686872386209c414882b10261fbc40c9109233e36ac6a8857114360d4c21d84b307a20ffc50f438d860e1a0c2779102860f25844f88349037a0c1c1c683b28967109c8909348876728745ee8aa0871b136496743078dba25842f389f1069206f40a6831b091213cc2f6858d07660c1c5128a91153a2af426c84090d8e141c413882920221fbc7e384b3096e204c1c683d0860f0c6c36e85ed0b1a17ec30081d9057e228c21082d30bca441c1a286ef0dd20c1c380891c914713240ec831b0692053436e85ed0b1a0ecc4b08489057e19c44518f8f114a230c230912a9187489c96e83f2914b248c5458a969147132415f8671244e21142fd86a704c24214009800b021e4c04124809c876717ec30081d9084e297c3eb89b7093e441c8e0909906fe549c6cc83b28bdb132436e85fb12c218044f881bd06360d240ec82bf11462294464890f0bda230c37e869f0e46130451a8655253e528c5544a358ce23ec491383ff248a2aa2461c8c31ffe370c55483ff1f1117b65128abd065e17b2487c5fb0c0207643eb85b9136e2b640a28671220e3f5c8dd90852661232654e87d715b229a2452c8a30dba17ec4b0860113e206f418d834903b22a6445288bb153a2a5c6e49107119229a2452c4c90dba17ec3008349029a0c6c0ec88a51246102445c8a911b92441c53388c98d4e23243a387ce914b13642fd89610c0212240ec88a50a0e209c41485a115661f5c546890f117e28d2546c48909e62a3454a842d0d8e204c1ba945504c128d624484d90a0e20a42d08601057e406c4878a3516564a1434b8dc2956713f40ec8a911186243c6e48aaf086213bc0c74a99829a122427983dd05a62a2c49194e1104e40447c78f891dda2894548948715792a2e2798a9d15122a843eb84031515228e4b08349029a0c6c24484f303b20fec2138421114a228c54e8a8915421f5c545c3770d8e531454c8507085a526a451c1d909120d2418d89f10dba0fec2138421114a179433085fb12c206f40a684f329c2209c5458aa306ee228c8088a2126862aca551ca910fae2a32545c7831522468c53348a595522a5c54587d709b23fbc55146dd93e20c6c1a484890992076415f87210d0622c41fd8427084203fc08288a505a62dec524866b0b1a293457086ff0e4a13542778507105220ac2d088190dba2cac6c58b3306ba2c045454b3394d2523c54e4b2b951a2abc80d85bb14692c063c18a91291e299a570c7210ad607642a285a715af49440fa4a4d8a761a7c9289300949317844b087210ad609840058f1503e922c626481d9057e19bc3398f330bc2489c96f9085021e50f45bd81451162290e34e854493e30c6c8a048a58912290c522936b13e220ac52488190fae29321a4c31b06911a060fa937686930d242fd860103b20afc38086810842198416985e5114a441c1a286ef0dd20c1c48ec71d08bd22961a485fb0d02109c21085e51146122426e83fb0a0e20ac8848819105216844138e0509920afc4529011091213cc1a2832d04c20c1498d800b003604fc170868312be2c7c68d8b3e914b0d3413088cb028a002ca6f937691471c0426484ef2916247413046819c0a0d2426481d9057e1a0427787d722061a0c45188a5267a2b824abc5a70a89228e2fd84c9057e232c277948b08621c04371c2610016063ca6f8cfa8d03381426483490bf60afc4ab8681068a0984005801b015a04fc08881450dc62c044518afc8dc7098405680b3060a381426e82e10d061c7435386e3017e2b5c0948f348dc71b8c5954ad799ee33d445448a3817e228a340c8cb06910b9638082c90d3e0b943404957857e22968d68344869313240ec82bf114a252c18d88d50e4213043418633069219bc79985e1244e39e43578261210a002c4ab434986361c841fd8ec1065a399c1a4902d01fe2ab65bd814492af4c045bd8bbe914b22944a5c4ef11a9247600580b11bb6117c8e348d58636252a452c8a5118b0c6c39048a589ba) (ReplayFast.packedGroup 6 0x17bc1df957f0fda21d43874249891a01cc8c542118c4224a20fbc04703ed07e66c38f0504523e5a0f5cded1f3609bc7a240bd87ae21aa059c3cd11f9020e784928280b700ec18d8d38807700ec15f805b064e181414b80cb0e42134497f870106420c4c277900905a2545c07f8e0280770c6c15f80b3010600ec023811d135e07d41a680ff01ee02f208ed4df26021c8205ec047057e19c4066824f002647a201dc2bf017a00ec77540bd857e016c0598083017a04749cd803b0c6a07ac6ac81f91dae084407f8e4a84230afca13867083f308bc824883682b741249fc403b80b60afc0598083017a047477186012736056c132803b0712493c79d839507323cf407d8d6e807702cc04180bd023a056c13282bf00b64e6c31a803b084e19c410882230a9e35d441e903527f238440718d6f005a07ca01dc0b3057e016c04180bd023a4e6c0ad822304ca153c77186010c6a493c79d803b03f219c4a138f1303e635d46b7883d01c640d49fc8e1083f303fc738415b857e020c0b382bf00b602cc04180bd023a07ac6b9802d2736056c2a78ee30c0218d433881f903e60846a138f12840f002400980cc83f30e241cd8399249e3d820f9c0550ae64cba0f5c2bf01ee0d320adc2bf042208a4789941f1ae5047615f8b5702b607ac7b2821104523c6c08e8d7683d70afc11182210416364408e8f2c82b70afc7868ef1045e085c6b08edf023b03ec03191e90ce102f605982bf017a0d32041c0b300b60afc0419305057e0d346db80bd284e2d5c3388105071a3c346b0822f1de102f6124825100c647a4a0d408380b60474816808309a2056a041c2bf069a0afc08e856b010607e4020871d239e4c0c34181d500b606f405e87d703d626e46b98e3502be3d3a0f5c13b00e102f65278bef15ca18cc4dc4083823a15ac81680bd03aa02cc02d82bf03d61ac434f834d028a09a42fd871b03e6093c07580830626133c73c905683e73b2c2a281ff0243415c189411d817a0afc0598721023a013c95e8427013224d4a9a810e823b1c8402d81212a160b3c025948b027e04740adc7010625048605e930d0e42075405982bf089a0d3437481c9037a12940f98ecb024200240ff83e129bd048602d82bf23d2081c338858908421c0488184bd097e13141c383130242056a0f9c2bf069a1c8405e81d50166093c075808f29be0b840f9833d86b239e20f9c2bf069a03ac02d82c70e92440c26084c5016902f63d889af03ea002410082bf01661ec44d781f50082405c05e863116ad02f615f805b027637547aa8d731e2e3d641cc86e4816702f419e81d525be016c0f980b326060b3c3908e210caa169c0c291a90e460f462628312816707cc19e81d525be016c0599447008e4e342d380cd014e0f4439083e185c20b243e743d183aa46a4ae440b3857e02cc02d838b82763d7a0f9c2bf067a02cca1e92df00b607e496b804b122e3d7a09dcf0b1e8902ce15f833d069a06f40ea92df06e20514277869d068a0cb4448813b03e602cc2d387cf0e4904ee0ea92df20ce217409d91a90b4e07d219ec05b057e0f449828371069a0d140de8145065a2244277869d07ae2d5c1c580eb28720cf431a82ab0f72408470b8f4520e626d412b8f310caa3cba1ebc3d7071a50e41f08f5304163c7a1f0c20d1c390f5e77c8ef10456084c6b094391dbd0f4602d82bf069a4e3407b82e5028a13bc34e838b16ae0ece1c68ef91de208ac6b0438d871a35f410f8d76871b08945e8438ba5be169c12381d70f9e49321a9c0d30eda1efa17ac51f0c310b967a295331ebd06161ab835907e20b4a05ec2bf017a059e07f834c817b0afc1a682bf0cc2016c134894b028902ce0ea8d3703e5016e02d80b313e20c6c0e481bd0e42258446a84ef144502ce4f882bf0392016c26480b3086213bca4580bc81670afc18d8345037a17ec2648261003602b400588cb065a0724300818500b607640a2813f06a602cc33085a7021e151433e82e5160629b44eb8c5d017e3caa059c5fb09920afc18d834504c2002ca278353261a006c09f8145060a06f400980b3015a0cb40e489610c02179c02d81d9071607e417086830d4e1a7c61a8a0110f2059c127806f020a19c430a83b3071a0bd21d9c9ff13ee280c4fe87f313e50bd636384f7029a05a43bb87512022433439984b9096246bc40a8b3506ee2c820b3ca01068a0cb40fd88450ce20fec1d986c7071a053417a87cb20fa1e5c0b38a5b02524ae459d43b393fe25ec4fb8d8f13e50e3617d8ce3156e18cc5a2438b9c32092408288450ce10d4e15f831b119613240a285fb04c2002c300868083470b1c829418586ae0d641698421030502f646a85fb0e020c6c46586e31781016e18d84c9057e02f427781a30e42016c0c283530cd64b7c1a6814501fe2dec3d88a4d0b761aea1a9c5e106a5061626482bf0cde489c842810f02223c64556405b83461c8405e84c10992076415f805b0cde3ccc2f092271cf21aba02dc9610a0602f427781a3291e2804390868300b613740c284c9057e0fec2109141028a041407f850716f620ac5248819139619ac363925b138d0d4e4b08e0503461c8405e84ef030a07641c541a3899202f42779141028a180415f88cb03460d4c0fc937686a7068c05e871d0bf613bc26482bf068a0984182801b28bd068e2fd84c924a1)) (q (ReplayFast.packedGroup 6 0x50454ec1291c792a66a458248951707941948a8a952b0c74a844a91812e4882546c2d301be0cf44ad48158dea328a1f3c61707cd1fee3f9923f0ff6205406f86d104be18b24bbc4e312ed226e094889a951738bcab24a7d89021a2c2204a69828238e252cc5770c3129367ca8b06928b133c4a24a498d524eba51ac5491759200e0178802913f027c44f48c19cae2302512c63d1fa924fe10e91aa8fdb1c1c3f64903805a240a3a3c3cf127d1c2638487469447138c6814a21805e2eaa30fc54f1549186e01d8a7c898f01248f040af898e02ba22ac61f0c36188c169854480fb115403e4731891e1cc21e1c6cd0785287e1aa8d2e928b132c4a247c183ae1f0250dd3170e41077603781dc93ff0ff489e44c98b2213224fed0610775250e1ef894293e7475c7ed49f18376427a4e0c4eb0ae126de8f689af82a606dc86a8bd292af0cdc383818b1f96115c18e88150a66097412f82c705921d247e5824f0b66255a4c0c3291fa22daa4bec0df2a4925ee27593b492ef139c60943d98bea02fc8ab930f096e0f624a3c6ab22e6251a2aec55d0dd125ae0dd90c69297125435595a0928f1aac09c8e7b24d24eb4374492787fe249c994493586d2112a1f6c43307d916a60df935687db1c040c5831f11e21404277818b0862444c9e3804d0d4a12541f6927d257a40ccab491070b521512494c4092035249e931850a9247085479247338b761ccc376491d87e60b4a1b3c3670895226e271889a835b11940d6439f88fe0ff41cf491b8c2e26aa2c5c58b05bd245e0c08bc8921f441c9fa48e98d9a1b242fe48d588fa5242452c31d1149232613b8da4917f116401247338d9a0ac439948bd981a064245dc0df2b3922e69438aea91630cb48b348ad811e3862455c155010205ea1f6c7010d920b241f648a583ca515c2c5d17d05b901b623c858b00d9228e37590590ddd226e85084ac88834b5422048918d8e13dc95c814f201521e623184772b291a7e34f90f88ef70ddc1fe877a90c304d4acd485d8aca0eda2bac57501e21fca428ce251d4a10ec7564815863a0e423fdc3371fb91fce91f833708ee48aa3f6c33703160c523e7ce591d0e08746a141f7852a07dc14b46a3a1824aba29dd3c109da1a8c38f45358a6a14ea3c7c49b24f514ee29d862c8eef3a0438c471b8d4e214a371c32d2b691aee44d83708d271b1c349468d855e093a343c1bf0ae9114618e909c849300ec600417f849201cc43087ea807729640bf86bb00750cee11791a082ff1a1c02d817f18261a3427386d30302114419d468d807605fc34386dd0e351a1e01d86bb02fe00ec34686e312c20c6c0e1871b28de1a1a371c1b915de258438d85a78386169a346c03b02fe304c5f781b915de139c3468c2d21521b8a3bac1c72aad1cce2dd81e5297d169e251948f08a64ac48d1874f2aea1ccc53f417f807605fc2d345b18bde0e322d3c5a7007606e42d840a5814a044a2eec5f31771169e01d85a70bba1c1c1998c6b29fa533426283190e6e534436792911b7a36e480a8e7e8bbb333c61245a7838e30920d7c1350f89069e0e192b082ff4e04612403b94b205fc0d3803b03160cc40e0891b035d00ee0d3803b034e169c15f87cf0b6330ac3bb8aee8b4f07240bf43118c0616c433941a782fe0c440e083311f9e11948b8851b01ea069a188c17f062213b44b081c90eea169a188c31113810cee2ee8c28862305fc19d831103924c7c3c78b1e867705fc18883890392304c19d8db125263aec2d3841f242a3b0c1ca83c925ed169e3178ecf185a169c60f433b8712072460980b7017e1fb420f8ec306760f34aae47ed8c5e3b3c5e783c786323aba188c17f039242a4199870729fa429ca6884c508c61b4428d841f1ff20c4418b83c68f9f0ccc1a545a78c2e309a2c4c6cb278249aa1e3d56318dd05fe52c89c102fe3814612817f12c20f1a234c10901fa37da0bfcbef138230ac6098c25074220a40f7831702fe0cc4ad78bb082ff27040bf8c25078f162461641efa17e1e14ad6417f984a42a40bf8c6f18e254fc99e417f89e230948548707066613fc1d0882b22122064414878518260c5c18585a725d6429ca6894b108d2188c49382d3078e1ce4269817f2ab630a40388b5f233e10bc15a81ef26f1169e6128707066642a439583a11056206441487851826139c2d381812ab630a40388c272156467c5af858d26c51f2e26084cd0e451e5e37486c90d791e3e66290c919850e1e36383868eef06048828c2c8e973d7c19f8f7e8e67025ca3e471b98522f74616470fa6ee1bfe46582e48dc70c5c19981c30dba38246148c2721562d7a36ec33310911aee0dc8aee8d1b13740c08451865e114437a8c2a8d0f128c0e18d071a120d3475182b90f6201ac72a8e69041a2dba340c323299d0f9e20383e687f30fe423a922a8bdb1b1417d94ba8bbb42a461645a7874220ac40c84dd062e122459e8b4121522cfc362933d05f642ac8cf8683158e163415c92c68b130c3457741b5836a0e422bac7fb224915c6383857087c312c41f045718316140419b923f0bba3f72268c4ed0a31132674e8ba4896712cc5d185f3172912f67c98eff04ee3792259c5f50be22e2466c44af8916251a252cc6318b223a463443e1895e49221ebc1370f890e3637a90bd21950e1e92484af24950c8630b86f509ca) (q (ReplayFast.packedGroup 6 0x18d413182b70622043c3d78f8707961054063875f10011ebe24c926706e60a6c96185110832371c5e2425584aa361c42e87ae912f0a0c52a83c91f351ebe3048429112d09563d78f5f0c1210a47c88fe3088e09546f692931f0e0e5c544897307923e6c2d98d9b1c7a057c7b845b388523e441cb863504c60a0c1488f451e0a0884a4a8051000a01549eb8f2523d23e7212ac60908523e447f18b0504aa2a241cd83971f2e3e1c2d9836a8f5f182421487af1b0e03e444bc9f11bd91ebe30482bd08522c1444b8dec8c1318243d794fb263e109427581c901ee3e446f683ad875a29e23d7c6090f5e37b442ec0f71d5d1ebe30487af1ebe2174082935724362c0242ecf9104aa2cfc54d8f9b0c9219047cb8b3d1f3918263d78f5f1b0e2ccc1c4849929f64c7c2128e5b0986131427581c51f2227cc131860901ca032c70b8fe5294a014c1bf838110ba3d1418990dd0072224c3d98f9d1c7a1d5c8f4802b1246217a42ec2831ff23e6c7ce864707be2a9a304cf911b0e3d7c6f68029167e3e6c304896b04be0a4a304c609243e217259fc3cd0c8e2a6a599cd87166637b43d78f5f167e2d0607f8eae967f3f8c7c892931f0e0e5c54786490c82191c7cb8f9d1f362cf62ad857d2a621754a46860896671ebc05b8b3313e613b438087230e4a0dc42b1901f07152cee05080c11b661d72599c9f1016e1ebc59980f326ae295457f954b16012cce3d7810b039229424f8c25514a91ebe3d78103020e4d5c98f851909da25ec4f847af9b0e1ebca7d931f084a13b407880fd1f2227cc70b8fe51bda014c52a83cd1f3609f4a768f451ad200e47ce47af8f5e27cc27687010e460dc49da87250ac6518c7a28b331e0a09ac6f680fd02021462599c74f1b0e40949818e271ee238f47cb815f29ea25ca3d7cd8704c62ccc6f680fd0202039c065827b051a4d5c7c88e1706da3d147cd8f87014628843d7942a96670abc6c3935d160b1d1412a8a8912ea01cc51843ad875a0f2c7cd8d991f0d2c061f28f8695ff02dc7cd829b079e2a8a1d6c3cd079e3e441d68f8695c30f3452a4ad9844a3dc24ecc6511e4909567f189d91f21094e81a902121ba094c12a8e17000a14842e981fd1f3a4fb47924aad9196254c1724aa3a04a3e1a2bdce1704ae3c9202ec57b00ba07f222dc47f08b527661e683cb13b12a7e9ef8e16953b0fac7fc4a83841e2d5a53ed4f51f2d29de65d8cbf081633324fcca830d16186a4f9c60f0e263e6a4f8ca79150a2a0430d8a770bde0d744eccf9b2a963e1a4ebc4e52485267658785ef163525ee0e48eae8e271c4c5258a9b0bea2ae2389c71306e217cc54f47138be24b122eec71319ca177466a496b8c1e098c9d485671e8a4f240508f9d0182409ca0447138e262f5c2f78bca85ab0b5c16a93b692cb139c2748c9692b332cc03f8b1a919f50bc58748c9893a27c244bc0fd1d5d0c3e09e8b25061d22561388e4a8feb3aac4648e4a878f375c77a82771edd022e1e3808b0d7e2a8c8b18bf0878f1afc045815d078e311c0e38141153a31120e3c26313e612442758fe326ae10a407f8109038d1c4e2f885f519a51afe35f831b17cd1afe1e3871301162fc4131832b007604a40ae86be8e270f1c5f8826322c60caa35fc141039238c2045c08b17e1129676a81f1009605ca0e3c26315b1070629695b68117275c1e389591602022c0e081c70e26431c01d85170eea353c40486bf094a31d235fc2630c1e1afc62f8c550bea4aca389c1c7093a060413190db007625dc28b87750c1e1c4c5de87f518f2318c62c80bf119e102c95d8c69083e37d49498fa48feb1bd453e915718c11c4e63a8a7d18e507060c089dd0dea455c4e8408b81164e044b289888117098c04590db0076138c0e08bbd03722c2457e86c70dea02fc3fa8d4f15fd07060dc87751609022e131896b0116254430781c91d9a2b8450485f513f1022e01d84e304c607044bd89dd112a276c44b898913a227645de86f50d861a2c2408aad017e558438987f5065a273c2c6859113a64cd4890808b13392b862f885f313f525ee01d931913ba276c4e889cf128220be4178d64838307044c4496b892213ac739898692b3275c4ac897b12d642944e6497ba19231324b5cae1137525661e3897b137642944b58afb04c60cac24d87d912b2183c59a8c41017e2ccc6f34b35966a17c42f98c96966b32bc2fa8c9292d725ac573497b878e25ec4dd4b03990a0d74649497ba32a25ec131832b176e1ae45818eac96673c9c7848083135d2c0e0dd8afa95b32dec9829569203d275e1e38c3504c6302c4ef9381038e275c863803b18fa319428b87750bea316c404860f2565275e9c08c7d15b231ea1e3c4f917ce0f1c5f8916306322a8a1e3c4f916060c641e389d716570acc58fc1c306992c0e1e38c0296034e044dc4aef865e48ba570cff118950f1e5f383c7137129f637a86c314fa120434581250e2656f45b64ad9a2c6145c3ba8c650076316cab08c76878f0dc40e383c6954705745514ac7980a185c5ff48ad8012079c4564abd86620c64ad74aa3954600ea55bd16300752ace86691b8864310041904387891a1bd430b8377070d0f86361861715660ddc1f04ab38d8613dc2c7840506ee4a82557ccad0bde3252556c4e921692aa62f789e28dab067436a4aa5825244b405f87789547) (ReplayFast.packedGroup 6 0x3066f6834f0cc24ea47a2838b014203043ae9021279650242e68f9d0afa3a4a2a6cd871ebe1bfc6f68029069e077c2b390251f0e15ec7cb94f50a9a23b43b0874d177e3e7431f86088e9b098c14080c101423d122bdcded069e00dc2818661275210ac7a2838b014203043ae902128123e747fa83eb041208dc2bd46ff83be3d7c6c3834f270a0a4402385eb12a63d149c692171c2e1bfc5a08f910e9a0edc450926706fe290c2ea85d70ce2419ca754a438ace0754521861092d729141ff8a468e9b43ac11b8f9d1e4a19042e983df14b11bfe6c38b4112d63e420efcf5f1b0e3c14110874d0712077c6f69377000a1e849f541df9b0e1d347af834f0dfe0e247828221005a077c3d08759167d1d366c3874d1f222d7c9bb8ded1ebe3c141108037175a2a24002840d17552eb6110802d006e102420780c70ec62eae3df82aa96bf1d347c88d8712d70c44529474d806e140c1a7874d26ee37b46c38f5f1e0a08840168b5f03bd1d366c38f5f1e0a088419e80e91f0e385c029874d1f2e53d45d6826329291d36029833d1f0e3d7c78282210cc22eac215826305060f740e68f450f36028ca18434f869e3e6c6f6874d12d52f5e0788eae8e9b4d743a64bd3879e3e1c5e8c3ab20492dae1188f7095c308647b8474d869e37b47cd874d12d72b847c8474d8e9a1dfc6c347658cb61d923a6c3fb069e37b47cd8f5f04ea2dac3a6838912d63e1c1d58f97045e2cce4018b331c2d1d361a78ded1f361d345514b6b9bda00a47cd8f5f04ea3c1411093db16bf1e843b1905b1c2e200e0798eae869f3e6c5af810101ce03e47c88e171b0e200c9c2828712aa3d147cb85490c860e6c1a78f250466405c7c383b707922a22401cd871e0a04ac131826d1e8a02a480a80cd1f3a01244018f8696bf21747af8f9b1b0e2d7c9c28f4516823e443238b6b1f2e08bc096825496d73d7c6c38b6b179f08ac7b84b6b9f363d7c6c38b5f270a3d148238b411f22191c0968e17179e37cc792805516d60a941c487bd0f721d5c8108079000650aa5e7cf9b1ebe3e44323866f14b92d7e6c38f5f1f363c14016822104e61cf43d0875916822d7c1c48b3e979719240ad4bc5a812000c6ad4bc18baa19c25d8cd871f0e53d45d84bbf8cae495a5d8c02f0a9a217c9959406975b3c142a78d8700a63d7c110802d1f0e53d442f94950eb60b944109407210a3e725d5cf051ebe156c33084c70c1a495c7c385db1f3a15647a282e5285a4c1a5d2c22d1ee1229e1e488a696df190c7c84b6ba04a0c447c3802f279e288252ccd8923ea29625afcf9106222cfe42f8254967718dca02412b9e0a361c59d8f8715b2361c016873d0f421e8c3ac8821167e157c2b48f971f3e04ac7b84b3f9b0e493c1c4807900a62cf60738e1696773c146c3839707922b644534259854a1ef43dc88412042096428f85210b350016014876300092cce014905b2a6e217a459cded1b0e15941c488b3160b3c146c3826304d60b347a28f9d0bb64f7ca3190771c2e18d47cb81f90a9e15bc8ea932b0b3522ce6f683ad1e0a00a406087610f3e1d5c4818f97160a385c83888b31e492c167828ded15b24752002c7590182001403c49f19bda3e444f88263071650f49d48f970ce216cc913809f1c2d27c61e5803513e2031c28f854d0eba3e5c810867d27963d12580c5670512519a54fc61f15371e843b1905b13e703bc70b49f1806a0f2c96580c691db08bc4208757280e01e442f8f9d00aa385c87f8f248b4b0e244b58f9b0ace075401a835b1f220edc1e580c70ec21d743ea902106c2147c2ab8f9f27963d142ed93a9050218442d285bd11da1abc8dd496b806a09d41e787472032031a491c289075a0d6c1c48f91076e225c33182412b0a155ca7294ab0d4e3e7a44bc3cb27c91e9601a80390f4a1d843ae87d52042225c7cb854d072a0d8244bc6550cfa3e747a280a12811200678281cd043f087c7b847af814200d43d285b30eba3e5c810876528123e723d2c039018d1dfe0828eae8ecb15f4121877e8e9b3e4401480370a0609d42a983cf018e1d843ae87650faa1d9c3a686890bf23e5c7ce865b08560f741f58e1700a6027c0694609845e4f747a285db07321534a03883f10861e743ac861f23aa3c1470b828120d116ce1ca83cb0a9a4f9220ac26312050eb6050809f153e3d121b9d35d1f2108e67c88f9b0ce60f2411c433d8aca493a188c39b072e3e5c11cc2391f0d095670b80e51d5d07de0818eae80730f341e58f9b2b9e3e1a01bca5b0c1218d421484471fc63e4412a931f075a03f407b80e51ebe361c70b805303ee081c6cd8e3d006e3d1401c8f9d23d23c9410a87a5025a3e5c32a8f9a806f095498f83ad01ee361c30484291fc6111c0fb8d9b1c7a00ac0728e1701fa3d7c1c480a9270a0334782804904423e1c42f80370ea907de12a931f075a0394304833d01ee361c07e8f5f29f6130c26288f1093210a47c88fe30622032c0648373294a3e1c98683b706fe418444b85b31fee0b1c0fb43ad84aa4c7c0e4860908523e447f18ded075a37b430484291b0e00a420a87af1ebe043c4008f4502762cea400c0ad26911ebe12a931f0c1210a47c88fe3057a03c470b8fe514aa0f341e58f9b1f0e196433192671f3a07e41ef8a32882b37b46c3802904aa53ec2609511071218242148f911fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192001c6351ebe3e6c0018f970ce615cc10b820f01f637b413a80ef205e385a107cf5f00063e5c10b8f9b0a9218d46c388472a9e40947c394f5041d0b461688f7105d63da2423cd871f3615247af874b9e0a09cc1e4c02d23e5000e7af8f9b0e961d840018d870f4215f432d95531f223e1c1e480c71c2e390c32d8f911f3615f4aa98f8707922de23d0cf9b1ebe1d8431a866f1f3a55cc4f940038ec22d5c31a80550de23e7415587bd0f721e7c3ab90210e7a3c143ae83890b4a01e46f6800304fe50ac7a2476184c609d41398ded288e3c123a5c1df1ebd0a1e02094d8841f00bc0f941f7a06220da019c20f1f363c946f6884703ee22cc0198f0516b60acc5ab82870e9617c45b3474b9bda00141598b57017e2e4a019c27700664f6c5ab87a105661d645c08b7f0e96361c07681071c2e227c7c8474b80aa01e4207837283ef211c1078ded1e4a3e6c45981f70e962e044318d870ec2041c5b78f968e973c9414e8eaf0e960bb47b8486380522e045bf8b8310c623b43a987550ebe1f4c3a38f87202e098c13c8f450142095c0628e17081a03d47c841f79166211c1078ded1e4a3e6c782827727b62d5c3d0875905662e0c43181f711db01548e2486387122f346ee48479e4a2b840fbc1f71b0d1d862b0950d0ec217244318f911f3a0ebc7a28639108e3e1a459c005041e37b415b82bf296d1ec6a33943d0ad61ba22c2d2dd0c5e420c9138584850f1c8435387b0841f22cc107854d04f63e6c7ce80e70202385c7c892dd07be18e41fa8c22841f22cc073810101f23e6c7928f451c2e3e446c3820f05660a1c7828955202e3e5c2a4821d0c8653d408c428784da2a0a107cf2501f2361c7cd820f1e0a0a1ca748ba90e422cd2107c20f16b522ce459854d04f63e740738101057e385c7c892dd07be0fd45ff48b3916625547cb80f9057e361c5b58b5a916722cc15a8f9b1e8a3c141368dca91673e6c7a28f0504da225e15b8ba890bb158482045df8afa18bc31589110bbe488c82045858b0a0fca427c33f1cd920fe41f8f83073635fa41fc395072e360a3d3c7a71f251e8e3d18f8a90031d5c427420184060804294800903e91ece70a8d9304ee38323d7c2010406004ca2647a79dfe09b479f47a59f163bf413b8de28f473cf41368efc8eff075448747658026002c04e45838afa160c3774763a88e07c40fa86a90dd106ae27f82471c3206ac82147618ac240fa3aec57d0ac2171a3a6c587297d1bfe2e789428de340c46c446898d12360c1158f6c8d1308bc1168d788cfb000c069465187120dba304c0e5069901ee02a893f073620fc42187d30eb21a2403d82eb1f0e38f47b482cf23ad16ce13c85e115ad16961c488fe8a9b17842a641d183a21e9c57093fe8af7014c06945518476510a2a6c27b25e50ec68388e1720e61ecc3cf8ad90e790d3e0758eae854b09fc842425987621d920efc2131ee1031e323902f054a40ec9e8403987ba18b201bc6791b1228d42a985511e4a3e5c7c38f9f0b0208dc02783ab2a025364355928c800b00dc0fb8004806f00141a780370ace010401c80c7013207d2063c0370a9a077c1a78039071237b47af80c71f2e3e44324826305023d140508ba504b100e62a68ded03be3e440638f97006e001481280391f0e0e54544454d83be031c01b8005069e254c04c854c83bf1dfc00240c7806e00141a7867d287a4eb47a2826305223e1c6f680c71f2227c41c487a50f5d031e1a78037000a50f41488ded275a3e1c01a83b10af500de7af8005069e3c1401b8f9103be37b49bb8033018e3e1c9d695cf1f2e0e24324861f04464d143d087a31f3a1d8c410905b1aea385c0cd8f24818f3c1401983cb018e1d843cf88008a9b3e447cb8005069e573c7c3839514a5077e42e8004806f3c147af800501f637b49bb8033006e0ec454f8f96806f3c14002834f01f637b401993771ebe573c7c38a9b100100161a78d87000a00dc14480c11bda077c7c8854d0712248c7c39017048208cc7cb86e51e490c46933906723ad03062b38289059a3e749c2895312aa04047a280e7041208cc7cb8f910ba6385c792863d128500de0028d87069e3c140ef8f91006e37b41d680c11f2e0c441c488b31f0e156444b40c19b0e077c7c880371bda00141a783ad1e0a0e6c2d980c11f0e159458243118cc6156c74b94631e4a3d143288f9d21d60abc7fa403783be3e446c38f05005a00141a7828d01ce385c0298311071200dc7cb81f9076e01e402485650ea60334166881f01523e745128f44806f385c7c8834f006e198c8758f9d1fc20f7c54b840d154d0c461a7800503be3e446c3803706222a242068a8f0cc60af40fc8a2e83bf4d7400240c1805a504448140059b0e0d3c01b8f5f03be1bfc6f680c11f2215342d28f97076e08bc324835524ce124c86183bb06fe0014521896b0bb604ea002c54d0712098c0028baa8b4b1bfc060834f1ebe043c30485a503c204ea2d2c0c11f223d7c1a7860921d63e743208d8703be1bfc6f6854d0b4a292c4958f868c13361c0ef86ff1bda03047c8854d1ebe00a41a7856703aa098c140874d0b4a3d143ae8f87014240841aa926728123e7432a857d27921a747e8454da04a3e1c1e58397151103066c38f5f0dfe37b401481df069e15341c480c11f2e08bc21393a907162cca2e6c6f11c79) (ReplayFast.packedGroup 6 0x3d7a0b0c2a30f7a1ee43cf90211789047e104811b847a04661e48d8681a31ef43cf930680cb01947a28f5f208e01ec7cb80d10546094c3dc40d1974a3d7a03dd44300050196001805900ca0afc03d8b6305663dc45f28f970462361ca3387b10ad656245ef407b9f363d1415f826304de37b44aa804729d21d8c7b89589186d01967cd8f4500063c1413680651ebe0a545ab82210446361ca1c8f9680cb01647a28f051f3609b4001806500ba2d8a032c2b516ae01767b88225044e019202cc00300b2082402e8233208e2ea40d48255052d017602c8f9b1e8a3c141368ba9055e0a5202ccf451f36000c02c8f5f208e01749f68e17283a26d202ec059208e2ea414b8f711ebe000c02e8b81045a08ac032cf97240e361a02ecb410cdd0166001942700b23d146028f9b00ba37b4137889680bb2554080866880b33d147cd8f0504da2ea414a82991ee20adc5c0822501f2361a015c6891eb23d3c1188d72804714a429594410409000e00182091f363c94011802b1ebe01ec08c8ded04ea01647cb864527a6385c721811e80b33e6c7af8ded04ea082402c8e1700ba090c6c3834500ca3e742be8333210618d42de865b05563e4481287bd1f0e1f541cb874680bb3e6c7af8ded04ea3c1414d93db244e1e747ce87bb0c760a8a02cc275039e00146928d290412016404f82a10f7a1ee43cf87410eae1d9c9ed940100ba034478285250af206040a782431b0e3dc40148d5505d61cfc0b0815f02361f7208ccf251f3604641048f251ebe3e5c322815b1c2e038c127411981523d7c7cd8209023218ec3238f9d1f22178409682a51ebe131c7c385991e0904b6131826082333d7c09686091c2d01ee0158f5f1f36000c1048f45208e174403d8ded01424f5203dc02b0046000c104834d0352039470b402b80460ae400140239e4a3e6c001820900463e5c0158f5f0c8a01ec6f6827529262ea470b829b03ca047c08c8c48823f07dc6c3407b80463e5c7cd802b1ebe19147928003041201ec071815b1c2d0466077867280f7008c015824f000500ae7cd8003005637b403d823f023101ee0158ded1e4a008c7cb8f9b0006047c03d8f971f3607a6321837280f73dc46c38005041207a47a28279175202fc03d837283d309bc5d482b11809047e0158ded1f36000c08cc2591e0900ae0118f9b000603e47cb85491e4a08240738e1700560464321834e823315cc08c859b1e8a20f42a6903528063e72015cd8707360d3a011cf9b0006082401185bb0b5616fc0158f5f023e18ec3238f9d1f2207a46f6827517520a6c14b8243153a361c70b802905421eec3af8aff175d07a67cd802b1ebe047c3238f910c763e7400182090dfe0a9411c81a99ebe3e6c7a290470ba24fba08fc003004616ec60240239f36000c104802b1ebe15b46f6827500461ef4150402380563d7c7928f9b0ada37b413a800304122ea414d82431b0e01947ce857d005201547b8950303ce07940f487570b4a01d4802815d02be196c7578e3d03962c9409e810f0352008c08f94588adb00ac7af8f9b000608242b686350c76191c7ce8f910afa131c7c386ff0486361c8028389047200bc2a9885f0eaa1d643e987bf06c217cc15046ff898e3e1c7af8f9b0006082478282730b33212c0e6456d9ebe3c947cd8255025b08242b68f050486361c0968f4505521ef43a08d89054a3e722b6c2730aaa0a8c3de879f27c207346c393ad1f0d00ae7cd800304823c1401583af9bda096613b915e80573c94001825901ce090478282451b0e3e6c1048e1700563d142a68f9d0c720d3e0808f90805709b40154259967a000c7928f9b04123014333865d1f221bfc7ce4257a0923622107c257209d031e2428906806700b4a1b873c8057095c3cd873c800700cc792800300563e5c063820f1ebe3e6c3229493069e385a107c0331e4a000c0158f97018e3d7c7cd820f0082098c823827503ea2f846f6420f9ebe085c7cd86451e0a09cc5ab829b05461ef407187411b76385a063cf5f042e3e6c32288e71702238c2a48d87018e083c5ab80651f3a09646f6829700521784a4981f31c2e0e6ca7a8f910ada47f4168d139214d096610b8b5700aa3e6c32288e50a9215cc0e7804704fe0b447a287211f3e17443db8ba310765742107cf5f1f36098c823827503bf37b45f09444818f361c7cd85491ebe19143a5402b80663c940018f5f1f36077c0158d87018e2d8c323863b1f2209647ce40c78056361c7cd8f5f0ec2000c0ef8b571e0a0a6c06380fb1f21031e3b086471732031c1c483af114e3e1a063c647171a038c20480c71c2d00ae00180051ebe077c7cd8761041e00ac7c880651f3a21741c483ab1f0e16646f688ed279a1d1a2ccc02b1f221d840ef8b5704fe3d142e893ef047303a470b402b80aa077c3b0864717321bc41558f9d0f7a21743ab85a5071201e4000802b1b520e82107cf9b1ebe1d840ef8f0510961cf2032c63b0de1000e7af8f9b0c6a000c36980651f2e19cc2b98549042e447c2cc8e17107a40d407788371b0d01967af8f9b0b721d840ef8b5700ca361c3d0865b1f22083ca81829b1bda0a5c0208e6f079a031c70b805f015a02740918d3911c2450a107cf911ebe3e6c0718e170472031a032c5b903be1d8431a86f11f3a196c7c882ab0f7a1e7c3ea873d14422a8c782406180c2)) (q (ReplayFast.packedGroup 6 0xf7421541cd84de00dc6c38f2500060a949ef8f45039a3e742e980e71bda0eb40e841cd8006156c6c3938f0546371c57083eb039a0d5414288dd10450a96001855b04de3c946c38e17054a3e749ae8f9115c20f7c02a800327fe1eac3b680d301460ab6a318f44854b000c2ad826f05660b32151c57d1ad109be01b8f251b0e000c7af821504de0a8c7ce85771b1208c43d68f9110420ab47cb863f0de20a942a3856529ea501a156cf5f042a0154001855b03fa0a9607480c5818a000a151cf25006e09bc6c38f5f00060a8c7cb857300b2085402a81fda0a207f202cc263244e0b9402c813a85473d7c10a80550006156c7fa838904aa36bc13dc003238a01e46f6802d12a63c12137cd871ebe08540018e1704f63e5c2ad826f1f3a362411887ab206a3e443ac87b904720a842e2827f84c61d3a062c38b018a4dda13dcf5f1b0e08540018dbb0f5640d43ac87b905422ab413cc2631b0e37b49bb91d5202e53d2137c0030baa385c7af8d870ab64e3c7fa857d04da18b408c849f0baa0df41f9925727920ed43e581f70d4a5144a81426d842a000c11c87590f7e0a8412cc26321d500de15c82091b0e3c9402a80031ebe207401b8f9104623e7412a82591f2e092c324839b00b20aac6f688ff0f79096600185d51b8e09547af820900aa116415087bd0f3e1d040fe851d27c23c140ea82d084ab000c129c26324ad00de01b823d81e60d3201bc2b9006d08d62ad82cc806f385c1048f251b0e000c7af881d006e3e441188f9d17963e5c6e38961279108c63208256806f385c7928f5f1b0e000c40e8209046200dc11a8f9d1b121eac81a87590f720a8413182390e9e54c211cc3890756217c0178f86846b17542be8e930b8100de7928f5f08b208c46c38209000616ac1239497069a08d47ce8d89206a1ee41508263006e03fc10740378bb600da11ac0030baa42a431542319e4a3d7c1048003049601649d4820e806f00dc4b3420f9e8a04ec107422d84660a2481b82bf0e9d088e26c892882c320fc0b0421f850207820fbd0990f9507a6708826b1c19061e2b385eb030e151201bc037213221a20d4c4350e0606a439b41dfa24e17aa0e7ccc1198e334c1fe8cde839b17542be8ff50c5a0fbc71541a989fe22a20c3c6af143505867c48d8107323e020abccb914ed04ae2a783c8823f125434c86e68237055c0c3411986ae0d6448e405d8bb60172062c28100f7176c56b40658ab6176c0ec85bb0b46441c8dd854521be1c22031cd0b1a2609c467c405d8e02063a02cc24f12a501466cb8de1087637aa01bc697143500ce2b1908e80534cb46d2400380063e6c02c8033203a3d7c01b8209046e08d47cb8d870c8a01441528ded04ea0aac3de87bb0eae1d7c0cd8e17108a00a47af8f9b04ea47545d7838915fd01467cd8033000600dc11b8f9700b240747af8645000a19ac028834d068a0cb46178331038601ec57940518066000c01b82371f2e3e6c02c901d0cd63d7c3228c04806f000ca13803300b2000c7cd80511f3a018c13f8ded006e40747af863b000a01747c387a900ca0cb41988c2f15e6069c03dd185138901960018059006640741a2805080c740747af90171f0e077c02ec5530c7609d42fc903b054d00de7cd901d1ebe3e7431d866b0cde1d84a1c8d87054e1ef43dd8741104a00dc9c28bd11c990146a13901d1ebe3e6c7ce863b180a3e6c80e8f5f1f3a18ec335866f0ec22ea413f8ded054e1ef43dd8741104a50e46c38bd3006d00ce02c800300ba019401980510b0e018ca64908280c73c14062829b10890146019806504123c147cd805d1ebe09cc2aa800500063e7431d80511f2e19ac0318bdb016e15bc2e7863b04e6155415185f7185e1ef43dc87bb09d21e7c420881f104a1cf40e68b3b0c3219e424287e880c701740018f051f3615547af827300ca3e7431d80510cd62ed2028c209023500ce03282091e0a3e6c02e8f5f04e601640018ba9053601ec2c380c5210647a40cd87f300a2018c6c3803302ba373a062c2091f363d7c13985550c6a047c33980fb023101ee02e8f9b1ebe3e7431d8c051f3601747af8f9d0c7601941048f0504e6000c335823d1b0e417439e40659e0a3e6c02e8f5f04e6000c03d8b57053601947af94271f3a18ec5b140659f363d7c2aa8273284e3e7431d806480f73c1410f8f5e80cb19ac33784c71bde3e1a02ecf0500b2000c02e806500f60ab4422407b9f360164032854d075d019615c800304763e5c7cd8059057a0ebc7ce863704f64b7407381011c2e3e441fa83df1939017600194271f363e74032805d00f63e5c31b82bf16c5028613b8dec80cb01745ad40599f36000c02c806501423d7c3228f97046e510a050c06500b23e6c0018233288607a47cb406580b23d147cd80031e0a09b40328f5f052a19147cb80a1041206a482a8e168143087c5ab406581420ae403240a19e8a3e6c782826d00ca01741598b5680bb3c1402e800280cb3d147cd8f0504da01640018ba9053201947ce940d020204ac7c8406584da18dc31c8f971f2203ec1d88d8680b33d147cd800300b201941048161046608d47af90471b0e0d340d48e1701ca37b4050802905561eec3af80c5079a03cc7c8416180ca082402c8f9b1e8a000c782826d0aaa0ae47af81611f3a1d347a282091f3609b42aa811b8236) (ReplayFast.packedGroup 6 0x1d47c880c11e8a09f42a68ba90b0a37b408680bf0fe6072c0ae8ba71f0e1594a3140c1873615cc029800320260a2c3d58ded01821d64782802d00f101d670b82a3006d01666c38e1700a6082401b800104823c1401680591f2203147ce83df28061eac3ac876d00ea03540ae8eaf033a072a062c037000603147a2827d0469031601b82411e0a000c2ad8001007237b414682cc80b300dc1208f050006156c00081011bda0ab401cc26b22bd00de01b8f5f0002361c01c8f97045e2d6a01cc0372886361c7af8f25042a00045ad803780b200e47c88f5f1f2e19240008d87195600dc0628c9d07fe324a062cf911ebe3e5c324839b190a037c4868b171a6a3aba02cc03720aa000c2ad80391f2208247af80011b0e3c9402a82311f3a09545d480c500b23d12062c05500060a840fe87bd0f721474290879f20424c1c9f18f05052237b201cc803006f00dc7cb8f5f1b0e385c104800300723e7431f8bb1055215943de87b90f3e40840e68f450ba6028c12d403981a23d7c6c38e1700a608240018039239a232c42283dd047900e62c380030baa014c10480390189034601b8f971ebe361c70b80530412000c792881d02b615cc31f81fd04a63e7201bce1704123d7c0008d87006e3e74074823701a23e443208c0481a3000c06885db0ab604ec141860c82773d7c0298ded26ee0a840ef87bd07ba1d5c11c842a81d33d7c70b8f9d0006156c6c380531e4a500c11885770f563e440fe87590eda098c11c901f1e8a028c14240379b0e385c02982090002000c01b8f25046e03a406888cb021d03467828f5f1e8a0b949f782a10a3e0342074c0031ebe03a48e688cb07ba37b49bb81de81d33c147af91c905ca131c1508f870d221ef201bc0031ebe361c70b8053041200dc08c80e90afa000c2ea8f5f1e8a083c09d826305ca165c0ea8186827707f429093ee806f3d7c00185d51b0e014c104826d006e03a687580598006098c141828103fa0a846f68f050a3a3f9c3de403784120744062400180020afc00080370006016409d8f4501d241c41168f0503f2039c1598ded04d62d5a074c003006e000402c813b1e8a03a46c3815f16d63e5a0afc059288600da09dc27d0046518a074cd87006e000402c8e1701d23e742a88f9700a604ec7c8839b144a200413d413b80b200041598b57000a04046f6812b817e2d72074c059284e00da02cc2b9000300dc6c3800500063d7c02c8635000203a4110822f1e0a3e5c4a985810caa19846f68f9d1f2204ac70b821f1e8a04ec2e9941d279504ae32a8661030a254c2b3863500a6027c1ef80d30ede1d9c40287b9054e04ec05f806508260e242e340e98002016401b80e91c2e0d349f6956f01e619c2074c00100b218d47af8d87000603a47ce819b05521ef43dc879f0eae1d9c0958f971762057c782802d1206217c17a827882bf0a0480b412b80a6000c2ad86611f220f7c13d80d307120e5c04f8f87249e37b2074c0530c6a000c32b86551f223e5c1cd82a504f500060008f9d02ce082402c86351ebe361c001826f1f2e19c409593dd01d237b2000c1670412016431a8f5f1b0e000c32b86551f223e5c1cd8f7104a20d3410f80e51bda04ec15587bd10821f543ab859f2b960004ac48f8702be17320b3c20900b218d47af80371b0e000c70b81671f2e095c7ce867117620aa43de879f0eae0b44782802d0c3e217c6f682f587120cf2168c4272049095e70b8f5f02ce3e5c10486350006195c7c8839b04ae3d144658ded23aa0a963ac87bf0551095e70b8f5f0006014c104863501460aa43dc876701a60f74a648b2282cf0824001865504ae3e7202ccf5f006e361c00280591f2e08bc0b382a5019e4fb41a68f9d0c7e2e640de81c315962694158c14909124832152c1671ebe361c02c8f97045e00dc0018e17284e3e7431f8bb1055215943de879f03360736158800283373d7c0018f45039a4f744a98dec82cf3d7c6c380591f2e00dc0b3819b1f3a0a947c8839b0c7e15bc11782a9185e1ef43dc8841103e501c28f861907fe305a152c80302cd04ae7a281e1043e098c0958f0482cf3d7c6c380591f2e08bc70b82a51f3a15bc31f8bb105521ef43dc8841103e059c7c8839b07be0bd4a0341679ebe08bc31f82a90f7a1e7c001856502ce0ac62ed93a90c1a105478241679ebe3d1405193fd02ce04ea152cd871c2e016401b8587000617547af80531f2e08bc31683dd018a232c422823d9bda098c0efc09f06a60a82062cf5f00063d1405180d30ece1ee4150813b03be0b9202ccf5f1b0e2f3c01b85811b0e0164062823d206e09be01b82372a3508f67af8f9d1f221904001855b0b02385c1ef8257172e3f842e240c5818a08f470b40c580b23e74001855b0b023d7c12b85c504721d643df82a104c603144a9860d0bb6073212bcf5f000608dc78281cd119637b49bb9417054107367af8f4505ca4fea02cc003068a0ccc6e34037806e0afc01b86351e4a361c7af821500b2095c7ce40599e4a361c01b8f5f039a3e5c2b982150c6a0154001815b1c2e01640fe41cd842a000c32a86611f3a08c47c840379e4a00dc13781cd1f2e361c15280f51f2208745b18b61081a2d72152cd87043a015470b82a31f220e6c13d83630ea50a8e00181011bda0eb46c3821d00aa20dc14587ab07121db4142c0d303a3))) (q (q (ReplayFast.packedGroup 6 0x26ac593415b82b609f42238899047a27aa13ec677049200e40ad82210d0e09f438c868310a6301a13ec8d1047a2c620adc15b088e26ea0adc26d044219dc12480bf029a0bec0ad426fa1ae2baa136c31717f908f601c823b8a220b4c24d877c846f304c3458c60845b08b458b4231977a3df2117c6c5029e22da110c291149d087e1a08ecc83230d7426f82a0831b163c2058fa31f5d05f61f28eba81df1e3c93986a721d61c7a06ac4910d620a2a01cc17d0072298a062c181113500e60be803901aa06340c8821f14aa4d5c01d921504420314077841f14de3a6c53540ef81aa00e49ab803b06ba431419180ef0c1e1c4c75b40c5807203540c68191043e29547fd84d526ae48541fd90c5083e0314389832314e5088606a818d062e299a10fc1c901a9064601c895101a9063628b80d482fb140c35f831701a903be95490a30dd10356528803901aa40a413e40d581aa302a074c4250e89035652885030d7e29444b2803902fa08ec07787d9038a1d146a7931f07f603540c880e9194e087c65240e9830213dc11086f50d8e053c074842d190a063464e4221885a13dc6448caf194211fc363814f236d06461368b1681ab31fc64b8b0f18260354646418d88fe544a0beca51007208bc0be818d13da262c4f189e901d3446c074418d80722944117818d04420644355826e844353ec275819196264324653418d80722944117817d12ca08841188683063a2ea405f8191025222f44d88b0c82fb126c8cd8677098210a46a2818d13da262c4f189e113ce1bd40c092b908fe10b40be8791112218546e8837507e227920c6c2371626320c496892f02924ae4246818d0f262df488482f72a4108de118814d136223444698b0d22020bdc0c68ac0846326c4587422f94a200e411e87292a2206fc90a935707f608c411789e884630a8c1188c9b1906329c3b98ca484630a8c09482310dea0a942f780e9046e21d45598c80854b120c21684f71606321464e86c7029a47ac51142a3992631fc64b8387191909be24d84eb0aba44720c8c12904de06443c686e910fe16fc15180e909550a8e17b8b8484df05340ad423d9ac600e2110c4830e3204a42208b1a831b10a42dd82bd250a1e646d14167a46a17d443a8220818b2aac5498ab9031a185c1504039807209bc06240398072301a0afc129139900e6062850301160c7c28180c501160c5c01c40598252391c51140398072140c062808b183a32dc0af8ca900b227bc0e28447263e32c4ab08c8a82bf140c062808b1fc64d5c27582d5084a10a40828109076603045c34059830e17d42334039818a09bc28180c5011600e402c82491fc64d5c27582d5085203fc0848bfd01470c7405140c1a9fe059a051cba90c1e17d47588f6680b31bd44b2843900b254ac094887d101e03040e2823d263e028a060c9e31aca2784a88815e80731b0c64b8039194e3f8c9ab84250852107c0df81c5191232bc1178ca105462c6a01cc93b127a10e406081c50e8a4c7c05188770071030606089ec818b0a440628a7085430ddc6ae40c5818a0c6c0629163018a0a4453a8517054229ca118c231195d0a8e0a484ae818b0a4428180c48543186c345848100ea424443e880f07ca10f2148c31714a103be94b88eb01de00e2146ce312ba63b42145c6ad1aa5058e8a2816315f50a1625c87168503126c377427d8a061afa13dcb0904f30bec0b142558302052412a426f8a060c5c35f426d961e2c745868b1116263a6c58d407589c201d212dc2d7287a1bb211ec03710fa203c11e8cbc830f1a2c0c3425785ee2de212ac4831a9604a42ce422d845a2c3a11ec125119108ee27590e284431bd4aa4822084730c8c1b8421f99521bd410f423789ca12b448f880b096a21ec38a422f93de27b44f189e5064208ba118ccb7194e3224650891b192d087e6548c13043e326a117c9ef13da278c4f089e71d362792116cb0d163255845894221a4861384609421f8c2e3674074420fa28a312a0fec1252b1a1c420fcc39d06ee27920fbc52b268d077e5638c0a83a32aa44f641cd976e29a20cdc9ed02c62c6a0c3d4752299059ea3c8251048e0eac2c0900e82c705240c084e3025243a4896415fa192262a0adc1290ef244b209dc6c5237904661ad87ef217e5542074c5ef13ad03561bb842d08fe4aaa068c16316f100e60dd8038818b022c53240c1981201640948a50814701fc4ac8b0d16262c3c37a882f006d01d62728c1280b3120434584e1088100e624e9260806f1384a95400587ee0fd423084c10a29000e01b8bd7000a00dc00082c11b0e01647c880391f2e0e6c01b8e1700a60014001826305123c140fc8903286a09ea01cc0751f3a361c01b800500020b04001828d007237b203ac059000a00042be80031fea4e3c2ea855b0232177c31686cb294249ac47d81f68073000c13e82891e8a510c4ec8f04800b00145eb8036800b00dc0008d871c2e0014792823b1f2e00e47ce80591f2218f41cd83df190a3f8464e4059a6ba00da01cc037000a3c9411d8f9704663c146c3802d1c2e014c10480030baa161c31683dd00b23d1405180391f220e6c03c94310ea5016613e8844807300dc0808ded000200e2002cd871c2e014c104803700b23e5c0028f9d28064d743d58f910eb21db41cd83df0cfa01e2002ce17006e00046c380050006) (ReplayFast.packedGroup 6 0x75c171825b02f2051c95a8791202207bc4138fc9182508de251813911820b8a117c46b00d508b625c8bc8841f11f4a0941d7824a04e40d08bc90c35067e01c8c0301de061c0cf81d703aa24ec49984db063a2ea42f88095292e093414e858d0b7e43f4490419f88b203bc0c386cb27ce03bc0c386cb033e0b5c8c6419f830e16fc18e80ef012a1b2c2518a49175249b42cb918d0d360b6495f9299033e386493a810901fa18a20fcc1db03b21fb20e8c4a30dda0b6416b9269283e21aa077c31701dd073626b85f11d6a3f220cec4db0d45066e4338c1281df00e46018187033203bc4b8898b0302422c4f386e3179106362f880bf081a206a077c19901de2a1458d83a110521e140c6846681df00e40cc81cb030e03bc845819b1c3e28b20cdc489255e209c8088829063a56d45d4832d03de4c6c60993ab15810666ad1818681df0c5c01c8c03062e03bc604418d8302556c64b40ef9376122418e8ba901de0634341869b0d521aac0cc92af105242fc38885f1180a11549364199925a1fe445a418d863a2ea407792850d9641ac24484db255e20a44168785217e215c0cc8c050be2063438a858d09721bb424a8c0122a629420c6c4db0be2063438a86150e760cb468a8ae683331224957882d10ae20a43c288270fee4a14365906b21f21c1c19b818b21ee45847e586150332066c2c685b5031a2a046428ca5126e454c95f84b70f29066e37684651f9e48ac07880eb049d066683584950dda16340c68a8103de324a0c6c5f12672192a0c3c46701df03bc0bfc3171811058e2fa8a7881df0a4418b8c0701de121c18b94bd02b720a40f78bfc81df0c5c074c03918050356249893481a33ad4a7c40c5800e3b32060c1ef1051016624983668073016401c90a900b20c6c0ad80c101aa31cc63c80390442056c02c80c101a217bc28b80c50e8a0fec6a780d522c600eca68861518ae064463340c581aa016401c82210182458c01d90d702b603bc0748a0d018a2d42077cb4b018a281a074c03900b20304110815b01a217bc18c80c100b2458c01c814101aa056c0e4860f214e0ccc231834b0a36041c75089da81ab00e4110815b00b2030406891630076145c86b80e91a9e03540778bb3169a33241178ce081df03540ad80590a2e00e407489d50b92353c11080c101a2458c35c803b0392435c26480ef05663eec5268c6918b21b140a7845a81df056c30783710be63ee206ac0590182458c35c80d481d300e411080590182458c35c803b21ae035413d89dc81ab01648b1803b03924c72068cc1922c61ae401d851721ae06644ea85c91712318c11b8fba818b0a145fa40c1862e016602c8be68147262c58b8b131622477c586405980b2030419480390df613b4077405980b2056c1108039014607149da8d4f01d21d149ab84c307f603143c7927110a62f5482082d924e903164b28cad192a32cc5578c9f190e09241df837706ba11fc729891f0fca185409285930e6a21e45c140a38072028c060908b1801030602c8c06814708840518059007203043bb89ba8183060464a89eb0d2a031412a8d4b065a321c0378787093253ec212880b0986288c39b835b2b1d028e02c80390146030484581cd1625030658c85a90491028e02c815b007210e4603849b0d961624051852f039a2c5c467899d1f55028e01c8059180e1e3c05195110b7e262c5608221063a2ea40a682f71549028e0e68b0e80b300e402c824909d6028c37d94fb01a9028e0ad86d300b209249ab8fe307f613ac16a8491030e0714a7d841f021203fc08280c101a2028c65789ed191232845c2848f02920bf40bf40d193c6034463f405980b23fc40c34059890210e4110818703021b4c0ad803902c613b419494fb06e238040cd80bf00b217cc13c89e108160d742c783d5031a1fc420f87e703f1066e13c89e282c708840c3818102b6058c0cd868b0e3227a40e8871110fa1e2caad8466833706744f682fb0335061e0ad8187049213ac16a820f276a2c5c27593571fc61b4c4c594fb020a042458680c10b1e2b042e482fd1d09083e4e08038830f1b4c0ad8039087207340c380e9038a514c1168b1a830f08840e6815b162e262c18f8b1b133a061a0e6c687007101664f48b0300b1056e01c815b0392553423190a683332bf413789d082b7111c0cc8677188a08840ad820f033200e4625849b23121a0c4dd871915f5056e5fe822102b62ea401c8199047207347f482488473568c01c420f841e19dc124420f807208840cc815b17522ff436981cd887205040af8707041e073427691a70c0a1c7c9548e3706ba30fa0ccc15b0472056c23341638302325c8a589e282b700e40b190a902c6056c01c8221047a09f40cc8bf5088e02fc86b851122c600ec14289dd13a627fc28b89ce850b06048a5827a8333058c01c815b04fa435c0cc8b0684fb0c6c0b14199844208f401c816302b6066422390d71311066655b8517033108f611e8c1902c60c6c110815b02c609f422389bc84fb2adc137c1812296318a11ec03904de058e0ad8263065613b47478c07044200e40ad8263065613b42b88163088e27320b1c15d0cee058c124419983320604062914b181d056e18b815a8333435c27385110252473c21481c90986146c23187350c2a08f42fa868b229a2044405878d10f60a140cc423d966e)) (q (ReplayFast.packedGroup 6 0xcc46b881b1019e05645f983a1104e033c5fc83e717d905664e289cb137e185c20383e2823f0adc21385b9023e17f433940d581aa0564984815b053e062c01b8701066e05a4124839104be458434f817f033905a634f8337031600dc38088f10a0210cc0b4419d829a00dc47883a1105644242448129063e495456a92872222059449c8c87121201bc969868c82d33b9c4c089450da2189c87b415981aa0a7c1d0882b221205fc0ac948b062e09220acc15b01aa0a7c0bf83ed0369035606a817f02b215d4ad1815b006e0e4412f853305921c1c0c5833722c207e414f83a11056442440c848912ae115c5ad814d05ee05a403780730c6216347ff91a1190d05660ad87fb01ab05640bf80d5053e056c01b82b704c618d41d0882b2212206441387c7180e053436282fb267a467c6a8842f05ce1ef41538f5e82b3140c0bf80d5053e0e844159109006e05640ce8cb482b30e844158819104e43346038c092466301430a8ac72a82037ca928bfa81ab056c0ac829f02fe06d41d0882b2212053435584950e66122401b88fb181630245ad933722220bdc5fe832d024a05a411190f300de2fec8a8934f084e16e406a82c704ba27f20dac257074220ac88488290b42209c24484f318021fe4094868322220bf45ad4159853e05fc0da88fb0742209c8668489151a302c6048c05266e1b1c37a91b9065a48ec5ff861501be05620dac29f074220ac88488290b42209c244817f09e606d212bc14d074220ac884848919521fe40948683222205945c3806f03ca0abc70c9393054106d60a690cd181630246028c010dea1b1c8dc80ef24762ffc5fd861512f9056e0da825702fe2ea414f815b063a2a6212bc18b04ae05fc01b8321251e1a9c38083ed0e4223c42fd89bb064632a49d58b8686471b1c600814d074220ac88488290b42209c24484f3025203bc88888e116ee3ba4869432182fe2ea414f815b9812056c1d0431fa4aa325218ec3a11056442418bd255180d0bf6600814d0d8e04a451180ef02ca0d6c2938bfa84af05fc602817f04ae00dc28180031d5e026408293391f21095e12b817f053e0bf41d0882b2212522c1248129222249545c142fd82fe2d6c14f83a11056442412b83ed02fe053417b912d18010a7e0bf89ba84af05fc604817f05820a7c01b8ba909124abc41481ef17522cd412b860f1edd0a7e0bf8ba9006e27b44f4899f0be20a7c3078f5a8267116409942f59bf2377c36b8dfe85e756247b842e78f861d0417942e3885e467c171821d1e350b8e19d842e85c3066c94242df905253e216ec3a109121b1499e868304d90b660a685ec836b00dc0da42d78d060494150426d9056206417d919f0b1a09b20efc63503bd0b5623f9186839f00dc8f3419187fa064209dc2fb0275055e0ab81ce85a300dc35f41c78072071a156c54916750aae2508a90804300dc01042a98072539a152c03b1625047e364811e854700dc17042a1806e0b9a148c03705bd0a2e01b82dc850b00e442d427d806e3c1a13dc037207109e601b8d2a84df1d0c6a8426d806e4b1a03ec35100f9096e21b8e9e827b0ee409e424d806e252211ec0370a8108e601b9528846f00dc2c541f3843a07ca117c0371b5908b626c8926841f126c29d41e380b6169a0e8cd311a65073602a81e2833f283485589a882b348ac1fc815909820f144a5419d885e01bc001419b8d061aac3fc803a831b42cc40a417f806e388a0b1c47d091225e201bc31f006d03be21681291446204c1c78164806f00dc0bf40e9944e04a44cb40d1891e0bf4a904037862e03a4077819f063a0c5c5d48037062e136c8648163071900de18b8ae7062e073418b831d17521bd426d803701a217d45fe40c181e219ba01bc317180e00dc37a84db063a0c5c5d480c11cf60d6c13683d914a1030618b8a51062e0c745d480c1074220a40f7826c81830c5c4dd403781821bd426d831d062e2ea40c6908722ce22ec107832d23f6221444590bf21da141c0cd8037190e100c64f418d8dea00e41248a011f92067441489f90d1607bc64a40c181de03040a984a3036e498486c831711f60742060c18d1a7629440c68d3b063a2ea411689e7182603041d0422d863a2ea40ad8fc88407023c74a41d7840602f20b7cdd31b9a05ba0c6c039031a0c5c601418d831a05fa0e8d0d5151a450a0e6c0ef1815067e18b8c0a833306040e6418d862e03bc0cc818d033e2c5c8648a80833f03bc0c686f50332136c0cf831d175217c49218875219a432c50c419f81de06340cc831d1752205443a901125722b9a0c6c19919622c7418e8ba9150e06040c68c988333302c6028a5103320c745d4881510ea433445891fa83330c745d4881510fa43b41d089ba830f0bf48b640ef862e0664077818708ae23ec43941998072300c604831d030e1b2c077819f09fe0b040cc8b5b09461bb416b81d1045e21aa0e6c5f1031a1c4485c8c12833306640cf81870d960c7457382c117521634a2181cd0d560b5c05e880d145a185411641cd833e16340778199030e1b2c18e8ae71752073439d86150b2e075c528822d830230142f8818d18263f2441688570c9a0a7c5ad41d7863a0b045d484a3118208dc1818915016e294426d8181032e1e2442b8c051d222ff20e6c31d17520cb417f823703ae2a0430d822d0399075e5d484a30302) (q (ReplayFast.packedGroup 6 0x20ac88480d324aa26e2069c0d3212e276a069cfc910521e1485480ef0329029601d8035003211f4052896101110296052803b0032034c09f80e9024a56f400c803b1f9220ac40c847d17e64a545ac413f803202945fa40e9814a00ec01a8fc91056442400c847d09ba03a44b0813f26c249544ef413fa92231ea077c47d2922237a074c019014a00eca9180d391122162052d0a9007600d400c847d011352445fc4057868e0d140818000806b07e400cc01900ae0afc01b94c9007600d47e488272022060415f80370112070c1a1832d23a10226044803500763f24415910911aa49544e54089806a00ec23e8067a92230ea01ac2bf006e532402d82bf006e00ec06a84dd036200d40d781c3024605a41a1832d0112236c5aa868b0d8a034c04a95bd024a47c40d283fb0b1a02940898067049d034e06a868b08fa2b44973886c8113035490e8af6806b06c401d80d501d21a2c3fc89868033006402b8035006e070c01d81e3011100d602b801901de0ae401a8c3705ba271201ac057003203bc15c803b01123f244139011030200d48e882dd0d8a0cb48bd89cb12c22724383803b1f9220ac40c847d0d161b642c6819926c6051201ac057003203bc104803b01123f244159109105216843c288272022060423e842d09e6053c8e8920d138e04a43fc95a714462b540b2814b006a027c2ab82ef036a47543a987550ece1f4c069818506c103be01d80891f9220ac8848819027e053c07786c524aa282c4d2896105f244dc50440ef974203bc503413f80763f24415910909ba04fc8559255133504fe044803b029e271c5b280ef85ee2b52044c0d515e602240e180ef0a1a45ea077c0890246070c0d7803b08fa035426e81b10d8a03bc57b896111b2236c568929505f2164443792a502b643b41fd8b290336287c87240ef8d8a070c01b80d509ba1a2c1a69093056642ac3458ac316ae4ee42f881fc811300ec06a808916962d3c4c9896123b22d32044c03b01120ae423e80d509ba080c07786c505ba2664199870712c245ec4cb868b0a1220a441588190db216349b1814503de263a077c03b08fa035426e8b53132a0ccc38389610a1204a43fc917b005e2d444148683027e1e1485f82a122ea328ca71408981aa137404480ef01d225848558ad081df035426e868b0ff203ba044c0d5054d006600c88d5007500be01b81a28033015c01d80d509ba00bc0918af315ea1b1c1638019118e025415c94968033070c0d7872b157e0254ade82b922f60494196801908fa22e45748089004a44840528aed07f6185c97e4019803214dc16981590836382a163c6c705f21644952840d15d503be8558982805f00ec23e84dd01de1424415910901aa261c92a802e81d3035407440ef80ae00ec46a803708fa03bc0e18e29068d0a9e56693ab132903be06a898723b22bd202bc057006e42a401d82bf00b634e4918832d122e0354077899902520b848888ad081df035457b847d09ba142441390cd23f5015e02b80ef007600dc0e181e383020a9c5e440ef80ae00ec7e488290f0a42a446a8ebd1395015e01d80d500ae03bc0f18af681df070c25190d9215203540778af8833714142838b29080e448459c40ef81aa2bcc0e188ab035e11f436386f501aa13744668459004a066c19688812766101c0778ae883371bd401b80d509ba0d0c8bd829d05662afc56988150be221d497690cd15d246e4077d12115d9015e0cd90a90da600ec06a898715f200be1d088290b42288c4159109025211f40a68165005e44443fc8557104e433421680d509e61b1c077881300ae01e43a98755106a1a3c291867506f646e4579419b807611f426e85091056442441490bf0b421e1441390a901aa261c094819b22ea44441638b4f15a2328c1018ae3114a079444982a0858f0534511835b08fa035427993370d8e2da40778e8b15d10a9e1968346853f27d406389fa84af3b64143817283f3035457240e981d2265c5a881b785f621c20dac14901dd06c606a8af4830b45d43e64175892e20c4430937a81ab03548da8135826a06d20acc5370a7a18ac0c2413581aa22ec0ac88fb05a61cac06a825701aa04d40ba88bb01aa421c0ac80d52b3a459c067832d180e310c2538c3e82eb035445d81b105a6035409a81592b3a05d404b80cf03f22ffc2548c05084e49720d8c135036204940ac81f927ee2fea0d8c2d302b203540bac4a302a606dc703959d22ce26dc4d7817505fe0c1400680ed01c6376209ac0d5117603540d8908705a60354091818b053e04d40a981b70dc10a7e26e8159180e03545fd8bff277e20ac0db881924ea49fc5ad425782a606dc94e422d865a47ea0fcc159180106d60ac8c0a836303542518a8d0649067609c86ab1cf64094150417f82a64a7209ec1db03aa0a4200acea31d320bac73440098012005409e416983b614c40ea85430d6a0a420acc1b901a904ee16c81fb0275035606a8be701aa056419a95b51d8e05fc0de87070a060e84413882b0fee2064884818b097644946b893411c9e3f2c8b0861508ca051c16980cf0ee206740d8919f05f61cc41b48157085605a44a68c528363319c1168c60833b00ec0a0812915aa0bb470d4169845a0fa41bb8c5082b305a469d815882ff03544dc415982b205a606a8be682b7103c2c792a482b306f406a84dd0316) (ReplayFast.packedGroup 6 0x4ec01f8019006a1ac427781cf024a0c9cad580bd15ba06dc4c3413b806a00fc09d83272b56121ca488ae4827700d44b080bd007e0064277884d105604ec35881cf024a213441591091aa2272a09dd4f713be31dc6478bc30926316a01fc03502760c9cad580bd007d04ee01a896114c502f6a3f8034811702f4a0f83b2806b0c64ad5803480af28c42068a38806b015c12f81c91866097c0e4805715e2022c864803504be072402b90a91869022620585930f69015e02b8af70112022c12f81c300ae26144e44089806a42a461e80578116022409d83a1104e433415980568277022c01a90a904be070c0e482b08113022c01a90a904be070c04489868117097c0e48a5b0116097c0e18184811742a401a4057845a0d12022cb69266d00fe4b6830d142900d602b803f028a00d404582b3029a00ec8b1804502760d14244832d00564cdc8c28b52829b00fc0a28035011610e400c830f027733a45a290c919d5015e0d3808a807f015c1598035068a0cb40458145034e0acc01f813b029a056416e8b4682b34614619414d940a28444cb8487292104ee0d382b30542053409d82dd1691053698d824d0f2500fe0d3814d007e0b7c619414d834e0ac490e82c6828b297c169805783924ac40454035806a022c18782ff00ae0c3c61840579872068c57a4045940628340d18994806b00d4045830f05fe0acc199830b04561c1c017804500ae2d1c46b82fb029a44c401d815916861c1c1998ac90b2241fc03794b10289015e22c83330e0e00bc159822b0616015c0acc1e50e925184123858d03f6467c688886f058641f4735845080af0c3c6198707066652c40a4802f061e0bec898803b185e066402b81b5028b1b1415981870c6221bc0ac907d1cd5015e17d82b30b924e8c7a88f1d20fe08540cc404581160c3c159834d0386270a01ac08b061e0bfc1598487109a20ac40c831700ae01141368034808b0acc16e8057109a20ac88488190e0e0ccc00c8487056652c40a28493008a0b8c5654045909a20ac8848819105213748558fcd1aa22b14a6186830089051640c85cb233d015e159834d0386015c15982dd109a20ac88487070666137400c848705660beca589183028a04940378159042d0c5e045830f05fe0acc1a681c3130e015c4e4430f83924ac217fca5f05a7296c5308b2b14ba53e404584db090e0acc855896d04da28aa045c2b3068a0cb41a681c903860b84045830f14e1022e196808b05fe46141698b08861f285c5368ee114e90b8615982e085ff2774008898885fb181c72442f1a3524d42177d36925f20a6a0c3c48f030d0bb671494ce85af3cdc16b9286844b3c7c6b682251dbd0b9e76e8ea305f23992015c02b16a10b8618c94c885bf461457b42d98f2e1bba09dd1fb110e206488487c902750b4e583921d161509b6362882b25ea09b20cccb6103322d62150c2a113910b26366849f24a50b1e8648af084fb2bd4197827c841b08346b042b59e1a3dec1128d90856330d4153c08915f10a8e01c83468543272c8648986851b30d41978af084af128c12b86e90dd639bc53f428780720d3213ecceb19e2066463d425f9a820d32115c31906661c1c00d42178c622d9a105cf5f00023c9410582171e0a39bc7cb421b80723aba0fec141051907e61f983f50706420a0dac091010a056a0cfca3f142628f451c85b11461061650a8a63061a25b20b4c18515d1052e5cf8ac9146e43245ce40ef8116296a00fcb9b003228ea00dc01f0026002c00d815a808b1034077403f92fe281450484dd033d00ae91c8a0c80230c6400882b529920222008c08900220c64199938880230c640448333061642a4383819b00320acc1a1803f061e012c0068011008a00ac149829b0e76097c231949f22724544ab4403f86661c1ca5890a90336006426e8159007e05a4341814b10d64cf45ba414b850e18c45ac403f89ba05a438394b109ba02ec4158819221206d44358b5880571854092830f007e012c022829b0bce4e3c0a5802b032a269c3c282de8297137405d82b102960bc441680cf16e6215c08783fb0c9e08ac5ac41e396da2dd4639859318ad06d63d4844b09262fd45ac919717d102260cd81810112122488289de8337006402b81392b7a06640cd8057003204e413e849702321acc0da833308ae1ce20dac01900ae06640d8819b003204e40c084dd057e06d20ccc01900ae066c15a8947006e53240c081e3065a06620f1c681033506d60e193b90ffa0d2c0a3832d281e4ad4808882729f24abc2428cca8337015c00c81a303361c1c19981b10272125c01b81af038656f49dc8eb906964a447cc94b1023203e439d86b306ca07d410d8b57097a12cc755419b8032015c0d181b10d6e0cb40cd41b18272125c355819d02323fcc23b906a82330a8408c82a282b317242e1852902b1068e0d38056833706040ccc4dd281e30ec92094f8830b0b8c249806a82d3266c4e390ab1389056e18594da82b3170c83c8058828b12240a488330175015e0c08057065a0ccc0a2414b8912052488580ba828b0de486489ca81e7256c0798158827f1a8487c4119859e341202bc503006e015a077c1250232112a074c0d515d5034e01b8d38814b1214244898c806b2d345a89295159d0066052805b007600d400c847d01a6070c989949117ea42a45fc40d39f92))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8427895c708b200440ec92dd20ae0ccc18481f909a6055c696400988b2028400b80112a0e4c5c307874f0012176473087ca8013022c00880170c1e2c040838745038602841a380ed012e03e409e8563037a0c141488008837b028404581070e8a070c1a380ed012e03e400b801100e24e940ab83f50666244209ec01100e20b34a3183f502ae4e92069c209036e510c15a80d3044e08a46be40d3a2fe3be2050c0170345022e0e1834d04120044117808a802f034c00b82bf0419019e00881bc802f028415f8209038600440388067002d028615f82090386004403882150142085409e82bf0412004410c88cb015242140eb826084330afc10bc01126ee01c210ac2bf03860c041a541d79b6a4d2209ec2bf0386082409e8257094634fc0eb420d8412022a105d0150299080e0528011109e01c20fdc4a30dd9078e00c82d083bb343c67e82711a2d07461a08011023e01c20e7cdf91e1a09ac7a341bd8e5a01c20dbc225102e086410641b5865a004405e8070834f00443fa80708347069c008803700e20c6c5f98bbd0346398c10f81b71a7a565c02081bd1bf63df41338f49036a3ee4127884529e506f6008803706362ef472e41b79cc6068c01b8bf3034e004401b807106362ef410f8f671bf63efc1338f491efa06d47dc86e90dae318405f8a70836b00dc76d8f2f06060bac7b541a788b2068c13d8011006e3b9496b852b0a5a158418d8bf3177a398c47a8f7d1f7e21a46368fb88347398c01b8bf30346069c008803706362ef400880711e1e3d9c1328f4906060c0477982e91f41069e008803706362fcc5de8e63043d068e731803717e6004401b831b046104de01c90e0800f001c75f41218c0a01c208fce7d1caa09ac6d840c783b20754a81930500e1029614a8ee300e100a62949364802f4dcc0f8804702c500260d1801100e20c6c08f80a50572070c2528009005223d400b402981f200a200bc4590e020c6c0b98a4f00321a7409b8db90241002600b8081001205ca052c11f00b6070c0ec8199018e025c040808d08b2004438092dd03b2415c52780190bd23b9c2e480a4818f1c0408f831b0386069c52780c70031069e00892dd02d602c438081731b7a125c2388ee68347070c1a441998386004415c95bd012a00240cc81a31c31047e5f884ed2702429424e81c528a6443c28a919107f6107c08f41a3a9964962004c459002600220ccc24f24ca091a0c3c011071601c20c2d233216235920b4c44f00e1058e134829700e1056614191da829b0a648068070827b00dc8a0407189f2290406a8ad3148206045d48071003217a45dc90a9220a2eea038ca41027a0dc40388ba8828b136ca63413d81aa13e209dc407081a304208fcc3f1892313c62183e11895042e0ec8bd881e7035452740ef83ba3632063c4ef0e4902f672a951504ca39f2050ced503e24dcc88c8047014102960f18d00814309a408583c10f9e074413a8eaa80cf4dcc13d8e2c808b475c6a6403f9f36028478240359caa3b3413b8db0805717240f18ec88023004401a805b00ce30cc01a8d3b0056004403382c701de00dc15994c90022019c61a402b81e6004655e80ef006e00d402d82b3005648c469c832d002202f400c86ab21124a1409e86e90b5e16e401f8c0f008a2b3c1118b2e808b3b040a480c707f6100c4a783c319a100fe4cb814f053d004601a80ef006e00ac1599231065a34e402d803f00320044a6486ab21124a1437486c10b7201140529128808b26645988ad104462ca201fc0ef006e00d469c82b3299200fc514896909120bb201fc0ef056600ac01b94c914c60c340778037006a34e4447888d05da11ec24281631a7e047c4b9402b81de00dc15980352992011402d803f038604ec26e802b187a121c9b08af6807f03bc01b82b3006a5324022805b007e0b9c015404581de00dc15980352992016c01f814d028a00440ac804505ba261a0acc03500b600440338995091209f499b4045806a016c0088019090e261c02294f91056442440c84db088a121c21880ef28520acc0b44145829a051452f414d806a016c1538a62828b2f7450a40ef828a019c1598319299203ba0a2c03500b62fdc01a805b007e293c06a801115c904ee01a805b14c103ce0338a5a817b00fc170818480cf00d40e482a8807f0c645954035806a02f4a3f803f029a1a9c0338203151500fe01a80bd28de06f4a3f8145027600fc0ac80f30bd200ec0c3948f2346008430385ff0e160b244e1819916862b245968089164106660a282b3006a0c9c6a38344830f051401a80bd28de06f41598327068a17a401d832d28fe04ec01f89c3030e2bc20acc03528de06f409d803f064e0acc3e8819902b2082c5644199817a1b2c01a9273291e468c17e845282b30acc01a8327017a0d14196947f028a04ec01f846f007605640c3d32505ee2dc20acc20b134502f601a813b007e30c40a680bd291600d205ec03f006a04ec1598145029a0c9cad580bd0076061c0ac88ad15161a0c0cc8a7b1321066631989c2830f00d419395ab12c204ec01f828c82b32bc44e18ed316c1053601f803502762fc20a2c03f006a296c09dc1c928dd019e358813d09de0c9ca4793c7092a181c1aa857e807f00d419395ab007e00642f480bd0276258403389c70912524457a406796a6283c24480668277) (ReplayFast.packedGroup 6 0xdc5f38037149e05ec8548011063600dc0cd800913b62774a7c882903de27420cdc1a10336060400883a110521e14aad803717d505ee008831b006e00240bd822104c631f41d0882903de3192131c1a103360c6c01b8009061a05ea110c31b006e00240bd81a103360c3453a41a181aa08820cdc03715c90636ab481c283130524856413588d6063a05dca5d180a063426e8019002204d40c081890336282c05d88290f0a556c66d419b865e0c348648bdd034228248c78a06831304d45f98c05031a00642818449033606246778bdd19d904d6602818d026a2bca105c2630415070613181c080e30bbc038410b821601c2022c263008906c613181b08037006c038415b82b601c2008c01100e108d613182348513098c2c2402384c6008a143c263060d0176131805c8507098ca1d427d84c61eba13dc263062109c654a807082cf059c038416b84c605aa136c26315ad09a6131906284cf098c90b411d84c60472132c2631e4d081e131820684c3098c744425f84c6230a0c1c263030509761318ee4831f098c0c7423d847a01c20a5c14b00e1078613181e084af098c166424f84c60a3a126c26323ad08c613192dc845f098ca6f422d84c6541a095c12b00e108ae1318be48453098ca1e422784c6511a112c263244d088e1319014843f4eec038421b84c64dca10cc263269108569858070841b098c842420384c6405a040c08100e10806144807083cf079c03841ed83da01c20f2c1e500e107d613181f483e3098c0f841fb84c60b020f1c2b700e1075e131860e8387098c30840cd84c603320dec29b00e106e63018070835f0a4c03841a784c6182a0cfc2af00e1032606480708197032c038419984ba01c20bbc17700e106360128c2e831300440d8803b0312006423e84d726c22aea0c4cab519ce4324672407b831222fa028c4ed0e4d012e008804b0ad650ec18d8001063625ea025c07b0022405c462856703ea012c226800b12a60c6c038803b02d6014203dc011202e23142b381f50096113418d8701007601ec428833f273101ee00888c50ace01ea028cdbf294e01441338e3308763cea0bfceab1c9609cc741417b92de27744ef80d526a5049e2f0805680fb06040a4848f0d8613dc17d832f15de48d496c92db264612c437c86f710ca049c3f086db0dbe152c03e417788b20bc2085c459021505d622c817482b711640ad406588b201920b9c4590efd059e22c88e882a71164883414b88b217f20a2c4590e91050e22c86ae827b11648ff413188b224c2095c4592959046622c870481d3116482b40d388b221ca05ec4592351028622c90de811b116484c408b88b244e2041c4591fed020622c8fd080af11642a2402b804a00ac66b8aa119ba0354632819b166100ae0158025182900ae015830d0102015c50e4081861a03a202bc0d514a900ae012800913ee27ec4ba80d52192263a012c1c90435005e0e48286802b138484d40098012025415c949703860d3401b81988013070c757831b00ae070c0048017092e022c1eb88ab038600440d1860f002a0d0a00bc009038602041518019002d00260158057001206e401291630076020c51e8075033d020e28b91630386202400880570c1e00e458f87450202020a012c32d0056015c004801100e228ac012808d00322e645ce818d23f5009600880570c1e0f5c04581c3092e22ac02b81a3004900ae02b90a90666070c1a390a7006e11dc8a3802a811b28fc00c8b9e8117076c0ea88f502720a2a02bc05700b60044004807103721b7469c81e3147a28c45098167147d015e15f80570116125c0e18011094a06bc09c81190d6607d2045c1c3002201c46cf889d011642043e2405783860afc00880571ca2125c3ba805b001202343e2817302ee471c95e815102a6130c262844b0dba158ca1d80a102962d9c0cd8abe814300442b186110bb6070403882cb062a0cb405e408d827200448ad81c300e2212419680bd057e0c0458f408b802201c46cf80cd1139015e22c877500b60afc00481c3002222bc7288a3d146e28c40bf8a2f1426102424286dd147e0cbc3638144804b005458f401780122d8200ac015002e04043a28056802f005401d82bf057200240e18011002e049402b85171012020c51880250e2628bc1fd841f123e0efc5194083857e0ae4004801100e2020c5d1957d1725020e28b82b90012004403880830be204ac6f34083972a2e3c2f980bf1af5015e15c800900ae02060048a2a80af00645b04025947a28c451c8a2f0bde4f1200bc03b057e0ae400481c3002205cc94893b9020e009481181f5287a15ac0fd8081003e005c00c80571aae3e2200bc0170bba3eca040c1c302e6041c3a240258386069a00bcb8b1722102c5cc401588b2005415f82b90386004403891631d72125c09c87fd012e041c07c811908ea05443598025287651540ab87a4802b116415c81c30022129400a80f902e6005c098802520ae02a41018fc4802f070c07c8173002e049415c80090076050c0a8817b0946007c5fb8e7516e1015e00c8056802b070c0088071057212943fa40098386004410480810012034c0b982cf04020052040c0090412070c00884a501a5005e00891630105002604580ed011a025c040810701f2028400b82090386004403883470e8a00243fa901728ce3d342b582791b4e)) (q (ReplayFast.packedGroup 6 0x5ec7af4033824600ca13ac3df0af509861cb83cb26b2475212dcc210802305211dc17b1ee101160bd84ef1dce117c13c80451a1908be0bd8f90844705ec754421b82f63522030c15500c205e210cc17b208d085e0bd8720841f05ec757420182f655e20bfc17b02fd07f60bd8e6c83d7108410c41e782f6361a01fc17b007d076e0bd81ea83a305ec08c41cd827a47e20e4c1090189071e07b80c4806300c410041c188c64a8a09bc701026d06ae2b181a78bb6069a0d4c42506dd068e3848056823304647af418b83c619ca0c3c1d9052905f6020822e816723f41e580b31ee905de07e80c482df300c06a8a5082bf067c70c4147962a103458741418196079a08cc0a3015305ec6f640a384ea022e0bd8f9a810f175404540838ce61d7433740679e223d2c1358dfc80b70e64421875911d900e605480cc805300e4043400f8052009400740298936016c0b7858900ce214c01c84ff09d63f8c35594fb276a00a420f8707038e0a5c0b1927100e2178412d400fab46003a014c49b1ff603fc289400f801e00a424d841f0a26130c938862710a6189405084bf242a016c0b7858900ce1b2c01c8bd529660a6404181bd01ee03940d58fe51145020e429800f0052126c20f8513098649c4313862501421b2c37784bf00ce13fc93393851cde54f408783ef08f2051c53280291a9e003c24d841f0a26130c938862710a61894050814102320cb402d816f0b12020c58b82a5133a233c0af8e3e81074ad44e689a1188900a624d805b02de16240338853001e1b2c01c80a3276a1314406853500521bbc2c18127014a391404140a38e0e05dc24d805b02de162403388530d0600e4938853500521af40be8b0f13162c5c58882a5133a028c1df84010252120c90284251c8202dc16d81bc82fb046419689bb263626846004119801e04620bbc49b00b605bc0bb858914aa301453085ef14ae3ed20bbc49b0d961094297817d0936016c0b7858900ce214c36580390a1e03fc0de81630ad617940bb869b0dde049c406417782de214c0d4932082df126c429800f00b61b2c01c86fb09da083c939869729aa094c2c1817680cf126c02d80670b124314084948c80cf00e4033808789da5352033c85300b61b2c24d803900ce3f8c90a851301e203f426084c3098a49c404394a10a6a00a43778127029a391418940878d96019c7f1849b0a5e144c2619271242a03f408181c90e8a016c01c8bd50dde160c8208e971c4e067c0a68223078e4e5459a8f231c7636147808f850ab20732033c05b0d96126c01c81010212109420f8ffb098649c429a80290dde160c0938e270299003e02d849b007207540ec88f5001e1c6c2c4814d014a03f498f400f91ea07640ea805b093600e438d800f0b120292007c0390936016c47a871b00ce248449d893303b2075400785310d9616241b795b1124a053449685ef08160d740808fa480cf14e436582b91145016e00c849b007208ec0ed81d90532466a01bc1c9000100ce04388be806309040fd401f8cc24ea200bc17b1a4d00260048017003e00c41a081c9002200045809382806300cc00f817b00620042019c017003e00dc0c34023802e007c0b78010803f00240e485db0046156c2b18033003e016c18d82f280b7176c03380228067176c0198023802240f402d81c2803f019c02d896100120c6c2b285630ab6159c00b801103a6085c9ef82b90206042401183b703f2440c0ab84ef01de007a033c0170022075c15f8567002200ee0bd9376801b002c0b5400982f600342ed80110012070c0eb8017057e159c0334009802200342ed805b207a158c0c58565034613bc01d800903f9068e006805b0022176c81e85632205062e008800d0bb6016c81e85632752068c1a383050521019e1318010801b00341a682bf054d0036033800d002e0742033c00d002e019a006c037054e005c008821b045e0aec020800d022a098421092c2801b0a9c02d8011006e08bc00685670382070c2eb8331031645a2153c0110346005c1c580110346075c00b93830572012a00bc01701ee03e40dac17b0699005e0da895302f60ae400b8000836b232c00882a302f603f40da42a382f60b920dac1b5068d0a8609c8e7684df3f3c1de813c83d307a46c941d383ae17643e58563207904b6005812c81e707040e9403180620b9205cc16b00161a12018d0470bd60e2a00cc01917e200945f3401997ce00640798ae4803300c400c82a2806300c45fa90a905422fe2018cbf300622f745fc4031802223dc4798a4f03021374426814f104e20a441594830f8e1e1485f8819221225845fb8ca322ea065c05c8031001209bc4dc42a382f60a8c5fc833320e90a8e5ee8bf4803342a45fc817b11ea293c00c90c90fae2fda150c009061a26e2046d2732312160c312808c828b435408d8144824f0764093405180720142010c02111e90a7e27582a482e714b40b941a98d9e06a20d7c38b035d0a6e11c8be6837b2dec0de429989860f4214bc4eb0072110c4899505204a2dec03842958a62075429f81c31dc50a4e260922c851f118428d413181d204c2146c41d0441079e0f381bc84c73a0c44a8da484430fdc1fa84612301045e08b8dc483df36c476682751d19049e2be812683430784087419b98162b9c8648c08832318540c8417b807205ec01b8bf082f7) (ReplayFast.packedGroup 6 0x15c20e837d093254f4a528905009206f204ed2ad034a0d7414081290471020e02b841d010613041fa80c10106130420c82af09da1354394954700ae144460d82bb00fe0d241498351053e0d141a18d650d86202c956887b0b1a250410f408380ae107402f8041010608c415f408387e20fd4230851501e203940de405f8082015c0a680a503fa078a020c041023a015c20e805f057a058c08780ad03d604c202fc41d02f6047402b805f02c619cc33780830ac2049c30e849b02e6006202fc0af098201040bd82af09d6499c20e809d01e2017c1fa409d808205ec15780af09d6499c20e814300bf19740b04041815e130420e805f07e60e14020405f80be0106020817b00ae10740c2844701390616121823f0ce505ee05784eb24ce130420e8499248a54f4075851a823b4e140578729098a130c288811c81b306ecaaa40af81b202bc20e80570315047e3948613293a01fc157829306a20d340c282a481bb42c491940d981ba03640bd80dd015e015c20e811f057a03b4101929b06af0584157411f8cda08940b140018002047a0a3c001028d00c6000803086ab00046044353800232421a8c00116390d3e00086d4869b000458d434b800224020efc00103bd0d260008958868f00044b243458002233a1a1c0010bc50ce60008b34861f000447c429b800223ea0e5c00103950a4e0008b0e851b000464b42818002278a139c00113d9092e00089ee8473000453c422180022a12108c001150d07d60008bfc83e300044dd41b980022b9a0c7c0010671059e0008c0a81bb02bc02b841d0ce6078c20e851101ba44d481282af002e02bc27d8729057a059c020816082cf00040ea81f503e214ac0c78239099e09ca06ec4cd01b9050602b86728263079400c40af815e04c426784cd226a158420e92130a221ca410885c7057a090c0879385023904c620e80dd95b60fca057d1350ac2107490981d500ae059c30e865d0eba02bc28c80dd01ca058c11281410261069e017815a82cf107402b81670cdd05ee02380cc82cf03c428c4057883a015c32a8143044203ac20e80570caa105c1578fe32a9605ea02bc41d00ae4a6c1578fe32a9605820a1c51b0a321184485411d80020a6a063c839049607ea002c0e301ee001202bc293083a015c2b381b9018e08840768670818f196414b4057883a179c06381d51602010433885d50c42015c08e841d0ce2188430a8729088e059a08ec1d50242047437e84ed02860c3a0b3c1d500ae10747f1806f0a220d0c24d8173034d031e20e8fe313661ca42238d9900de179c288834501d6040c1468211018e06bc30a85d500ae10d41a381c30686059c140434789f60484276805c8687000412482bb06862c741a38b1a868700041a18c09068f1b0c34584e10dea51ec91d434380020d0a1a2c41d067d0d0e65b8a8713de05248ee433f867e0aba149c41d01c603dc28d82930a3101b623a806c833300045ff416985e60aea074c169003102d645f80e90256066405a4097812e0aba0c8c5e703210d0626084cd05e1066e000819a867f3b2476183951d75026e04d82ae86670ccc234935e86673a3476181011b610b6638082f080ff000403f425183ca094215fc1e30cdd0aee0008c0680a31a0c02842b98bde022a158c6a700310abe0008bfa84e74cec07440d381a600620fdc00116b506d6330817a83570b741648397060105be000816e834f39bc16c417b8612079c1cb822e82ef00041a04151800207ea097c0fd041d012e0d593af034d00de0a8812f02f100ae0009338804b0004601402380022942008cf731eee0f3c47e4009980a00060128011004600040258037066600240e882bf067e02ec1ed802a806f0aec01b82b08003008c0bb9449057206d407b8025000105de008800902ee002415740238046083c07e800902f5008e011827300210a4614b8273852209cc176417b807e004208cc22703a1012e004811902f6012a01bc103006d05ee11f800082c305ec0b0418782f6061a0a0c17b02810d060bd8dce83d305ec0f4403782f600da031c17b00c50cd60bd939c84c705ec131433182f61eca195c17b0f4d0ca60bd87a283a705ec0e9411d82f60472193c17b14f908560bd8214841705ec10540c782f6031a038c17b00e1006e0bd801a82b705ec0ad42f382f60bca13dc17b04f50c960bd838a864705ec25e416382f6058a190c17b1f1906f60bd81bc863f05ec9cf431d82f64e6a18dc17b27490c660bd8dbe835f05ec0d7431782f6370218ac17b1dad0c4e0bd8de4862305ec691430f82f61c8a185c17b1bc10c260bd8f86860f05ec6bf430382f63cea180c17b1ea90bfe0bd8f8285fb05ec79042f782f63472178c17b0e490bbe0bd8de885db05ec78242eb82f63c0a174c17b1df505360bd814c814b05ec05242e782f63482172c17b1a3d0b8e0bd8cfe85c305ec67942df82f63d6216ec17b1ead0b6e0bd8de285a705ec6d242d182f63602167c17b1c1d0b360bd8e5e859705ec6b342c982f635ca163c17b1c250b0e0bd8e0c858305ec6c942bb82f60d1a15bc17b1f2d0ad60bd8f24856705ec70b42b182f60d12139c273011504660bd811900210abe0bd90470021047e0e5811e83fb03f40fe42a982f63a9a153c17b1a550a660bd9382800705ec001429782f61c3a000c17b00010a560bd8f9c8523))) (q (q (ReplayFast.packedGroup 6 0x2840a981a28063002403f8146805b2c04001402783c6083c0818002801b024c0194003800604bc0224003801a079c0138963005a00c401a8039009a0ba41618003007e02b418d855b04a6019c1e58397013e014c1ef82750ed61da43b787d50eae1d7c402836106be01dc06184110aae1fe201fc027000600d401f8044809b0134001c031005a000a026c02d008a016c01a81e70072009c0f4826b001a0c0c2ac8963008a098418d803f8212573201cc031008a4f7c01a802701e2573201ac045006a0b0407882d2806b011401c81e7004e00341858031005a258c02280ad05b60e5c02981510aa2082418b8079046a1d4ca0a82ee806300b40f3800d004e258c022808b006200d4056862914420e5c3ed875b007e0134198805300b601e2026d07102a20c5c104805500f100fe0458a210fb61d6c1cb8277007e0cc48388151062a0824476403f8aa6016c1304035804e00d4022403982120b4a018c30b04ee0ba2016c027007e00340188044804f00340228027005a00c63328663015900b605481e700720034022802d015a042401882cd0dca088a018c045001a0134056402d804e00c4022402783ce00e40068027008a022c056802d009a013c18582fd0dca0bfa027c0f5009e1d1c3ed875b00da0b1c167821d11d901b63a387db0eb6475402dc20902a1013e08b8312809b042408d402d801a009c05680450cbe022c01c81e701f2037418482b701520ad414a805b0559009e0ed808b007201142b082410b6600b433380a9056a0a54117802701820aca016c02d008900e6022901d00720724022800d045602b201cc045046600340a8822b0cca02b2001c0450006075ca878136805b09040a8400d801a011401682bd04060134024803904010136022802d057a080c006803e805b00340228009005a012408080fd0006184c04e932701160c842a683290c860caa016c00d005a085c0068339011500b6006808b067215a4016824d009e1ac49d38127251900b6006802d0052000a01ac109006900b6006814d0ad2002400182b1057600b4317841f051100b60a6808b009a01b43148639005901b621281a903ee04b2026c3230642163c021c425055d00b6177827705d500360558565001a40f40368043005a029c00480af009a0da488982af03ee0aec2c781ce815f00340368141024e4af2055c06d0aca0034116827f017a09ea036c00d03ad010e2b28045001a518a016c56506d602ac006c0a7008a19943318043005a00349338298805b1994331802d056e0a9c11781e707360abc0e08493057a01b41dd40a7808a0cf405380ab0cca198c45040ab83ae050409340a7a8a210c419e80490aca0114236838106fe0ea41d380a703ae08b40a080bd04d1029e01682bd040901160878143015e012419e856528a2124c13280cd02b2029c055804501fe047c236837f075204ac7738130808b075c13f80bd0089047e0878143015e0cf4a28849301fe24644508227052d03fe0878143015e109c19e40af815e03fc001411d8276096a07fc0af0286075c057814304fe03fca468143015e050405694fb2a6103fe08e80af0012050c08780ff084a075c862827f055e0aeca98858f11960c7208ec4fb015e050c08781d5008e159c08e80ff084a075c862827f207a03341578141017a07dc08f8fc2823b043c0a18953015e002405681570b5a15f4157811d0355055e05680af0286055c24c849b2a61055e0a180af1cb6075a057c143021e02bc1578427052202b498682268287043c14893850431043e08781d0828313b400141319782070a095c4c30bae02f40c6410f821e0c9208fc2e105ee0e64188410f821e4ea401d410f823e043c21382af05224094057410f821e08943384127a9f6000a08fc55b0bb6078408786612079047611786410529046e5e3821a805b00b415782b703ce0e6c11740f9856e079c10e82b4805b0e24056863503c60af410182b705da079c01682b4801b0034a2740dd87124094193402d8a9e00b40f940c181e2083a059c1f508120092057c1b5064d02b61db8356811b109c157407b82520622025c11b00f5000600482af01f203b40838103033e09141118001006a0aa42c7823102ae0aec1f981f90d961184046804a813b184c9334063835e0774031805c810f06f4a7881ae81070df41574075855e107c485949c80a31b642f3805080bf12641574057a5160aba020c32d22d60aea017c029050a158c897808723c900460598010800b10742888057008200bc02f81e3037a038c00280f70c2a306c4ae82bb00ea0fcc260811e80eb0aec309872906fa0abc1a4807f05260d44152834301ba3cda02fc41d00ae0104017805f050e08c40de818302060a3a02fc0a501f20532017c0ad055e020caa3805f0082015c288841d005e118423d849b093a097c05782bb04921aec0de80b7013a163439480c100ea0d34110828d04e60d2c0c087fe813b10740178461015e050203ac07501390306108824b183a0d44094835d1561027634586c3013900be05680832a8e017c0208057083a00bc2a6865d03c60abc10583230c52002c1cd839506da0c1a017c0c1083a144c261805700be020c02081bd041a0e140ec85110e5204ac00c818f005d03060208057083a02bc0de85130a36130493c40af8106107402f825f03c502b604195470082) (ReplayFast.packedGroup 6 0x942148027009e00ac0888207007a012c232851a805700340df8001004a10a43098393004e0aec015805506aa000c07181e104921a2c18c402b80020d5404585f503e9009602c804c802f0034002819903ea12740dd91a506aa27fc0159296801b07d403b81f1004a005c1fd840d08120ffc04b8009006a06640138083008a011c1ad803b05760034124805d24ce483c024805306a9005e012807f02de06e40c0802509ba142c41487852ab6005c0fd882d10ae168403b81f1053611f4018801903ca08dc16b8035013636340338125032610fc05b819f00da023402083cf037a06bc2c6803300720024182864b010e014433f8006806305bc0dc8181004a137428588290f0a556c00c801703f600dc037802509ba142c41485a103ca0b5c018806c806f01bc012801703f613740b7850b105216843c281b9053600dc00c406783ca05e40aa815e806f10e40c084dd032a065caad8125016e01b40f2819f04e208f414582d7037a19ec01c8050802f009426e816f0a1620ac40c88290f0a06e40c0807703e2005c03781952ab604940358009004e0034124847d003200dc15d833b00ce0b72035c02502de06e403b81f100fe20a43c28195024a0604aad84dd003200dc85582ba806f09e423e82090302128c9349577006e0554a488bc900d6059c19681b70e0e07b40ad401780ee07c403c8ec304120b9c16882e502da040c0b88eb3002d01e601284dd00f20024046842103321cbc1ae807e80f3009403c807f801a092203cc02509ba142c41587e708fa00641d28279041201dc0f88035012e086c170810900d60b241658213047501de01280d502ba05da03ac08300820112030c05f00c10136026808a80db067c128406787f60b14415881924fe42ac046800880cb035c02540638b2a164c15d839300110186021851480bb011c993804480b7020c03a405980020ce202bc1d904dd015600080f2801b0354006405380020852028c0010101013e0008186809b00040eb404787760aba022c3b5055d010620d82ae807f0244157403b8b720aba01cc5ad055d00ce2db82ae80370214157400d803206e40068355089207c41869185007601040b3400d8372060414d870d03361c1c09f8039024604e401f82bb0066121ca7c8827105640443fb881923a20cb400d800d008a1cec30a862308aa066435981f500b2015a022c47708e605d40fd927f23420abc2c682aa801b0aec14d84dd001242ac91e81fb08ee0034418403f807204e409184970a061c340cd82790372053c14d8431036239ec87186cb01a600240ce888303ea1304030840d1abe02d201dc503069d00e628181768067060415d8adf017e07d2018c5bf055d00b636183770b1e122c20292492402206437980508057108c157401f8abe40fa00bcf631ef2084c794400783be02ea000c007000203dc00140018002005c00f80630061005e001801709f600c40008007003e0414289845d0065005e0158031000e072c2808016805700c42b3802d0005001e01580c50056001c000938502fd00ae003800301f600f40ac802b0ace254c04c800104524f6419f402b80020a8a003c00103de001c000801f005656fc171805c802f000400f801700670174192402d812a0a0a015c27902fa000a003c26300030004015801f0e020bc4332822e800300b4000802b0066001c19a4033805a00040e4402d805a00040158299020208ba000c01f0e0200c4001823102d602c422f85db27be05440ec8107020608fc04c80950a2a00042808135028900ae0158027055e002420581f48063007c16c402b803e53ec0138009003e047401580f12942074c1a0402b804e00ac0a88009023a528426784cd09960df427e83fb0132472c08682bb049e00c40d683b48057009c004811d01be054401891cb0575007e26084ed003e0fec01980270012047401594a121ea0df407880ed00620544ad282ba806700cc277803b24ce007c01c803f008a0abc02383950616028c180404785be028c1894045803e00cc01c8003098213b401f81ef01d60feca50811d0ce6002201fc0330076000c9c281c68073007c276803901660aba01cc03b045200cc2779267003e0fec27684c1007e4c3485b80090576047494f94a121ea089401c8030807f00ec08c80338076159c38e801f09da130401f8047064a4ea401982bb008a159c023832507f60682023c3fb004e095c004811d253e00aa01fc03b0ace1c7400f84ed0982011c133803f00660aec001804584520bca01fc3fb0012094c1fa811c80770a4400f83fb09da130401d802700120474015929f2942095c12c80ed063e0eda01dc01f09da13041fd802700120474015929f29424484073820a80570abc015840b06a5007e117801f020e000a00fc01f007602dc0e8403b845e007c05b871d000600ec580856704520c9414193a9250a05a201dc1070075001e07e8006803f007c00180fb045d007e01f8df703a20c9401d871d003e4ea401982f5057500fe14e8332807303940b1403381d200e401986a7004e0a4412e81d0807300cc35381210072009c14880b9064900e60908039004e0a5a019c2170242009c1488039064a02e410b85fb0c0207540a980650dce128c8e08032807317ac947895280674a3c30085fb024209b40b580330eca09f4063403589420aba019c55b0b46)) (q (ReplayFast.packedGroup 5 0x36540cc4013801606e2003c00d000a071400586fb291206e40068249050a1a0c4af880720224c6c1968021005d00160068005083e0664006801306aa001c00a945303e10056003800d000a010c1bb81f5077e10a4004801306aa431415d858f09160fec005801506a2092c2248249085a0b543f186c5029e44ea00ac6170059001e0068005008607d4214800900260d5420f83fb23be09242489095000d004e0fa800d000a10a41fd8043083e00242f784e9001600340dc8199000e0efc1bb800f05765584245858f04921f94275835b0542110ca3c81f1024a1a0c8ac4005801600343098977037207d4124801d06aa004c0028009004a005c030803f012e006c26181f11dee0cb40d3400580de0034002839303320aec345807b03e2025404b81fb00c61e0a009c00b03ea00741aa800d0c26092400982bb002a02dc00180c90196007c0048005004e066408989ff01c2017c034805c803f0034309824903ea558402f805d010606642008ec2803b0034276910f00c2002400bc40b1d8500560068613049207d408a8027001200940cf81fb002a0d5427695550039005608a802700120aec012819f03f6164408680cf053a0034309824903ea55842f7805f002a066496183bf080201743298375256e215200ac00d00be01d402d8083003e011a009d21500190046149828104aa304a005c015005200340df800b002200240fa84d10065004605b8031001a06fc1c9910f05760d5400b8be303e1002e00681bf0052184c00a802b03ea002c0138393037a0aec0f2926703f60be4008400b80120054014800b005607d401a8163037a07b4009403583ea002400a8029005600340cf81fb006a13b40194035806200340df80d9003b018404481f080270a6c00681bf039a04f402b80cf01be449419681990d26059a005c02b001a06fc009800b003a035c0648065022211940138515001213b41aa82b903e900a600a800d037e0fec2148043083e002400681f5000e00a4019c2b906a9001e0cc83bf001200340b380070ee60d54862802d0575005600681bf002a10a4021841f001200cc00790c503320d540fa877302cd00ce006801500860aec24584290012163c20f83fb0bce07d40cc84e709ea0efc1bb87e506b60d74124849109d60a84ab4947903e21ac417d87df29da4e8468c4015801a06fc018801509a20d52018c00d037e184c1244015801a06fc00a921505750056386802b001a06fc3698015266a06cc06780df01b6035c14d81f5033222fc06581ed00620454037839f007d00c6013819f01da1f0400481fb29de100407740158bce0cb400a833702cd00ae00681bf0006) (q (ReplayFast.packedGroup 4 0xd52004c00d000a0714001824903e2002c0dc82bb135a059a001c00d0002010c00281c50016003ca468355037207c41248167065e3bda000c013001a00140e2800b00120004001834700de03dc082801505260a0400881810292123424884eb200e23bc09284431be2194200ac0bf07fa0b6a004c013001a00540fa80170b1a164c0048429004e3f8c33986710322092200bc0050026005400681c503e2002c0dc814903ea0ff400b82bb00e612343da919304921fac6d0875122b9005e039848d0b2a35ac068401583f607940cf801306ee003400281c500160a6c0dc81f103ea052424684e7077e0ff400a8249092213ac00b801b003a06f40528071016e032400f86b307a5007e14d81e5001a1944221947902661a8412381ff02150076275849103ca067c2f395690fca0d6ca3c86a10d56091c036858102964e8200dc4eb0922123403780f7011e0e8c0de87eb2ad21d44328953a802f00340fd8015049207940cf800522ca04147f14015802607d41fe800d000a07140f8800b06ee04a41ae877b002a1634037806c802b06e40f88149091a1e040b24013801a00140e281f1002600340cc841f001a002c0dc8167061e00541aa948d00fa0aea00ac00b0372060488281668027003400782bb000e0d540098181002a452c1244015801a) (ReplayFast.packedGroup 1 0x118019001a00040218fe3001a00140e2800304920aec00581b903e2060400480072296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31706 : (runProg 6 (evenMask 217) (s31706,get4 s31706 0) p31706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h30 h32 h64 h72 h78 h87 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u87 87) u91 91),Z5044,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2052,(R (R (R Z5545 u23 23) u32 32) u87 87),Z2052,Z2052⟩,⟨Z2771,(R Z7037 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z172 72),Z3880,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1128,(R (R Z5153 u32 32) u78 78),Z1128,Z1128⟩,⟨(R u43 Z2245 43),(R Z5754 u32 32),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,(R (R Z7333 u16 16) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4388 u23 23) u87 87),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1494 93),(R Z5241 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7457 u30 30),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4920 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),(R Z5378 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z6850 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,(R Z7776 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z5067 u78 78),Z1001,Z1001⟩,⟨(R u72 Z2085 72),(R (R Z5567 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2819,(R Z7177 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z200 1),Z4100,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1222 u8 8) u23 23) u32 32),(R (R Z5171 u78 78) u102 102),(R (R (R Z1222 u8 8) u23 23) u32 32),(R (R (R Z1222 u8 8) u23 23) u32 32)⟩,⟨(R u107 Z2277 107),(R Z5772 u32 32),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2982,(R (R Z7358 u16 16) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),(R Z4554 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1554 93),Z5280,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2495 49),(R Z6580 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3206 u128 128),(R Z7532 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4943,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1861,Z5412,Z1861,Z1861⟩,⟨Z2654,(R Z6921 u16 16),Z2654,Z2654⟩,⟨Z3495,(R (R Z7814 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1028,Z1028⟩,⟨Z2178,(R (R (R Z5609 u26 26) u32 32) u102 102),Z2178,Z2178⟩,⟨Z2850,Z7279,Z2850,Z2850⟩⟩,⟨⟨(R Z268 u8 8),(R Z4176 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1249 u87 87),(R Z5198 u32 32),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 Z2315 109),Z5798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R Z7386 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),(R Z4592 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1665,Z5302,Z1665,Z1665⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,(R Z7601 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z813,(R (R Z4973 u23 23) u87 87),Z813,Z813⟩,⟨(R u45 Z1898 45),(R Z5438 u26 26),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,(R Z6950 u30 30),Z2675,Z2675⟩,⟨Z3553,(R (R Z7852 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2228 107),(R (R Z5629 u26 26) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,(R Z7314 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),(R Z4276 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1356 u92 92),Z5219,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2335 45),Z5848,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z7411,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z585,Z4712,Z585,Z585⟩,⟨Z1754,(R (R Z5335 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,Z7667,Z3375,Z3375⟩⟩,⟨⟨Z906,(R Z5012 u32 32),Z906,Z906⟩,⟨Z2015,Z5505,Z2015,Z2015⟩,⟨(R u113 Z2720 113),(R Z7002 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5052,Z989,Z989⟩,⟨Z2060,(R (R (R Z5549 u23 23) u32 32) u87 87),Z2060,Z2060⟩,⟨(R Z2781 u102 102),(R (R Z7058 u16 16) u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z176,Z3884,Z176,Z176⟩,⟨Z1134,(R (R Z5157 u78 78) u102 102),Z1134,Z1134⟩,⟨(R u43 Z2249 43),(R Z5759 u32 32),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,(R Z7339 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z399 72),(R (R Z4398 u23 23) u87 87),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u93 Z1507 93),(R Z5245 u26 26),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4924 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1837,(R Z5382 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3455,(R Z7782 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z5072 u78 78),Z1005,Z1005⟩,⟨(R u72 Z2095 72),(R (R Z5574 u23 23) u87 87),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2834,(R Z7183 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u32 32),(R Z5175 u78 78),(R (R (R Z1226 u8 8) u23 23) u32 32),(R (R (R Z1226 u8 8) u23 23) u32 32)⟩,⟨(R u45 Z2300 45),(R Z5778 u32 32),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R (R Z7365 u16 16) u30 30),Z2987,Z2987⟩⟩,⟨⟨Z472,(R Z4561 u32 32),Z472,Z472⟩,⟨Z1563,Z5284,Z1563,Z1563⟩,⟨(R u113 Z2506 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z758,Z4950,Z758,Z758⟩,⟨Z1866,(R (R (R Z5421 u23 23) u32 32) u87 87),Z1866,Z1866⟩,⟨Z2662,(R Z6926 u16 16),Z2662,Z2662⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u92 92),(R Z5096 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2204,(R (R Z5613 u26 26) u32 32),Z2204,Z2204⟩,⟨Z2859,(R (R Z7297 u16 16) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z276 72),Z4194,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5203,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z5812,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4620,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1675 u128 128),Z5306,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R (R Z7629 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4977 u23 23) u87 87),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨Z2679,(R Z6962 u30 30),Z2679,Z2679⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,(R (R (R Z5119 u26 26) u78 78) u102 102),Z1099,Z1099⟩,⟨(R u107 Z2233 107),(R Z5636 u26 26),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2887 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4313 u23 23) u87 87),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1361 27),(R (R Z5226 u23 23) u87 87),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2339 45),Z5866,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7424 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4904 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1772,(R (R Z5339 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z922,(R Z5017 u32 32),Z922,Z922⟩,⟨Z2021,(R (R (R Z5512 u23 23) u26 26) u87 87),Z2021,Z2021⟩,⟨Z2737,(R Z7006 u30 30),Z2737,Z2737⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z5056,Z993,Z993⟩,⟨(R Z2071 u8 8),(R (R (R Z5559 u23 23) u87 87) u102 102),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2785 u102 102),(R Z7098 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z180 72),Z4064,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1140,(R Z5162 u78 78),Z1140,Z1140⟩,⟨(R u107 Z2269 107),(R (R Z5763 u32 32) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2970 u26 26),(R (R Z7344 u16 16) u30 30),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u72 Z403 72),(R (R Z4412 u23 23) u87 87),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u93 Z1516 93),(R Z5270 u32 32),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2479,(R Z6416 u30 30),Z2479,Z2479⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7487 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4932,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1843,(R Z5392 u102 102),Z1843,Z1843⟩,⟨Z2646,(R (R Z6877 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3462,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z5080 u78 78) u102 102),Z1009,Z1009⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5578 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4132 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1240,(R Z5181 u78 78),Z1240,Z1240⟩,⟨(R u45 Z2307 45),(R Z5785 u32 32),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2991,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z489,(R Z4573 u32 32),Z489,Z489⟩,⟨(R u93 Z1601 93),(R Z5291 u102 102),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2510 113),Z6717,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3236 u64 64),(R (R Z7565 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z774,Z4961,Z774,Z774⟩,⟨Z1882,(R (R Z5425 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2666,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3519,Z7835,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R Z1041 u92 92),(R (R (R (R Z5105 u23 23) u32 32) u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z5617 u26 26) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z7303 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4214 u32 32),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1342,Z5207,Z1342,Z1342⟩,⟨(R u109 Z2327 109),(R Z5821 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4648 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5310,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6777 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R Z7647 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4983 u26 26) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,Z5494,Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6977,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3632⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,⟨Z1107,(R (R Z5124 u26 26) u78 78),Z1107,Z1107⟩,⟨(R u107 Z2237 107),(R Z5641 u26 26),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2891 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u72 Z387 72),Z4352,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u27 Z1383 27),(R (R Z5230 u23 23) u87 87),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5872,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4911 u32 32) u78 78),Z609,Z609⟩,⟨Z1781,(R Z5347 u26 26),Z1781,Z1781⟩,⟨(R u49 Z2578 49),(R Z6819 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3403,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z930,Z5023,Z930,Z930⟩,⟨Z2043,(R (R (R Z5516 u23 23) u26 26) u87 87),Z2043,Z2043⟩,⟨Z2749,Z7018,Z2749,Z2749⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R (R Z5063 u32 32) u78 78),Z997,Z997⟩,⟨Z2081,(R (R (R Z5563 u23 23) u87 87) u102 102),Z2081,Z2081⟩,⟨(R Z2810 u23 23),(R Z7173 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4082 u32 32),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1146,(R (R Z5166 u78 78) u102 102),Z1146,Z1146⟩,⟨(R u107 Z2273 107),(R (R Z5767 u32 32) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2975,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z414 1),(R Z4436 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1547 93),(R Z5274 u32 32),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2485 u128 128),(R Z6549 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7507,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4936,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1853,Z5408,Z1853,Z1853⟩,⟨Z2650,(R Z6917 u16 16),Z2650,Z2650⟩,⟨Z3467,(R Z7791 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,(R Z5084 u78 78),Z1021,Z1021⟩,⟨Z2155,(R (R Z5584 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2843,(R Z7255 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z255,(R Z4156 u78 78),Z255,Z255⟩,⟨(R u72 Z1244 72),(R Z5188 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u45 Z2311 45),(R Z5789 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2995,(R Z7381 u16 16),Z2995,Z2995⟩⟩,⟨⟨Z501,(R Z4580 u32 32),Z501,Z501⟩,⟨(R (R Z1623 u87 87) u91 91),Z5297,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2514 113),(R Z6732 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3261 u128 128),(R (R Z7588 u30 30) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z809,(R (R (R Z4966 u23 23) u26 26) u87 87),Z809,Z809⟩,⟨Z1887,(R (R Z5429 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2671,Z6939,Z2671,Z2671⟩,⟨Z3545,(R (R Z7845 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1067 u29 29),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z2224 43),(R Z5623 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R Z7308 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u72 Z330 72),Z4250,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1352,(R Z5214 u102 102),Z1352,Z1352⟩,⟨(R u45 Z2331 45),(R Z5832 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),Z7405,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4688,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5327 u23 23) u26 26) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6784 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,(R Z7655 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4987 u26 26),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1968,Z5500,Z1968,Z1968⟩,⟨(R u113 Z2713 113),(R Z6994 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1122,(R (R (R Z5149 u32 32) u78 78) u102 102),Z1122,Z1122⟩,⟨(R u107 Z2241 107),(R Z5650 u26 26),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),(R Z7328 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z391 72),(R (R (R Z4381 u23 23) u32 32) u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u27 Z1422 27),(R (R Z5234 u23 23) u87 87),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6066 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4915 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1792 43),(R (R Z5374 u32 32) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2590 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3433,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z934,(R Z5032 u102 102),Z934,Z934⟩,⟨Z2048,(R (R (R Z5520 u23 23) u26 26) u87 87),Z2048,Z2048⟩,⟨Z2757,(R (R Z7030 u64 64) u128 128),Z2757,Z2757⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u87 87) u91 91),Z5048,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2054,(R (R (R Z5546 u23 23) u32 32) u87 87),Z2054,Z2054⟩,⟨Z2773,(R Z7054 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z173 72),Z3881,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1131,(R (R Z5154 u32 32) u78 78),Z1131,Z1131⟩,⟨(R u43 Z2246 43),(R Z5755 u32 32),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2946,(R (R Z7334 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z396 72),(R (R (R Z4390 u23 23) u87 87) u102 102),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u93 Z1497 93),(R Z5242 u26 26),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6285 u16 16),Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R Z7458 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4921,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1827 107),(R Z5379 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z6851 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z7777 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R Z5068 u78 78),Z1002,Z1002⟩,⟨Z2092,(R (R Z5568 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2821,(R (R Z7178 u16 16) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z5172 u78 78),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u107 Z2278 107),(R Z5773 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2983,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z455,(R Z4556 u32 32),Z455,Z455⟩,⟨Z1556,Z5281,Z1556,Z1556⟩,⟨(R u49 Z2496 49),(R Z6582 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3207 u128 128),(R Z7535 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4947,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1862,Z5413,Z1862,Z1862⟩,⟨Z2659,(R (R Z6922 u16 16) u92 92),Z2659,Z2659⟩,⟨Z3496,Z7818,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z5093 u78 78),Z1031,Z1031⟩,⟨Z2201,(R (R Z5610 u26 26) u32 32),Z2201,Z2201⟩,⟨Z2852,(R Z7293 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z269 u8 8),(R Z4180 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1254,Z5199,Z1254,Z1254⟩,⟨(R u109 Z2316 109),Z5805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1672 u92 92),Z5303,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6767 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,(R Z7603 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4974 u23 23) u87 87),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u109 Z1930 109),(R Z5441 u26 26),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,Z6954,Z2676,Z2676⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨(R u107 Z2229 107),(R (R Z5630 u26 26) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,(R Z7315 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z380 72),Z4298,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1357 u92 92),Z5221,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2336 45),Z5854,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,(R Z7414 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R Z586 u16 16),Z4716,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1755,(R (R Z5336 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6794,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3378,(R (R Z7677 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5013 u32 32) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2017,Z5506,Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7003 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5053,Z990,Z990⟩,⟨Z2061,(R (R (R Z5550 u23 23) u32 32) u87 87),Z2061,Z2061⟩,⟨Z2782,(R Z7066 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z177,Z3885,Z177,Z177⟩,⟨Z1135,(R Z5158 u78 78),Z1135,Z1135⟩,⟨(R u43 Z2250 43),(R Z5760 u32 32),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R Z7341 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z4400 u23 23) u87 87),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u93 Z1513 93),(R Z5246 u26 26),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6314 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7480,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4927 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1838,Z5385,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,(R Z7783 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1006,Z1006⟩,⟨(R Z2096 u102 102),(R (R Z5575 u23 23) u87 87),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2835 u87 87),(R Z7184 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4121 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1227 u8 8) u32 32),(R Z5176 u78 78),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u45 Z2301 45),(R Z5779 u32 32),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2988,(R (R Z7366 u16 16) u30 30),Z2988,Z2988⟩⟩,⟨⟨(R Z483 u26 26),(R Z4563 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1571 u78 78),(R Z5286 u102 102),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7558,Z3211,Z3211⟩⟩,⟨⟨Z767,(R (R Z4952 u23 23) u87 87),Z767,Z767⟩,⟨Z1875,(R (R Z5422 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2663,(R Z6927 u16 16),Z2663,Z2663⟩,⟨Z3505,(R (R Z7829 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5098 u78 78),Z1038,Z1038⟩,⟨Z2205,(R (R Z5614 u26 26) u32 32),Z2205,Z2205⟩,⟨(R Z2861 u64 64),(R (R Z7298 u16 16) u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4196,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1304 u91 91),Z5204,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2322 109),Z5815,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3031 107),(R Z7393 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4624 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5307,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R Z6773 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7631 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4978 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1956,(R Z5483 u102 102),Z1956,Z1956⟩,⟨Z2680,Z6967,Z2680,Z2680⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,(R (R Z5120 u26 26) u78 78),Z1101,Z1101⟩,⟨(R u107 Z2234 107),(R Z5638 u26 26),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2888 u128 128),(R Z7320 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4315 u23 23) u87 87),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u27 Z1362 27),(R (R (R Z5227 u23 23) u87 87) u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2356 109),Z5867,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7425 u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4906 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z5342 u26 26) u32 32),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,(R (R Z7729 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z923,(R Z5018 u32 32),Z923,Z923⟩,⟨Z2032,(R (R (R (R Z5513 u23 23) u26 26) u87 87) u102 102),Z2032,Z2032⟩,⟨Z2742,(R Z7007 u30 30),Z2742,Z2742⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R Z5057 u78 78),Z994,Z994⟩,⟨(R Z2072 u8 8),(R (R (R Z5560 u23 23) u87 87) u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2786 u102 102),(R Z7140 u30 30),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z181,(R (R Z4068 u23 23) u87 87),Z181,Z181⟩,⟨Z1142,(R Z5163 u78 78),Z1142,Z1142⟩,⟨(R u107 Z2270 107),(R (R Z5764 u32 32) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2971 u26 26),(R Z7347 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u72 Z404 72),(R (R Z4414 u23 23) u87 87),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u93 Z1517 93),(R Z5271 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2482 u128 128),(R Z6458 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7492 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4933,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1847,(R Z5393 u102 102),Z1847,Z1847⟩,⟨Z2647,(R Z6892 u30 30),Z2647,Z2647⟩,⟨Z3463,(R Z7787 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R Z5081 u78 78),Z1016,Z1016⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5579 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R Z7218 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u72 Z1241 72),(R Z5182 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2308 45),(R Z5786 u32 32),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2992,(R Z7377 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z495,(R Z4574 u32 32),Z495,Z495⟩,⟨(R u93 Z1602 93),Z5292,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),Z6719,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,(R Z7569 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z775,Z4963,Z775,Z775⟩,⟨Z1884,(R (R Z5426 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2667,Z6933,Z2667,Z2667⟩,⟨Z3521,Z7838,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u43 Z2214 43),(R Z5618 u26 26),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R Z7305 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4216 u32 32),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1343,(R (R Z5208 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u109 Z2328 109),(R Z5828 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5311,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4984 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1965,Z5495,Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6978,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3633⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1108,(R (R Z5125 u26 26) u78 78),Z1108,Z1108⟩,⟨(R u107 Z2238 107),(R Z5647 u26 26),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2892 u128 128),(R Z7325 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z388 72),(R (R (R Z4369 u23 23) u26 26) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u27 Z1384 27),(R (R Z5231 u23 23) u87 87),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5994 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3105,(R (R Z7443 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z612 u92 92),(R Z4912 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1782 u102 102),(R Z5348 u26 26),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6820 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3417,(R Z7748 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z931,Z5024,Z931,Z931⟩,⟨Z2044,(R (R (R Z5517 u23 23) u26 26) u87 87),Z2044,Z2044⟩,⟨Z2750,(R (R Z7021 u64 64) u128 128),Z2750,Z2750⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z5064 u78 78),Z998,Z998⟩,⟨(R u72 Z2082 72),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2815,(R Z7174 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z187,(R Z4084 u32 32),Z187,Z187⟩,⟨Z1147,(R (R Z5168 u78 78) u102 102),Z1147,Z1147⟩,⟨(R u107 Z2274 107),(R Z5768 u32 32),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2976,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z429,(R Z4448 u26 26),Z429,Z429⟩,⟨(R u93 Z1549 93),(R Z5275 u32 32),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2486 u128 128),(R (R (R Z6565 u64 64) u92 92) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3189,(R (R Z7511 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4938 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1856,Z5409,Z1856,Z1856⟩,⟨Z2651,(R Z6918 u16 16),Z2651,Z2651⟩,⟨Z3488,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,(R Z5085 u78 78),Z1022,Z1022⟩,⟨Z2175,(R (R Z5585 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2844,(R Z7261 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z256,(R (R Z4160 u78 78) u102 102),Z256,Z256⟩,⟨Z1245,(R Z5189 u78 78),Z1245,Z1245⟩,⟨(R u45 Z2312 45),(R Z5791 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2996,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z505,(R Z4582 u32 32),Z505,Z505⟩,⟨Z1653,Z5298,Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R Z6748 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),(R Z7598 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z810,(R (R (R Z4969 u23 23) u32 32) u87 87),Z810,Z810⟩,⟨Z1888,(R (R Z5430 u23 23) u87 87),Z1888,Z1888⟩,⟨Z2672,Z6942,Z2672,Z2672⟩,⟨Z3546,(R (R Z7848 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u43 Z2225 43),(R Z5624 u26 26),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z7309 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z331 72),Z4252,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1353,Z5215,Z1353,Z1353⟩,⟨(R u45 Z2332 45),(R Z5834 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),Z7406,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4692,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1731,(R (R (R Z5330 u23 23) u32 32) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6786,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R Z7656 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4988 u26 26),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z6995 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨Z165,Z3876,Z165,Z165⟩,⟨Z1124,(R (R Z5150 u32 32) u78 78),Z1124,Z1124⟩,⟨Z2242,(R Z5651 u26 26),Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z7330 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4382 u23 23) u32 32) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1423 27),(R (R Z5237 u26 26) u32 32),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6068 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7454 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4916 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1807,(R Z5375 u32 32),Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R Z6843 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3434,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z936,(R Z5034 u102 102),Z936,Z936⟩,⟨Z2049,(R (R (R Z5542 u23 23) u32 32) u87 87),Z2049,Z2049⟩,⟨Z2762,(R (R Z7033 u64 64) u128 128),Z2762,Z2762⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z985 u87 87),Z5049,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2055,(R (R (R Z5547 u23 23) u32 32) u87 87),Z2055,Z2055⟩,⟨Z2775,(R Z7055 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z174 72),Z3882,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1132,(R (R Z5155 u32 32) u78 78),Z1132,Z1132⟩,⟨(R u43 Z2247 43),(R Z5757 u32 32),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2947,(R Z7337 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z397 72),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u93 Z1503 93),(R Z5243 u26 26),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4922,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1828 107),(R Z5380 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z6852 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z7778 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R Z5070 u78 78),Z1003,Z1003⟩,⟨(R u72 Z2093 72),(R (R Z5572 u23 23) u87 87),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2827,(R (R Z7179 u16 16) u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5173 u78 78),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2294,(R Z5775 u32 32),Z2294,Z2294⟩,⟨Z2984,(R (R Z7363 u16 16) u30 30),Z2984,Z2984⟩⟩,⟨⟨Z459,(R (R Z4558 u32 32) u102 102),Z459,Z459⟩,⟨Z1558,Z5282,Z1558,Z1558⟩,⟨(R u49 Z2497 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z750,Z4948,Z750,Z750⟩,⟨Z1863,Z5415,Z1863,Z1863⟩,⟨Z2660,(R (R Z6923 u16 16) u30 30),Z2660,Z2660⟩,⟨Z3498,Z7819,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R (R Z5094 u78 78) u102 102),Z1034,Z1034⟩,⟨Z2202,(R (R Z5611 u26 26) u32 32),Z2202,Z2202⟩,⟨Z2853,(R Z7294 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z270 u8 8),(R Z4188 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5200 u102 102),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7388 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4600,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5304,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6768 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z4975 u23 23) u87 87),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u109 Z1931 109),Z5476,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R (R Z6958 u64 64) u128 128),Z2677,Z2677⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,(R (R (R Z5117 u26 26) u32 32) u78 78),Z1096,Z1096⟩,⟨(R u107 Z2230 107),(R (R Z5631 u26 26) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,(R Z7316 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u72 Z381 72),Z4299,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1358,(R (R (R Z5222 u23 23) u26 26) u87 87),Z1358,Z1358⟩,⟨(R u45 Z2337 45),Z5864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3092,Z7419,Z3092,Z3092⟩⟩,⟨⟨(R Z587 u16 16),Z4720,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1756,(R (R Z5337 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6796 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3380,(R (R Z7681 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z920,(R Z5014 u32 32),Z920,Z920⟩,⟨Z2018,Z5507,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z7004 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z5054,Z991,Z991⟩,⟨Z2063,(R (R (R Z5551 u23 23) u87 87) u102 102),Z2063,Z2063⟩,⟨(R Z2783 u102 102),(R Z7073 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4050 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1137,(R Z5159 u78 78),Z1137,Z1137⟩,⟨(R u43 Z2251 43),(R (R Z5761 u32 32) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4404 u23 23) u87 87),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u93 Z1514 93),(R Z5268 u32 32),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6316 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7482 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4928,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1840,Z5386,Z1840,Z1840⟩,⟨Z2628,(R (R Z6873 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3458,(R Z7784 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1007,(R (R Z5078 u32 32) u78 78),Z1007,Z1007⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5576 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2836 u87 87),(R Z7185 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z5177 u78 78),Z1238,Z1238⟩,⟨(R u45 Z2303 45),(R Z5783 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,(R (R Z7368 u16 16) u30 30),Z2989,Z2989⟩⟩,⟨⟨(R Z484 u26 26),(R Z4566 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1572,(R Z5287 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z772,(R Z4958 u102 102),Z772,Z772⟩,⟨Z1876,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1876,Z1876⟩,⟨Z2664,(R Z6928 u16 16),Z2664,Z2664⟩,⟨Z3506,(R (R Z7831 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),(R Z5099 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2206,(R (R Z5615 u26 26) u32 32),Z2206,Z2206⟩,⟨(R Z2862 u64 64),(R Z7301 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4198 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1338,Z5205,Z1338,Z1338⟩,⟨(R u109 Z2325 109),(R Z5818 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4628 u102 102),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5308,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R Z6774 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R (R Z7642 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4981 u26 26) u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,(R Z5484 u102 102),Z1959,Z1959⟩,⟨Z2681,(R (R Z6970 u64 64) u128 128),Z2681,Z2681⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R (R Z5122 u26 26) u78 78),Z1102,Z1102⟩,⟨(R u107 Z2235 107),(R Z5639 u26 26),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R Z7321 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u72 Z385 72),(R Z4340 u102 102),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z1365 27),(R (R Z5228 u23 23) u87 87),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2358 109),Z5869,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3102 u92 92),Z7429,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z596,(R (R (R Z4907 u23 23) u78 78) u87 87),Z596,Z596⟩,⟨(R Z1779 u102 102),(R Z5343 u26 26),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,(R (R Z7736 u30 30) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z926,(R Z5019 u32 32),Z926,Z926⟩,⟨Z2038,(R (R (R Z5514 u23 23) u26 26) u87 87),Z2038,Z2038⟩,⟨Z2746,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2746,Z2746⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R (R Z5059 u23 23) u78 78) u87 87),Z995,Z995⟩,⟨(R Z2075 u8 8),(R (R (R Z5561 u23 23) u87 87) u102 102),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,(R Z7141 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z184 72),(R Z4070 u26 26),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1143,(R Z5164 u78 78),Z1143,Z1143⟩,⟨(R u107 Z2271 107),(R (R Z5765 u32 32) u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),(R Z7348 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u72 Z405 72),(R (R Z4416 u23 23) u87 87),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u93 Z1518 93),(R Z5272 u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2483,(R Z6460 u30 30),Z2483,Z2483⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7502 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4934,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1849,(R Z5395 u102 102),Z1849,Z1849⟩,⟨Z2648,(R Z6901 u16 16),Z2648,Z2648⟩,⟨Z3464,(R Z7788 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R Z5082 u78 78),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5580 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7229 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z244,(R (R Z4150 u32 32) u78 78),Z244,Z244⟩,⟨Z1242,(R Z5183 u78 78),Z1242,Z1242⟩,⟨(R u45 Z2309 45),(R Z5787 u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,(R Z7378 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z499,(R Z4575 u32 32),Z499,Z499⟩,⟨Z1608,Z5293,Z1608,Z1608⟩,⟨(R u113 Z2512 113),Z6724,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),Z7574,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z776,Z4964,Z776,Z776⟩,⟨Z1885,(R (R Z5427 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2669,Z6934,Z2669,Z2669⟩,⟨Z3524,(R (R Z7839 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u43 Z2222 43),(R Z5621 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4232,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1350,(R Z5209 u26 26),Z1350,Z1350⟩,⟨Z2329,(R Z5830 u102 102),Z2329,Z2329⟩,⟨Z3056,(R Z7401 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u107 Z547 107),Z4680,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5312,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6779,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R Z7653 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4985 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1966,Z5498,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3873,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,(R (R Z5126 u26 26) u78 78),Z1111,Z1111⟩,⟨(R u107 Z2239 107),(R Z5648 u26 26),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2898 49),(R Z7326 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z389 72),(R (R (R Z4370 u23 23) u26 26) u87 87),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u27 Z1385 27),(R (R Z5232 u23 23) u87 87),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6034,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3108 45),(R (R Z7444 u30 30) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z613,(R (R Z4913 u78 78) u102 102),Z613,Z613⟩,⟨Z1784,(R Z5349 u26 26),Z1784,Z1784⟩,⟨(R u49 Z2587 49),Z6824,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3418,(R Z7750 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z932,Z5027,Z932,Z932⟩,⟨Z2046,(R (R (R Z5518 u23 23) u26 26) u87 87),Z2046,Z2046⟩,⟨Z2754,Z7023,Z2754,Z2754⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z5065 u78 78) u102 102),Z999,Z999⟩,⟨Z2083,(R (R (R Z5565 u23 23) u87 87) u102 102),Z2083,Z2083⟩,⟨Z2816,(R Z7175 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨Z1201,(R (R Z5169 u78 78) u102 102),Z1201,Z1201⟩,⟨(R u107 Z2275 107),(R Z5770 u32 32),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2978,(R (R Z7356 u16 16) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),(R Z4460 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1550 93),(R Z5276 u32 32),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2490 49),(R Z6574 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R Z7526 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z724,(R Z4939 u26 26),Z724,Z724⟩,⟨Z1858,Z5410,Z1858,Z1858⟩,⟨Z2652,(R Z6919 u16 16),Z2652,Z2652⟩,⟨Z3489,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R Z5086 u78 78),Z1025,Z1025⟩,⟨Z2176,(R (R Z5586 u23 23) u87 87),Z2176,Z2176⟩,⟨Z2846,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z266,(R Z4161 u78 78),Z266,Z266⟩,⟨(R u72 Z1246 72),(R Z5191 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2313 109),(R Z5792 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R Z7383 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z506 u78 78),(R Z4584 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1654,Z5299,Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R Z6764 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7599 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z811 72),(R (R (R Z4971 u23 23) u87 87) u102 102),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1889,(R (R Z5435 u26 26) u102 102),Z1889,Z1889⟩,⟨Z2673,(R (R Z6945 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3547,(R (R Z7850 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z2226 107),(R (R Z5627 u26 26) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R (R Z7310 u16 16) u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4258 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1354 u92 92),Z5217,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2333 45),(R Z5837 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3076,Z7408,Z3076,Z3076⟩⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨Z1742,(R (R (R Z5332 u23 23) u87 87) u102 102),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6788,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R Z7658 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z883,(R Z4989 u26 26),Z883,Z883⟩,⟨Z1996,Z5502,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6997 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3642⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3878,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1125,(R (R Z5151 u32 32) u78 78),Z1125,Z1125⟩,⟨(R u43 Z2243 43),(R Z5652 u26 26),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z393 72),(R (R (R Z4384 u23 23) u32 32) u87 87),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1433,(R (R Z5239 u26 26) u102 102),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7455 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4918 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1815 107),(R Z5376 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3436,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3436,Z3436⟩⟩,⟨⟨(R Z959 u23 23),Z5037,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2050,(R (R (R (R Z5543 u23 23) u32 32) u87 87) u102 102),Z2050,Z2050⟩,⟨Z2764,(R (R Z7035 u64 64) u128 128),Z2764,Z2764⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z988 u87 87) u91 91),Z5051,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2057,(R (R (R Z5548 u23 23) u32 32) u87 87),Z2057,Z2057⟩,⟨Z2778,(R Z7056 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1133,(R (R Z5156 u32 32) u78 78),Z1133,Z1133⟩,⟨(R u43 Z2248 43),(R Z5758 u32 32),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,(R Z7338 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4396 u23 23) u87 87),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1506 93),(R Z5244 u26 26),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7474,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4923 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1833,(R Z5381 u32 32),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1004,(R Z5071 u78 78),Z1004,Z1004⟩,⟨(R u72 Z2094 72),(R (R Z5573 u23 23) u87 87),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2830,(R Z7181 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1225 u8 8) u23 23) u32 32),(R Z5174 u78 78),(R (R (R Z1225 u8 8) u23 23) u32 32),(R (R (R Z1225 u8 8) u23 23) u32 32)⟩,⟨(R u45 Z2299 45),(R Z5777 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,(R (R Z7364 u16 16) u30 30),Z2985,Z2985⟩⟩,⟨⟨Z460,(R (R Z4560 u32 32) u102 102),Z460,Z460⟩,⟨Z1560,Z5283,Z1560,Z1560⟩,⟨(R u49 Z2505 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7552,Z3209,Z3209⟩⟩,⟨⟨Z755,Z4949,Z755,Z755⟩,⟨Z1864,(R (R (R Z5418 u23 23) u26 26) u87 87),Z1864,Z1864⟩,⟨Z2661,(R Z6925 u16 16),Z2661,Z2661⟩,⟨Z3500,(R (R Z7822 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u92 92),(R Z5095 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2203,(R (R Z5612 u26 26) u32 32),Z2203,Z2203⟩,⟨Z2856,(R Z7295 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z273 u8 8),Z4190,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1286 93),Z5202,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z5807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7390 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨(R (R Z1674 u92 92) u128 128),Z5305,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2522,(R (R Z6769 u16 16) u92 92),Z2522,Z2522⟩,⟨Z3325,(R (R Z7626 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z822,(R (R Z4976 u23 23) u87 87),Z822,Z822⟩,⟨(R Z1939 u102 102),Z5479,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2678,Z6959,Z2678,Z2678⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,(R (R Z5118 u26 26) u78 78),Z1098,Z1098⟩,⟨(R u107 Z2232 107),(R Z5635 u26 26),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R Z7318 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u72 Z382 72),Z4300,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1359 u92 92),(R (R (R Z5225 u23 23) u32 32) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2338 45),Z5865,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3099 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4732,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1771,(R (R Z5338 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R Z6797 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,(R (R Z7684 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z921,(R Z5015 u32 32),Z921,Z921⟩,⟨Z2020,(R (R (R (R Z5511 u23 23) u26 26) u32 32) u87 87),Z2020,Z2020⟩,⟨Z2734,(R Z7005 u30 30),Z2734,Z2734⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5055,Z992,Z992⟩,⟨Z2066,(R (R Z5557 u23 23) u87 87),Z2066,Z2066⟩,⟨(R Z2784 u102 102),(R Z7086 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4052 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1138,(R Z5161 u78 78),Z1138,Z1138⟩,⟨(R u43 Z2252 43),(R (R Z5762 u32 32) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2968 u26 26),(R (R Z7343 u16 16) u92 92),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4408 u23 23) u87 87),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1515 93),(R (R Z5269 u32 32) u102 102),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2476,(R (R Z6348 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3179 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4929 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1841,Z5388,Z1841,Z1841⟩,⟨Z2645,Z6875,Z2645,Z2645⟩,⟨Z3460,(R Z7785 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z5079 u78 78),Z1008,Z1008⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5577 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),(R Z7186 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4126 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1239 72),(R Z5180 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u45 Z2306 45),(R Z5784 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z488,(R Z4568 u32 32),Z488,Z488⟩,⟨(R u27 Z1591 27),(R Z5290 u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2509 113),(R Z6715 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z773,Z4960,Z773,Z773⟩,⟨Z1879,(R (R Z5424 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2665,(R Z6930 u16 16),Z2665,Z2665⟩,⟨Z3517,Z7833,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u92 92),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u43 Z2212 43),(R (R Z5616 u26 26) u32 32),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R Z7302 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z300,(R (R Z4200 u23 23) u87 87),Z300,Z300⟩,⟨Z1341,Z5206,Z1341,Z1341⟩,⟨(R u109 Z2326 109),(R Z5819 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4644 u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5309,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6775 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z7643 u30 30) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4982 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z5488,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6973 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z1105,(R (R Z5123 u26 26) u78 78),Z1105,Z1105⟩,⟨(R u107 Z2236 107),(R Z5640 u26 26),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2890 u128 128),(R (R Z7322 u16 16) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4350,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1367 27),(R (R Z5229 u23 23) u87 87),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2361 109),Z5871,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7430,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4908 u26 26) u78 78),Z602,Z602⟩,⟨(R Z1780 u102 102),(R Z5346 u26 26),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6809 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3390,(R (R Z7737 u30 30) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z927,(R Z5020 u32 32),Z927,Z927⟩,⟨Z2041,(R (R (R Z5515 u23 23) u26 26) u87 87),Z2041,Z2041⟩,⟨Z2748,Z7016,Z2748,Z2748⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R Z5060 u26 26) u78 78),Z996,Z996⟩,⟨Z2080,(R (R (R Z5562 u23 23) u87 87) u102 102),Z2080,Z2080⟩,⟨Z2795,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z185 72),(R Z4072 u26 26),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1145,(R (R Z5165 u78 78) u102 102),Z1145,Z1145⟩,⟨(R u107 Z2272 107),(R (R Z5766 u32 32) u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,(R Z7349 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z406,(R (R Z4420 u23 23) u87 87),Z406,Z406⟩,⟨(R u93 Z1546 93),(R Z5273 u32 32),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2484 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3183 u30 30),(R Z7503 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4935,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1850,Z5399,Z1850,Z1850⟩,⟨Z2649,(R Z6908 u30 30),Z2649,Z2649⟩,⟨Z3465,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z5083 u78 78),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5581 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7250 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z247,(R (R Z4152 u32 32) u78 78),Z247,Z247⟩,⟨(R u72 Z1243 72),(R Z5184 u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u45 Z2310 45),(R Z5788 u32 32),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,(R Z7379 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z500,(R Z4576 u32 32),Z500,Z500⟩,⟨(R u93 Z1614 93),Z5296,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2513 113),Z6726,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u72 Z808 72),Z4965,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1886,(R (R Z5428 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2670,(R Z6937 u30 30),Z2670,Z2670⟩,⟨Z3525,(R (R Z7841 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1065 u23 23),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2223 43),(R Z5622 u26 26),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,(R Z7307 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z328 72),Z4236,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1351,Z5213,Z1351,Z1351⟩,⟨(R u45 Z2330 45),(R Z5831 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R Z7402 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z551 107),Z4684,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5313 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6781,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z7654 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4986 u26 26),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1967,Z5499,Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3874,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1114,(R (R Z5148 u32 32) u78 78),Z1114,Z1114⟩,⟨(R u107 Z2240 107),(R Z5649 u26 26),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),(R Z7327 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z390 72),(R (R (R Z4371 u23 23) u26 26) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z1421 27),(R (R Z5233 u23 23) u87 87),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6036,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3117 45),(R Z7448 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4914 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1789 43),(R Z5373 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R Z7755 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z933,(R Z5031 u102 102),Z933,Z933⟩,⟨Z2047,(R (R (R Z5519 u23 23) u26 26) u87 87),Z2047,Z2047⟩,⟨Z2756,(R (R Z7026 u64 64) u128 128),Z2756,Z2756⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,(R Z5066 u78 78),Z1000,Z1000⟩,⟨(R u72 Z2084 72),(R (R Z5566 u23 23) u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2818,(R Z7176 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z195 1),(R Z4092 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1214,(R (R Z5170 u78 78) u102 102),Z1214,Z1214⟩,⟨(R u107 Z2276 107),(R Z5771 u32 32),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2979,(R (R Z7357 u16 16) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),(R Z4464 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1552 93),Z5279,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2491 49),(R Z6578 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4942 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1859,Z5411,Z1859,Z1859⟩,⟨Z2653,(R Z6920 u16 16),Z2653,Z2653⟩,⟨Z3491,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5087 u78 78),Z1027,Z1027⟩,⟨Z2177,(R (R Z5608 u26 26) u32 32),Z2177,Z2177⟩,⟨Z2847,Z7274,Z2847,Z2847⟩⟩,⟨⟨Z267,(R Z4168 u78 78),Z267,Z267⟩,⟨(R u72 Z1247 72),(R (R Z5194 u23 23) u87 87),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,(R Z7384 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R Z507 u78 78),(R Z4588 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1659,Z5300,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z6765 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,(R Z7600 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4972 u23 23) u87 87),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u45 Z1892 45),(R Z5437 u26 26),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,Z6947,Z2674,Z2674⟩,⟨Z3550,(R (R Z7851 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z2227 107),(R (R Z5628 u26 26) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2876,(R (R Z7311 u16 16) u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4260 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1355 u92 92),Z5218,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2334 45),Z5843,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3077 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨Z1753,(R (R Z5334 u23 23) u87 87),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6790,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z904 u26 26),(R Z4990 u26 26),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2006,Z5503,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3649⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3879,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1127,(R (R Z5152 u32 32) u78 78),Z1127,Z1127⟩,⟨(R u43 Z2244 43),(R (R Z5753 u32 32) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),(R Z7332 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4386 u23 23) u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u93 Z1493 93),(R Z5240 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6258 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7456 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z618,(R Z4919 u78 78),Z618,Z618⟩,⟨(R u107 Z1818 107),(R Z5377 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z6849 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3437,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z972,Z5042,Z972,Z972⟩,⟨Z2051,(R (R (R Z5544 u23 23) u32 32) u87 87),Z2051,Z2051⟩,⟨Z2769,(R (R Z7036 u64 64) u128 128),Z2769,Z2769⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31706 ok31706)
