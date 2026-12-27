import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 1153029267752779812) (lf 57349)) (node (lf 99517413499013) (lf 918828891647868944) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 950340894362599432) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 720657313366704136) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 140753326932024) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 116560312827956) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 1004396185324437524) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274537) (lf 1062937482385784844) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 138550008840220) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (node (lf 893009) (lf 738671706507608084) (lf 893009) (lf 893009))) (node (node (lf 1237127) (lf 1144021519011135528) (lf 1237127) (lf 1237127)) (node (lf 106115557138605) (lf 9298113863140357341214) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777877) (lf 134155384815672) (lf 1777877) (lf 1777877)) (node (lf 1711436585663037532) (lf 114359947362360) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1335431) (lf 3178789) (lf 1153051258119880742) (lf 1335431)) (node (lf 15503532199) (lf 11274616860) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 950373879711924232) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3359067) (lf 140751448539216) (lf 1006739467)) (node (lf 1062952877763674252) (lf 123158187999296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 140751649538068) (lf 121510062301325) (lf 121510062301325)) (node (lf 8255266859) (lf 1062952875548573708) (lf 8255266859) (lf 8255266859))) (node (node (lf 5435957263) (lf 13087604776) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675319459988) (lf 900825483422728220) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 1071972720931880998) (lf 696403) (lf 696403)) (node (lf 13724936101521842143284) (lf 1062930883168108564) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1279072873654468620) (lf 954875284275494988) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575611) (lf 9298023796645367906344) (lf 12953575611) (lf 12953575611)) (node (lf 1827027) (lf 134155385405556) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 140750240350270) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 1098976173398360114) (lf 4630683653)) (node (lf 2751766537) (lf 105563719991326) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 1004400582834143244) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 140746615619592) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3359079) (lf 8781713142954398154832) (lf 42333143932939)) (node (lf 130854635749518) (lf 139651802185806) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644900102929432590) (lf 116012436684880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 7231862345302922264590) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7674566190327676371080) (lf 13423370312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115755) (lf 1135019264605519900) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510330671253) (lf 1062965521945559082) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 9003074038853966594068) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104910) (lf 113259361976336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564831) (lf 1144030865128407124) (lf 1564831) (lf 1564831)) (node (lf 6241820749) (lf 1062972121565462608) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 6567788577942053109796) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 114361826410552) (lf 2617368583)) (node (lf 1044928033423917192) (lf 139649252048936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 122605076414478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 720654015100207116) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3195253) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1134993975837704220) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 950357388916310052) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 1153051256509267982) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981059645083369476) (lf 138551552344092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911211163) (lf 837764099294576670) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 1071972721737187378) (lf 1777875) (lf 1777875)) (node (lf 17114833147) (lf 1062940782262845478) (lf 17114833147) (lf 17114833147))) (node (node (lf 417827) (lf 6198817656675055681552) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 140753461993582) (lf 1040479) (lf 1040479)) (node (lf 3285391) (lf 8781451909986754379812) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 1153035864822644772) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144008873016803344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 950349690455752712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191840) (lf 9002677715489687502856) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 110510650499207) (lf 3391821) (lf 1062953978281427006) (lf 110510650499207)) (node (lf 95119232770189) (lf 105565599039546) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 116011094409236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 7674584201973245181964) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892722831) (lf 10939924496) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 900818886352863260) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 140752454975524) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846332147) (lf 1153011674492731412) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 864793393975787578) (lf 3959676955) (lf 3959676955)) (node (lf 864795044787683500) (lf 6862999535715749363752) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761931) (lf 122608298721342) (lf 761931) (lf 761931)) (node (lf 139105067245805) (lf 134151156957240) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3309861) (lf 936852087995236394) (lf 1597579)) (node (lf 15503515783) (lf 12885426204) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 1062972116733624328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 846767998537875464) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3318163) (lf 1071986466303623276) (lf 5033287691)) (node (lf 16040419495) (lf 116561655005256) (lf 16040419495) (lf 16040419495)) (node (lf 130306960629901) (lf 116009618112550) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 1153035863212032012) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 1597612) (lf 5435957257) (lf 5435957257)) (node (lf 12819161239) (lf 1008911876090232860) (lf 12819161239) (lf 12819161239)) (node (lf 1990867) (lf 140752454991910) (lf 1990867) (lf 1990867)) (node (lf 139104664576213) (lf 936852086518841364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581247) (lf 8265042157312772997160) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 17181696188) (lf 1728715) (lf 1728715)) (node (lf 14093884494345342271550) (lf 1071971071261786192) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 1071960077353467954) (lf 11074084997)) (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1044957718492545036) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1062952875280138248) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 8781713156148537688168) (lf 81000833945388945089052676)) (node (lf 532497) (lf 138553498501216) (lf 532497) (lf 532497)) (node (lf 131405666967695) (lf 129756533358700) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 7231871352502177021966) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936836693155217544) (lf 14228676692) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 67623924949035) (lf 1135023662652096540) (lf 67623924949035) (lf 67623924949035)) (node (lf 8117540287063797563540) (lf 1099000916034355242) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248887001) (lf 801730904363253796) (lf 17248887001) (lf 17248887001))) (node (node (lf 123705863954577) (lf 139647641436176) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1071984268823871592) (lf 6241755165) (lf 6241755165)) (node (lf 141304358772929) (lf 8560036937906308562980) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 134153036005432) (lf 13355786375)) (node (lf 58827831861259) (lf 13423181896) (lf 58827831861259) (lf 58827831861259)) (node (lf 5167996939) (lf 1004417075643023374) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 864783491727163420) (lf 16308920467) (lf 16308920467)) (node (lf 6510223439) (lf 116011094540324) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 801728704534691860) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558232961156) (lf 837759151492251678) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 7527082316872943042590) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728711) (lf 140752455090226) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 103365502828586) (lf 17114816755) (lf 17114816755))) (node (node (lf 1466531) (lf 7379409277394614468624) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 5239505895649074839560) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 936838887815708708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 936839987327336486) (lf 77978150488493595035746308)) (node (lf 1324080283297005574) (lf 7527172381168909221904) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 6912811079) (lf 950352988990685192) (lf 6912811079) (lf 6912811079)) (node (lf 876645) (lf 936836692550746120) (lf 876645) (lf 876645))) (node (node (lf 110512261177481) (lf 3408207) (lf 1044942878306795588) (lf 110512261177481)) (node (lf 130303739125901) (lf 116560715481146) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 950367283447365652) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 1153011673955860492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892706439) (lf 918841536031588368) (lf 13892706439) (lf 13892706439)) (node (lf 103915996881045) (lf 1135006070465789980) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 122606687027238) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 801722101290909716) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913260) (lf 8264979106917989695528) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 614427) (lf 122609506680912) (lf 614427) (lf 614427)) (node (lf 141304224522429) (lf 114361827065936) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1153035865225297962) (lf 1089541)) (node (lf 22542605918217) (lf 14227767324) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1004380791624548364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 7674611221371986198536) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3473761) (lf 8707746012778725933118) (lf 10403029131)) (node (lf 12819161231) (lf 113263388508236) (lf 12819161231) (lf 12819161231)) (node (lf 8707854109071898132620) (lf 116010423418930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 1153055654421626892) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992841) (lf 12482723875) (lf 88520417992841) (lf 88520417992841)) (node (lf 12752044182) (lf 927851479636181020) (lf 12752044182) (lf 12752044182)) (node (lf 64327135043605) (lf 116011094589482) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 1153025968144105492) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572064459407374) (lf 86871082516496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 9371873823335123632168) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1044951125180874820) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 1071984265401319528) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 9002947954557074407474) (lf 13221601413)) (node (lf 57728185999369) (lf 11544100904) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 116009215311886) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474236461060) (lf 3342701) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11289668610479358230546) (lf 810734797835190300) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8191291231262545068174) (lf 134154579869812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598604) (lf 1062952875682791438) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 1144052852273938460) (lf 105016045559987) (lf 105016045559987)) (node (lf 729171) (lf 122607492333618) (lf 729171) (lf 729171)) (node (lf 16376463576) (lf 882795697656070180) (lf 16376463576) (lf 16376463576))) (node (node (lf 123156108132496) (lf 837748699420655632) (lf 123156108132496) (lf 123156108132496)) (node (lf 141300197744829) (lf 8265096210403906191418) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980386013) (lf 1071986467847127148) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 765702100364902436) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1044949469739221048) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 15033794656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772262603) (lf 140751649488910) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 6567707499954620760076) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 1008898681950502940) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 950367284521107492) (lf 5436448841) (lf 5436448841)) (node (lf 17114718415) (lf 882793497827508244) (lf 17114718415) (lf 17114718415))) (node (node (lf 116560313360516) (lf 1135014319085289502) (lf 116560313360516) (lf 116560313360516)) (node (lf 9224218816401005428890) (lf 7084387480700872769566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1630359) (lf 116012436029496) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 103366039699506) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348921001831055364) (lf 7527028265980833103888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 7600977402648716738632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 7231754255613330292744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 855787294299766820) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1062952877293404198) (lf 1335429)) (node (lf 1384615) (lf 8265069165716397735952) (lf 1384615) (lf 1384615)) (node (lf 13893181639) (lf 116011094310920) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 6125057697579801018376) (lf 942183) (lf 942183))) (node (node (lf 900812293645844612) (lf 3375445) (lf 1044949475376562256) (lf 900812293645844612)) (node (lf 130304812884109) (lf 109964048269376) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 1062965520469164052) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1098955282677432332) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 1335324) (lf 9346855575561) (lf 9346855575561)) (node (lf 846776247694688404) (lf 927843783054671900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229322190992) (lf 1004417077253636134) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329169461) (lf 1153019371074240532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237020685) (lf 1135014321366990912) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823350956091) (lf 7527136365566029725736) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 129757338894444) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 134153036365940) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1153055656434892842) (lf 1409392645)) (node (lf 7046766631) (lf 92369580261406) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 1004392886252634124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 103363220275208) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3162467) (lf 1153055658179723332) (lf 13624270987)) (node (lf 104465014505614) (lf 139651667968076) (lf 104465014505614) (lf 104465014505614)) (node (lf 61028331806735) (lf 14966816928) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 936836692953399310) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 12885426211) (lf 114908697043081) (lf 114908697043081)) (node (lf 171528109367348) (lf 1144024264971190300) (lf 171528109367348) (lf 171528109367348)) (node (lf 102762974726246480931749908) (lf 950373881993625642) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 1153035863748902932) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 102264245534736) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 918836590108311610) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 1099000917779185732) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 1099008062188847212) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7231862348606289805445) (lf 3227961) (lf 9003074055346641010738) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 112161460944936) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 950350790370050062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3457393) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550840499) (lf 918821190502694940) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 950350791846445092) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 8781587005880947834894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 116559171977244) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 7527028273677414498334) (lf 103916399648923) (lf 103916399648923)) (node (lf 778263) (lf 950373882530496562) (lf 778263) (lf 778263)) (node (lf 8389615731) (lf 1071946882005975076) (lf 8389615731) (lf 8389615731))) (node (node (lf 123158188531856) (lf 927820693310242832) (lf 123158188531856) (lf 123158188531856)) (node (lf 140750441922748) (lf 7600959383852160712768) (lf 140750441922748) (lf 140750441922748)) (node (lf 1135030266232471756) (lf 140753327775852) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195139) (lf 846774597486788644) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 1062977062656868408) (lf 40133315338247)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 8634004080183119200394) (lf 950349691261059092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 738678309214519308) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412517) (lf 109962706092060) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1044951123033391140) (lf 6510223433) (lf 6510223433)) (node (lf 909417) (lf 1071944682177413140) (lf 909417) (lf 909417))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472891) (lf 7822284265248361283614) (lf 139101174472891) (lf 139101174472891)) (node (lf 5973385289) (lf 129757338239032) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756268) (lf 140749435043890) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 95119098552453) (lf 9371702673355143708688) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 9298167931624653324364) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 6124958618387998687240) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244301) (lf 1098981674178215972) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8560226089090658467876) (lf 90117)) (node (lf 125906229502117) (lf 927836090902626320) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1004384089891045384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 6567707497755597504520) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9740205152083120300038) (lf 3244363) (lf 140753863868472) (lf 9740205152083120300038)) (node (lf 15772115115) (lf 123157382692916) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 950357387842568212) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 6125057699778824273932) (lf 7047028777) (lf 7047028777))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 139649520484380) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 1098994318561935396) (lf 123709085573325) (lf 123709085573325)) (node (lf 860241) (lf 846766899831537684) (lf 860241) (lf 860241))) (node (node (lf 1269787) (lf 107215270019136) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 9298167906335885885470) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101272265) (lf 17181597752) (lf 15101272265) (lf 15101272265)) (node (lf 141304224768245) (lf 127554087092280) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1597575) (lf 3195173) (lf 801734195918815274) (lf 1597575)) (node (lf 127004935774343) (lf 1409052) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503777927) (lf 1004417075240370184) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 8781388844198808289288) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3391835) (lf 1062977068025610344) (lf 2885787659)) (node (lf 1062952877763625100) (lf 138551351017536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 140752454844436) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 1071960074803331084) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 1409059) (lf 1140957193) (lf 1140957193)) (node (lf 12819259559) (lf 918839882200645660) (lf 12819259559) (lf 12819259559)) (node (lf 680003) (lf 1098994318696153126) (lf 680003) (lf 680003)) (node (lf 16980549875) (lf 1098959680723943444) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164980977407000588) (lf 1135019269370642508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575611) (lf 9371810772940340330536) (lf 12953575611) (lf 12953575611)) (node (lf 1827019) (lf 17181409363) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 140750643003460) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 140749434191922) (lf 4630814725)) (node (lf 7046766629) (lf 109961766567966) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035271) (lf 122604942196748) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 882808890184990728) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3457383) (lf 1153051260938453072) (lf 15944059559941)) (node (lf 4362412049) (lf 123159530176596) (lf 4362412049) (lf 4362412049)) (node (lf 100949364644899552838074382) (lf 122609506451536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 7674584203072756809742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936828446616682632) (lf 13691805772) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638576050203) (lf 954876376337989660) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705007206549) (lf 1062972119015325738) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248985321) (lf 1153051256911921172) (lf 17248985321) (lf 17248985321))) (node (node (lf 8191210140627843072142) (lf 116557896908816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2089151) (lf 8265006135112823734324) (lf 2089151) (lf 2089151)) (node (lf 8389369941) (lf 1071972723750453328) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 747687701855387684) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 127555966140472) (lf 9597689991)) (node (lf 127554691580040) (lf 12081004596) (lf 127554691580040) (lf 127554691580040)) (node (lf 8560262142083443753096) (lf 116011094360078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3228021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602810945683) (lf 1144001175226662940) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412361) (lf 1004400584444756004) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 738678309751390228) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283283) (lf 756694358199435294) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610987) (lf 918828892587393054) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 1098994319501459506) (lf 1827033) (lf 1827033)) (node (lf 16980599027) (lf 1071947981517602854) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351843) (lf 774706006990241808) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 8265069192104676802624) (lf 614467) (lf 614467)) (node (lf 778271) (lf 140753462091886) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 9002812838871671652388) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 1153055656032239652) (lf 155659)) (node (lf 8412526037914533249156) (lf 7084387473004291375120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 1004392885984198664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005126304) (lf 1153002877594271752) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110512261111943) (lf 3457357) (lf 1098982775300456510) (lf 110512261111943)) (node (lf 130303739125925) (lf 109963645616186) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 103364025901076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608430249) (lf 8560027917512914272268) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480971) (lf 13087408144) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 918833285130780700) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573265) (lf 950352991003951142) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 6567806583544469602324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 878307492936286266) (lf 10671579283) (lf 10671579283)) (node (lf 9298023808194401697964) (lf 9297969753449839362088) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1007709) (lf 116011631607876) (lf 1007709) (lf 1007709)) (node (lf 141304224719085) (lf 17181179960) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1044938479052324906) (lf 1335443)) (node (lf 1384489) (lf 13422362652) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1098994316682887176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887))) (node (node (lf 2885902347) (lf 3375457) (lf 140753327587436) (lf 2885902347)) (node (lf 12819193999) (lf 123158724870216) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132676) (lf 122606687879206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 1153049057351761932) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 12080021539) (lf 79724190736521) (lf 79724190736521)) (node (lf 12752142502) (lf 1135012667535654940) (lf 12752142502) (lf 12752142502)) (node (lf 1728659) (lf 950357389318963242) (lf 1728659) (lf 1728659)) (node (lf 139104664576181) (lf 1044938477575929876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 1135030264486920288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8265060171711282511912) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 1062965523287736382) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1098992669026058320) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1098981675117740082) (lf 13221568645)) (node (lf 3825541129) (lf 123155906297886) (lf 3825541129) (lf 3825541129)) (node (lf 114912455598217) (lf 1071979316256817164) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 1071960074534895624) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 1153052362060709992) (lf 9887797105876965343236)) (node (lf 167130062716944) (lf 139653010145376) (lf 167130062716944) (lf 167130062716944)) (node (lf 131405532717199) (lf 129757338665068) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 9002812826777043746830) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 1144030862041055260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003002018649834406036) (lf 140751649718314) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753864818904) (lf 90170691354660) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 123708011454623) (lf 711647907975233552) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592313) (lf 9298023806540972556346) (lf 4362592313) (lf 4362592313)) (node (lf 8389369885) (lf 1099005866588143720) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 9002758795676143108132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 17181409336) (lf 10134610055)) (node (lf 1342104577679573002) (lf 13691617356) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 7181295691) (lf 1044957718626762766) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 8781289767206029213708) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213598867) (lf 918826688060915740) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412305) (lf 122608164306980) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452495) (lf 87970862792724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116560313360530) (lf 878304192522305566) (lf 116560313360530) (lf 116560313360530)) (node (lf 9224227824150620029098) (lf 7600869293167915466782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 14161510456) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 1044928582776586282) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 9297870661063897497616) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 720652915320127496) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 1044925280483213348) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1044926379994841126) (lf 1106053)) (node (lf 1324114368224616482) (lf 7600959357463881646096) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 4899528711) (lf 950357387037261832) (lf 4899528711) (lf 4899528711)) (node (lf 942181) (lf 1044923083607834632) (lf 942181) (lf 942181))) (node (node (lf 756683911430455428) (lf 3457359) (lf 1062957276816310340) (lf 756683911430455428)) (node (lf 103915460010125) (lf 123157785346106) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1004410478975811604) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638012073) (lf 846767998806310924) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892837519) (lf 1008895936393117712) (lf 13892837519) (lf 13892837519)) (node (lf 134702859460773) (lf 1144013269854748700) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085524113) (lf 116011094556710) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415253) (lf 846774596413046804) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898681516) (lf 9297996775047603634216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1007643) (lf 127557510332520) (lf 1007643) (lf 1007643)) (node (lf 139104664527037) (lf 127555966599272) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3260711) (lf 1153049059365027882) (lf 872488965)) (node (lf 57727112241189) (lf 15033171996) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1004384090159480844) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 801715504221143048) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3490145) (lf 1153029269497610302) (lf 11476770955)) (node (lf 16040583335) (lf 116561923440716) (lf 16040583335) (lf 16040583335)) (node (lf 8707854107422429315212) (lf 14161281080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 720657313769357326) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 104465551376534) (lf 954873077803057180) (lf 104465551376534) (lf 104465551376534)) (node (lf 102762974726248130400632900) (lf 122608164356138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 9002893894868871446548) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 92368640737296) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200686117023) (lf 8265096200508301541416) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056347) (lf 1062965523690389572) (lf 2056347) (lf 2056347)) (node (lf 140204578824383) (lf 1099005863165591656) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 8707908135768241799218) (lf 11074183301)) (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 122606285078542) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920815357093109794) (lf 837756396002066460) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8781650092566125297806) (lf 134155385176180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 140750105985038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 6641584558137745408030) (lf 105016045559963) (lf 105016045559963)) (node (lf 729159) (lf 116011094655026) (lf 729159) (lf 729159)) (node (lf 17181769944) (lf 936838893184614436) (lf 17181769944) (lf 17181769944))) (node (node (lf 123158188531870) (lf 864770297587531792) (lf 123158188531870) (lf 123158188531870)) (node (lf 141300197744801) (lf 9298113878533520130106) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832804045) (lf 1071986468652433516) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124213952) (lf 9002776810074652622884) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 1062963868517138488) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 16912842876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 140752454795278) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 666609714423037964) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 1134999473395925020) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 1004410480049553444) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 936836693356052500) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9297996769550045495326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 999917878626533526) (lf 127557509644344) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9372081034555501134010) (lf 855781796473192498) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88255274414891845003001860) (lf 7600815242275805528080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 8265060189303468556360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 7674476113383164837896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 1044938478649671716) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 140750106181670) (lf 1597573)) (node (lf 11342766215) (lf 9298167898639304491024) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 122608164077576) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 846766899026231304) (lf 942187) (lf 942187))) (node (node (lf 900812294115631238) (lf 3391829) (lf 1062963873886077008) (lf 900812294115631238)) (node (lf 846771849111306380) (lf 112163071557696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 1062972117538930708) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 882808890453426188) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 1597468) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675319574692) (lf 1008908577555300380) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008921229322158224) (lf 1044957720237375526) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936101522781667380) (lf 103364025581588) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1279038238836817932) (lf 1144021520621748288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 7600923341861002149928) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 130856045215854) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 17181409440) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 103366038847538) (lf 2483134469)) (node (lf 31338833174537) (lf 11544018974) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1004393985764278284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 936823494652919816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 8707908152260916215888) (lf 7453250302387237781643)) (node (lf 130854635782310) (lf 116562057658446) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929465414) (lf 122608298491966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501035) (lf 1071944681774759950) (lf 8389501035) (lf 8389501035))) (node (node (lf 114909770817677) (lf 12886237248) (lf 114909770817677) (lf 114909770817677)) (node (lf 171527639564328) (lf 927853678659469340) (lf 171527639564328) (lf 171527639564328)) (node (lf 134704738771141) (lf 1004417077522071594) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 8707908119275567382548) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282383) (lf 105562780467216) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 954875282731991116) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 140751649931332) (lf 6510321741) (lf 6510321741)) (node (lf 1153061708313116862) (lf 140753327358060) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1105927) (lf 3277113) (lf 9003083062545895768114) (lf 1105927)) (node (lf 92919873962120) (lf 116559507521576) (lf 92919873962120) (lf 92919873962120)) (node (lf 7969930299079227113608) (lf 950352989393338382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 1153035862943596552) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 927828389891653660) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 1153035863346249742) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46731190509587) (lf 116561319460892) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393267) (lf 7600815249972386922526) (lf 138001394393267) (lf 138001394393267)) (node (lf 974919) (lf 1044951123972915250) (lf 974919) (lf 974919)) (node (lf 8389615723) (lf 1098968479770247204) (lf 8389615723) (lf 8389615723))) (node (node (lf 303139) (lf 1008885487810871312) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 8265042170506912530496) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1826911) (lf 140753327874156) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7010564478907416199204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 1071984262045827128) (lf 40134926016521)) (node (lf 102815948431499) (lf 109963242962996) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 1004392886789505044) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 87970325921804) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 112161729380380) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 1044957720103157796) (lf 53331750363153) (lf 53331750363153)) (node (lf 909393) (lf 1098966279941685268) (lf 909393) (lf 909393))) (node (node (lf 1237139) (lf 1008898686447255592) (lf 1237139) (lf 1237139)) (node (lf 103916399665325) (lf 8265006123018195828766) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288969) (lf 130856044576824) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065756252) (lf 12617777208) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125905692598437) (lf 810742500590780432) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9371954912317672259668) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 846754804398145544) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293453) (lf 140750106165284) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8781587017975575740452) (lf 155653)) (node (lf 6641602578041397330052) (lf 1008900884195442704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 116009215262728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 666607515399782408) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9740205152083120300036) (lf 3293515) (lf 936853188714823742) (lf 9740205152083120300036)) (node (lf 8633913990596238000266) (lf 138550545711156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 116008409301012) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 6567779557548658819084) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671497359) (lf 3506559) (lf 10671497359) (lf 10671497359)) (node (lf 103915996995749) (lf 837768490630152220) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 1099000915631702052) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260479568) (lf 7674584206371291693076) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080612379) (lf 112163273670732) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472877) (lf 9372080983420424912926) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843417) (lf 17181696056) (lf 1843417) (lf 1843417)) (node (lf 141304224768237) (lf 129753110380600) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1204363) (lf 3227941) (lf 9002812842170206535722) (lf 1204363)) (node (lf 1368199) (lf 12080021532) (lf 1368199) (lf 1368199)) (node (lf 8486430125394151096454) (lf 1044951121154342920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1153011673687425032) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3473755) (lf 1071984267280367720) (lf 5033271307)) (node (lf 12819194023) (lf 139650862661696) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629957) (lf 116009483894820) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 140750105968652) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 1409187) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819259543) (lf 927847081589604380) (lf 12819259543) (lf 12819259543)) (node (lf 1745107) (lf 1099000915765919782) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 140747420925972) (lf 16443662549) (lf 16443662549))) (node (node (lf 1279072873654419468) (lf 1144026468625399884) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691405471) (lf 7527172394363048755240) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 17181597884) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 1044949473497514064) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 855787295239290930) (lf 9463472261)) (node (lf 31338833158153) (lf 112160789856286) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 116011094343692) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 936852085713534984) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 3178857) (lf 1153052360450097232) (lf 42333143965709)) (node (lf 532521) (lf 138552693194836) (lf 532521) (lf 532521)) (node (lf 131405666967755) (lf 127557510103144) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 8781388847497343172622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936836693155233932) (lf 13826023502) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 67624193450027) (lf 1008919572671741980) (lf 67624193450027) (lf 67624193450027)) (node (lf 134704470204565) (lf 1071972721200316458) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985305) (lf 1153055654958497812) (lf 17248985305) (lf 17248985305))) (node (node (lf 8191210140077751713934) (lf 123154966773776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9371900851529957670964) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1062977069569114216) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 846768000416923684) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134560903) (lf 3162431) (lf 129754989428792) (lf 10134560903)) (node (lf 127554691563656) (lf 12483657786) (lf 127554691563656) (lf 127554691563656)) (node (lf 1663051) (lf 122608164126734) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 6124958620587021942796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 810740295393411100) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 116009483042852) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 747685509006147604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 878294296917508126) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 6862999530218191224862) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 1099000916571226162) (lf 1777863) (lf 1777863)) (node (lf 16980599019) (lf 140748629737510) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 6862900443329807499280) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 9298086860234290741312) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 140753864646772) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1153019372147982372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 9002812839971183280166) (lf 548875)) (node (lf 8412526040113556504708) (lf 7379562399781945344016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 950350789967396872) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 738678308946083848) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 92918464454789) (lf 3490125) (lf 140750240579646) (lf 92918464454789)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 122608164175892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 8781388846397831544844) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 954862082686615580) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 950357389050527782) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 765693304271880212) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 918841538850160698) (lf 10671579275) (lf 10671579275)) (node (lf 1135012671898730676) (lf 7084387486198430908456) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 761883) (lf 122608701374532) (lf 761883) (lf 761883)) (node (lf 141304224719037) (lf 104466222415934) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1062952877561839658) (lf 1597587)) (node (lf 2751782949) (lf 13690830876) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 1099000913752653832) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3408225) (lf 140753461805166) (lf 5033517067)) (node (lf 16040583339) (lf 138551887888456) (lf 16040583339) (lf 16040583339)) (node (lf 8117504253868195217548) (lf 116009886548010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 1153051256375050252) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417992845) (lf 12080144436) (lf 88520417992845) (lf 88520417992845)) (node (lf 12752142486) (lf 1144019866924613660) (lf 12752142486) (lf 12752142486)) (node (lf 1744981) (lf 116009885696042) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 1098981673104474132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 1144052856904466556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 9371864816135868874792) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 1071972722542493758) (lf 1728667) (lf 1728667)) (node (lf 141304358985967) (lf 140751448309840) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 140750106279986) (lf 10000375941)) (node (lf 7046897705) (lf 138549069316126) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906181) (lf 140752454778892) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 140750105935880) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797112474236461066) (lf 3244397) (lf 1153052362329145452) (lf 9887797112474236461066)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 130856044986478) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 936852086116188174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1135030259721961500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9002984002601856041108) (lf 140752455024682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17181868264) (lf 103365100175396) (lf 17181868264) (lf 17181868264))) (node (node (lf 123708011454609) (lf 756683904920027152) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028280) (lf 9371810782835944980538) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 1099005867393450088) (lf 15101305045) (lf 15101305045)) (node (lf 17249050817) (lf 1153012775078117412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 1098986069003108408) (lf 11208351879)) (node (lf 1342130966965346338) (lf 13825835086) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 99740291179273090748661770) (lf 1062972117136277518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 1152999579327774732) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 927833887449874460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465169) (lf 950363985986175012) (lf 5436465169) (lf 5436465169)) (node (lf 17114718439) (lf 103364831641620) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087049461892) (lf 878307491057238046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150620029082) (lf 8264952079822667284510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827015) (lf 116011227922488) (lf 1827015) (lf 1827015)) (node (lf 17114816699) (lf 140748898172970) (lf 17114816699) (lf 17114816699))) (node (node (lf 10773132748219717271556) (lf 6862945479326081286160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 46734412161093) (lf 9371954901322555981888) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1098968476816965668) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 936852087726800934) (lf 1138821)) (node (lf 10847144904496058220550) (lf 7600977371862391160848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912860231) (lf 116007603994632) (lf 6912860231) (lf 6912860231)) (node (lf 827459) (lf 1098966279136378888) (lf 827459) (lf 827459))) (node (node (lf 900799099506311300) (lf 3490127) (lf 1071964476071067716) (lf 900799099506311300)) (node (lf 130304812884133) (lf 138550948364346) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1044951121959649300) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 801717703244398604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600770206283894702214) (lf 1008913528579162128) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460757) (lf 864793387331960860) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229322191048) (lf 122608164323366) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329415221) (lf 8707664924895688933396) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 837756402512576650) (lf 1008911880586788928) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 9371783751342576058408) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 127558315638888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 129754989854828) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1153051258388316202) (lf 2483101701)) (node (lf 3825541159) (lf 16912449564) (lf 3825541159) (lf 3825541159)) (node (lf 99135754527527676485877828) (lf 116009215295500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 7674647250169005228040) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3514795) (lf 1153051260133146692) (lf 13624254603)) (node (lf 16040386703) (lf 123158993305676) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898083468) (lf 14966587448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 738678309348737038) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817679) (lf 12482797626) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737953542185) (lf 1008916274136809500) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762089264516544363790356) (lf 950367284923760682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 1153029266679037972) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 11543904272) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564859) (lf 9298167911833444024360) (lf 1564859) (lf 1564859)) (node (lf 9224371956932425629850) (lf 1062972120760156228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061709118554334) (lf 140753058922600) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 8781695112063214223410) (lf 13221666949)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 950349690858405902) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3375473) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920812058490978322) (lf 864777994168942620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092566125265038) (lf 17181597856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 8781532962685419290638) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (node (lf 138001528627387) (lf 6862945487022662680606) (lf 138001528627387) (lf 138001528627387)) (node (lf 974937) (lf 950367285460631602) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 1044925284241702948) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079184) (lf 900799095143366672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197728417) (lf 9371900854828492554298) (lf 141300197728417) (lf 141300197728417)) (node (lf 16980353237) (lf 1099008066416705644) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 1153014974101405732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 1098992666072973368) (lf 7305658333200028598407)) (node (lf 12550774955) (lf 17047060606) (lf 12550774955) (lf 12550774955)) (node (lf 15772278987) (lf 116009215361044) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 9002677717688710758412) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3441021) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864371) (lf 1144006672784883740) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 950373881590972452) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976937) (lf 1044923084413141012) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 2080563219) (lf 2080563219)) (node (lf 106115557187765) (lf 9371783745845017919518) (lf 106115557187765) (lf 106115557187765)) (node (lf 1777753) (lf 127558314950712) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 936846589766008882) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 8264898028930557345808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 720654014831771656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 1062952877159186468) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560226090190170095654) (lf 1138823)) (node (lf 15503532199) (lf 9372080975723843518480) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 1004407179635572744) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 7231862342004387381256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294115631236) (lf 3424597) (lf 1071971073140834384) (lf 900812294115631236)) (node (lf 1062952877763674276) (lf 113262583201856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 1071972719723921428) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 936852085981970444) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898509) (lf 10940039198) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574676) (lf 1135009369000722460) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1008921229187940496) (lf 1062965521677123622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724904574675183108148) (lf 882786895388934164) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 1135017070347386952) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 7822284270745919422504) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 130856850522222) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 1062953976402378814) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 882803388063350834) (lf 4630618117)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 950352989259120652) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 1044909887320424456) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3309923) (lf 8781695128555888640080) (lf 1155085)) (node (lf 130853293572238) (lf 123159127523406) (lf 130853293572238) (lf 130853293572238)) (node (lf 100948774286038799349235726) (lf 116011631378500) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501029) (lf 6125057700878335901710) (lf 8389501029) (lf 8389501029))) (node (node (lf 114909770817673) (lf 12885450816) (lf 114909770817673) (lf 114909770817673)) (node (lf 171528109367336) (lf 954875276826345500) (lf 171528109367336) (lf 171528109367336)) (node (lf 119311307415701) (lf 1044951123436044330) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 8781695095570539806740) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191075032088930599054) (lf 109960827043856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 1144026467081896012) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 1044951125986181200) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 140753461575790) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1153055656971763762) (lf 1006706695)) (node (lf 127554691580068) (lf 123156577386536) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560226109437932765320) (lf 950357387439915022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 1153051256106614792) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 954849988058529820) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 950352990869733412) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8781695092272004923406) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 123156241842204) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 8264898036627138740254) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 1062965522482430002) (lf 581655) (lf 581655)) (node (lf 8389615675) (lf 140748495519780) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 1134986279256293392) (lf 319523) (lf 319523)) (node (lf 1153027620231151776) (lf 7600977398250670227520) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 794719) (lf 1099009165123027054) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 7674647265562168016932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061023700435124228) (lf 3408201) (lf 1071986461069115448) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 112162266251316) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 950350790772703252) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071984270166769830) (lf 103364831576076) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 113261241024540) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1062965521542905892) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 140748226986004) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021045) (lf 9371810767442782191646) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272277) (lf 130856849883192) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065690716) (lf 104464342564920) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 99517145063557) (lf 837764098355052560) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 9372081013107238862932) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474209) (lf 7674485120582419595272) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326221) (lf 7674728330355460833316) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 9002947946860493013028) (lf 90119)) (node (lf 8412526040113757855906) (lf 1135001673762045968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 122606285029384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 7674512142180183867400) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92918464454791) (lf 3375437) (lf 1044939579771912254) (lf 92918464454791)) (node (lf 103915460059301) (lf 139650057355316) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 122605479067668) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 7231862344203410636812) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995733) (lf 864790088797028380) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573321) (lf 140751649669156) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 9002749779680795328532) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959660571) (lf 138551552737404) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971885) (lf 954857690277511208) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777865) (lf 116011228954686) (lf 1777865) (lf 1777865)) (node (lf 141304224768189) (lf 130852622024760) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1335435) (lf 3260709) (lf 1098971775351849002) (lf 1335435)) (node (lf 1892519) (lf 12482723868) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 747672308692598792) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3490139) (lf 140753059151976) (lf 2885804043)) (node (lf 11476983951) (lf 113263120072776) (lf 11476983951) (lf 11476983951)) (node (lf 130305886822541) (lf 122606553661476) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 7674701295563557027852) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435957261) (lf 1409091) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 954868679756480540) (lf 12013854871) (lf 12013854871)) (node (lf 1728707) (lf 140751649685542) (lf 1728707) (lf 1728707)) (node (lf 16443662517) (lf 855787293226024980) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 7600959370658021179432) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826971) (lf 17181409375) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 1062963872007028816) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 936852088532107314) (lf 10000343173)) (node (lf 57728185999397) (lf 113260301500446) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 122608164110348) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1044938476770623496) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 1153055658985029712) (lf 9887580933094851559428)) (node (lf 335889) (lf 139652204838996) (lf 335889) (lf 335889)) (node (lf 131405666967751) (lf 127558315409512) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 846767998940528654) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936836693155233928) (lf 14228414548) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 32439015923739) (lf 1135020364117164060) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003002018649834406084) (lf 1098994318964588586) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580633) (lf 747687708834709540) (lf 16443580633) (lf 16443580633))) (node (node (lf 106113677910161) (lf 138548129792016) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1062977070374420584) (lf 8389369933) (lf 8389369933)) (node (lf 17249067201) (lf 7674593222366639472676) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 130854501072952) (lf 11208302727)) (node (lf 1400875) (lf 12886310976) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1004407180038225934) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 846754804666581004) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308986035) (lf 837761893560287260) (lf 16308986035) (lf 16308986035)) (node (lf 44535523123217) (lf 122606552809508) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 765699907515662356) (lf 17114718443) (lf 17114718443))) (node (node (lf 98966046916740) (lf 94568940027934) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109995) (lf 7084360459103108497438) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777815) (lf 140751649783858) (lf 1777815) (lf 1777815)) (node (lf 16980598971) (lf 93469226237994) (lf 16980598971) (lf 16980598971))) (node (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 140753864745076) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 103365099323428) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 103365233541158) (lf 548883)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 1004393985495842824) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 103364831543304) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3359055) (lf 936856487249707076) (lf 110510650499205)) (node (lf 130304812884139) (lf 113262180548666) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939107644646129676) (lf 950363984912433172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241449) (lf 9002749775282748817420) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 878307490117713936) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 1008905279020367900) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 116009617260582) (lf 114912724066449) (lf 114912724066449)) (node (lf 1126034063570387122) (lf 9002776801278559600660) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 12550660251) (lf 954870335869190202) (lf 12550660251) (lf 12550660251)) (node (lf 1135012671898730668) (lf 7600896320263237877800) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1007691) (lf 116012436914256) (lf 1007691) (lf 1007691)) (node (lf 141304224653501) (lf 107764757299268) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 140750106214442) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 13825064988) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 140752454746120) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 1153012773199069192) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3440993) (lf 140753864458356) (lf 9597722763)) (node (lf 16040419471) (lf 139651399532616) (lf 16040419471) (lf 16040419471)) (node (lf 8707800064226900869260) (lf 122606956314666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1153052355886694412) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 13087703092) (lf 114908697059469) (lf 114908697059469)) (node (lf 11946737814) (lf 918844280247222300) (lf 11946737814) (lf 11946737814)) (node (lf 64327403610133) (lf 122606955462698) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 140750106034196) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 9663905808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 8265069178910537269288) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 140752455188542) (lf 2056395) (lf 2056395)) (node (lf 141304358985919) (lf 1062977066146562152) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 9002893911361545863218) (lf 11074117765)) (node (lf 7046766601) (lf 139648580960286) (lf 7046766601) (lf 7046766601)) (node (lf 119310502109321) (lf 950340894765252622) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 7674701293364533772296) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474035109892) (lf 3309933) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 32439150206995) (lf 756691601501437980) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092566125297862) (lf 130856850292846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 1044938477173276686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1144037459110920220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003002017000365523092) (lf 116010422566962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181868248) (lf 855774099891798052) (lf 17181868248) (lf 17181868248))) (node (node (lf 105563922088080) (lf 94567663894544) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691421857) (lf 9298059835337991585850) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305037) (lf 140753059340392) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 6567806592340562624548) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 140750642249784) (lf 13355835527)) (node (lf 1342130965958639626) (lf 14228488276) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893214411) (lf 1071972719321268238) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118569510) (lf 720657313635139596) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 43431850270727) (lf 3375485) (lf 43431850270727) (lf 43431850270727)) (node (lf 1482805) (lf 954855485616750620) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1004407181514620964) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 855771900063236116) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087049461892) (lf 918841536971112478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150619963546) (lf 9371756724247253647390) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 116011630624824) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 97867272749106) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348927599102173218) (lf 7084306408210998558736) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 97926681079912863791333380) (lf 9372081002112122585152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 846753704886501384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 140748494667812) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1044938478783889446) (lf 1204357)) (node (lf 10847144904496058220550) (lf 8265060158517142978576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912794631) (lf 122604673761288) (lf 6912794631) (lf 6912794631)) (node (lf 876647) (lf 140748226887688) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3539279) (lf 140750643232836) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 139650460008506) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1044957719029415956) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 9002812825677532119052) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 286748) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 900822184887795740) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 950363986120392742) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329300565) (lf 9002812830075578630164) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944730714125) (lf 1008913531800387648) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 7379562412976084877352) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 129756533588076) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 130854501482606) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 1153052357899960362) (lf 4630585349)) (node (lf 2751782921) (lf 17046683676) (lf 2751782921) (lf 2751782921)) (node (lf 99135754491495030974873608) (lf 122606285062156) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 9002812823478508863496) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3539297) (lf 1153052359644790852) (lf 11476787339)) (node (lf 16040583311) (lf 138552156323916) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 14161510560) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 103364831592462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417976457) (lf 13087752250) (lf 88520417976457) (lf 88520417976457)) (node (lf 1405158271937314856) (lf 1135017065582231580) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 102762974726248130400632852) (lf 1004410480452206634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 9002947938064399990804) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282395) (lf 98965710602256) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 864790096044884020) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1071972722945146948) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 1071986464424575084) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 8781713126461723738162) (lf 13221798021)) (node (lf 128104447402121) (lf 105564391079976) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1004392886386851854) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3408241) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031319405306755432466) (lf 900806791724777500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 17181696160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 8707800029585975410702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 107214866432028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 7084306415907579953182) (lf 103916399648939) (lf 103916399648939)) (node (lf 729111) (lf 1004410480989077554) (lf 729111) (lf 729111)) (node (lf 8523849851) (lf 1062939682751217700) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453079184) (lf 918813493921284112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115624304800) (lf 7527172407557188288576) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980353229) (lf 140753326932051) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 801730897383931940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260741) (lf 140751447654456) (lf 1122313)) (node (lf 11611234443) (lf 102266661453876) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 122606285127700) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1153002877862707212) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 3473789) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 98967589650460) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 1004417077119418404) (lf 5436448785) (lf 5436448785)) (node (lf 909421) (lf 1062937482922655764) (lf 909421) (lf 909421))) (node (node (lf 2080563207) (lf 878304193193394216) (lf 2080563207) (lf 2080563207)) (node (lf 106115557187757) (lf 7527136360068471586846) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288981) (lf 129756532932664) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347548) (lf 1098976176351641650) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413531813) (lf 9297915697060171284496) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 8265069198701746569292) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 6051171642093026263048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 1071960076413943844) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1153035864956862502) (lf 1204359)) (node (lf 11342766215) (lf 10603446300) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 950367282642059272) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3490133) (lf 1098992670905106512) (lf 1138699)) (node (lf 1062944631225090188) (lf 116561118134336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 1098994317488193556) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 1044938477039058956) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973577) (lf 13087522846) (lf 1140973577) (lf 1140973577)) (node (lf 1098977826827436180) (lf 1144016568389681180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728595) (lf 1062972118746890278) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 936830091722686484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1279072873654468628) (lf 954875282128011340) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1432179870104240158) (lf 8265006128515753967656) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1810587) (lf 134154580099188) (lf 1810587) (lf 1810587)) (node (lf 9445872510601273245884) (lf 1098982773421408318) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 1062947375842525234) (lf 2483200005)) (node (lf 3825541157) (lf 102265185058846) (lf 3825541157) (lf 3825541157)) (node (lf 128106595147973) (lf 1004396184787566604) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 1098953083654176776) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 3342691) (lf 1153049061915164752) (lf 15944059559947)) (node (lf 130854635782286) (lf 138552290541646) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929465358) (lf 122608701145156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 6567779558648170446862) (lf 8389501005) (lf 8389501005))) (node (node (lf 720655664502898824) (lf 13087801408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 1008918473160097820) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 1044957720505810986) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800691) (lf 8781713109969049321492) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104918) (lf 112159850332176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 1008922876307046484) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 1062965524495695952) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 140753864228980) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 104466221613112) (lf 2617319431)) (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262138234951729288) (lf 116008006647822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 1153055654153191432) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3178869) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816485367955) (lf 1008893184392282140) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 1004396186398179364) (lf 5436465229) (lf 5436465229)) (node (lf 8523735143) (lf 1153049057485979662) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801187861) (lf 123158389325852) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 9297915704756752678942) (lf 105015911276699) (lf 105015911276699)) (node (lf 974871) (lf 1062972119552196658) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 936839992696242214) (lf 8523833403) (lf 8523833403))) (node (node (lf 352291) (lf 1143993478645252112) (lf 352291) (lf 352291)) (node (lf 140750441922720) (lf 8265060184905422045248) (lf 140750441922720) (lf 140750441922720)) (node (lf 778319) (lf 1099009165928333422) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 8707664933691781955620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 3424585) (lf 1099008059235991608) (lf 9740205138888510980100)) (node (lf 129204227498123) (lf 113261777895476) (lf 129204227498123) (lf 129204227498123)) (node (lf 42336231399437) (lf 950352989795991572) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 936836692819181580) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 123156845821980) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 1071972720797663268) (lf 6510223377) (lf 6510223377)) (node (lf 893033) (lf 6567779561946705330196) (lf 893033) (lf 893033))) (node (node (lf 1302679) (lf 1135014319756378152) (lf 1302679) (lf 1302679)) (node (lf 139100906021037) (lf 8265096195010743402526) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564368585) (lf 134154579509304) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 107762877497400) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 864785696119324688) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 116009483362340) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 8781289765007005958152) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 8781532974780047196196) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p37127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d408b82af01c237f408d8df2a3131a648bf81ff22b6078c355828523161b4a8bfd15b1c7609c40f191890cae083402789fb055e0aac72783cb176e02d435586d322fe462e1bc8e4493f737cc1388dfd0286046c4fd51898d32461e10c8262a30b07741695183905a23ac8c0c843059545fe00a8284a2fb197436951538cda454a8bdc1dd0426084433680611cae0abc6fe517983c21c1c169440b87ca129c205517187c2192c29883f2a2db078c02983110419458e2bf854a894b129424b85b48d331a64722484b91d6212a8a9c2ad1cad45162d784b08f3f213c473883a8f2f1e5c2ce879ea27f01bc2b9511387ca102a5c3c6710d291c7e1f083f30e3e21de43b88e591a62392500c2b31c9d1a6634c8e5903c6308450083111c0e38ec889804f0526082488f86571ca2394c298824d22622e1a889cdf32226447c72886991cb2192c50083111c0e14c413883051c6a1c1c89f8a010622381c1828e3502961a6472c870703c209c48a2514f82961c1c0f0887122971f5c8a2c84b05a9444e50083111c0e0c1471a814b0d32396438381e104e20a1c14a8e311caa1a74051826f10761f7c42782d49403280434c8e5922ea394432583e103c6081c105828705260a5401880531c6237cc72a8e0703be028c34e84870a6209bc1f9883711d621c2428c8ed10891a6633081e30d322142138d11304e245c234cd153229509c6177827103c6280410580531c0e013c6f98031222645d472883e1228a192c7228287052a38c472a86990146121c137912d2221280632e8a00a29b1bfc72a511384e20bbc0f182070cba453a138d14504e20cfc17781e3229a38ec8b68e35222639641809162a227078c88951639c0e014c0a8820d0c460bb28a6ce3b229a45468a98e54a29b454471a82ef229a396418091631c0d45468a2915b04e238c472282931be6028c14a8e550682393c8a88e310d3a08ac715826f10721f6c4178213042219b40308e5711a30adc6fe47e78fce23428abc8eb105945160ef8e3122b6078471a81df22ae38c2138c2ef228a078c138865d22a6081a138c2ef228a45d472883e103c639548a58e590c8a1a648a7915b1c6228041058031009e014c6f98e070146121c888912d04e128065008e54a2ef37cc1498e44a2eb078c02b8663041545ce32283e1007a121c1f987190d81453e72a82ef03c6081c500c657229d1a6672a82ef03c61a6434e8e571c62456c88f82051ca2013c6f984af055e121c5005145a28a38d471d82f522da45c67228e59052a452e72a86ff2296394a418c7df106122fe30e87e7117d45be027820ca2db0bbc0f182f305ea381c72c80530cc20832266c3e700de133433b8424a22b4454718516b8d3a09b28b4c3cb1c75459e36891658d4e1aa42da5145a28a381c177916382a245860298166a2bf20b44758842845318ec0178229005e45760c08330a28b4514718915722b70a1c7225159804a09ec176515785de078c8ab86210c4639141ab82ed004a0a128abc2ef03c6083400a8017222a0bb43188284a2a70a547225145a28a454c71d5155a29209b46f9869d052e39528a9c3011c8a396414a8e55229b45348a8c255229f1bfc729514d84c6452e3a18e5aa28b38ec18091451cb14526051826aa28b08ac17781e30cc21c2c106801b0062013c02b8df31ca2028c135883710721f5c3ed882f228a451e10c8e2aa28b0f84109860f0cce19b4888863b1cae121c3528e54a28720bc8a0c8ed107144be1a0912f1c6944fe3eb88df0e39214610383131c890b460a582d08fc31f84428513d909644ee4758854a27344b43fa513787ca015c3318406a26b14b42988e5122670f9402b8663081144c62c0854c9013077410947e582c21f94404512f860a3912896c8eb106d44ae41788ed109944a60f0912780120b52892c32f0ace1d4225ac567066112be25a859b095d233e36080cf119e1fee45487faa2471fe443ac8e710e9448638582eca23f078c02b8663041144762988a6ea237239c41251198c9200fc0fa511782a21c2c1ab82eca22b0d5c72251138cc21c2c1768017041944463fa8871019e057c1f948bb8fbe22ec30e4a019be637f40a1811b14011b6e2e6857d0c0d1b5e36b86210db5443e0ef80610429443647f88169427284c27e84f12219284e887910d09be284a887c4f709da2fc2886ca1509ca2842231c05f08c5442e2f285830a26181a884c5e50a4a15f42b951078bca140c23784d0889b113421f8572a20b1c0c3809078a20743e437951018ee21dbc31d50ffa1ae071487ec18d005d118e335821688bb118c2b2845ca1f70f942a2865f081543e635786ad0b6943de45690f591e6226a879c18d017543c644e88e9101d43be40690ed91e622b244ac46709151fa63f488948ab3157c2ac87a4a1d7179c20c846f0a021342874c76704ea0dfc1b750e78bca141c20c84d4a1cb10642f2850709a11ee63b687b8a1c7179428685cf0c0943863b3879ca1bf17a43b687bd055e0dba86ec76d0e1a0bb286dc5e303121d7c0d690d98f4a207445a89048d6b061c1a5436b8d6a16d21b4c36b0b660da286bc17903160712361c6c30d9218ea86ac6c50d9618ea869c18f037d43462ee85770b7217ca05ace570dee3952058c0b1016a16d2743c1db03e137c6743803b006a37c2743ce8700663872867c04d01c5) (ReplayFast.packedGroup 6 0x38ac11682cf1bfa0abc72b866d042620b447588211ca238ea167c00d1c3e38ac11680eb1c6a237c7278e45068238c419f81db01da018416082110d6220b441788eb11da20843ec8837059e39546f9803b014207c430a80109cab079c059828d050939460758e35001a387c178822f106d381e2b8832c91bf237c00687d71c3d237e0758e35001a387c0ed88df1c560a9415982b11c62395c6fe88391076239c4128bb691bf03ac71a800d1c3e07fc7038e31001a387c41b8215104237f447582b711bd381e1568e570cda202441688eb104203ac71a800d1c3e2ede0ff8837801a387c0ed81ed03de00c4021803f007619243268e511c0e37cc72a8e59094e43ea075cbb71c5603ac8b7918f104223ac41b882d1c76003470f823f03b645ec10982111c62185c8a951158b0e1d3a5dbcbb71c9e03ac8b7918f104223ac41b800d1c3e076c15282b30562456c7184c218d5602cc1488284976f38ec1e580eb22de003470f823f231e208c4768857066d260e165885190a2208a075d1151c8a03ac727800d1c3e38ec1e5833f047e076c6108c2306b60d644c1918f1042208c47588ed106e21148a4916b059637cc72a8117176e0a640734983801a387c71d823f03b6308461182ef05fa0bfc7038e59130646440f8882111d620dc8a4916b04da37cc72a8697176e0a643c986590db146460068e1f1842308c8c9518f9c8a38ec0068e1f047e463c8c840eb86a23912073c0e7002a03aa8cac5870ae5464e32786491ca2395402a84a521f546460068e1f03b607bc0f6864d130639628c7c00d1c3e076c18483071cb2381c326803f03e546363c7838ea2ff076c42a885b11d6234c416882704260844307800103e545de41188ed10ae0cea8b7ce3b001a387c17e82ff1c0e39648a8c1e922a1456e72b8dfd10731a7c8a6421580c2076c41c82150c1e185c0f79135229920e60ed882d105e23ac4768821107207bc308914ca2ab01ac2b9515182a20c3c890514d814e09ba8a5c5cd0a95451e2c386930ea144ee1f0848707e544d6896882090f322a443c512fa2ae20825dbc499095216d2500c151009a059a360c69d0d8127fe20e802e93f70f8429883f09307003470f8031008600fc7288e070a8a05440b748df9cae19b434f915491a3028408d80c6918b076c135484d8afe15ca3ebc23f1c751a66329869484e301542a2816e83ff0bc471d41fd80aa43ea006ce450d3200340fe82551ca60a548a6400d83fa07fc71881e3001a1a7434f8e551cae1974138820d009e0ad44fd4271801a185c7228305109a38d2006c69903fa0954729800d0cd2395c0f18271056a27ec027820d0cba4532138c69903fa0954729800d0cd2395c50086991c7607fc71881df045609c41e5912f04da0cdc89d8836801b39143eb8305001a38d23ebce3b0fae393c1e58e4504e227fc5db484d83fe38c40ef827106220c4c7038e5902961c1c8a5884c8faf07f434c82551ca60acc37c8e56801b1a640fe82551ca607fc71881df06220c4c7038e590e0e18fc42687d7106e22e4137800d0c39213634c81fd04aa394c31f822b04e2231446f86850e3a109c89a47db83260644017426987460da20fec1ff1c5638c40ef86990456098c32b81fd04d238d4109882f0fb620e44268e4511a207fc71881df04e2078c8b68e0702960b5430d870704de3964051831322de37ca468c1ff1c6245dc8a842698d3208ac71d8e2b04d2393c13883cb03fe38c40ef81fd0426260c41642698d32098c32b81e304d223447228305041a0adc02789fa91a309a413888d1228e39128aac1df105a20dc10a9153800e09ba8a3c30507522eda468c3c91c8a396c182835107161e3c05a426983fa07fc7158e3103be1a641158269042607fc7188e570d3e077c41787db107245dc137426983fe38c40ef88d122aa451c1349152a28f07fc71881df11a2451a3fbc8ed0fed234634c81fd03fe38ac718822b10721f6c417910f11a1454e0ff8e3103be454a0fec1fd03fe38c48ad9177814645da8adc6991c5619b472b861703fe38c40ef822b04de20e43ed882f042201846fe82b71c9e07fc71881df0d3208ac30b826f106e1f5c42a8e3b04e244aa3efc6e90c7507f6715866d1cae185c34c8e3b03fe38c40ef822b04e21f7c02781fd1be627ec05182b704de393c41b83cb13071f5c42a83368fbf186434c82630cae07fc7158e3103be08ac13881e3041a3914182916d1c6a381c3ef814b000e260a8a9c26f014e2342893c5d70f311f7e0ff8e2b1c62077c34c822b04e2185c30c826f107220ec3ed87df105e213c8938210a2a307fc71881df228f09bc34e9150a2570f2c19b49ff9c220f5472d498385aa44ac10847d58faa00420ffc699045609c471d915b22fe07fc4c183cb1c8a393c8b68313060a381c72c8e3502961c1c0f089ff1c560b5442687db105e454c10949ff9c76260c1e582a51c9d260e4c18e4f22b6451c05980b71be6050c6fe811b075227fa8a3c9831c9e0ab48c780b49307260c3eb882d0d3208ac8bd9146a313077433682129307210c8c6869922fe07fc8ad81e32312260c8c78e55016a1bfc3588e53050a19c431d82e104aa0e54195518f8d3245fc0ff915b03c61aac14286d306fa39128c6c699045602cc05b8df31bfa462e08d82caa3134624421869922fe07f48ad822b0596)) (q (ReplayFast.packedGroup 6 0x49d290bc3b7242d488e3b092228f870eb43e14c2183ce3082871c58321c5435e2f590d6a517012c04941c58bd60712944c41b0ae54a1e27986bf21854a1620c850908c14a0e35f8fbaa503007c0b6527f88de12c293ec5e7083215ca93dc30106063f9a93cc4470ae549de1db817f065923d638c88f4a4eb17942e7850d0c0d49ce3ab92650ef549c62e5809ca4c31c64930488d91f222d444648f58a42172c47a526f913e23e2936c185033d49ae32b8694a4d31d5c2e5877aa4cf19fc3a84e538bba394a47ac77b02be23d2932c7110e9d21f643e8434a4c71afc85552618b96396a2f9c5dd0be523c647988f10ef543b60f190eca4bf111404d525d82b2476a92dc7650ec618ea474c59f0b661e7243fc8e910fd22de45b809d102b21bc40a48fd91fe178447e87a4909f239c42752598ec20f0c91152578b7e1d7c92ac187073a46968d290d98aae155486c52538bd21b741e187bca3a31c1425d86b923a146e63b085e9237147862f584190a124782927c5eb249d49463b091caa49f0f1c0df524d81b600ba29ac5210a69492e5339249858a29422a3c54723b20fec36a46738ae619cc34a5247881e10e22a5c5810a9549160f1831aa4871d4c920c6730ae548fe0298168a47b057c0cf5237863648dc18e4e5b82be396a3f1c01111521f8a91dc6510c7548e61cd83cc873f17a41cf45378a42056429b480d915a23cc40681a0a46f014c10452358212439244fc8b5113d223e47f888ea4671d9c1be87330f3148c687c922f8ce21bca8d6c76706fa46b2916c5930b16067a915c2fb033d152e292854aa3b314948ec48258a4a209246cc8db11b148a62b3874ea44f175c3ca52258ece0ee4911c5e90f7e1eda8b1c5250baa1cec8b150d3876e05fc86952218e661d3a2a5c7310a95434e0c785eb21a622cc0e2521f86de485c0bf82a7066148762eb879a9be7178c6f9521b8ebe0e7486cc5e121b146462f09190a43305940b1802ea42f17ac0bf818f038948562ea879ca42711bc2da5209902622d447c50d9a1b206aa3e1c5e90f864822908c59d0b3e0db21cfc3b9073d469e2cf8597234d483e1dc919c90bf23cc42f520d8a420fb4299520b9206224e46d8892a4131d843db52078e7617543cc4e81818a3a02901c7cf240548162f583bf21a5480e2e886088bdf15ec27c85eea403041c87551ff8cea1a528fec5850fa21d3a876c657040d21960c28757073a067c43290ec89f715ec27d85f08a9717542a551fb821243aa8dfc2cd065922ce08281d8902f21a443688ff116a205c45991bf035547e62c2914b8a4a452a40fc86f103d47de16c91f5876a0cb28f9c8ab11fe21741a582cd22dd47c67bd8f9905fe3d328f7c5cf0a22181a8f6c5850e9d47ae47988f10ef947a6434886d11fe22d440b88b3035616342f94df39be606aa471c8e711c546ae8d58816a3cf1dac3b4863aa3cb14a43b4870ea263149489851e38bd21db41df87bca3c3041c26851df8a4a174c2a551dd834e074a8edc5250a9547661fa8546a3af141423784aca3ab16f42ee88ab11de17d48e9c7010ef9474623284b2a39f14942a351cd916a22ca30ac6a50c2902760c3819e8137026c009809ca39717a41e387b6a39317443cc51c78ce247163288694a3871efc3a751c1878642328dfc5570be546f6392873523771b9c376863aa3730f0c3db51b78e4e1cdc31d4e5b8a42396a8dac7530ca61cf28d9c2d906d146c61e58f7aa35f1d743bd51ad85b20db28d2c5e1234946ae47f88aaa1db178487651a98bd60eac8d3c17f037d46962f988ab11fe43b640b88fd21d943ee2e590fa9137179444d51a3916622d443651a191fe23f28cfc3b702fe467616c832ca3330edc2f59198a337089c141863aa33305fc86950fb873643ea8cbc2270665464e1d4832c913716042e6889aa3231e9447e88ff10d20f328c7c39b0bc616f45db914911e2155447988ad0be537f62f28dfca2f705fc8b7c3c1065945a647988f0a2b7178c1cb8189035523d647a889d0a6d226e3e8860890fb226c479887ca2a71dec72890d0913b23a444e50f78a4215dc29b90f721a145262f08757176e1e9447888f3120143ee2f08757176e23c44798819120243b60d5855f0f490e9e3b685e90f8e0e9c3db4dfd8b0a37f272dc5371caf2274474880f033d395633887b49ca71dec2f98e51a1da23c2727c5250e6a43e431d4e358e461cbc31d481d916a2072718d0ef033d38ae479880c9bfb17443e586089be70f3440b88ff10d12ede3ab877a91bf205c432c8ff10151b6e2f286da90a31ce441bc5810e9d20b60c681be83e3010c0f848258ba60fd42a447d9810220b447587ea8faf19ec2b9439f8eda1eda109c6310c6a055417641ff809a03a2075c2790c7502d672280eb0426045c05a88df1c9e003470f8e3b047e0f2c41b882111d621941cf81a71c22396c1ea81ce81d7003470f80eb03fe38d2109c8df1c9e45a410942cf90962082109ce3b01d638d40068e1f05e208fc1658851106d02d60068e1f0fae03ac71a800d1c3e2edc46f8e4f01d638d41a08e3104260a9c6fe82cf1be6046c050800d1c3e00ec1548e571c8a209447387f9019602d437c847b0d560a3c72986158ca21b52167c8df1c9e03ac71a83411c62084c15481e7067e308405a421391be393c0758e35068238c40068e1f03b6) (q (ReplayFast.packedGroup 6 0x832348c21904b91a2e34586910c754e1632c93838d4a18ea9c0c3b10f6d4dfe3e3874ea6fb0e841ec537b82fe071415a8330a6f3448c1f7532581e24c9425f537781e206a29bac3ad26e7479c3db537190ea0fba9b7c6bf15f54db61d483d8a6d729bc2bb8a708dd721ec41546e58dd61b9431d53698cb6101a43ec15f10f94d9e371875723424c8c3d380ed072a070a9b2c18503554d8e2128572a6c3057c797535f8eba22129aec80b221a223c995d32b03514d6e32f840290c70d2c43188faa6b31f143a7535788e612ca9aac0f11d714d4e32a8264a6a302bc070534f8eda1ef2130c21904c14d3620c84cea58f38ac8b492c6a6971a4c3a953498b1e12329a3c8f9239a17d29a2c46711094d0e0288404a68303c40d6533f881e4a8a99ec5b90aee13bc1f692cc9c6315dc71885f0821f0714085c10b021e00ba99dd3110f394ce63b3837d0f391a6e34d8884a66f086c03a52a58f7e4a9299ac11f09814cce173870ea6631a3c31d532f8cc6444a996c89311614cae2ae84bca653137495153278dc6130425f855d264b16440d45323a342223c3ab86e30f46156c26053218d4a1b5298fc5af0f394c7644989030f514c6e36e87a2a63301442035317a22e099298ac731239d4c4e0bf83c506594c462d784b2a61f088433e530d8afe1cd41fd91cea6170f143de5309891a4c1e4458810a60b1a4c3478406a607018c04a52f981ce1afc97c5301812a4bfe00f8166a5fb0f1c97dc76d0f6d4be60628eaca5ef1edc3da83950dba06bc25f92f59126206a979d25b0b6914de3888536a5e31d5c3d152ef88e218ea956c3c125594bb616e870ea5d7163c3d151b98b261e923e0c7c12371437e2be90dea5d3063c0e252e7804a059a92ec71124b9132e87c84cb08f14b9620c84d0a5c7496c3cc52e1881e12f296fc04b08094b7637c8438a5b7196436952d988e216d296bc5d125a9436e0c090daa5ab16143e58604a5a7042426952d18b7e17cc0c292cf915644340d452858122161c3499284a59b14d487a88ad0be121f62e083ed10fa14d23f4c4bb0e0a1fa446e52cb82f200ba964c7570f494b1e916877aa58b041409f52c3878e488a960c65f080d4afe2c884bca57b05e40ab52bb87824aba95cc54f226e0c8295bc7e311454ad632a8406a567172c8d752b18262023446952af84320b02956c2190661457610f915ca5571afc38252a980ae198c10652a7882210d2952c7610f694a8e23384baa5430b64195529f8262134294ed1cf23b60594203529b8ea20fac33f8434a53312242c7877ca52f015420352958b021d42949c7310ea1453e8a780caa523041490b528f84320caa8f4c7c5073d474624985b4a2d71b8c25d51598d2611728a9c6550805453e00887f8a29b20a43fd80d0a27705648ef51198132011c025854ca22f011c0258548a22306040348572a1ff0ffc8e750f782b2153286fc5cd0c09436e0bd802e9cb716043a18451239d393e26f86bf091212ec447888691ff177c8e848f38e4a393a476c3e12221151e292854691d7171472d48e78b7a454a432c5cb10c923862ee91e8902f177440b471f8c961c7a46dc2f5229d234e2f590fe919316e487b48c3876a437a460c39d21b513ee2ee84fa83e3193c0f848bd83ba453245cc647227522d61839116804f009c8ac42d183c20b42231c23d08c522a60ef916a90df076c88c41ad8bc606b2108c1dd042117de2ee85f685ab078416a42d383c20b4a16bc1e105ad09be0ef826e84d7077c135426d83be09b2139c1df04e50fbe1f083ee87e30f841f843f387c20fca0f7c1db03dd07d60ed81f4897b177c25e45338a4214ca29cc5210a7117d62ee85f48f4b17843d241b18bc606c20d4c5e3035106be2f181ae8f4f17843d347a38bc21e8a3d5c5e10f55130e2ef84c28983177c26044bb8bbe12ea25fc5df097d07ce0ed81f283db076c0f6486390de218a450c8b51141204e45a8812910322d4440401191ce0042402c8e710091fbe47387ee90b3239c42c48a791da2382439c8ed10e5208e47688228cdf236c337488b91b6222a441c8f3110522264798888914b23fc452488591fe221242ec8ff10b9219e43388c890f7219c43d446d915211b2401c8a910051fc645487f090b7234c42d480791a6201a30ec8eb0c391f5647587d48fff23ac3ff466f918619ba452c8c10cdd187645c861c914722f430e4595914a1652450c8a70b29221645085949107228c2ca446d910a11b23eec88308d900463ee8010a51b19ac10bc1dd042d17be2ee85ee8357178c0d545f18bba17c28ecc57f0ba647623d4c5e10f5139562f48e54a3df17948f7482d8bd620b2901c5e5240545c602091709073077c41c512183d244823dcc5e90f7143760f490dc841b078c106420b83c6082a201c3e5080510261f284088e1f14a438741578a56055a103c1e3040d08260f18208840b078c102460b8bca182a304c5e50c11181e2f286068c0b1794302454f8a4a153a2a4c5250a911536292854c88f30fa423c440587ca1012203c3e5080d13462f384d08c1b1794306442587ce1092142c1e70509134e2f384d2899f179c26744d58bce135226bc5e709ad1ef62f487bc8f6b17a43da4e1f801a387a176c1e905d9070e2f581c2837b17ac0de41bf8bd606fa0e0c5eb03811ede2f487b68f7717a43dd52758b06) (ReplayFast.packedGroup 6 0x517e01d81eca8bb17a42f286f70fa6376c14c828f052a31346a68d0900761a7c05181ed28b344d41374d75a8b235d41218ce6a8b70bf47fc5459847e093467d40c9807a0fbc89180c8a8af00d4743545580763a1aa29c44b226d45068a0826e8fe721ec3f95451814609ba4d0c40f09c612f24cfc9a1133e00baa27c113242d506e022812b28352fc62798bf097e7137c2728bf297e313a427c8bf0a89b1a94368544b82661472a24cefd1eba0bf47c54f399e72402417e9076a88f0194a1653158b02175498a52f38bae4bcaa22c4510caa012c20454138af6504aa21c57b0bed510654c91d9153546ae2a9855d0be246ac0d5543f89d21b8ca1f87a30aaa156c2f8932d097550fe48189051126473425d85530be150f63478750a30b1c1c8c2543b809619542288406a0e341cc37f9070a8731aac32e828b0da93ec67db86ff1f6103a6144804f01d150de09b813d0959081e14582069c4350dc7f58fc904763882a1bd437045e091471654379c7a08c4809543591b222c2a19c5d50bae444aa18c65b0cbe1e5aa17c2430472093c70c542d808e0262a15c029003603a2820c65d04113f8e28186049efb0bc47ae4f179efa0bc47a74f11804a05ba77fcf111e2e3f8c1808efe9e2f0bfc17e8f169e23410478883031fad081e32e8206a85301340b75427a7823a1a0d2c5cd0afa18220cdc19b0b1a0692a12c4ff09e626faa11c4bf0b1217c2a10c5bb0be1507e2dd84f30be15076028941b815e038aa0cc0b301c5505e02980570a915056896826ca76f4edc45654138b7a17c2a08c58f0975503e2be85cd280f473ca0391daa81b43543cd540b9f261be47cb5409a3b6473c0a8940780aa059aa02c59d0b3e0dbaa01c275053950062b8817d09a24ffe23b802e904b15fc41253fd8afe11829fdc04d00a215229fcc087020204fa87ec65104bd07069f681c3038205f487e53f781fa040401753f5811a021c01753b3809e4eca9f9c5af09554fc60c781c08207108408184d0a7df190c743912f042d4fb60c58179037d4fae38c88c8a7d31bac1f752bd83164af29f3c27505414f962eb86cf0f354f8e2648518a7c3011407153df88ce12fa9eec27506d14f6e37187a8a59705f4965516b89e2119c207916a8c17173c30553d987661eda9ebc5830a2618329eac3772759182e288860aa7a31afc9e853d3818a17240d053d18eba1df29e7c3ed1f454f3631886d4a79711e42da50b18d7e42c29e4d3a703614f1e1d887baa78b228447c53c38ed61ef29e0d11b0ff14a060099280a77f198410653bd80aa444a9ddc58b0be5114e22984430ae54ee69dc84d0955715dc2bc8aaaa7730adc26753b791121232337c6530cdd4ed60ef81f0a767197414b820ca7630fb429a50b187da42c29d7c0a704d54eb61d193a984ea0dba9cfc27505354dae13e863aa5f3160c30452d588623e8a8a0d141108949b60c385cb0341499673081231be9486e27f85f4a42316fc93651b5830e0682493c3a106ea0b6490848fd91fa22aa0b8c81310c105ae0b8801702d524962e293a921a1104e2098a6e924745a440c48eb85ce0b6439e441394ce104c0e581cd1446248c4938a3b0f9e16149108a6323da1c443a985d125aa06144da8929124a23ac2ab85550af2486c5348a6521c61a1c283876706f229ac0738e3514da1e6c06286a50dc63aba493c7c314e9248e5338a230826072c0e68a3b124e29d453989b50b8a1f442c2892324ca173c30284d90a0629b4078919ba64623bc5db4927925224943e483ad0f6e1da42c291b4924726d453986d725f229aa478c71111e1104e2098a6e81c3013c07047dd816e00ba340c8bb0fb919be32887968827299c2098a230cde1a048688a708d0322b471583ab0f9a17149cf8a6507b2061c1c1819f02be298a337ca7114ce1f0c3e6939914ca28ec92b8a74882f0eac1ba921705b20cac1538368882729bc209936b1446299c2e289251252248c4938a7114e628ec0e390d1136a22ac45688b110ba38ac8b483ab02fe0cb419882cd041e4ebc532818724e21d7495981a10efa0d3c0ae815b0e221c4c38b80c5017e1ae435d8a6b233629d413782191076294445d80110d021d0436f84170cdd466e1d5817f06621f1c3dd93ad0e9a19e48cd53af874e0b6453a938b14c54eb60bf83ab0f8e1eec8e5937f0b3a16bc2d98587095607149d5c4c90a354e2e3ab88f4a6eb0e841ba938aa2fb1aac8be4413882629ba8cdc65526e9104e51181a703a2045c0c285e326d6299c29085c51246249c5388a7324c2434453188ab115a22bc715916910fe466c9d18a6524e21d7495981a10efa05740ad88850e22499429880a50d7e1d342c380cb0cfe29a43fc84f90022104c21a519b925224941ea83d30f8e29d49c48a6505b24e2c19583690e6e1c9c8cd538ba7160b643a8832b063a0c6c029865704aa08229d4c8ad1c5649b29d3d2f509814e961f485b4a7470e841ba83d8a74316e42f8539f87560de41ec539986f24df28dac7c7273246d43a7539d8e3246ba9cdc3b10de21eea9ccc7c726fe0eb43a987b70f761cdc9cbc67123cd4e5610c915d06560b940175393844a00ba9c8c7b70f764dfc9c7c7530ed61da433886530c754e368f387b4a717159c1d0919ca47f1f3491051ad85b246b418e831b029e48fa9c4c189073a1d7c8d25387809e)))) (q (q (ReplayFast.packedGroup 6 0x376c15b82b30d3a2d6c63948fd8bd217943e98dae91830bbc01a81ed1046211441091570bd2179446082cb07961f4c6c248c18bce17942f58117023e075462980af022a016c03682111955176e2f485e50fa631321a2c28d051e300ca2e8c4a815727dc46082ef01560d1401a81ed1042455c2ed88fd0546312c5d88c29189123f646089f701560d14177803503da20848ab8823108a176c14888fc975f017c10b48fd8b4a17a42f2859711fa0b2c1e48c031bc651d43e948fd823e31941578d9c8bb701dc0ed829d053631ac6ce8bb104be23f43528bb10bce17a42f286f30cce176c23187031a32128c655813b0a3123f65d880770bce15b42f285631a2a23f406e812d025e11846618bf117e62eba47ec8fd198d345608b8129198f17ac2f380af022a016c35285e90bca1bcc33382171a32128c9f14c6b98d63672634c11f05950d1605589f711820bbc1a2829d053631a46ce40ad8bce17ac0564c6998d22ec46ca4c699836179c2f58c6b198e31a4056c0af0159331e2f385e5094604e428c4c698e0634ec63482151a3131ae35285e70bd230ee33c86f2868b02ac4fb82ef068a0a446258bb11892190c0f7882122ae30a661482a9187530a6335821700c20abc618434581560d12601c5e70bd21ac415486f3055e199c33885db0dfe31b467d8d1e8bb7346c67d8c6a868b179c2f48d991b3a1bfc35886f30ce23652055c9f7188e02ac14883450bb61bdc6018c288bb7176c37b8c28997f19246da45db8272176a601c5e70bca1bdc37c85db0a3611546e3434585220d142edc6fb0dee37021a2c2ef006a07b441487f110f20a441a284270bb6300c08b812f01021bdc02e8c6c9807179c2f285188bb711ec06e849d006a17942f581d1199632fc32483ee868b179c2f285db01ba146a055c2ef13ee311c6a488c1053a300c410882922ae44b443c87f1198e3634327804301560d1468a842d1b22128c2ed4d158bce17ac1f7847b0bb6345408b811f025231a4057811500b601b45d38d189a2b020437d80071a76308e34f826e8bb7179c2f28514868b01dc2f3856d0bca158c213845b0946146408b813b025e020402e8c5281573634021864f0d7202ac37d8345094603742f385eb1a76308c34f883904de31a404f9468868b179c2f285eb0df6145469d8c230d3e20e41378c69013e02b609594688157363421383f107de14842e085db1a661a7c41c826d04de001c05680ab174e1bec2468887110a0d146c48c6505623452663cc0300a2129c32d84071b9a1be46634c0385de07b460181ee998f196c02884a7080e34fc34f85e50bd62084896826f013e038c08b82cb07921bec0e98cc7287611246114dcd85de1be469f869f006a373489a81ec9b9b0bbc01a81ed10521fc437c8dcd1a7f34fc22486fb1a753736213805104de027c0038081192f045c0714c2d83a632e2601c64d0c86193c31e8031006a00fc6c684a7080e300c0fe8dcd287630b2601cc0308a2325a6a4c1db108e210c88d912d03e207b40f78003006a00fc31e86110c8619343248db5052209bc69b8c811a92129c2a293bc9b6b36d46e3547380c22e9aa35c21f24315196033802ea8c30b5c00788bea82b01841084db59852326c6ea8db50a8a5112946c7d31a9933ee030821699d750544104c3990422e968ab821096b7029c10a826f1a3e20ec324911b03dd27de46089f716b62e946808bb1053a2ea61c083870bd217945d44bb18ce2179c2f48bad8d4a1bca5d2cba505de51846754ba98fa634225d3c66d042d2d6e4608c3916b6329a5d2c38119d52d6e2f285eb16b6074409b826496bb1b1c31d4b5b99f6179c2b685e50bd6158c65381d101ba04ec09b8cf708c2302c2198ba9174e13745d249f7918230e41468cea93e7018494648c191820a1c1448c4693e306142df819c91fb179c2f289f309d227d2460d4650bca17ac460838103a52306623946528d6230447e81f7052e2d745ad82930b4e16942f285eb0ac627c406e81d5139a48fc0c285bf13ee1d5c9c491a513da0e541b749f18bce17945d689f10a3236425d6c13b025a31b43808c6896bb179c2f48bb113f204ec06e812d16ba2eb25adc5e70bd62d6c4f0813b01ba04b45ac8b5d89ba31a247ec8c128d651940fb85e70bca2ebc4fa813b01ba04b45d584df18d12306a3581f70bce17945ae88fd03124e841ce875f035a207c48388c1175e51be37187a6918306241ce81ad221a22ac460855509fe17da9d0c5e914c12e3e2bb93a091fb0a4c0fb85a70b4a17a447e946f172923f614981f70b4e16942f288fd28de2e4247ec11705260a5c0fb820103c6179c2d385a50bca15bc47e839506de2e3c4bb84eb065a0cc416d8225005e02bc06b851918d123f62f385a70b4a23f42af81af221a22aca39946f171d51ce2aa84eb0bed23f62f39473171e13aca3b8b930b7a1d5c47e85f4a8ef16942cb94758e661e72a39c5a70b4a51ba5aec29303ee169c2d285eb16ba2d54a37c2d906e12d762f581f70bca2d742f38b5b09d62b3c2f585e516ba061c2df880d0be951aea3580a705260a5ca32946d079251cc08b946ea8e75194a38c5e50bd60742a37d1410d3a3662a36c5e50bd6074aa35c2931a6551a6031811493e3179c2f289f513e613744f85467814e45068a082caa8cb30dc1498cb8a8c70bbca30c38728b9) (ReplayFast.packedGroup 6 0x305c10186750d2a1d0c1eb820103c616942b685e50ade17ac2b18225065a4bb416d89770616267c62182a11762074415f80fd026a00bc1f2845a988715b42b18c4308b60f9488980d7005d310e2f285eb027607424b2c0ab04562ea400283d9182e080c33a86950e860f5c1008563247e16942b7859700ce396c19692ed05b60c2c4cf80930d2a114409b813112ca0a84620d44d057d305e5d48005015608ac2b785971aea30c4605806707520cb41ec82db0e860c8402380991cb605a2605cc17049608fc6054c1799ce090460b4c2f88aa025a4cfc1e304f209dc144828b04520f942cb85a3096632346238da11b32267c6c64ba9800a30b24f6c06700c60af247ec277272500162f4838106f6001447e8ba913da2a925d4c5eb148127b61ce8a8892cb168c2cb80dd095a12cc22a91c491fb17942f581d302af0f2c65a400591fa259405582ef175208fc00289ed05620a941598d2f1b02310c6308d7d062a0a6441c8c871af220ec88d886e800b02ac11f815705de30c432682b1054a0acc1918d2f1aa231846be8707107220ec88d884f03ea001416a4ba991fa055c5d4496582ae17ac1c080ab0bca30bc4f682b1054a0acc1918d751882339c6828c5719be34041258315014e20e46058c7b107e00e43fd8c4908f650ec6538cf303aa120c4b24c4181560bbc01d823f1aa236046308d7d1a5e0c5441c8c871076052c61fd11b109e07d430982d4985f055c1c080ab05de179c2f28d7518620ac415282b3064630bc61f8c571a02338c6738cdf014e1c1c1258839181620ec41f884f0ff6200c89482d501f2001425c8c4919ee11ec22a8514987f00ec326823f03ea34bc6308d7d186720848968838986330c466d823f1a2130c611a822d19cd27b62b7832f061227b20abc38105de169c2d1856f03c608041438295060a0c4c1888293065e31ac0ab82b3044a02ec01783e50b2e158c8ed8c311baa1bdc6ef4c318b2e168c25985a7017615bc0ab8c311902350c61f8d37133f14c4243899e986331b46328c411866312c6338c3098db357c6e98c9b18da319e383814b10721e7e3cf82d498cb028c34e826f107620fc42787fb18ca00f42438c4898cb355c6498c1d8e0e052c16a48fd870e0e0447e4c1b8d3a09ba607c03b03e927e66558235196927b66c082351a4926064c0822d046e302a4c0cc0f0482336a4b2c13d19ed0d1608c805d00f902ae4fc8345015602f46638965053607dc101820103c616942d393ad0792362469980a31302045c08d812318ca306c4f0c063012526062d385a32282278434b898113d927e61a28cc713f20f4c65c49f9868a36a24c0c0fd017525964b28277198e0d1405589f907920bbc60e898118e530762f385eb19de517c411884523160b2c6338117024604540318c1c93030f2415582a5055a0f4c4c04c7387ae329c15582a5055a517c6298cab1a7e333a4fcc965068a331c1e480ab0516362415582a5055a26041e98ccb0dee333a4c0cde318e634a4a39915f231525de2cb856306160c348ed496584ee09e42d285a7068a331c9d680ab017a35244b289f9054525961ca8d4904f2079c2b785eb0ac625dc4b28d9092ef25dc1ca8d4904f2079c2f4856f0ac60e744c08d9092ef331c1ca83450b4a169c9d68d4904f2079c2b7856312ee3646196833105ba089c31d86590ca21d424fcc1e70402080c4f6c3950ade17ac4fc8d9112ca27b26c8c3950bd215bc1ce898113d927e61ca856f12ee27b619682db05ba08a24f0c5e90bd627844fc839d13d935261ca8277068a331c0fb83d71b2235226cac47b0a2936462f385eb054e096c09894689a9302ac1a281f7017a0a8c10c8d489a9b109c28a4d4984ba2ec41604d3fa25e51ca69dc21904b5347e10e825c9a374f040634d198ff6031a68ac2770175331e1a28c2d8bca17ac6164cbf8b724e224fbc39d17450d162b789f7068a0c141968c6b8ade0ac41974c4d906220224fbc9f706892e4e383884f05a927de1c3837b070202ac05e85a70b46078c10081f7050e0c1418880bb13ee15bc2d381570bd217ac6268b93159e2b9c57a8af303120e5c3af85bd234931362f2856f12fa31325c9c56f0b4e055c2f58b9312ca31360178225065d2e4e2b78b93072a0cb25c9c1850b7e4e848d292570eae2e4a4fbc5e90bca17ac5d08b5717462e7c5c68ae90bb7172c3ae9254868b2ea44fb80ab03d60e1c1c080bd053e0d142ed4c0380be2e9a4fbc2ef0156517c1c3838113ee20848ab86b90bd21794a2e8c030fa6378a617c5e50bd630ba624c5e50bd6032c617c117023607546294c29904244b45adc69d28a10b4e1a082d293ef0bbc055945f03d60e1c1c080bd068a176c14f882122ae51746018dd28bb70a3c614434585de02aca2f88290ff62084896803b03d60e1c1c080bd0bd217942f5826701460a7ca31826f0d2e0d1408b81d50fa6335a1a2c5e70bd21794065847b0fa61b4430f86f31bc502ae4fb80ab07020e1c1a285db05320a345ad8c298bd217949464b5b85de30a4410912d0bd217945ad80ad0fa630ba5adcb5b0bd217943e98c729853076c0f881ed03de00fc321864d197d2d6e17782150bce17a446088390d2e1a746e98c3b1a3d2306053826e868b0bbc4fb803503da20848ab80ab070e0e042f485e5068a176c14c88c111fa51743e98de31a9a)) (q (ReplayFast.packedGroup 6 0x9d414f54ad872e0f0c7c654ab87360ed47d05309818a4c249e954a984ea5012a08c3b9282112f623384bca94f0ee49a754a58cb6100aa51c8310ff152862c185070c09526e89b949b080d22562708894a93f1b749a744bd89c212f2247d48f091d27fe1f389fea93b45a4322549b8cb60a72a4cc2191bc5525e2be93fb229552563fb87eca9270f0c3de54918d7e1dda081c50b0205523e1f58711197552361e187ba979b1d5c3ae8bcca917119c4ac47d988c6017c3ec4ddb8432376aa44cba50fd5521e2628514a90b013c94654839fce40ec17b8f1a90c7218c8d753d18c3e4f42655c6370c660fa4655532f80ae4cba9a9c405080644dc0259352a9030fb4548547fa862100aa3ec053041551ee0fb8320a5830544176514b8afa452c9608c4aa79b188c9e654798d560a12a3bc1e303ce0a6a114c1e905ca08a2a3ac4530a3951b6166834ea8d3516c32d85b50ee21b4295ac4492569518e112833286db05441b6545d82a20cb2a2dc65b0d521b42a16c65d04155046378934ea7ff1aac36853d18c521b429e1c56706594f0620e808b08bd4ef607884bca76321741a553ad958e0fb455753a18f924e029c9c2970dad4e3e10c935f86560cc40bd82eca0fb08941985079a0f21be483e535980a2444a192c3250ae54d2610c82b8a683188c31886d09b73178c6dc5331883a1182972c0b301c94b3635c82a0a5730884131528d8cc2082a92ac42109ad493e13a82bea47f0ea484651938cd222ea8c2c27505750446088802ea25f39448d75105a69a2a3a87dc201054542f61d483d691fb0b0447e82bea17707dc3484c538832314a840cc5321b541ce32c9071a89a4f0c3685067a3b615fc95c504983c60c622a3c57f0a8d41062b38c489fef0b1416489b29e0f3c1c3be4e219c423e127f1ce4f1f293c1e2c593489cb71afc3224e4fa156180c84d4e21a102180c8394de3876a4a826efc21921b609dc15c4ddb83ee096a6eac2850c4208326e9c3e70a4e15ca080c0d301b200ba03ac101044a01d26e6c1e903ca0cba6e3c52905da0cba6e0c531215d01d620e8074943313dc27984df1431256629085c1110502164ac895b005d020e0418001010936e60c4935e9b6b0eec9f84daf8212368628492e49b3b05fc1e081c29b23042437884d49b1b142c30385650ace13442d881bc9b1317049d84d7da20a41c26bcc5c727a1239e38c88e697e713a45f94d7587020f626afc2f52309355e12094569a930c04a2d446d87c611b26a1c18521f5332e1c18cca980f197c6034d378b9e3f8a074c0b301d134ce2c2935883e305fc92741db83b607c245cc03d117122d60f488b49a5f15dc2dc92cc989715f46254d2985c24792692c2cd069e099c1508305053d344637194110f4d24960af89249a031d5c1cd91a4990f0d2c430885f103a24046434cf789aa134c21093fe909b149442644cb89c6103c25d40b98b6a02e42654cf380d211042124cef88ce171c7274cdfa4c2164c47a4cdb831e17ac3b385d70b69268623389a099a71d7ca1f4ccfa10a0f2c8304ccb8f9a1ccc3cb4cc787460f5a4c2c9870d7e261265dc57d0b9a473a65ac3e907ce142c08484d0995f1f442c285cf0c1132ae3b985b4994f42ec37b90bc99373bfc79182f11e0d324e2d9879a991b50bc7104c87831232061ce8c7b8f4a31de2af81aa86c30d842da4c73873a4d02636c5bb09ba119c9db8b8e901b16e44068b8e98d716042a44c6782fe0cc2632d04920ce0bc47fb4c6186f6315e0fb831a98a703fc23b84d0989b513436886a70f69312e2e68548989308641da8330980f15142044a0986f609d4101829a8f031a2499846ad8ce21ab431d47798b0a1f149ac87bb271e1eda322c7790b161e02205c0510cb6102a31ec219065d158e35b863a800b00142b791f688c7077423142cf859e0b5a0ffc0670125055e2dd9388800b00141e48c2c815b013c82040058c8a055c1e482ef0b2e158c0ff8005060a0c2418391db28da32ec1918c77194e32ac01f863d03e620848ab821100be018460380ad18a518f631e864f0c9a19246dc8dd500a2102a002c1ff000a15bc197821914a107fe0ab83c9000a16942d185970ac608ac5048311062a0c1c026870f071e30c46058d7503ca0894113942d08a211548e78169004a00b40ff86c3095528261158157079200142f285eb071e074c50480050ac61ccc3a8831f186f195c0278208941319141828cbb194e32d41178323195519162f48645073627e61cb8a968c8b17a42f58a3f0732293a0abc64502ae28246298c371976312415889f898930aac15b82b1195e333c655869f0cda5144623cc4d1075055e504815684db1a7c1364c438e0e0b5a60bc24314a1303e3f7883a97630c4c3a84ba98cae2ea2322ca090c892ea612c8049041128261e4946c940f1fc441449fd8ffe03e24cfc3070659191666b80ed133e051409f83c91972278c3c68cd30f1e332c3228775186e0bbc2f385a30bca165c2b1875108aa145425994450a5a152c390831111ca329c4138c0e93c717a42f287d2933f30dc65c811b000a17a42f285eb13c628244e78a05030a0e6c2df9257234a27f43ab837d140d25de61d82b892cb09dc01740059752158c60b80050ea20c342b79192800b2ea41d4856f000a0cc2055c4670eae50fa002c965015608ac5d4800507b2) (q (ReplayFast.packedGroup 6 0x119c26e86bf276e17d2ac9d5932b292ebe8ab884b175e186416a542d8c8210c404187f307dd0816a1682a1040956de8779270ab6b23e48e68b8eab670124ad8c657041556be295852502dd56b61d783deab571bec37c90bea8fb0c5ca3e55a980ba00cc08c8080ab4f13ac97a55a5a43247e2825c23510113fe68258ff905e241a2661ccc1198616d2ad1c8ab10ba46fc1a555a1911e468425f54fd8b9638ac8b4927129fa46baacfc80b11de49c495994fd82b253f2aced0d11ca24aca9c8c3ad0f8e16049c8558d98d61cf26eac305050e0d5cac682ed004a3752acdc24328a9566605080caab2f019c12980989fd73fac11c8fc2ab2b3d2c1268f549e033c0417d8fecab27090c11f8f82ab231f5c9b1558f86fe4f9aa11c37707ad13d62dd84f50be912ee46a88dd111e47342fa85f70b12154c25d53c98bbe16ec9a253ad8baa1d843ca52eba75a2ae2905cf4521060bf48054d8d829e059a3d5c5250a521cf225fc4c1097e156c97541bd820e36340e4859b0b3e13442b881bc898713ac99288ab28464f220d7c1af035a15742af85910b26130c90587aaab1b005c00a8357050e0a1431882ec91db191c24388ecab1710c41f75589822e283427e8bdaab0f16143e28608ab0b15e447a51498aaa4522ac1c5bf0be556060738e80aaff06241cb81acaad30e6cab4557d8ec21efc37887b4aaf7479ca5f55798d1a1a1c8f350d983121d7c86c85f6aad346848869568a64b223c8869324a79317d42fb858927914bd62de85f4a57f4afc45592f4a8c319543a650ff8e6a160487f4d8d83923632a2dc49728b536262bc8d88a72b0ed49ca533589da4cd20f0c1e128c123b601e88ec9a0316f4680540182f2500243ec57910f955de343874aaaeb156c3d5557388e21ada897c5bd225e52d2ab8c73123b1559e2c09566aadf0c34ab6c70b0e794c6e206855b2636135aab3c7cd0e621d3aa71c5bd2a5d32060c491a1221a1d7c64053bd87361b8c3d452f581e213acab385f70b1a16242a981ad25ea4ef29e4c5572791508e2c685f4a79303c4a7184bea5ef1edc1ca80f109d6508c2ab855325ee16449e4556b89d64afaab4c1ad035e164c2ac556789d617d495f88aaaa731a1c9ddc41b08b131de37784d68f5344348d087a70f52164c63b48e18dba54e2436c39b10d221b447091a1239a4eec2ac5565854250b414d411d823a17d2ab1c6e3173555863c08264aabf1a1c3a9555d86a20cc2aadc6590e79556635c93e68ee31dbc3b895578f021d42aaac3e907ca12ca114c2e70451554e3ab877c9cd3048c73455518de254e2aa7d223158955363d4855b1a21552e14080baa4ab11bc92a4bd989f22f62aa4c5050285551e2c091dea57f223c88680f1035e06b42ae92bea56f1c4c38b92b6aa8b0f0ca8294be9b2314246c84c538a12314aaa1c3b527ee09d49cf82a1269250b2aa0c47301754e9629393a4aa7f446ca2a4a0d89f213fc506553d896612bc237851aaa7716f45db504983d24122a9cc1092a6f1414a9ac46f09a554ce367879ca63f12bc2588545263d54c63ae85bd296a54be728877ca427179c909532b911e44342c9858f265554b62008548aa5703c4993411180a6096a086c10d02211f7e15c82bf044e1f7a992c0f1264953861f594e0a64b4c94a94c55d0981549e0fc825aa8471ed43db86dd072a508c0d6858d0b2217c499684bea847206c88688931156508a5ecc4e917b1549620f8572a63b1b8c98e92a2aa4719fc38255218dc62c928cbc3b5232d547e00c802b02cd51ee1c3947aaa3b50248f251ad86fa46b2a5cc0912971546e8ed854f0afe44da5ebc4f909e62f5aa8cc65b2225545e7ae822d1ec9545601a864903e5540e8c895030799544e029816eaa230dfc9ee4c0780aa301aa87c4f90bed457e8af8210aa1b103ca2188ab111e4ca2a85c6dd249f0ed49274b1f872e0e6c58f54c98bae037436794c8aa134bb4361879ca9035204546550784ea0ae28d1d1a321a154160f481e50665540e4358e2b2459494e9299328aa03205c1e64f9f8f1a3e7aa7fc73b23f1530e16c94c2a9fb1c448fc54fb82ba4adaa7cc6fb1f0153de1da8f8ca9eb08dc60154638302518aa79d10d22b553c68ec8a8ca9df0b145104d918832364203ac089030201d2a76c1e903ce0da2a75d431222552e628794b8a42b1cec90a54e98b3a1eda3dcc3bd0f71539e32d8659239d53960488ddaa9c7225c40f81a8a9c31ae425554dfa4121df2a6ed4bd1bb602346ef54db81da0512a6cc4010959535e28783f5095945560379154a9ab018c0174b49806a07ca59bcb49166e0fb45a054d3858a297aa68c49d2685533e0238168a99b144436d50e58b364392a65c189190d1f960a587e4a9530deca54472d8e5a1c3a430c8a110c1532623785050961531e32181f4a93b52744564923924646ba309c2d70c2607d23f2c7e510a531ce0c48c72a98b288c0fb8a20a9870ed4a47c37b27b91dde244948f0eed530635f85cb018a13dc0d08f079022205444588fb1e0d4cfe26d933ea97f46eca4954bd84320f0c198530788ce4c1c24549ff87ea15fc4ff808908b552ee2e191aea97303740a454b78a06181a1ffc3ff197552d62de85f2954f52d427684fd154d52d64de84e5138152ce1e4838d1f354a662e39298a96348240d0535d81e2119c9ae81a0a95f) (ReplayFast.packedGroup 6 0x55329e2c7d107bd3dce07692169e2f3c5c7b95367873606ba885c4df0d7e1d5caa986e3254623ba740d3c51af106be37184bf01e206ba580ca691602299c74085d122164a0e16489b49d0349d45358a230b921b5c53986bf1d02144c9418a752aa623bcac08a3b037a05fc53684df26cd56063d486fb1f4d4a0e3e293d69d03288c53580e71d0226d2580cb0114d1480e3e895ac9603560493a8afb0b06480c58092750fa21b5c94155818b06480c93a8a7314d65ae44da86d70d7e5602b5cc7d127ad331e1ba8cc6a55b05fc95656b7881e1b8c07893a726ed5ad61e287baa77f505c9df5581822e56028a5c0192a3e452a46fc1852422237c0d556b3a1de4f4ab58c4550a390dae1b58372ad5f0ea41ef5011ad5e40441168fe8ad5f08fc11a8fc6ad5b0a0c1b953cd8e6220da893c763224e4f32980c0472601433e05790ceab1700dcac556ab8b021d4ab54c5872af21d4ab53c243202538a611d8e28ad4b143c25853978f764e5c3db56a3899a0712b50c8f30e955a7e95a874aa74b00a4016819527495a760e59198ad37071c0f856998b924d72b4bc6510da55a5617a95d8ad27127495a56918caa4c62b47c7eb00f91c863ba872093f701044fd4baf82962eba621c14b18855a3629888db11715a2e0259368ad13109c04a568786b60c1438682ecad0b0c4c9df5591844a5642b41c71128115a060e49670acff042c469567d8ff6032ab3dd11f0a9959e60e491988f530e6c3d444bf903e241c40d889301e21b8c25f4559920220643af855922b5568e0c395a2a697161c9a556778c9e0fc4375c6eb03b559d61cc83c11f41226644c8d88ace707c42d9930aace304146ce566fa59615ca273c40f09ce1302b36c75f0f4d21b64368b8eacd71bdc37f8dc8acd31d8c97656678bae1b3cafd56658baa14942a58731262a1e5402a84a526d1226644c888f267d22360e69656902322343be448f9022205444588fb0efa19142c7848eaab302f4aac5663831e16d2b30c5810e724dfa919c5d12465597e3e890e2acbb1ce4aa3565b87020f5a00ec045012a007407156598396480a44ac5c9018a225297ec7c525f9595e3e885850c11595690c91daaca706146805209a41249a2b28c80b1c56468445687a50aaa17cab27c83b10b20ceab26c18507360684405910d23424d942af92c8ac1f52c45db535d830a0314270935ca347468cb07564b8e2254ea357c6e90a2d11e63578478ac9319543a5527d8b0e49f24ffc0db0b62167c287882529ae053c6c680d513fe486206dc5b10b3e143c1fc80db09594cee2eb86cf2675591e24e941ca8fb1984a3e54e9a9d2561ab22c1e903ca0caaac5c6412b15590e0c7876d077e0dbaae6c00b000e0b5430c8216a21f19b434f95cc917b455c896910f0c2e22f276ecedd1daa10c46ff4df1806e37c2b20c3bf244558fe32886d0ac7b174c1fa84aaac7716143065639878e044c3de85af0b66135c2b881c4a27b0bd489e56378fa620dab1ac29b14cd58ce1e49567082558c63888836ac5f0bc482c562d8d3a587c0519458ac5744e413756298a520bb2b13d123019d589634e945910dd2d263268b48a4f707940f382bca3230e6c0c28757232237ce2af8df29cdb03147365195a4821134834c58108113f168ca86948477091411d8fc49e3741a478d503ba0760bd417f8fd8a0773f9c17c903aa0d349ec83454f3830a498491e855729e6202a91ec5c52479588e31d91010e4e0b84387513d867644f4aec562186ae0bb2b0fc64928a94a8e44791a12546156c3d154b78b9e52dab0ec73d0ea1586e3e69398ac331f449b6561786ea1f449be561587620f62a10c5850fa24882728ce512841584e35c8d24990f1d7c0c4839d190d1ad63ae86b4ac07063cb01561187363e32b07c39907995836455910d03120e5c8ad81732b45582e9598159059a1c4418f560983ee1e0412e56078d121d4ab02d2d90c75580e1dd90e8ac030a84188829eabff0f0c3bc51b9856a485a431c75d10c521b6ad088aa902f21a44368817234215548dc50d9a1b2320445555fd8ad614ac2d481c5095612c4028810aabf71d9c1bf879aabf31f8c41f55f78b9a445c8a555f58ca21d32af9c2030d9a0a7caf8c0d701be00baaf7c17f2bd94f2626e9421279222aaaf6c1bf11660712af5d4ed0eda0dbc8ae87daa36346c47c642cf8c22186c16781f48ac7149c29485a90b56158a7ccceed1f320c047bd55e9aaf21ef2af3c6550811230634e88c0abcb120421683ee90ef14c44fd88770e393da67c683411ed1184e41d911b109e184a9acc65526b1578e34e82729a7f34fc0f955e18dee3ef2aefc01d002a025aaeec28b1751576e0a58160abb31c1c16a55d78c9a0c0c01f81f2940f00dc5038080abab029c41c95d381f2200c41f55d1802a09dc10455cf845e07caae6c217000e09baae5d41d2836116aae4c17f0f7a16cc0e255c78a26160c30255c58d7e172c3ab916b23d62242983c5c923f232ec0ac83eb260e066a0dec50b0379570e1498c368e3f14c4383871e9e333c6417e82f720853c6679282f11e3157067268431212d4c7626f931cab7f053c0ca54238746508aadec8ab2b771b8cad04b3d8b7216ec2df8b3ca59f061496785f496bf2d7c35f8b58940f281c0ed4bf98b92172c5fc55b99c5622b42fa5595a2ea082c32b845ea76f))))) (q (q (q (ReplayFast.packedGroup 6 0xf2499380ed249e104a77cc01b12b600b49d081690bda4dec04289450c6618b49e384d90bea1bcc455891b12aa1b8c9de8ef9129224fc0af8cc7125d4f1e4ad89450c6618b437984e91f524e963718954a6f74a4448f495ba522247c1cf87bf0bda02143b68945077a529c9d08951274a256cb7890ef26f54e964a890d1115a38ac2f6808526f6246a9d0c3e5003600b42c085d3239e5ba49ae537b830a0f943198625242206840ac80bd26ba4dec16c94c325421b4c15495550b3e0dca9bdc9490aee337c497535d8ba631aa9aacd791a0223e42a891cd283d4bdeb3982b503853a060ac87111fd915262ea83e5003600b47408548a54b13849aa4fed8b9649c440a88fb235d3a0674091ce9dff0f9400d802d189632ec740c73b02cd34063ae85df08ce3a02305c1c90c15332e0788eda932f02f49364921839253322e1c3c52b91139e680893f0b863bfc66589971fda24843e393c70dba045c00d8023012a251427589511282146c05a9413023e22ac44784e69243332c3e38eff26960b1c4905251a7b21eec2d9937a9c630ad40e249979996170c6808e310f86265a718cccb1dfe34044a292a50dba1efc3b087c325ee49444b64ccba74a38c49ae93a112a2250c66586cf125155d61c187cd274f0eac1ec53a59fda25542de9389123e3fb42de894512aa4d74718875f1236061cb788929115622b442e8e2b22d20eac0bf81a10efa0cb405e9612a7433fb44a28955244316ec2338cd2a0772514319862d0dc61bcc28c90c49fdb170c4a64f0181e21d7c7f64e31928a170c77f89551e0238c27f6c4ed24413c064a684eb125e246c340925712923fb448f4e318b8625344a889451dfe13ac1f29315125e25242dc891b030e057c7184effa076255448d935d1dfe0cfc31b802d27420bb478053a1a6ba1f1c2e1890b1dfe0eb41ef87c30bd20cfc319802907b20e0414293a527421c444a689492b3a25429d2d349297a0864098922906560c3412d53a18a4e0f9c316862524523f143a64eff8f8e006c0168eff10a2059a780c7c70c6e18941d687c32dc60cb277fc7c707ca16042a4859d2701326e64d8eff05ea0be4780535d9a0224fa81dcd01127e242cb70891f0b86253492b891a9ff31f1c9e34dd7a0763fe2655c2fd1edd0216042895f0b9617144d340858b7a02122e1c5c30b0a5b7448f4911839247ba2e1cd01128a24442e1893f1bfa17441f29315034e179419f81cd274a1d543b084670312177c4a4890b12aa256440c8c728b8724fcb758cab1292242c4a8891b0b864d72655d6eb0fa2073444693d70b3a4e844a88949128225543718cee9223069c680833f0052008c4888dd7022e04544a1893f0b9e16142f286330c6e149c01680290c5a18943e890e3032a5bac65583ad23fa1d4c39e86951aea086414282b89baf250c0d385850bca0cfc293802d0052173c6eb96ed121d375e2e78993acae073448549119a0237f496b8dd7122214444854911932607344884dd7928a375c4a15221903e241c40d88930dc60e74aba84c09baf1f2c87180f125ae13642e881a70bca0cfc4a0840f274a1d844aa86e3274e31ca680c3e52dde247c0c48d010b0a375c4a893150f965b944a4922102e624bc8ad88191c5648f448d4dd79a025bbc48f89450eea16142f2833f0a4e00b40148dd71286173c164890b2ddb14440ca96ed0c09375e3ba86330c4a11ec23385c70da2442c6bc86bf12aa23bc3e28dd71b715bd63ae85cb24da49c43be803901465bce065913918353406680894caddf3404b73894caddb1f1465551f3873251ba680d1f3128a247c0c496ed0eba16f468089552dde5bc627485f4addf0f0cb0656eda3e6247c1cb89512dda436492c8954a3e725148f996ef25862542b77c5eb0eba16f40bf96dd1ba615d42c3894912825bbc20784e3115a22bc715916910fe1deca5e89210d06246c21a853101395bbe2748b8ea3e75bbc4aa891b030e0e643ae817f2dba15d48f994b4addf5bbc4a840858b7e16e404256ef928a0f9498a895512920e64b768b8f11564684a3756ed89d2251296ad2d51f6951be3af946e934f0f944d349ab83a63bf24d3c9ab262a269a042c3e5003600b40148023010a4c544b056eb87ca006c0168c4b19765ba639c8166adcf1614b6e4dd38b02374a7f6c5812db9326e77f8c9b05e60bdc7f656e58bca16146e955b384b256cab71c73d24515b860e39670adbf1f1cb0a56dd8bd605fc6e956db8af24982b6cc5ab0b4a15ca649c59f19255b5e2ea91ceadab173c30256d386f20ddc36b56d18276039ab67c5d10c0900063fd88030196000407b4b4985fe2d22b66c5850f8a1d2a677c40f07da33baab7c6612add56d6385935ea73b0aac1ec46818b7a56d49ce4411881e10443404deb823637aab65d1cd25e948dea5a8555259122fe922923683bb077433688bead93012404c56c78bae484ab62c6e325455b0e27486e310d95b0643e8a72ad7f1f2c2c29220ac67444488b809290fb58cc92596bf136a288c3e592d70b0a48849a584d90a22142c53193cd0ea629a45358a6d14de19fc207887cad7f58cc92581171bfa4ab40e75633ac6637f2b34c72b2cd15af63af94caad77214420956b9a4325972b54c3ad0f8e5aa43db56b38f8e1eeaad6d6b309e956062f9855722b54d9e2769366aa9b468444786e309da) (ReplayFast.packedGroup 6 0x19b40308d45056e316a187c5250a56011c187816ea03b149429594ce9fd740747f5503b841e15ac198501d8c9a190c6a38d3d20271d0c6a54febab9e00c401f8feb18fd400e02285270a5602bca6a4feb8a4a14ac0b44fc9906a1fc403e4fc385fe58ba7dec6590f5536ce2428db29e5b35241a88c9a9e3715e49064d499e36352478182ff1e593ec6a9e851c9807121c4b548a98422450c45443638d3e300c8a1826e86c30d8c1b04f9d806604940404f4f8fa61d0c3ce4ef982a205a276cc42b12d517dea7185f69daf3d3c1e58f4a9ceb100c9ad96489ce70f2c7ce48178736205a738c03728591c7e17d871e9cdb16fc9674e3f872e43624b5c04312d50d1601983449c7b172caa94e2d808659da713c57d2bed382632395e49be3192436049918a5626421f9c64f07e5371e145917c9a231f2c9194b49848a2d22621c2fb1885332e3529696996b01dc6f84cab825e591a4fdc64b13f52fe60249596935b16fc5fc49a58786518a4d1ccb5004502b614b80ac9343174c87f499da986550a4cdc5d72a1123f693d88fc9333175498f499389da54aa4c8c56b1b8d263e2bd950e931b174ca6b49878b9a525a4c2c31122c105b60a8830702d90fce02183f292ff187c31586892d561cf247bcf8b046a3d92445c5c9111616442c794df27a5222e2e480c5091a4c24445859311ee1df2374c6e90d6d25d68e6921a92e343544b7c227066125b602293508edf1dbc999496b8c9e4fa40ed495b80a2102c25393fd26d125663248e8692af0c241ac8155224125162e9952c9283250411682392005250680e82431f8d249e4938941049a092c7164941924e389c1279012924f08d411b82391c792446488822d046a3faa488c911047e5a9a488cfc3049a3f22483d0511e6e0bcc83a48f59c7e38241798e36918f39cc73a82f51ce12266324945691233ec443bc6f70df23eba40dc4b10a360fe425947599062084217bc2f719551896743860f19f5154e213842489cf0e9408393f0891735e4b7a44898de258e20cec0a101ea453a0cbc57711e9030e2e280c302ba0672042c7cf26f900a699f88911112172423385df07da22644ac81970915008e244891f09ce3be401180290aa6266a014cef9074e2554011cef9010a008c01485cd0ba218dc31291fd124e1cf2319c1cd27ad008e011802989ce24fa011c91b010a264c00d80850fa2161430284d900461224014888d022a2514078863301c639b44a14633928a061404290e312825adc0b996e489cf139c49b86330aa62552319c94526ce242c4a2839b010a5b940b9863307364d9448d46338dc616141f283e907ce206c40f8893120e4f6c3d3855b0eae344426c84df09ca4b5c4d1899d23de173ca1b845a8c5b13b40d74553a3d202120d6c185035913ae0e98f94897f13b425f44bb8f8a0f1ca744489adce0216042894c882b171c88540f38b0a2442042c4e7126e13ac94880851286139c49b808509d618b44a2891f074e4894a5386dd0c66045c49f86bf09ba12ec38284670b7617d44568889091219049db803d1156223c99484150aa64f7c07991691c5654342ef82c50d0a231c3fb8873018e0fc40c2895924c248b4322875910ed18cea5386dd077a0e9c26e85bb133217d4455888f14e64f7c13a80ed26920b144bf462d8c6618b43798945123e139c4ab895b09ba16ec2fa88ab12d64ef44aa496b89ba16ec2fa88ab111e4f7c076898b249e299a4add3a51289255e319862d0de625544a284dd0b76139c05586e312ae17d445595a101da2644927898692af17b44a284dd07ca0f9c3e684bb1f7a42dc862813d027614547578587090e548c22f489580ee19fc92344eb810a22544a2890b12b625b44ab895b0bda14640118029022a251448584eb0c6618b476d87bf0de63b643718975134a0754952495792b617b428c8023005204544a2890b09d6139c31986250da225ac4ab896d1dae13ac4b792bf09860e54a4f496f92de1afc4b8496d81e20b244b649578c4a18cc36885ed0a3225142758957131e1f4c943495b8bda14640118029022a251448584eb09ce18cc316895b12d60e9c379898501e225bc4ba80ab12e1261631286330da213ac76b924f130925ae31286330da226344c8896b01e21afc76b495b8bda14640118029022a251448584eb09ce1f344ad8ccb12d5256e3e685ed0a32008c0148115128a242c27583a712b603c481d897492b713ac76d4895810a251444a8ef9031e256c4d089ad1d671d9c0c783a506f2487a4d6c9ad1346119c2dd943f0eaa4f545394db583b236d24d0ceb31df1263e4d687d32075256e77c88952c8225424abc7d32076269244ac94509ce242c44a85bd09d617d4455888f128a5b7490b858701da250c4d08940912b16f44c6895b115a38ac444916912ae0f94062889527a6066c2c981590ef61c442989131131d3ace2f68cdb83b24662055c5bb0155021666d80851215336e77c83e90a4e4e8448d89490aee3acc66d895119be467c4974eb3928a13ac9d08949171e22ac886801b005a05a448d8ef9010a17b40148023022a247c0e880f12ad60614759839526ee057c0b9919d125d3be6273893692b713ac1f295a712b502162738085126d256e5c78991262a263a042d37b0bda4a444ad8085128a18cc31693a11df2074cb7888ab221a223c27486f312aa)) (q (ReplayFast.packedGroup 6 0x8ac32583e103c614a429381dd0ce218ec34b88e318fa45b468948e380be51443acc759107522e605e859907d616a42598525184e121c5dd8531180245b460c43118e42192c1f081e30a4a058445c81f7223a077612a822b0016028c0ee8311193a30041b18c7c83bb0954115800b0146366c34f8c231082238c6008c0d061607743838c1291c7028c1b18d1291731c8445c88e31ad61c8445c88e318220c2c6444c118e42078c0b0800b1172238c6088c19024600f405182ef1b36354c61183630e0e20ec689884f0fde19d489491c5084e0202608c24b1831238e1888295190a30041258a509173149429888b9052a29ba45cc5251ad630641258a5a8e43192c00580a305de078c12c8c111172058461e853118b611ec2418d9b1b1e308c22a91c510764f44471872098b7028c8b88871225a308c6cd4c3d9172304432583e1187a120c12c800b0146077c62d869f184620ec6448d8f061611546a991c50e0e199c45d4c7f856202ea62dc1e302c2366a61ec8b91822096401e800b0146078c0b0864b07c2195c0ef8c891b360c2c34f8d5304de1c1c41d887511760fbc3338c03884e1a5245ccc11001615ac45c8c890616300a45ccd970a62028c45c8871182f44b460d4c1197520c1414a856b18070cbc32b81e30ad619d42b188db85660cb2106d17110e2236c8968c1b1aed002e292800b19ba34c41068c03175256cca228293052a0c4c18883051a6a30f46a08d471a5a31fcb468d2a9807002c66e8d3120260c5629485250ac21984189873d0f1a1d4a106cd2d182234c40058cdd182e31fc1068d3d18b632ac61e804f0526300c18a968514f60c046a34cab98b6083469e800b19ba34c465592a9052a43fa655cc110246316c1068d3d001633746988c1718fe158412585691a6a117c7388431090e29ec6a083011f7a351a62dc20d001633746988baf8ac22ec2106cc11001633746988c1718fe092c0f185a90a52149c29285990cae083461e8baf04aa19d452d863b18b60c4c6a385311a6a4cbc899911f08921b1c2584c5b987a34c40058cdd0b5216648769175052a34d42598d41090e296260bc5250a56014c188816e975f342c02f80330246092c698807d0fd6305c62d8d2b05e62eba62dc5290a5615acaae82ec982f092c698800b19ba0bbc1828baf1a5508360058cdd0cae34c42b5804f0526570c1068255060a0cba601c5250ad2158422f8461093a4cba472c5250a56544a403c42722651c7633087508dcb012ca8c41618ce2058218ac5250629002e0058d2c861f14c42438bba84e3017c108400b801634c20b0c5290a4e19449c1400b995a002c0b081371fd6342c0228067047e149418782711a7a095ca228a51012e34d414c845512d635042408d3884e309c43818d38861f3fac6858067008a04dc213809704ae34f460b8d35085634e4138c30f21fd058600585251822058469e8271062b109c21884331a6a534469c4271806a09c411f81ed10521fc47f58d0b0df207cc6a282b518b505866088035047e09c47f58d0b03da20a443c87f102c207cc62d903b0a4e14ac0f2806d015e00bc0268c7f0cea0c3c6a0864919560ad469a856307e2194c2988d4683e7017408f808082c3304401a8271047e07b441487f11fd6342c0f981e5216e34d42168d3902c2047c62d82b51a8a0c3c37b8d40861f0a6425196d082c310b469c813b0a4e1494295807d138626d402e83ed0702316c4df81cf01be042a005c23f04e23fac6858525187a00ec0f688290ff61fc418786e51822048c6018427001634d432a840308f6032c003807c801700ec13881ed10521fc43fd882711ca201c410884b03e6193c005807d000e002406583ed02c1002e63f8315060e351c69587070e3a0fb4065800b2bb1300e09180828dcb19d461e81eb0a4a095ca228a511a6a0a7c3288695084e11544b584831a710c3e61e803b04e208fc0f688290fe221e43fd8feb1a1607942d485991a7a352c1ea8c03203a31fc1878d3522c245f48b8896b1a8e10ac3c68d39027a180c0ea81bb096643620ddc6030b5616a429485270ad2196428d87d30dca135c0dd87bca2fb11ec2418d39027a43628b0cd351a7a00ec0f6882910f2109c37c896b13f6351423d84871a8e35048a7c7930cb25132187cfeb1a16019c0f285ad0b52149c295804b005e0c3c05d4c1780961494204865b21fd300e69e8c3d007607ac2928c1104ca048c60b807d01060a7c00384270862032c69a847b29490c3e37c82b51a8907ce6018c11061e31fc01f82710a4a08fc8a794451a6a193c8bb81f2a29f15843a88d3d1f7a43fe37f8d40a1b3180c28e4c03861e31fc1388feb1a16079429485270a4a09145298a811806351caeb8531105234d43f890130cea195485b863b21b230f4091808314c6109c3639352a1b307ac14f8a62a16f149402895e72d26109c81dcd390252020a809c5610ea1300e138830f18fe0914529803f1fd6342c0f58fbd1a82545441487f11806316c02e811f00f9300e03b81e50b5616a415a86b70a52149cab0430f8a4a05aa138c2ef05fa0bfc1788d3118fe351c69590131a7a091c81d8c3d0a5609c41878d351806304281dc04d2b5d300e7de8d41202634f42188c029f7b1e4c7de4feb841e40ec7f582ef05e2264469883511a553fae7f5882122ae40ec11788090422) (q (ReplayFast.packedGroup 6 0x99c05181bb19c20cdc41487fb0a4a15a42b08215059e356409380cb08f612146ae9519294a0064025816108c10cde17787211a9d0b3e10a8cb104ce028c0dd82ef059e0cdc352865b289a0e1c36a433799c258946ae42d3982e2082167cce10072028c13380bd08f6126c14f8d5d10de359c41483d50ff6299c16480ca842b32c413380a30376338401c82ef1aaa193c0fa88290ff621e43f882151ac6353c11f82cf12d6032c2138117024e046c6ac8c5d0992146c168c6031acd0b3e23d8487229e357210accb10a4a14c48b880c50906270c6ac813d026a304c62e8241068906ee2b083131a9e358c0dd8d5503bb07743a841bb80721494997913308f6109c0dd80cb0ff21fbc10a8c130496020a10ac525288a112c6ad87031ab106ee09381231ab2112c6094199801e028c0cc821503760c146b08d0d059e353a0ddc00f1aa608540cc830d0146099c2928d131b36367c6b5823503760d8c6c98c1903ba51146c542158332028c177821519fe339466c82cf984608d43368c46842b00ec10a88210e420b440f642158146455c8968c231af6348411f94510c2e20220ccc00f01460bbc0cc8c8919063274642830518460b4c63c4199801e066405182ef042a0b3c1a383091bba35fc19b8d02868f028c6cd8d6b19d20cde61182d3a26a1c82167c30d060a367a10ac00f0332079413385290a4e149410a82cf060a364c33a82550cae07742b1863b1b164cbc363911e859f003c10a87110072066405182ef06420b3c611883b2236216443a82d300b63392169c32304ce02f41778721194a33e433a8ced07960b5c169829e85af299c1ea8d0685a7194429283370456092c604944519e21a5421389fa859f079405185290a4e35ec67f8dc90e4219d4410912d04de1a5c34e863b0ca2374210ac7110ac2499a0f0c61704dd06ee37c8d9a8333028c13382ef1ac2354c611883b2236353c3908ce103321be46ad41998626358c0f2867504aa195c0ee85631aaa0a5488f405b8c9a07d2007c199001e07ac16680a305de321418f87211042455c8968c23193a016c63e81e50cf20b3c60d8c988333003c01d80a305de052c0cc8c23187e20ea0ccc199001e07840dd8d7b068208546b682b718bd085610a82d1845a343a10ac2ef042a343a0ddc2d10333003c01d81eb03c20d0416680a305de14a42938561047e1c8418c831f104220a44159157225a1fec4338c230332079460d826f0d2e184430b82d3056633346e883cf0cb21e4c31d86751b921d4c3428703084e1b446e1847b0c06032c08b81bb03a90b4e0f28dad1b5619e4167c5290a4e4e120ccc0a31846306c13786172096348468b8d1d0cb21e4c0cc811b056e31620ccc0a3019611eca26400f85de184c0078c790296066466c82d70fc20b5430d861928a2450c8254199801e31e401c8613059a0c7c0f0834119da028c1778525056633fc611883b107e1fbc40287fb03323024091824b0106032caed842708f60fb49ad8cf0833300e40518c23107e1fec65281e50e220d046768bff19d20d1c1a48267017a16b42d485270a3e14ac03382b101763154017811b11a2012c065819919e2121c23f848319fa228467a879311f204f43bf89c6801f07841a0800f059e0b4c00782cf03c20b34177856b0626236c1a0833f014632746d68ddd02960f841378b9310750f8634e8dd1052a37841e8918c85af20cc41e805ba096185ca28400f8c26028c1778c231076213c418800f00b631f460e866880b708d48c4400f8146308c41f86dd03c20d0400782030402016c33a8baf0c7d016e0f180a304ce077c05e85ad0b5214a429385250a5618ec2b186c7052a54646448d871b1600e40a583e10fc6016c63f802e801f003c0518c23107e20ec1338a51223e093412582d71752306460f831303ba30aa16bc0a303be0bbc64a8d931b6200e40a5831305ae372a007c255001e0c4c31fc6f91b25003e0518c2310761a7c0ef800f0df2372a007c84f0e0e5a54007814b192a18fc8c9461381460bbc1678ce505a2308c41d884f190a35ac0a583132bb235fa16bc707109e0f8489487e285a7361c1598d9a85a307841a08d6d056635ea167c2cd04e715ac19741e1814607841398ce5190a35ac18988e31afd09ce0f080a305de00ec139814b190909ce167861304e5078605182ef03c222e416841e185de028c0f082d710421c846448c79062622e464f870705de357c1698c7d0566323a16bd12d04d507860f080a305de32746cd814b177633fc3908821225a212c139861b05ad2eee05183131bba238e62188b98fc220f41354721807608fc0f646699a26348c1898cd883c3028c611883b109e446c420869f05de1c8464488b9192a0934334945f18f20c4c64f863f0e0e078245ccca1109e0bbc3a19179193d1c860518c231076213c17782d08623149488e420d817a16641f585a909661494613830f1801077639083eb017a195c2d485250b320c4425981dd1172309c243820d04122eec0298531180108366138487017a002c05182a12c020c14600820d182522e605e800b0a4a048c45c82a12c020c14471824b181a32642988a5a981b00f405184872de5238e0518d77190a353c243820c917302f42cc83eb0b5212cc292820914a2014c1258c85061e35da0eec721062207dc292911d0016195c12a81f71172) (ReplayFast.packedGroup 6 0x74c4a88527929e57fa1e8c76d0ec20f441cb8a948a3f45d4330958c87c3014cad843d18ec20b0c526438b8ea616140e94363a0be1ebc83543498cba43f2161c3c905860d1e2f6817f078a16ccaf64345878a05fc1a242c38b661d842448023078a05fc1879505297a1de450d82c317690d1619982b5066f1f143dd43138b0216cc2ce85e90f5a19dcb5043118f5e3e6a187c17f020a0712140c52b2c5108361c991f7071d07d637b8e3c83775b043ba852d05de4bf43e2838b144606660b59360801f003c0058281068e0c4c10681bb14a207d40cc813d054a096a0ccc31103320cda106c313061e0c440cc834506260a04106830f07a20762189c31103320c4a1a3c31103320c4c187820d05020f440cc8311066e180c1a385ab2616074a1a3c20d070e0c3c14083d1062206643e98313068b180c19bc3370dee1c046e143379ba21bec6df431399921bdc666428186220664189819906220bbc0dd81f5068a0a040f6882710b644ac6bb86f71af50c8e2b5832c862736ac37b8dac8623083418781bb001e002c2b086ab0f1e0a3c5288313287a1b4a106c311044e07d4106800f00161aac0f385290a4e18ec32c83208623344c18882ef037607d41a2828103da20848ab8199231220243358dc88623003c00581f5041a0b4c33a866705de06ec1a2828103da20848ab88091a250c3e6d281bb03ea0d141408199001e002c188830f1942378414786ab05de07b4414887906263794191837d28f202dc638864d1a7e349c37c821d05a6373a191c6d70da611ec32d91711b750c4e3c992da861f0664187431183760664007800b14a20a3c187cde10dee3762140c1f503320a0467c86f919fd0c1622592de850307d4140819906090a060fa800f001633a432886ab051e1b4c3c78d0683eb0c4c18781f50332003c005856905020c42189c30f03ea06ec0cc800f001629441458311acd6365a140d30f05010c3e2b08bb103eb06ec007800b0a5207d41438dd514a2095413942158e8636920fac1f5041b06646cb86f71b3507d60fa800f001650e423d8dc70eea0a2c355865703ce14a429385251b4a3754189837d28f20054104868b2266328401c8dbb1bca1c7c6b341f5801e002ca1c847b1b8e0a0433a95dd03760664292878f0f16344c60c8c891b36367c091803329ea017c417883510e61fc48b88214837706ec116823519ca06ec11c8237046a003c0058c151ad60a1c5d48d72837706ec0fa8d1d03321bdc69041f583ea06ec115800f00161aac145865d041200541428dc706fa344a0fac1bb19b208fc68741bb8332003c00582ef0a4a06ec01c81f5041a0a9c33a82d3061e08fc1208c15288a35dc43786f7105231bc6db87fb0142046c24380ca861f19d4169830599fe1bdc67e42d383ce14a429382d2841b07d41068cf9049a3392106c23f048635ca0fac1bb0456003c00581e7017a16a4292859903ea0a041068305054a09dcae8911f0cc212cc1888d971b3e0c3c6c543118a5215ac6ea832c841b003c00581f5050208ac1918311183230ac143911f041a307a188c323001e002c0dd822b049635ac143911f1afe0c446b74323862630641258d6a860b149c295804928c90b5e2d485250b324cbc899844909610a060f385290a4e1aac32e863a83eb19d40fa824b049e35ca0fac67503ea30941268c1483eb187c115800f0016079c293852b0092019c4b2820883770bbc007800b03ea066411581bb1802092c64241bb83ce02f42d685ab0b52149c295856b0b320124033802f054e0a9414082772ba21ef40e28c8f223e19740dd84b317722d8c1ce8bbc83eb079c29485270a4a0d1463c82430482325460082a70cea51146278c910142046c32781f510521fec06581bb05a71aac91d42cf847227ca10ac081100e362a0eec239294627ca0ddcc99090e32420ccc00f001615ac15482ad0661003e007819903ba06ec2b0830903d20b3a0ddc2ef0332003c10a81dd060a06ec0518267017a0a7c19183370796299c1a382d707aa1c841698dd8868f0d1c3908ca4868f028c410912d1836332219bc0a319da36ac16987208647099c05e829f03d216b42d485290a4e1494295859906460cdc1e882b714ce02ec924825d04b6511422a93f50f0212cc35743379a0e3764614872083bb02f410a819904ce0bbc0ee8321053633a43908821225a36945ad8d970d4a19643c586d283bb003c18681bb04ce15846cf833703ba362a19bc525265e44cc24d844905a3365c37f8d92842b003c10a8d6b060a339210ac00f03d206642b082151ad60c241678d76842b00ec05182ef0c920b4c0fa41bb801e066417781bb060a0c241688345066e0d1c10a8d710e0235da10ac0a30e4208fc4108829225a1fec3f88c1b014614946df81270196085427894450106309a19bc3371b8a1c046de433784ce02f414f81e9014614a42938d7d049a0cdc528866504ba19e431d8697068e5164a63434799fa1c0467a4345807600e463c433783d2099c05e85ad0b52149c295824d14a209741328067009600bc15a80ba85a3003c0dd830903d206642b082cf82c21d420ddc1bb1b1e1c046cb4215890636ca0ddcd8f001e07a40cc81610e06364a007c199001e320c6a980390146099c0dd8ce1066e20a43fd821511a2033c0638cb118ba11ec08b81271ab20b449f142158072)))) (q (q (ReplayFast.packedGroup 6 0x1f1c9cd802311725acc1fd86d30cce1c7c1898347030e172c3aa96a909f611142ba8345065a045c16688270c3222ac456885d1c5645a4245834e8c332aa430c8ac28da71b4c0dd466783761b4c43781bb0f8e4e6c01183b12d661bb48f383fb0e3e0c4c1a381870b9616bc3aa859d150229fc541852109d215dc9e48b8f14fa22b47159169235e1df438886b9132e199a45cc76923761eea437c1bb076259121a2c1bb0f8e1b4c1a24867830e172ca5892b2909f35249608dd6907b15f4a03482f9ed23dc2415c1e503ce0aea413caab24c1201e00992fe900b037425847e59fde0bcc7f2477f89e639446bc451f8e2215ec897438ba8fa147a161c6bd0e2e1dfa0ddc1bb14f21c7c1898347030e06ec1618aa10fc62a7c2c085cb0ed61d842d78613115a17d42f784d909fe13cc54c89bb07162a6a3f1c57724c11ebe0b58f2e858716742c287c50c0a1d843b6838d0e3e0c4c1a3818703761da43b587550b5617a449f893b0fc61ebc161863b21ba054c92147e38b9605ac54f852102be5b6c91e8c8b1532202c8718507110a2a6c2338a9c858716142ce87c50c0a561c3b0876d071a0c4c0dd87af0586073c2888a9b189a498a161c59d2b0e05fc16147e182be2a7a3d9c01525cd1abe2e593d30d7e0314783463f8b021eba1a3c3470eda29da1a3c1bb068e1db454443478da61db449987c7068e4e6c01143478f661c7c1a389250f8e0eb4b59876d0bd218fc5484347868e1abc3d9c76d15251abe369834703761db45b88bc9078e1aba3d7c3370e6a1d2a357c1bb0eda262c4c48778868f06ec3b686af068e2dc2357c5b30f5e07c418987550eda1c7c0e387b30e321c443578a908f67172c3bd88f912ea26e23d7c76d147d1c7e3b6871f144d1c86a9785f08e3f1c7c1898a250e4228cc48c891b2d524e445158a310af61c6489747218da61c7e0dd8a288da70eb4b2287c70ed21d848fe87790d165bac39e46af8f8e20da34fd1950d290fee2c086ed00461da42d9859d0bd246ec47983fb23b5199ea3084b286271d841898a3489f7199c3a744458ace199c91443378caa194c8e743138ec206ec5518ff906261d842228ac9066e13ea31fc5b30b3a160441b87530ce223ca19bc7610eda2a540c3894f12a216cc9c896a9158a2ab40af863f149a5a6c4e3923d21de0cda31fc5770b7e484471588ad0c3313e42f844fb83761d8455144458f661d844a8894f0ef10fee30f85ab0b3a501c8e7801f029a0fec9b1438b931a58f48ec80dd25b50d8e2c28604868b07441ef43378b7e13ea189c7611509052e0a580390fca5762188c1d31f3506ee18883950eda06ec19b8313058a2e241cb8b52866f0c441ca85b302fe541419b96e50ef10cde1ca844486231db43b083c9071a47043b0876d07920e343d78f8d0f8a1ebc1e485b32bde074a161c3c3066e074c1a281ce83771d843b683c9071a06ec16187690ed616ac2f4861903d24374960802d02a60c4484683c503a60e2c31f8585248218ea188c7690ed61db42d585e90f5e0d8c9af8f2706020bf48458ff10e8a198418846198ec21db41e4838d037618643d78363208a0bcc1788f271fe2014c0b3814d065918661e482c30c324c4c31f46198d3e1d843b683c9071a06ec30c816b2a3e16043a983c3272d1a7e3b0876d07920e340dd802d0036059c30c468b8b0a34cc333c6530ea518fe0e9838b0ca634ca30cd04d06c6131e1798f2e86231f5c31d4171a4e205c435a42c383761d843b683c9071a0c447c641bb85861d843b683c9071a16cc3aa859d037607c431f866702b2561c26385cb0c3228fc9388e2b102a22b447d8a4b23a617d230cc5cb0b021674ac381590eda16bc1cb8185033e38ac4568a930c3217d47cd8a8b09b213a43d691048ccf18fc2d981bb03e20e543b4876b0eda16742c0866723b61cd4345839712661a12345c735072a1da43b5876d123a1a1631d822726bd18fe2d981bb03e20b0c3b0876d07920e343aa859d02d618fcac38eed11ce057c519463f94920e5c54844c7944e0e5c50f41bb83760e54189c7690eda4e3a0ddc39505861d843b683c9071a1674189852d02d606ec19b81d3039e16143e2863f0f761814ae3815f0dba142c2888a2b145e33bc51641bb872a0f242ce90dd003e054c0dd81d3039e16143e296d90f761814ae384c70cee10920ddc31321ba054c00b80250eda1d841ca83c9071a16cc86b95ef061e16143e296d90f760abc26690e301c655940dd46698e6a47e21a2c9a50b3a0ccc11385850f8a5b643dd86052b8e131c21243378b6605fc0e283452bdd0c4e1e48313034e0e5c0e9868b072a1db44998937066e2a42189c3130cd21a14345c3c903a60e540b5951f0f8a34ccb7591bd0f751a161e481d30ec21db41c6863e8cd30e543b0876d07920e343b485b302fe07143348345258218fa334c3950b6611161e495ee86270e541e485b302b219a4af783950b6605fc0e295050ed21dac2ce85850f8a5b74b6c87bb0c0a133415a86772af2111431d96cd062619846468a5a8cd30e541e4891d03a6292448f8337a3f246f419b4667805a006c1f2816718d518fe3e28f2e8c370ad480d46138b961d542ce8e2b22d2184c0cf46198b961d542ce857b296a22b471591692422184e92e877a87a3571c0e742c385861db43b083c9071a0f441e183c91f1a) (q (ReplayFast.packedGroup 6 0xeb43e483de99d328c4685961b19d1222e35f84f7111533a66748d0b035e2acc8cc81c713862b0c56284f5115a38ac5a94ce9949206145628ac3035e2acc2e48d0b1a822b1c3ab8a6f06ee09d467488ad09e64bd26a0c3a71a1728c45488d0b15850ece3e383b29a7f166c2d787989a7b07447cd4d31838e34c269ad349251e376c13b82db27e931ce388832091d71afc2fb47cf9e0231ca0d7cd35035e32ba317c5af0b624f520d7cd35035e18bc3e796670792104a345c37726d918be69a81af2c2e0e843e885852cbe1d3c27d87530e7a23ac315928f0d2906be0d78a90812b19c43a940218b0a1de434580210c5e079400c81e30ea61a5404a825a9a7306ec3e387b6835f34d465783c9082634b40d74d31875e0f5a648c267259922361ce923e835f11ec69881af111a2b0a0d7c9c31a6a173c5c98c912cae13640e58ac714922aec1ce81ae9a6b11ec6988ac2911b173c44647218b7a1d743904d3189ce28c2696c3ad19f31f1c67c4d2b8f623e5a693c5bf2435349611287bd2a8a0aa4af94d238b3a16bc2564d21901638ac88688ad2b0134763ae8d2497d3495c5f44d17a1de17ba687d4bd1bb65374686c17b01fa4fd24d2c3c3134a349407e832d063e080486d49a5878653746928145027e269418f850f2d9125263af83992b45251e06f82a289cf34342738ab3128e0f0c54f92232a9e252495682c514b525263ae8a9f0b7e0cfc2f681d314920e5cb0682c91f1a0b142f789c3071e296ca5c8aa8928f2a7c4a489470b7e17b4563875f24ae0e6452483c102fe57bc19895a30316063411285ef243600bc55480db1385343668584e690a759f44294d0b9a160ec43e38c012c2a0e045374d0b958e495c52496e1255a270c1638a5a99ff1f341d496af18860f6267ec8ab115a2174715814ba2d2052a67ccd75180133d606a8473032603f4aa54cf181be43ea608c37f18211c7632b871c99df1a9414f4ced89ae008a674ce2b22d206843be80bd25993396b6588f889cf139c5184ce189d2568266ec6c704f20a82273c5ed1522139c66e8ac521a62a7c5249653158e529c1dc86f1157613a45378275058a296c9a48c4901da05cc7364cdd8bda434c3ba8a9f0bda074c52483b519ba553c5634cdd876a16fc40b839b19ba0df47c64cdd9f4205ac5408eef079a3e341808f9e89cf2acc5488ce1158a33740c79199242e139c563839f11870f5446144e7956633742df84e699bb33743ab83a7158d337667288ad19ba4bd2672ca49030a16fc715916903421df405e8a6f0d720ddc9f34ce1ac362a42273d21709ce513c07685f52b7a2aea66ec98f09fe13a455489c323f62aea66cc1d107ad27ee06a924c8ed31f1cb5987b70dda1b9c3b489fa999b15c49744cad893a0a8a655c1d12cb5139e27f84e913862aec0e384e687670ecc6004ca587661f1c92849fba36e27ea64fc5850ea531763e78c5d1bf9052e0c386b50b964acc938926d2456052a64ec2a30536539c9ff4c99839a226a64ac3292b21221ea0b93168eef1b8c3ab85c70d7e119c951888711de1dda425c39d28dd1bae2e7921287e71bac1f941e1a2ae44b4425904b2b9a0782134c1e703d209a2648c7d106c5323e02795b099170cd451047e18fc228a2642c4ef2885320e71a879698ff051c0228144967b2cf42f94aad955a410c7f282ff20b9131e263904c955b2ab47f782f921050dc63b38370847b10c411e4c7d98fa3fbc1258e2498fb090411f8e4098f303e44018848899f0f9c1f484cf004531c65468a911e362a2a395c7290c750b863b382e10e561c3a2e0c5c11e351ca62ea87630e521e622a7c7b3004a00542ea94070a9e15fc9b44c6f803200ac0b4904898bf177ca454c5d98864db262dc3011eb5316631c8c59005d0cce174833298b30ba4387410b8216070262ac04d009e326a627cc3f2b7d153e2ea854e989b057c5634c47988e3c3481382fb2045311e6238f0f05e64092623c30105ea3c2a621c3d5070a0f2462147e59e321f947844c43a79a104a61fc0151e2130f617a8ce09857011c0b34c2585023092614d20b184f309c17f83011e11309e79283031fdd30964ab85b4983f2b7c9568af0983b04a408f8e6887b71f1c600838107b5305e7bd8e0f04a23e4a60ac17f25ee0cc2609cf7b1e9a0bf47764c118ece30362eb953298133d4c7c082f11ee930060dd87b697ff0b64a314bc98ba616048e74bbd8a1e1b3c2574bbb8b0a181a5dcc5bd1af213cc9a34bb18f8e06ec9c0444589ee1afc2224baf89e64aaa3adc1c91bf91a6e3ad869b0ef92e4e2c287d11a6d2e263b6837296e30cd451e4b63a342473491b4b538b9613dc06286bf088a4f4a45bc5bf116e4342556c2f105ea402a555c16b1df20c6a364c6c90965286e0c483972a0127ee3c0874c93e7172c963499799764a5c8fc498b82be48f48788d8893130c3494649758c8e00f41f74965824204a46fa494f9c22048c73f48e38992145a46dc64304923a1a3ecc4f3146508f611e87d890df1c8c38748118bae12c23ecc0330fb10b8e171870e8e3f16042b946d39c2e3e8c7ae8667885a25aa30cc58708b5164e01193730de516462df95b9033511162c88593102212321fdd41b1c990d1e0c394c0868b142c9694313a80e05aa0ddc1bb07621da43b685b32d660c4c0bf8e3126bd0c4e0dd83b110de) (ReplayFast.packedGroup 6 0x125425085b48fc70a74a4282a0803307a400c802b03c605a418f47c988a656423ddc6f1004646ea37ecd8f1b261bf46cb47b582be1ade38c8fec8a6717a437382b5237646dc0e287510b5a1a34ac8421d8f0258243a8821d236d130e16482c513e91306715885f22d21ada245c18709161d741a744bb82be4faa060c52f018212ec3da85770b8a17cc1e1922309860b244d889c7098226e2261c577294e1b7437887bb0a6606142618abf14da530c3f18a7e8a67293466f853314791eee4d889c7030a1f8c4da94c3136d1ed606087798592271225dc0c1079207c60ec83c71829030606081f1039212ea3b5c6cf244d07c60f880c089a70404504420d820e54da0f8c11702fe0f149119291041a134c0f8876a85ab0b34b7a834e83e30f1491186e10aee17142f988ad22d238ac455885d0bba045c2908cdf03e2056c0ae8779030e46d4a5d875d0e26122c442834f014a214c16a4779a55a0b1452a41f18aee17142f988ad22d243d471583c502fe067c29a922d0336060c1f581f10ef91dae95685f7858a2972269c5c5156a2adc54685770be61d740c388ab115a21747159169091651b4196420da52217dc2bb85c50be622b41e2922309e6134c10686e1a55a534a269c5770b8a17cc45690f51c56027429a84d3152917de94883c5244617142908ac91526061c6808489157907c605e86b903e2071409a84ae82ef176405c40c1a4b214bc1e481d3018217140bb8a4d123a247c5228a4b0aee17cc66f88ab115a28f442e8e2b22d214cc51f81870eba02748da94bb0efa056405e871114761ae44d24533a98628ea0bbc3c90a5a05dc0b58533071a3bb40af94ad14ed14cea5385330dba15dcac188ad1c5622ac4478185022e17144929211034224ac4968a7d02b60574aa88a7f09d20674a9492d08a6714b40b5818507922b2455a8a8302be1c6466f88271dda27cc2ab850f072620640d480dd29b505de29985f70aee560c455910d02ee2a548ad8173058a52f452f455d89160d320bbc5772b060f0c0bb84c18eba58320bbc3c3079205dc1c791b082ef2a34aa88a8f09d224c449a8937078659142f185772b0622ac29088ad22d206142e2869b1c5648440ae815b0342223c08b819d25a24cac0b981770ef61df4198832d0dc2157435c82db05ba2a2c26088772af23492370c40f25c2130405286e1256d17de5498397129625341e483c31f1a0e3c1628d0f14b905d64058e2b102a217443588fb0d6a0f342fb91ae82e30e5c0c2819f1fda05c44058e2b221a21ac8ad83cd02ea17de162913c8a6706142e283b9294e467416c96452542159c0b985330aee560c96888ad01da38ac90881a102b202f433c86f10dce008c8db8145027e1d4418f845517f114cea618a708a5f1f1421045278a225b52210c3c30f761bc401196450ef1030692c84210182149c8f48a4a8a4f1084060852723d22b22293c1850a4e48f48f483c903a629c454183bd06f646c2293c81511f647a472d87191506135ea4c94c32491108606085c50a42108451f8a4d1496061c3e28d010a66291a210c4d7102a23ec21089510a4d10866bc8e5b0e22108226bc4d7096e008c29785278a4e2b22297c4b7004606142e285211a022a4c49995fe89af06142e285210bee068426b848508fa14bc54784f11b222a2a297c75d1b7223bc3be44d7830a17142fb819f09ae155c297847b0a5a083472d881911f2456c44f8a8f1b2231c22fbcac90bee2afa26bc1850b8a067c26b81a08d6f07dc35b45f78f8a14ce37883450b5e1ed226bc3c302b606142e28521041a21ac26b8e5b11de23e42fb889f08fe14ca2fbc5e3110a36e43aa8a930f8a1eda26bc1850e2210841cb875d1af20f3416288ef227a4ec2210cd331525030621080c089a748b40cd84870bed108621084dd09a614b423d8577167a22b47158a4d0d7e083426b44d38a5a11ec2bb8b3d115a38ac0c284d314e6530c2b2d23d1509134e296847b0aee2cf44568e2b242208368b488890d7e083472d4421a94e1bc42bb8abf14da337ca618a7e818314b423d8577167a22b4455888f0b8a030426e84d3030e108462f83970eaa46ac92944d389a628fa26bd22d0bed134e296847b0aee2cf44569169111238ac54a86bf1cb64844106c53125310306296847b0aee2cf44568e2b1156443408b85c5041a061c8da923d01821084abf8a1b22b605dc07c880110b20b1419d442197722932106c3c90bda074c547852d0aee1bc40849493041a16bc26c84d2841b04246c886f108f62cf4457887f07920f0ca4987550b5e1dac0dd84d70aca15c41f3840d083e10846e6832d236e0b6c3a8867f0f9208348d847c9820204fc03b843911d62f3a35bc6b52c1649c21e8c3d125f1036e0bf830f020a01d406d88d28297217c0a545ff878a05fc2f4850d0d6e07c4b3981c30b5a16cc26691cb0bfe15ca35bc3c502fe1434301860123965ad42d996a32db111d623a86b68d5f506414e43dda2025ab431d4085810a28c21bcc3a92789021604287c92d3a33a20d7cfa70dfe3e92042c1af0f920de40428ce8835f1f246748a4907ba2b144e181af156613dc0c286ae87bb07341d18a6f06ee1f441ee4d418a0e183262ec37707b11f263e48c5d19d11f2667487c91a17072c90147c995222b1452481af156635e44778ce9068e32044e18ac7039a))) (q (ReplayFast.packedGroup 6 0x2696ac8811321ad262e3ab9584926b04ec0ec46c387922daa269c3bb291e0dec0f484d285c30b8439985d726721b0c3448750925b19dc8814923846e3f241084537813a2dd2014c2c9005107be1da81ee85b70b145ca417587820cb419882db044a59fa060c185033e0b144058c81172100a60ba80c10a6e248c96b84d91bfa17442c287cb0b8a14b41e4892d039e0f44293850b2d7e39d40b589350052057c04e8f3510164bac8d08c8123e6291a014ca8714fa29fc53d875f0dc600a249aca3f15162a3453b8185131524b63e5852d0eb627244dc83992d7e0f040b589b702be3cc2491c53702ea0304491892d21a222ac456885d1c5624d44d2818724ae0e643af923d069628f41628a3b059a1ccc4758a38934b43444568e2b147e24949088a7702b21ccc1628a6528f6295249ad0d1115a38ac2e28a97149e02744928159150e1ccc1628a7528f62982496ca9314962b2c0c383990ebe1564a658e2b059a48f45418a71058a1ccc4758a5c924714dc0ba80c107922dac0c5818d030605fc1e09505255a17142fb90d1115a38ac0cf923d02b224b44a4893714ee1ccc1988225005e248c532492d82b205fc1e0950512aa2a1c3998331044a00bc53a8923870e080419048eb870e315a441c5d723ad14de0ba80c1079214dc3e58dfd25ae344444181cf027604f409a852d02d60cfc3ba96c106fe09d47978ed31d4a3934817815f02ba056c9d7805d0142077c49695f8910714dc3ba96032d8114de29b852d0792248c0ec83b5110605ac475815f136d248e29683c92522074c1da888302d623ac0af8a63147a0dfcb0848eb9dde0f2c775488386fa46c229bc3c921a614b41da8acb149e249454381ef8e6646b20bac1ef02ea0fde16489c683df0b240f7427f87ee57f4ac841f58eae202c40a81f483df14dc0f7817513723fdc16292ad04fe26c229bc2c90a6d1b8643b83f7895e12c41fb92ee8a6f05d406089c888774394a5043198a6e0c620f7c0c102ea07bc21d852d07922b34441816b150a057c1da86e1039e29341cd8eee9107530cb60443b88760b2426b89b70e32350c4d882c5255a26ca40cc2d9298629441da928e821f035c06f92cb021d1de608995348acb057c475421d831e0eec9d441ef818205d410e81ef14122b320f7c1750792076406087d3043a52cc7cd838f087607bc3bc96530abb0b244d841ef879207642ae90d1115a45a4934871703de3fda2aed675152510ee16489c8863f057c543421d8792076449a41ef85de08ac0fb8f8b1eba45dc0f7417582ea17842ae85850aca1714290821d152a061c1cc875f063e2934640855910d2202c42f8883079a46d491e834d058a0294351964f04dd0c7e3af81bd03922afc8f791f308762ada10ec9a3063e087221dcc5f12010c7e1cc88190a5a0b1413f9681123a28f451c8a3b217653946ed867f0d12290c03b94450af20c7c5228d7907da13c447c888108750c7e2c285270b9e144406e84ad095e1d0c2d792ed10ed09fe1cc87570b8a350c8c881712996056c89e421d8b0a1714296893304fe28fc1cd8d432c9a206438882c5017a29dc52a8a650432376c0fb821d065e023418f817b02d109fe0de81c9151e47bc8858a8c82eb030456685650aba03044d185850b8a2a5c4a99681149e05c4a79839702b2056c5438175058a46d45308a75017a07dc10e863d063e05cc388892322b508766ed808d03ee086416e82db043a4fdc9fa827f19de0af22aec0c107921f4c2b289a50aba28265648a9521a2495c526817f078225222aec117079228248689653115622b442e8e2b22d249a471e87110d721afc60a8757030e0e642ae4c15947e24dc546893314ca05fc1e092ad16d6036c06e83310b3e16c43a682270966195434a4a0987922a4c1cc8819058a2a0c52e8a71255a074c5044b6b878257ba0fad1a111f607d43d349a581822b34060856507921f4c4d281d329663e6c1c782c514c228267c582ef043207dc7b28f5d22fe0cea4d2c11702fe0f0456590d1115622b442e8e2b22d22a5c8df848a8d331d3c34c87529033171438c91492715159650480c1159a26941cd94d3030a526462481730356206471581850ac926964d28a092cf2293250dce571b1128264d289a3143628241cd8d430e221c641628b6b2492530c5294b6b876a59142c287510ede14b4a4c821913e650f48a3878114c6461453e840314f61a948584a09acf228245b4c2c514712826b3c85c513e628245228cdf221615e45239285148528261da9679293227cc5b486bf221628245b5827502124d2250dc0c1134a268c50d84d7179f2af45aec3b507920864624928f236259140bd839306ae4d2407e93f727ea549a50dca1b157b0b145304a1b876a268ca4c8219189259140bd89f315721afc5048275269204c4a9393f694130f241c986d720ca0f2c84449f3876a4a3c1738c4902f659148ae82192932173c2888cf513f64e549fa826304b61e040fc92a908e212b24d2c0c11349134e13a818f020a0eec49590d705720dbc15f817d09a619e488049aba52205ac4d549a5a5220f240e989358fa6209e1da88271f1524ae0c783bb2bd91dae0dd91ca8713175c3b583890f3123ae38c89f290ef1b345ae4859a11a0f2c83548538a0649fa413c3cb1f4120061e28c66877f0efc0c7837289430114aef80e2892b) (q (ReplayFast.packedGroup 6 0x3e341cb8a8c92870f240e9894312a22d74a6949438792074c4a187250e6a343e1dc8d0e94b359143dd49438b0217d45ca894316ba29622fac5bf0be929661628a5898af33f45268d4b037617a46a787110e4a28fc5dc912f18ae29126a7ca3f177229145cac1bb29261bc401185810ba654745ca4d4b8792074ca5386f100462da65ae8b6898af315c6a2c57b148533f61e481d3149633f41e4838d295a2a4a67ecac90792074c1dc8cfd0e4a1cd4687d645135533f63b794a70de2008c5ae8b95294e1b9c1dc85810ea258fc67e86bf1ce63e1267ec2c517552e560dd89a12a8e547ca5f45f78e4a1cd44d545f589e617d44568e2b111245a46aa430780320f245ca834b0792074c00c85f7060e534a2fbc019069617dc6a28cfd0792074c2c087390ea216fc1e183072c8a343c0b88bb902b20b148ef8a589a1f06142df89371a8e22b471586131a1e48426a3c5f5131e13cca788a8a9a8b33f45268739147e2ee45228d29a3b2597452181592b6e263a687c15925da153432a94be8bef00641a583c903a62e542fb83078786591439c858102ee4a3c8d883e5060e153267ec7390b021d4416c83b9294e0cacb228bc505520cdc2cf8b88978b34a44d5c7bb294d05de1e18751287a1a2494791e705ba52fa00cc02900320d2c6a584e71a9e0f240e98a49158a0f24b2981770fa62f1462689aa82ef529c36e83b9037617a40c284e708f616fc27986bf0bea22b44588e2b22d223640d08e5b0e0a02f4388867f0bb21d448d885610b0e4f0c1ac85b502ee521c0a24019805200646a58d4f09cd0066014834b07922b0c27380190fa633f263fc47b0dae31fa67ec47b29861b5c0e98c7f9f761afc539401980520d2c56184e708f60b641e494a70772483c0e992a12c8a060433c876d0dce1bc415482b500460dcc8db87db1a52006428a8c7e8033161c00c87510d1a46ea3cac795262a1cc43e58eff0ba24b5c2f596bf02fe442431f8389087a265a1c4c73113420e223cac7cb0f293336292963286970d2c9568ff697fb05fc1e095050e72343c0b291f897ab5bac5ea4503954e4c8a1ddc50308de0eec0898ccd09a12f56412951f17a71614871850d07ea476439287432776266a4d2c9a522412f062c087392ca90e266a38388967b47943dd444589ce03142df84f5115a38ac8da81a1088a2f4a4d6c7d7133714944d085d3220258124a4d1030cee15ca430d2132a4a44021fec3fd0a991b0e062844529810d2eb40834a89a70e642df875f2ca202720a5ccfd2ca248dc0a58900869700a42699291069621844a4854b262a01546c686c2929316042a493150a961cc42ea85810a4a17ac0bf96690ea249046e68655089a496c31d8695253a266c238830725e60cbc0c6946a90c30d2c4d6834b0f420f245ca47998e62501a23ed1df19ea48621a5d29115862a44273817f078217241cc875f2ca246d423d81870bc225241968b3d0bea0b342a8847d10c20d2a299c739253a0cdc3a8451f8a4a539c8b344d3ad02147c01485331782134a3cac7310baa14942f5818f0ece35143cc879506fe45942a34bc1958e152c98a80550e62160429285eb02fe1d44920844d0caa4c1434a49ad879205fc2c0810507822dac86b859f280e448419644d38a3e26b4299802909a616045658ab9159a26a627989a90be92e563e98850935322b4715888922d2356a269cb9517fa2fec27986bf0bea22b471591690efa48b42698c4d1789134e5ca8bfb17822ee45ea89a90792134a299d2c30792354c29983c503761ef40bf95050bd6374c2c0810516d646f486b859f280d21ae43583cc8a67160408283c70912008c0bf95050b86200419686ed05ba14ca6adce5b0e22355635f8d550ef9356626880229aab4a6491683eb21ed354e28f80291a962acc9488d4f958a2ee45484d4b80522b0a28fc0f30a3d351e2a587310b021494a03951f029a496c920874a9a8b17ac0c787672cc9345e4128e8123b133be0f281e70571147e0148cef0a3d34462c08731238533be677847b25862e542a5957102b22b2c54b8aaf0b7e345c04e4d0f82fe05d2677c5d708f617ac1e49641031e1d9c5ca85250e62152c98a8581094a4ce4a03814d125533a62df85f30af62aba62bc5d313424e842c08525104a0fd4396951f0c7627fc96c495382b21c44aa3472d8a1e54e228fd29108f600a41e4872d172a16049d085d315962a5c5668953030e315c5b583c101b6062c557851f280d315e2df965d0e7205648ec8c15833e345c557472d88f600a460a872d020a174c2c083c721ae554401186c30b6606343de86e7050a315ca0396452379315e2c0852518ad31c6ac888008e5b174c2c080dd020a0f1c86b955100460f2467485b3031a1ef468783c70f7a26842c0852501ba554401181050bd6597439c8c7119de2f240f3817d237615cc3968069060e0c2c0a1849b054533a6aa88023078e04141e495ed02fa33a43de882b057e06ec13b96b899d30f1c1e495ed02fa041467485d30b02149406e90d72aa2008c2f587ad0b6a11cc6778d0f871a501ca3b91bc99df5544011965d18e2079c90c4ce9878e21446004c718b0214941e3955118af0414b2e873902ca476415c80230bd607949659590982b139c5614b9589ce2fea50dc5c5143529ee01193f68bbf177c9a2431986320c6a504c37d29ed) (ReplayFast.packedGroup 6 0xb6c1b5839b05de47e40ac81850052030416296c1152a0cec52f875f0ab25af442a8857043207dc715885f1046229c0cd834d06fa517c0f08fca86fb1c1c38d42dbad7e34cc5664171869600140f782db0e7214bc03a87111a860df44fc8d430b9606140b88a87152e218ca7e82f310d505c60b88a9686fb0ed4b22852f00ea1c446a183c9157a04461da87250e725bac2e685850bca08648ae811118960df41ee8397277e09721eec689088a4c121bec2190b9a161488b805704b50446624817b04321ce42e6858502ce445c08842db83de00141a5807523f205640b88075030a172c8fc8159033e0f7465d80551a665bac2e6858506fa20f4a04814d0c7a47d416d437d830a172c0ac819f07ba1d4419b8a9706d70ed4b22847c82e3172c0b8407580ea0dac3988a4c86d716141e491f91976015417087cb149907d6880836b0c7501d62e680750c7e0f241e881a5039e437c28889970e220df409e8421149e49a447c8813229604d42e587752dd607d40c1819f02b2312c89b8c7d1a7628e20fad0df09b217342c285e50a3e123c0fa8e21058a2d7a247c5850ea61c942e685e5043225fc12d878111e6163c9df4075923a01d21cbc219091e098a0facb71147101d626087c503ea1c4493488ef23421d0c392875700ea1dd4b7585cd0b0a0f241628397189628e410c8691110e098c9df848f26be0e341ca87a70dba1be437d940b0987180c84c448f876a31249ca8ddf01fa4c0c0e7844b0db50e5e0ac8fed147e1ecc1da839721b651740b34397858a221c51c41f580ea5bac2e6858523f232ec41e940900aa36340a6863d22ea47e40ac8cbb0b961dd42e685250bca0b1492481f516aa09d41da839728d20a7c5ac8b5f017a123c0cd44c18f8a293a23ec76f076a378c5ff82270fb605da03ac73923f20564162807503d225cc4b1896718c207d44b4407585920b1439c91f902c605940ac8cbb2dd617342c28a4f03ea01d440c89e480eb1ce43a893f708fa14cc98292b5287601d49248101028507d61cc81f524e111f616285cb27ee13040cf81f5072a0e6423e44c18306061c23e83b516aa2d846ed80dd27ea11cc68a447d88fa2d5469a8b6088fb2ffc23e44458fb6266a1fbc9ff17a50f761cd81f4872f173429285850bca26848ec88612b2225248c2437d8e7247e40b28cbb0b0a0f24170c1a521be073c29392b50e9907be0028585069600a40f787cb1bfa4b5c2e883c9039e0f44293850b156629243e08ac707362aa455d840f22d64c7444b855f103e4d920f7c02906960014524852f03de2b1417082c506fa2a4452d8ac714de13042ac437d89ae0b862e5818515022b1c8c883971a8507be1cd8ac680330bcc7bc400580320d2c014800503de0b841be854b2a3e4c541f280550f66436c39885bf1a2205641ee92111c5622b416285f31a8e155c46f839b189229821bec54b2a3e4c541f280550f66436c39885d50b025024688815923ea0df2170c00503de152ca8f931507ca01543d990db0e6217542c09409058a18f452e41ef94922b0c92c85bf0792074c563839b27122a44537837f29ed03060c28df32a0500161e48733000a16fc92c81ef0b0217542a593150ea2152419b815902ca058c17080c106fa06141ee8a970736469449987551a8e22ac92595690f524ef41c38c0d01da1b7454792b519ed0f762df8d2101390df62228a4e81831ccc1be82d9018222fa170c54b02ca05642c087330ea2175419b8549262a16fc8a393050d120fdc17083dd030a130c9c48a64898716fc60a43dd8b0215242a5815907ba11162698a3e85c31ccc1be82d9248a0b821eec5bf19d225cc45682e11c5614da0f7c00524b216fc5248ac7271207bc54840058eea0f244d3925907ba074c22280051495030639982d92672304418d86c526d2078c3439622800b2b2c924839b1412152c0ac816302ca160439980050182130c16285c912f62eac9fb957101ba250c09f44458e6616043a885d5066e1a2498a854b02ca4c1453883f7870e23ac60681e924b50f7692c873316fe2fec1ee82c517650f761cd949917a21d7ca6582cd11d62efa0bbc2d91bc60ed40f283dc80330d2c00c802902ee11141e481d507ee1f4c2ae94b312120b24a558a1c92130b24b2989c88abb157416489ea8abb0f241fb87d3122a26c42df921b115a45a441b871124d2293a1fbc55d030a2d741fb82c90376524c2c0891f0de2008c48489bf237a2e52222c2c9003227120bbc34b003200a448983c903aa05dc3e988511f36270c273844506f631fa0bbc55d030a2d7416483c32c8a1ce42c08ff7121605da5aecb5d138524565c085bf13861b0c273491380520f2448987d310a22b0a489c02900320b244e189151226160439c817709852f3e388913a96d31c944d54b5dab5a139a52cd5b31c2d26a601185e71ba5136e26d92e0928714948889118923f16fc4d448d781ba55222c7c27905790e5e18081f5033d0c1e38287e911ae163c8f54019860e0d2c1e481d300321f4ca598397123e250ca558acc928752ccb298955179d247ea59891f16d10e5e1e481d314960f243e994b329562b2a00cc34b0792074c183801919fa315c4a1839707920e34a568a94872f006418381bb072e1c9439a85f587862964a49439780320c1c1a58cfd18ae250c1e4838d03a616042fa83c3172a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2142c08275280a0da417294090e2249a447c8813033e06840ac80bd18d64e7c02b899c82070e7408143d39ef641ac1e9905e89f7069c23ec1d128450fde060837c8207219464096bd11de0bec93440c185c2030467f8dfd25ae1f2c2e88185034e001453c819b07a2073c54f87e11532144450d8a9a81830b8408180c1000a0fdc5398a6308fa0214209938b0af22c0223ec7d10b0a061464c89b50e9e1c4493488f910264f4c5358b93080312fc53643f78fa216141fb808502d61004542819902be0ddc54a874f09f60e7439e8f310e160f3c3f28caf05260a549978ab71cee3d0c2438f34880302143e88585030a1d543a7871124d223bc640868b14ed0fde3e8818519320fdc4e3868b152a0e74640880b27a62adc5c9862d157d0fde64c87d10eee0fdc34589b887ef1ddc3e88585030a0fdc3a787530e221c9493488f910264f4c1d48a8d26be4e3cb2f81a287ef1f443454103950e0b8406087d10b0a2b3453a81031392073464c91ef27ae02140b58c4d25d61c647a2935b1e69040e56687d107ee021462681990e323fb408143f7822e1f442c286c92cbe1d3c3a9872507524db41bb938f26be068e33a869882070ddc54b40c1800a29e40028a670f2a06142f181a7000a2a8c2e587570182040c54f87e10a424e2c38c857924d22a6447788f921c62214409889f1536068c23f8538820700142e681a521be0f440e7850b0a22040a060c795000a2a8c3ab85cb0b0a06142f187a31376030454f852127161c642aa857924d22a6447791a1110a4bc423286e3246a2a72060c005154603043bb8a8882072a6454d95c515390306002858515461e8c4dd87570b9624fc0c280c115361afc21b877d153a23e4409819f076a09d4084815923f219a4392847c8183001449d893f0bca03740818a9d01820fdc54c4103934214442e685250b0a1794081846f0b6644042568861083e100484040c181ba14442e68005127624fc27280c113e61d0c392838b14ae2504a57822710ed1e8e2e58185034e001408b84bf0d86073c54e94b715351e560028aa48eef3204acf47558e32482491e44bf897e1b8c9bb89930abe224c48192f083371f2c398819a8e371cc40b546b78f964f343d7458fa202163a339c0bd192115961ea91a9234e4fb44ab94068a0714944d6443789be1dda1c4c2e724ed0b861708389070b00145508a8314e21f341c2843687131dd4b6087cb0b0a0e241c29659147a10deab3819887134b5c3e585850bca001453c8aa514821d6c4dd9603151205fc3ca81870ebe2a7c0b587e1247a14842e28ca1101615cc9568a5724be382c03d8a990a0e143454e85df15350b861708a7105c229cc0028a6714ea28ec53181cb11362c044c5808485c30b841c4837d15262b245418a4b086e1ed40424437adc227149568a5d12962b24549894d086e174c1a38ab4886f16041d7817f0662089c19682812dc24ab42f58ccd28121cd439291210c760e2c0c593ed04f2459463e83d50fc50e261708a4b05c24a444e292ad058e29721bec00515410b86170858506fa1f448fe96af0ea61c440e681cb0cfe26c451f8a4d149e28f443383891fda031447788f902b2057c522888f11020214b2f8b9326ba290c5238aa707d61b8c2079335086d0df60028a41071a00145448aa314f22a941be8a9f0fc21ada1bed681000a26ec95683c102fe0df46ce93ed01da044c38d8a9c86fb14940028a570b0a17941a38a9b1342345c54c868309fa19cc1be42e1876a0b841bb87d107b10b860028a410b0a0014b3c9217289e063c0bf96dd154629e455280ed153a1d5c1708a9f271615942aa89010dc61e8a170c005153a26ec49d9109081a140c47792690e2203041708a9a8a07001454e89bb0bca223c25e8a9b17aa140a38dc5cb0b9a1b6c41e84d90e22466a0ccc19901091c1e35f8a9a8d932b344e4888b15711b160bc818b2bd9134e26980af01c2096a31fd369054517ce3718ce08b1f4dac1b7455d876a4d222acd3011c4d15262be85cd27f6038c3d989868a6f133c67b45338bae1b22270c0dd17790efe3b683be89b700d446d44d7890e25d2269c12b12d90c3e1e0830e898f00dc70444c38c86566a260c085164d123e028969288fb33bc3ef444587865372208c3e30821108630f919487ff0ee4af543dda24e1e5a1e6c39d0ab10e5e932811f1bd50b8606282e08183173441e819102f603021c4c5cb176e4acc5ba437d8986429a1a5cfe306771bfc85342e189c24c1a16dc165128903062e6857d0a4a17941ff9409018107d63b789aa820714442e6852508de1bac081819113f653643ed41ef878242320f0c5e72a4905c69fd9417053d044623384da80eb0f9c1f48cec805322e43db4005869600140f7817100521cc4a6981e100ea1cc439c96eb079204441c681f505b60e6c54a8a852d7a32041668869079a0bcc2638eed0e86180c79587031e510b6ea8f87b322a2436c31e41f5843217342c29117282e096a088c3b52c8a04420f0c52f0e622b320cdd1f9197601542c282e0805300140f791f919760f240b885cd0b0a00a441e9409029a442431e917503c2066c1c682c51bae2e2a0f0c3b51c0d066e8fc8cbb00aa5bac2e685850bca1f2c96b83892d3d03063b783b5232e07d2014c00503de47e465d805502e25bac1a580750b9a1614b5f8751066e) (ReplayFast.packedGroup 6 0x120c06887f90fea21d489683ef0c225144a1c902e920700f424384d722460342092cea5024600f47fd824103b6281c41480071a3103260928483019123ae099930291c704cc04b48dfa05e028c61148db9ff6076c462c23f20d50d2e453851c85d7028c01e812706960bac3fa90a7225a226c45fcc23215922e6752803d003a17b47fd88b910521fec4688ed30696512c850434b824e0d2c06848b983b6130c115822d214e406c32891fe914f04f47cd489b8ce2096493548879d4a00cc0918ffb0482193ca1380d090fb42840198123003a17b424380d10fea1ffc37b90ad0a2a12dc2648ed300ba028407c4813800e3e72136c4f304d90bae21584830c820322136c4f9142109ae125906a83df196c98c40b9886610b48539691212d007605c826b12ba2cfc4af801d03de09b425090a10e021c0c26f86fb102642ac8538b45215a022404786510ce2314ca26802f2642440486a82eb10dd204e726826d084e02e400e81ef067e1c0438186fb2156429c856865126420a4414b902f1ff6090401a88db0f833b4c0968f9a84db09ac05c8b3f003a2cd427884a1214102e6135801d03de02e4136809115e20b149be8b2881733a94135826d15fe00741358b3f0696428408b80b903dd0d2e242848321565a2c84b426d84d63a9400e81ef15fe39340198117113509ae135826d003a0d2c7528755826e3e6a1a5c26d003a045c0f780b9069509b61368ea5003a0d2c250c13b1f350d2e85087030df61c0485390ad2156194435292d70da109b6453826a803b28cc00e826b90fa204a00ec01d13ae09b40f7833f117e09ac443902f06963a94a0d82971da63fec9d7883b223622e42258455212e2314853434b910e09b400e81ef13ae22fc1358583017a0a6c05c90df2d9e1d52135c9d703de0cfc3e090a104ea40bc05c8ea52836011425082971da64da41158ffb275e425c89a81da817309d405e889b053600f4a299096803b0fec850826d03de0cfc00e844b08aa425c85380b91d4a0114071809f04f640bc135883b22360d2c14b8ffb118b090c0ed40b984da0fec850801d08aa429c283802303de36946d480bd023651dc7cd8ed30bf6018c13a82a10536197402487db22ce1be43b380b921590076136801d07f6428413681ef017a046c769806311c642b413a829b0092025c12c87af8df2429a136ce4d04da039c7528123139d09b672688a71d4a09b421381ef067e1ebc4eb8275205e22fc14b8ffb048200d446d8ed3283a425c0ed8a071042001c89688c491b707cc60793ae917f42ac35f89dd0ba257ea45cc5832142181426f859b280a276420c93b88f5f09b421381ef1b4a36a41fd811f21423e6c76985070bf602bca0e80e3212e09d4009804d009e04547978ffb053a063cb01824122ca1b4471686591b8109b60f7833f0f5e12dc13689d713aa09d481788b91da602bca0e80e3212e01341f68987138522e602e93af014e574a136c8b903de0cfc08f8ed3015e507447180e3212e42b40278ffb0482076c410912d04ea09b481748b9a1be42849a183fb212e275c4ea83ed1385229e72681ef024600cc44dc33f04ea40bc051826b2272031a44bc0bd21560a8c2438860911b121424390a10896425a443c27503dd219e242886690d70abc7694119814204640634867824a275a431c67524d5218689b909690333b4c45e901a8c0304f485043d1808a27820f7c3d103de18040e48f9a8c0314bc1e0908d1f36180416488188c0314bc1e0817f039636946d48b2313a613dc85086010bf621840da81130f5e20f494491032159218676981c5023e046c0c68e4d27c23a9241ed521165920664ef839913a11f7eae090a68f8313dc27889d48d6f160c6a0401d803a3a920f7c3d1034e07bc7cd81c716520b1460f41ef96360f4435b93a7165212245a7839903dd1e565f98bf509e22fda35bc5192142286440c43fb824e048409483fa87a336946d487950d6e0c442e883d10f8216146fe92d70336073c2858135027a04eca3f81171da63934752909700ba00f43ef881f211a3254491901a8fbf2b6456b83ed15b91f0e0ed8ffa8d6f1e543e187df143e289c51b8c8728420e7451283d305e61ada3efc7c316361f7c56f4213842616d240fcb1f162a0e7459647df911a2d3a3e1c7c30f291d569979097007a121c3aa90aa8f2b1f7cb0a87949033285c28c8bf709da4282409c6d70f4642aa3efcf9b0f2a14bc0e947af9426145c85047958f2a4db43ef88130f5e2c7c571839915a51ebe3d78ae315b22b845698d790eae10544778adb2342142c3d386fb21411ebe51b8a2d1032207c58e8b17082a13c43d78b18903f32044778d79146920661e885130b36428491a84df145d204e56a8b2316562c543348b2c8fbf4db40e78f9a8f6f171caa947b597de0e741cd8bca8f5f142c85043fb9da60fec75247a3a6de5b023cacb4d167e2c6c56f8669169d1d56a1c865d205e513405190ad018e1b2689c8c228d671acc3b945c9800a17242e58be08d171d7c62f8901109519a66bc8c8111dd178e2e5960e86db059c6c6836c8a7308dc7e644fb947a4e2c52643f782a250a21c2cc8114150b866218dfc82075024a03817b065903060608a7105c203041fb8acb15060e14549810315910fde17080c107ee2b2c1bb83a129da06144a68a83070a2b242e584fb0eaa)) (q (ReplayFast.packedGroup 6 0x9c480d409f8552084480d401d83de429c00e8703214100760f790a701ca027c32e86d904da109c05c80e528a6425c04f80e71d4a07bc85384d9003a17b4145834284db02e400e85ed0695039e14b813901cd07be07280b9013e57745d4943b205e0a5c84b8ea503de42844a1842705d507be04f80e501722ea414b8ea52876425c01e801d0bda5ac422a811703dd039605c80e5214209b475283fb212e50ec4ab43fb9ff600ec1fd848301a20fc63fc911b11b509b607290a112ae02e407290a11ff600743aa826c87cb054c2b940e59ff602e404f801d0bda0394752803b07ca115449990a687cb007405c809f01ca5a2c45c9096824b00d468d84da81730fc4850895707e2428404f84a11c9a049405c8ea507e2428439581230066027c32e81e305161934484902f0fea425c051912d07ca4cbc61190ad0ce2513439490d48e5744dc84b8483085a2cba1f8ce4d01723a940918033024a1cac21383f1214e093c43e87c083fb07f479747c19c9a049405c8ea50066048c39583f1214e093c21389cf024600cc04f801d0bda0a2c326894b205e1fd476980a3225a4f8c45f43f1884e1364752809f0d72007433f84492872425c81780a3018e1fe43fa8875225a5144611861107e22e3c45888d90e091cae72680b91d4a048c019809f024a197489b81ef214e570448987f90c9a1b6699086a08c9b0a2c06380a3205d07be752809f003a17b4a1c8515205e028c06387f5225a308c85691c7099208ac12a88188173049404f8297276650ac05c81ef2142128422e895b265e106c32686a7240e4e4a326c65d03c61cac36c44a18c2a11a637d90ac83df049404f82970942039a05cc125013e0a5c0738e4d003a128405c90a0824b39347fd824108d2045c0f7842710ce42843e08ea5024a204c84b882928aa1934a2f47c19c9a11a40f784271ff6090401a8879212e1f04a2b81ed0c9b193485781fd10c11f0641487f10f8121e608b898690cf109c08b8ffb048200d44338ea5024a425c22490a70986244c41487f91291219e7fd8241006a04bc76981f30fda208c43384db214d219e7fd8241091e076c84b41ef83de428400e886709f2007205cc0b910cf13cc59741ef88d239347fd8035013e00742f681ef1d4a21e48538867098521e600e85ed013e11a40f78ea51c9a3fec12080350ca2219c0ed81ed212e4a5c430cf2f05fa41aa0f7c1171c9a07bc0978ed310c225d4853486180ba07bc84b8ffb048225cc28a8291096e076c8178821014e27f2234ce4d1ff600742f684691d4a048c4eb8861084e049484b887909e6428243cc427089221e2430c01d13ae17b44ea84ef0a3a4282234ce4d013e0074430842708d242841fd84f313ad11a67fd85ed08d221e6853896309b52186726801d10c242841fd80b913a921862f6851c898f112489b409fa15625b4263809f114e393204fc4d9098e045c04f8ea5215621e443084271206425c22490a7049e21f626e894b1da5218604f8ea5215621f443048799d4a00cc8558ffb0482587c433c8290ff6046476984dd826a3e6a263c09f1d4a42ac26390a107f612144eb44c7898e393404f8ea5215600742f684dd0546514c84b89150a3913762638e4d013e3a94855801d0bda2bec446851c898f027c75290ab0246219c4eb89cf2142121c44b909708920cea04fc09f12d2007204fd0ab1c9a131c074902f009e027c250896c813f00742f680e3013e02bc769811f00ba23044eb883f100603e425b84dd0a324282263ce4d21563fec01a8241113220a443c87f1098e12844af84270f8307cc3e044c79c9a42ac7fd8241113220a43f88879006a00742f680e7053a02cc0718051212e131c85086f7215a4f8c28e8ed3084e07ca136c8c504da109ca1d909709e625aa072cffb008a1ae405e85ed09b204e4b5890a70486265c97280e5205e027c4c590ad2642147436b9431084e264a4cbc5ed02725ac4853824309b21ae405e8291205e262c85693e30a3a3b4c213844b014e264e84b93b51c5a25ac41085b9171e44b4456826f11121a8c246498bad621eba4c3c241140e01743e049759ff6393402e8241212e570450349739ff6194424786d52642425c35590ad0c9e40bc6198d5692c7090401a88290fe207cc37c8ed327c642b2234cffb091e425c32785ed0a3a109c26c8241006a1ae405e94571c5a25ac41088290b722e3c8ab912d0fe222b40f988891da612349f18469215a308ca7a8963205d25a685585ed12d225b638090a092d342ac4b48455067525a609c851c92cf011409c8c2e84db13fc1364963854e406a4afd0ab2142131c84b969112af1c0c853481380661fec3f88813018d252e0198119292a07ca4a4c7f1018e248e0038080868740bc1a189228d431be485643438c82028c48e847f0b7600f46d18da711a21fe43fa883110ea44b416783f104de308c9d7901b171e1a8485688ab056622141a1908c92873a94850891f8906049c01e891f01a2184432087f5214e44b4aee8941a8a240ba48ac427111a191c481891f123a046c85080a31da62454817486ba15a21ac8174933898620a43fd88d112471be476990ad02664f8a48fc03d024e120c9bc80d0923b00f4b1383ee922b115415790a70dea42b2489c24f0fde1be404081f3215a186e02f861b1da524262138e4d0246240c855803d2142) (q (ReplayFast.packedGroup 6 0x22f48c040e181660a2407044d78ec24f92234c4270a390846855833b203642ac2348e4d04221c0437b90a1067a42b2108c4691c9a42ac1088a5105461c04850848f0086425a234c01d042242ac326870121421bdc8568231084e112484b86c91d4a048c23487f309ad1b2638090a1000a084437b90ad0462112484b80370c8e109c02f8a51051240bc34e86671da61324097851908f60fbc5d288708ccf047ca33464da15600741088a51000a3fec14e88991042208c8ab884529ea42b41578c691da5186e024928c88d3017c23442eb80920cf422a851b012e0bac92a451784761e6a219d1750e764cba215c5810b0e44ca128c59d228908ee2ce93108463195c5c3422f845e38a4807422f845e08c411d8fe6845f386c1178e388493092484884331c850926215842d1c8d091e1238fd905e63c0a123c2f105fa3c4a122c2451fe6386c1288fe6848b092412282471c8d092683182491c71138e292871e80530ab401444c38e8e15ca24cc6f10046079c1569396801b126400644b98bd659ba254d2cb0389126609481231d39039e0738e45024237ea0ffc04903fd045686d832e81a3013c02b84b2819b033400180d080d70454035913e88d300cc040400f801e3112006cdef024e0032203c11f0246399a035c06b02290fc66cf8d8b0a6232221b0d12d221d0a161428e470496418a142c24f049a38e2104c4270a2d081e213840683df109c21696912125039e094811f1d99027e09d8f94803b08248508957003a0fc410490a103de027c5d48259052e471c752842708a2247c84b401d9ff6039c8538243041242840f7801d08f6081a073cffb003a027c0f783f1050a406c1168209214211ec073902f06c23a9401d812701a21fe43fa911b225a3a1c308945086c30a1480d822d08f6129c022909703b625ac4108427117a3b4c0959302850b19c432886a503ca095c8e382b50509039e1f88209214207bc00e847b01ce3a9401d812701a21fe488d8831055e3b4c154901b045a1892073cda51b5212642548c2105220d8407343f1841211a48504207840e3a942538ed9212d08260f783f10cba027c00e84a31d4a126c84b803d08f612e485686a5067a429c3208209205e028c067891d0ff21fd42138831225a09bc30b84c3203608e440444c38092078c03382530cf2025c15985050b25082604f83f1097242b419e90a703de1974024801d09463a9424d9097007a0a2c15782091da6094c46881dd203512e60f783f1013e00742518ea50936425c01e847b094240bcaee87ae8943028c36480ce87e307bc00e849b212e0fc425090ad03de00742518ea50936425c01e847b11a2033c76980a3090512860f7801d09463fec752849b212e00f423d88db104220a48ab87fb11a2033c7698007014640bc153901b045a2e9a0f7d0ab03de0cea241c2af205d0fee14482ad01cd0d2e024806704a6024a1a1c725106d0bae03188e283df42ac04f81ef05d625b419ec45511350bae855826d8dee42b2108c23520d5081e093803b229a130a0f7d0ab12da42ac7fd81ef1d4a0a8c103901b04220cea103c03b045a25644108829225a1fec5ad82068423027c7fd8257118a2942103c8d10dee21aa0f7d0ab013e007424e90970676010e7fd8043215602e480d822d12b220848ab912d0dee42b40f7902f1836001c61c41ef855e505476940b980ce095c4b3409f8172027c726801d08f607bc8508129040e3a9401980d10ff21fd441887ef225a084413690a7049e10cc7ce894b0c3509b600e809f017239340f782071d4a00cc23d90a1025203443fc88310fea44b4108826d205e514430b82eb2036017c11b821685d719c4352865d03c60ad412a91c7050b43ac138c2b30b2509b605c801d013e39340f782071d4a00cc23d90a1025203443fc88310fea44b410887ff05160abc6e38ed302860aa43ba805d0142406cb608237140a252c27180f884233a9472690ad29ea406c46f90ad1c9a4284094828b054e3b4c0a195350972280a103ce4d03de4284094801d08f6129c14b80ad212e10b4103845d15f1081e01b822b04aa406c02f80810fd61fb48ab887307de183c10b41ef803a11ec24d84a3212e3a9401b812301a21fe43fa883110ea44b4ac590a7040e406c02f823729ea42b40f7902f28a2185c10b420789463a9424d909703c611ec33a8255238a109c28083ef004618443259451215e40bc35591b7040d02e672690ab01723a94019801d08f6048c06887f50ff220c48968b5b205e1bdc85681ef855e3b4c02e82a92036039611b8210817342ac4b690ab013e393405c833b21561bdc8568657186e4e1c11582552036017c072902f01ce0adc76987591181039e42c83d914cd039605986b1050a0ab49d1885914cd02e619d809f051240bc00e80dd1c9a1bdc856849d212e00dc05c826b013e39344e682552036017c07282b71da622f4b4740e590b20f644e940b99c9a047c76982b5203641ac11b805f042220cc42d82c90679027e726801d08f63fec01a8241013e02e475288870246425c068849b0ff21fd4850911b106244b4a2b860f0c221bec8568941055e0aa47698cfb203502e67fd824108f6128c25390a10cce425a04fd0ab1ff6393401a824112b21bdc8568821225a455c05c8ed300ba230404f902e81733fec7268241006a25644109157056a) (ReplayFast.packedGroup 6 0xd342af873f0362575441c80090f3d0e160fe88ef0b96299c1bd86c307090d260a087d10f8a0d2452081bd837a2a9454d841515390d263e8814106920eee2e58a9b0d8626ea1a4c7d115aa274c95682c715d109fe1e2817f056a435c692414182820d2413f877507920eec1c689a3000a27cca7743dd8dc628ba1ddc9a307760dec4f9924887771dd400283c9071e376ca77427f8f8a0fac13f83490b0a00141e481cf296e287c4d79367145d09fe0a083dd06920f243ba838d2332180c2c296dd0726173c2f283bb076e05fca82818f071249dc19882e5044e043c43b827e87d7001451b43dd87ba0dec94143dd879205043ba838f1bb63fda1a4c7c502821dd400283c904d609b41c683932cf228dc138c005145a07f447791a1082a1d5c0028a1f145e0e6c084950b0f4d09b60029681146e0014516875703fa105447791692342001450f8a2f0736142c08487a704da1b7416c83b51c0e1352136c005079a289a135c005042f0b244d7421187d622248b4929883fb1afc3db41ed877a2e220a0c005014d04be27695ba814f1f2c51a407f820a0502021d26f0b8100de09081271bd100769b68e4d0086007408b8123023e04a4752812f1da5007601b807f014e406c15a90ad26da393400e8005291a09ac4f78ba30212558a053d36d003a001403f8e4d046e27bc5cf8037014e428427481091735029e00e800509ba27ba01bc07f1c9a007400280431da601740538037214e093c37c90ad0d4a0aa433c82110cba02b41388ea50de612dc3e040379c9a09ac01b90a1014e01fc9b6801d000a010c5cf89ef0df613a40a190ad04da2e6a01bc07f0086194405386750d2a3b4c726826b00fe393400e8005008600dc30a87f1015a21248c58ea4814f3934769805d003a001480d8237014e19b485340a79c9a406c11b936d003a001403f8ed312f2010c32886110d4a19c48e3864d055a1e54395859280ff4db4726804300fe029c08b812302523a94097d0a11f36128c0ea81130a31029e09780a712ae4282097c07f045604bc12a906b054e3fec9b68e4d003a0014b1a8983006a010c0ed81ed1692425c17e90af094e07f2097c0a7214201fc115936d1c9a0074002901b0df642b4533848300be007400280430596085c42388430c1e185c88d912d1aae51447fd82971d49029e03f80a7056a42b43d7807f014e0a9c053825500fe010c9b6801d000a58d409784a30db1029e1158e4d2036017c05390a70cd600740028216814f393480d805f00860d2403f822b26da007400280a707ba42b2053c6a50ce2132415786f3056e1d5438f890d025e58d203fc07f214e1a8436a8e4d1da60aa433c80430d4a047c02e822b0422197405384b704e21bca36ac07f214e3934769811f00ba08ac00e8005203619b6335821680ff08ac03f82190c21185602182110d56194430a84a305221b5230acffb006a047c02e801d000a3a94050918b0f82211c42284b70fde1fdc01b8d950195184676990ad1c9a047c02e801d000a406c1eec66d042d01fe7268ed3045601fc80d8255055208467fd811f003a0014817946705961844108407f8ce2010c35286511c9a3b4c08f805d045601fc247864d03ce1fcc31d83dd199501fe33880430d4a1944726811f00ba08ac9b6801d000a1f0c0f387f3199618542eb84a3093601fc0118883121d1fce00e800500860a44145821705963a947fd860f2a7e211a3e1c22b0c991f060508c792315029e00e8005205e029c07c87ff2301085e8c182168e57123c2c386a521d610642689321289a116c69f872b0e62102ca3b4795823e08dc00e8005006e1fc442482ca8db314640898d3c806f109c22481f3006e425a326c01d000a1934817424984921b62395ce351a7d09b6352872b0cf2079413691c68eb3058c8b1426d8a12161c247826c84e319e40f286f104e1126624c895c8eab1bc415b85928e571a94b1f80dd199500a6378802303ce00a238fc6a503c619742c946d9a1323914218908e8ccf496c38790d489a72fc43ca4499800a2652247c3e707d23562203c42d1c590f7639183dc87f71964afa426d9c6a1d3a03fce3525c5010e855807f00860aa4136407fa156010c81783fb0e021bfc37b90a1214e42b419e825504620ad4726842708923b4c02e90971182047c01b883b0fde01fa1fdc01d000a42ac021829d0dee299c85682b307b10846423911b1aad010e108901b080e12640218ea509a60074002822b067701848af918a808742ac19d90ab04561bdc38090ad21420abc76983fb091e425c00e80051ff6076c41188450596047c0218e4c89a74e747694499803a00148558211045640bc34e84991d4a028cb1691411ff6048c726825906751266855833b09320a7420390ab042208ac12c8e4d07b2199c37b8ed3056e42b224cd0ab0676406c85582110e024284247909709323b4c09784d2893340bc1158667117a393441082590f85101e855833b003a0014855821104561a4c37b90ad09323a9453382a3054209641578e4d1da6101c01982cb108a1fdcacc847b112d1266855870121421bdc85682110d261a3c344822b0db2096472684990cce3b4c09793aa8933038407486b10a0a12643794667803a0014855902f0d3a199a36cc48f212e0074002821104563fec0ed8823108a0b2c7cd811703b11b2609b93e08c9b)))) (q (q (ReplayFast.packedGroup 6 0x26ba062c0f1018a222c078826d82ba00842f680c1070229aa0c4c3810336104a062c0f1004200240628dfd0d6e06241369699157d09b60bb80c51bfa29320c4cdfd156d0316078800902ba18cc0bb85850042310c1e78ab7149a5b0406284f72d320ddc55f855f0876106428395cb1d4d03c616580f10eae05dc0ae80210012287c27b81fd0d7e23bcb628c81145e289c28396d3218503c62f0817702ba00840048a2d042e58ec0d296571bfa1adc26c80850b6e2b845a3852108ce03c437193df112629cc1bb834d163a06242ca421782ba310c51a41b18eba061c44241779a1605760ae81772d7e0d220cdc739033606c20bbc15d000a2a940ae85ed02ee03020d8c7390b0a008400485cd253a0cdc3a6419b8012437c65d84490e9905de2c280090e9e1c4442885e1004205742e48005036205dc5518a41153e2a6c3ab81850a422edc47788f90bbe221444f8a9d08ca170491a8a9882ef00141dd8aa282bb28dc5148177042e4b5c28580090eb61744ae38585001200840cd8e75004228b40048a1f145628bc518839b07da057485983b5144d05de51b8a29042e05dc1c6802104da28d20bbc021042e10540bb839304e228d2241c3b506e505de2c28009042e00841bd87a30dae21440bb8e7504da2cdc85a4177934616143a787270e6e1d4cae386870b3e05da20ad681042d10060ac854b0fc10f369ad91530e99010e2e38042869b1d5c3af8b1c8597008451641cb8dae1e8c7564021801200842c28526837b001416541a3814658aa010c5cf0012438c2f685850c0a34dc3048023037a072c62183cf00420d344d780c10e9e0c240d1434d8012008c01084d90b0a17b41a683cd01820dd41c0841514ea06142004415959a2a543e78abe879b17b40608385870228ea1a6ca1f146e28bc1a68a3483471d4c195928f03450d363719325097e23bc2c69272837b00242e785850c1218140e785ff03790d262f680c0837b06f42f680c1042f085c51441bd801216142e78609039e06c62c2800900f305fc03c874e833b0e0406040a79b9a519408a409b92ee0afa034c6ef261d019603280692211010e38c8043176d002604d9681014e00240a0c005143d026e135800983621f4451485ed0906029c3e88a41233e1f440538a410eea0e3cb4087d1137624ec49f85cb00121b0c54d817f0b9e0f040ba92ad065a0cc4022809b05ba089c28686e0814f1f140ce8349028200143e88009014e28dc3ba839b0b0a0e4c1c681bd026209d41da934929dd06f60028a370eae47bc516841503fa28bc477850b23422eec3d3859b03790d260ce8141000a002403b80a7146e0e6c3ab8349145a10540fe8a2f11de23e48d088810f4a1e9c2aa855b0dba04248738a2b09e24b721a4c5850282001400491ef026e04c41a4837b14450d260a08005146e1d5c1cd87750fa20e3c5138189079a321c162885f059a2884a62834d0d2218f410c82670d1215c415e829f220e1b1c379419d84d605063e587d102821324514414182821f440d641418fa228a43e881410f8a1f4455287d113761f4455187d1033905060d38117039e050430b87c50b0a18520a0c1a7022e073c3e28aa5030a069c3d08585069212fc54e94b702810d16505800513a10ce64f38005139506f636e834482bb0624345414195122a94551815d148100260a084dd0fa200240a087c50f960ce407981bd15450ce600487c50bda03043e587d1028229045528aa3035a0676544819d02bb320454d88ef03f900260a087d1001228a202dd2ad15d100263e88141137617b43e280c10012467c30840098c221f442f687c501820bbc3e5800902822a8c5528a8906722f341dd885510ae208c1c28603017e1614b6e805b17fa2a7a02dc5850b9e178449e893902ba016c54c9147058e295a02dc4fd00b5057629081870bc2172c7f692710a6a1c4c38b880b102a15548d088fb25e21a6c36f861c817f05fc03cc30922dd016e0ad815d05de1d4433f857924da02fc3ea80791c3e016c72c45798af214840c385cb1016203c40a887f11f64acc34d87130e2e14c4953861c8a6b14840c385e10b9649c4405880f102a221444e88fb08ca14d4a709552870b17b406085850709185e3e58b2a8c2b2cb458a881f190218b44778b2503fa52dc591461182821f443088a28869306145f787b5179618b46408be5101652dc1a446118fa2073c3e587d102822a8c3e287d1028216142e58aa5148226ec3618185153612fca5b8a9c8c1f2d5c4fb8b8c8b271c1c551455f952a0e7452640098012050426ec7d11451002600484c98bda120e3e280c086934f4c5f0410b87824fb40854009801205040d8c7d10f962a8a004c7d1036200240a087c5069203cc5528a41035a067608b85cb0b9e11ec3ba838f15120374640877711de2a7caa9819d0d72214c54e41ad86f6299a0cec93d12722a24432839d1902212c0ae815b10162414936881d033a06b21a4c5850f8a06c4004814106920e16a5b8aa513762a74533837b1512061c1c284bf14810e1616383848693050430189bb039e16143ba919f2dba0e3c1a48a9909fa38ec03d8385a55a295a1a4c93b02fe0f040ba899f01be08041fc8058836305045144009869205043e887c5153628a455281fd11de443442e91a1070a299c08b82ef06f62a243ab8185073a212c35a92c90f4e) (q (ReplayFast.packedGroup 6 0x2a1cb618a7e801b10ec0064013a26e18fa006c0130e6659a4216800d003617b4002893f02fe0f045b582e111d102fe06e80c2802705fc006800515122a8c49f893b085a17b45b581750b3e06340098201017e0df42bb8a9e888b2a8c2c98a9b0efa13cc67242cb8bde0b2a21dc18f001a17b45b5442d800a0034533441585ba0cb21bac37525651046388841486eb104438881590829003600687c706e91056166831c8823061c936875d0efa19cc1a7400d8bda00320d8c5cb0361032621680c887fb006c83343ed80123f8a1efc0091c9d0f462479400879b006c0604119806604621ddc181266d0ec62c3872c875f006c637439382560f421c8c01b24290e3e00d91b2871b006cb10431d80360c72190c01b06410c6e00d831a870f006c1c8438580360e4a1c1c01b07190e063b1886e8633006c7de4309803630b2170d64512e107fe6e68174838f021c958419f80ea23f2097c01b0631036e1e080da81df0c24612400181420002062c63718b1013600d82010642013414d400daaea105c17083af038e16fc00d817f2c8a031469388ad1c5645a40068a97152a24dc3ab817504022d4c3be8a8d0d72251a006cd27115a38ac455885d075e05fc198832d059a25bc16e9645255a071c2f585bf030e56b40d080bd001a2ae4566895510ee3472006c5bf1a4e22b47158187033e05640d080bd1156217400d875f069e0044133808505365974292826d03fe51d400640c390ee0a8a008cd27115617742df875f030e148444283e3115a38ac061885d2b5a0d3c0d0819f03be028c351815b04de20ec41f801108da03bc09740c5875e05fcb22890b138e26e40ba820106fa15dc2bd8085137a1ce4062437d80360d24897815918e50b860e383af2c8a0b844da8a6502fe0014539841312520d1c2c0817505b629aa170c3af05c1071e1d781c705c10dd600d93a685c30f5c00dc01b06ea0e1c170437b9902287a1bac01b07060e1c53342cba83e0b2a010c39b00410d36571800516f906fe0028a26831323bc5b188f880f32dec0028ade8037006c13f801b00f200241be40798702006c0048a70804321a440b910d234216342c58c7a8037006c03c8021146905de92b8a4c80f3006c1c08a72803701e40df8189069a05dc004801b0fa60e3c16c927703a6209a1a6c34d14cd062603c81bf000a06220dfc3750702299203cc37b0eae006c0048079079200141cc87d3059221444d78a310aee1dfc51681bf23e61e9c4708a2e837f16f4480890522d247345db85ef0e22445451540f1945a28ac8fd8a2e80f30dec2de938900f20e14520407986f605fc03c838107560cc40df91a7038620b407880ed00da02fc04290d111565b8408989cf025e2bf20dfc38107aa5aea078c17f07560cc41c08dcd0b7a00248d381c3037e20b403685b1017e02142bb90d10efe22b47159169125229ac93695532dc205d408980bd0d72206a05fcdcd13522f0203cc37b003600243e98a2910a21d5c2de85dd030e02fc49c8079153e1d342ba85870a42434433f877f225e0d2454c88ab115a22bc38b87130a6213e4442916910fe10d4406869b01e10dee00d83eb00360dec1c08a7486f7006c552434d86f62c521a4d5b729690b2e54d82cb15310cde002827f801228ca00dc01b04fe0b860028a2284ff006c135801b07865914002891b29de11146ed8d0d2979085e3ec8a2c839726ac3938bc48037006c1d687c710a20e0420983de8037002400d8aa0835b16f472941a5878659140e5401b803606260d68a8880372a8c00d81a50bba16f449c893f127628a452b8a41030e062454f85210aee5674868877f0e221c5c38988ab115a22bc6dc8e2b22d221fc938926d0d3614c4052819b1532161c3a881cb8d1a55e40e5419b89f21a0c20884348313061c49d893f0e7209b40cd8a9d0b020f0c37894932bd2184c4568188834b00240bf83c510024bdc0ec9505067e0e3c2448b6b020a1b1411280230b66170c08082172626069437382a904020c2413f829f0d7258fc3a885750b0e2f643908021165509c627c84e904e22a62165cd270be226ec2748271a4022a720cec5810e95066e2de819b26aa51020cdc4e90b7a15ec2f7840f0efe22bc54d887f0335006e00d83ad2c8a067200dc01b297a0f0c947856706121d42136c7392529085e469802f01f6076441641cb8bea069639392ec8037006c1e196448037526434786930d120e3c10c8ddb07860cac16e85f50f76479c957801b11d6133a0cec7c727360ec401187688337160494d8bc8831352d42bd8a9882ef0dec513415d87c6148c0d840f1814a1042062c1650afe0ff2021c5c71a0100860028aa2801314bc2f680c5018205dc213815d0012066c0d280850042010c0788381079a1b5c0c483ed159a1afc85a4177818a17b4060815d02ee066e0e580c48313010c0108ab8818b28dc021c5ed008603040ce80c502ba0084004838103360f340428189279e2c020e5c5ed018206260ae83c903110676136804282ef0e0458040f185c20572021c00902ba5abc021815d039a26ba021c00902ba5abc08b80c502ee057401080091886085c5158a1f145a067451281fd0d7e010c4778085190215642a48a2706ee03c20cec15d0702288a078c6d70396048c72e40c581e20314004815d0c6617b40ce89b481e30314004815d0c66) (ReplayFast.packedGroup 6 0x49c44a992b284db02a468b800d0b0235140cb40ab801a05dc2f6811703a202aa0bbc177041f02a40efd6611761065e8978bcf069105de0bb8a97159a02a468b8aaf0af60d244a9912e82ef065c92b8177152906864d085810e72597416d826d1a6a47640b18b87033d05de0cb925702ee077c4dc80a92742495c2e980dd041e2a2c41283f523b20ec4287951f0341083e2df85ef115a45a42df81850eae46941ca80a92c9607f62c0810283bf16fc0cb81850eae46941ca80a9274205dc4d08581001a17b439c965d05b64764085816319564fdc0cf826d1a6a2e1a0cbc15b001a2934054800d0b7e065c68b8a3d148615ec2f78349225e22ac45682fb04e1068639286e0832f02a400687391a5105de53a817724ae29920bbc00d147503ae15182a1040603aa054ccff002302140088925010a004405484bb14e60b84177800d0bda05dc1bb83a3022e3362008c0a90022065c2f6800d022e0744a118a628023077c04281a114ee2ec40084197815217b40068117032d077e0068a3d034302a400d85ed001a045c0e890bc825f0eb41ed40a983be02144928cff01520e9c04281df21a222b4715812f03420c7c90841a1a1a222b48b48e2b030a16fc5428a6306ee0684aac955283bf077c3e693990151077e05483a7025e02142bb800d09f6003418f8b6f27d62e120ccc049008e0c820cbc1d1198d04be2df80850aee434445690f5025e02a403ac3a32542530c1c7822705524dd4153828300ea46da097c1e903c604ba008c57724ae0b8418f801082ef00345b284bb16e502a60bb8bb10151063e0068a4c82ef02a43e3801b2c2903d617f8ee2815303d4054808502b6249453b415b801a28fa07ac0a9010a03d492b82e1150d03d604280f5001a0b845b740f5810a33fc2bb800d09f502ae00d90bc815333fc04280ab152a02140558a97010a03d41d780a9015607f43ab800d21a222bc43f88ab234215dc29085bf0bba28fc49b8185234a042444283951a6a119452a8daf26362a2c27c8683086a10e4a40807711ad02ae0bb857702b643440558a7482b715dc006925721a228ec055c8ab115a2174715916903bd02a6042815b032e02a454a80ab152d056e04285770a42061c0c780a927921d7c3ae8acc81eb26e44e3800d1362176c4e440a9810a066454b8a950eae434445691691c5622ac8d085bf0dc613a4b61943f25e202a41f1846b0e821cfc161800d126228fc07a88a30ff6056c4f88d2f007a032a0fec01b000a07c620990bc82ef2b34006817683bf006c2df83750691066686888ad22d238ac455885d0aee00340cc8177159906660c3875d06924acc0ac871105aa0c720cbca8f031f4344455800d148e3204560415f82be4cf20adc15b29f5057600d8cf0829714943989315089a1d42085c1e903c60c6a04ec6af0545010e7be8f78801b02742f68043001a07c204ec005001a2a94021800d000a26ec69388ad1c5624fc49d814b0bda07642df919915120b8404e875f153e056420084450b022514085414b801a0b2a008c349178d0036008818f001a0e7c8cc88c3242d00360068eb30021003600883a5031e17ac0bf921701da0e24b228331001a052c0ae8951033216042718503081a2adc27a88ab111e12f40cb4199810a0034008814b02ba2b3490b80ed2d86065ea278abe82bb12ec04285eb00220e240bf89a90b020e94b22818f0662140c021942500224bd44568e2b115605fc2f583a5066216041c489a92c8a063c281921701da2d4c55c95bb289e2ac20a5c00d00220e940bf83312c8a0e240c780430bd6271c4e4890b0eae065c04285810a0626fca12807399ca07f2006c011074a05fc19896450712063c021800d0bd624bc4db8073010a14942c087d714c60ddc2c78735287a030e1638a5280e70044006921701da513c0614011802200341d940118022066454b817f0756010c4dc800d0b02559c1968a950eae16fc693888b115a2a348b485d32d061dea008c1992ace00440a58199075605fc4d49645065a0cc416681872b5a160400685bf1a4e01cc4568acd157245a42e99683235d01ce3af820f0bd6138c039840d030e56b42c085250b7e349c45588ad10ba38ac8b4834f013a0684051815902ba2adc41289452b22044c469415d83be16fc2ee815d2aa649a435e86bb18361c4438a883b0ea222ec33f87410dbe22920a5c1990a5a010c4e389c902960e5402192ad136605fc4b785eb09c60cb44e38581001a0df42b2842d281233343a18284885b167c2e981c5137e044c05589c086fb160441b87530d3244842238017131231f20ccc011010a057c2bb800d02d60df454b938b152a1f3477e8c4303310df600882e182be22da008c17f0756003400880850a4a29dc0c38043136e17ac2c09567065a0cc454295ad14fa174c68b89a52811004600683ab1a720034543800d008626dc0bf83ab14ee0cb4166801084e3217471591690915010e94882712dc2001454484890bd605fc13896e1000a0b849618aa30eba065c54f85810a4a061c54e80431536345c63842e1adc20b2e002800d14f1010e02185510efd052e3af85bf029509c600296e10bda4a445b58a890b3e062c1388005001a29e42df8401013a38ac45682cb21a215d43cc8a9e84e35b84002929115122a943af96710b7e17b43e98383088a007413886008187))) (q (ReplayFast.packedGroup 6 0x79c3ee427fa2a24b04386879c84d32f0c0028b0e8423008c49f80051235008e01181c283fb0a840e14021804248e20f8c2d906360ed41b593c30e39077e3b790412aad07366958f9a8387070c5388a23000a299c3e881cd0bda077c42880c083bf288c0028a6703be0736511800508260de453341c3944600140088a66835b1d5c47340f581ea042a0d4c7d31fa906865ef8005167d063e0028b3a82cb079c9b5416381aa11cc408415d8c560cc419783512581055e5ab8005159d0476ad590cb0e064312089c227065d042e65386fb0e02432207ac6f90e06430205fc0f51dd502ae17c8f4a81530aa4493401199fe00440118a7280e70bfc7df40118eea01cc01183c900220e1c0f8401180e6008c1e48011003607c2008c3a700461dd4039801116061d5c04288e715ed01ce039800d017d01ce0398023147501ce05480bf030a1dd405583a1176216f401185dd14ea1d5c0398a6b0ba607f4388953b0bc606b408e88f9017a15442bd89b5114229a4232898c817f008c51140a9804602a42c096dd02fe1ce408592ad02ea05940d440a98b7a063cb3087750151008e67f802280eb064c13d8370804702fc03a8023079a02fc13f8022817f008c1bb80ab146a02fcb708112817f16f4011807506ee02a6055838880eb008c00d8bb08047044c6988022809b13cc5754023809a044c85e81cd159201d40268023022642f40e696df14962a4c55a8669159501d603a80a9009a0e9c060404d815200442c080ab0046044c05f873902160e8c13a93dd2952013416f83fd239e0f5c185949b057e500c986944c817f02a41be80aa8153044c85e81cd1466008c05496df07562c745708b5102ae2d02054ca35015201d61348074815316f408990bd039a0e9c0118211010a43444569169146e1d5c512815d1459008e08990bd039a058c5648113217a02fc054816305c25b7c06e8cdd075206841ba8ddb07ce0fa4011813d253d068608981cd26da0ea45498a4b159629746438865073a0f4c12682cd02b2421c3a1831c82c702a405f81c3015502a608990bd039a28cc05f811301ba51dc85e81cd2dbe0b841d5896101521604b2e82db075206840b193f685c302fc0e1c11301ba51dc03a40bf822642f40e696df07625b7c08980bf05c2037466e837b2742174c4d081c286f70dec04240bf817e5b7c06080bf06fb044c85e81cd07a902fe08980bf01ba33741d18cf5273e4f7448d837c817f044c06e90bd07b64e842e989a1017e0f6466e81c38752070c39281fc8713289c1c48a1e817f174c2c0811301ba51dc3e381bb26fe0d0c3a9838b1caa02fa1edc113217a073404296df07b20b841d8837ba1a228dc455837b144d0f6608980dd19ba0e8c9cf82750c5e45d4a0284ad026a1414a838c3b057d00b600b802d02a204521ebc10914f502a604285b901562c74054938916a10f561088010879f1a2495c411399fe044a1d9c5ab0b4a490492d43b1818228ca1c7d25b28190df60fd81f904510dd6b228219251e0b74b0441c3ac8a1a120aec7192921044e0ae801b2c32044c956838e82bb0dd40e1815d1a5a0df41708b4c86fb05740e180ab1469070e0e1800926da1f440e141d181164cc20e1c1130386057405583a9255a33e40e8837c8387044c95681c2875f0c840a8831a838705740898d2d07524a3c16683ab03862b7a1d5ca1f0b7a289c1c4d389146d070e5a78c871635057608992ad08f9044e1ba81c302ba2bcc0898bb5001a07420aec15d06eb1f44004936c82bb070c1ba838f001a0eac0bf897d13ea25ec652896f0182467c20a8175172205741a38baa86eb28840e1c11303860f541e783770036002460082e1135e28945138a33146e28d41ba84ff115a1a048b480852c9620da0e1d61903850a0e20892b283870e3c0bf83ab071200340e18283018210544b79645075e05fc4a68ac9152605d41a38ab502bb21dc0ae43af801a2712141c1c3001a0a0a0e1c3ab03850eb62c39288874b161caaf438f83a2044a097c12f10010e2616389ae86eb13fc97a41c38f8e0f62097d1b9294d044e089812f284602ac1ba411386f204bc4d79423146e28cc51a85bd144e4e2450f83ab02fe070c07684ff25ea22ac08985f3145d0df61e683d686eb0f3485e40a9970602a4570434faaee435218fcf910e063e4a170c0ab01810b5600680c0859708ac7b29517046e186c70b42c38b62167c2568297095509c61388e0d049e3d52116c22d048214e2116ce25045a38ba142c49b19590a0e20b80c084e3090c1208e1284db13a427f89d884230ddc1d1942304ea31740e8940506d21604a0487250e6a1d0c10893490262461a108c275280a1f8c1c5939f01ba04b462041a986420c74185967a831f0e8400d94ed00e902ae05481df0155056e2798baf286a4bd2055c15b01562a520bbc4f30d7e4bd44568e2b22d24844322871102b208442a640ab82b62a5c055815b151a01ce279807282b705dc92b815b159905de0c7815b82b602ac92b8bb91571056e055800d17722912055c0ab1762056a08ec1850b7e1d5ca9d85e3035a23bc47c8557221a473408e81a882b705dc0ad8a9482ef05dc0ad80ab0152174c2df8a970752349c3ab81fd11e222b2107cf4905e63d2a0adc15b24ae09b41078acc84db05dc0548271115a349a0adc15b04da063a138ce2b22d2) (q (ReplayFast.packedGroup 6 0x1b340e1442d8d96070a0fdc1fb0385080e10181c285370a6c0e140d381a6070a06cc0d9038509ee13d81c2850721946408c8702b223bc1414425981a070a1bcc6cf03850d3e86f85cd0afa00242a58731262a1ca41bc879700aa1d9424d9369069e151a1c7c38f0385105e64e81c281bb03740e140eb81d6070a209d60303851046a6181c2881b0ed483e43a186aa1d421b0c3a11f9e3f4c17a8fd08663455c1b04211870a0cc20f8c21103e1077e10881de876708441d9438f84220e3a0b2c21102c90d3e108834e81d70844075410d84220432203c2112be10ffe108957a82eb08440ba41a584220692053c211014d0ff61088666822b084408a43e9842212e21f3c21109510f8e108938c87b7084443b410f8422043a0ffc21103fd0f661088bc081b7084406d43d78422320a1eac21123790f4e10892ca87630844b0443a784220ffa1d2c2112b490e1e1088770845308441144101842204021c2c21121b50d6e10886ac86ab08443c0435384224bca18cc2110fb5070610881c085ef084492d42a3842246da14cc2111c690a3e108921884eb0844479420f8422479a0e2c21111a506e610890d48353084431d402f842200ba0afc16702d60154b6b40958546070a039c275038501be5bb800515b101665ec8bdb09ca2f8a026c15f0b020844107865902be008c1c1836b00121c9402686a50c760d4c04a404d841e057c0398023070a0a541c18009009a0d4402c87d30fc9016601183830e4a1964687404d80460e0c9a7815f0a4a01cc0118385052a0e0c00487d30fca0d641ad804d26ba12946c28d0905fa328a026c00900461f4c0af820f0e4a19642928073070a0a5414782990706006c9e886d10d5206a4ac68597009a002466d82f6809b0e0c00487d30fca0d6400d82f705aa485c8cc813106d6002402c8c7d037215c40e2810700de04d421291591e72013457841b9842215cc25c81b921e50bde0e994488353008c1c1800900e60e1414a87d30fca0d64107815f0a4a14fca3485eb0351083e0af807300460e1414a838300123cb4aa385810a9a196c83887d3185102fe05f820f05fa316a107cf8906063d2a0e3c35505ee083a0afc38700e6008c1c28295070600240af81d3038e0d543f083b906310d567748eeb05e23b8a18ccf171dae0f2c17b8eea838f0e1414a8383003600241a883550631057e108815f070e008c1c2828f0706006c1b583bf06aa1d448f186510ce21a943b7863a82bf08441c3807300460e1414a838306d600242b383a50e8a1d24796815f04ca0c6490281c703b10c660e980bf0fc23b5c18182fd1f1102fe05f8efa82bf008c1c18385052a01cc00483a50e8a326c1ac8387003606ec79687bd0e92159c0af8911056a07140e9959282bf0e1c01183830b0e04bc5108009000a0c645cf8b9d02be2e5a1d2c38700e6008c1c2829507064bec1a887e4870f01cc0118385052a006c00487d318521f941aac6592ad901ce00d807302d50c66004800506322e7a1a9c9ab0fa501ce2c0807300460e0c1b5800906a61f4c3a8865916d10d4e2c0875300e70844011836b0012194403986710d4a18ec1a987d306860e9a1a9c21100e619c41b586510d4a18ec01183830ede008c1c18743073d0cae5069589141d01ce0118383065601cc3a187b880e7006c011807300121f4c1a1816a865701cc011876f07050c6600284e7124a2d5a0d4c0230012074c195415d8fa62ab2064c0c9187a340a064c2f105fe358a039c023070a0a541c1801b0012529c3e9807306aa0d4c1a883b7155a556c3a385430192147c6c28d0905e235a2064c21100360e1414a8aad2ab6150c2a2831906d6002423d88770cea25fc1d2815d288e15bc63e85b503a6124c3698c0880e708440118383294e0e1400d836b001201cc06488770cea05740bf81d2819308440118383294e01cc00487d30ca20e1414a801b06d64f4436891010d5203242ec955b155a0d640d48d831b0a459a0d4c1a90b6a379417f8d068353342417f8de68193084432886d10d52008c1c1801b06d64f448808009294e1f4c1c28295051e0a642928387155a0b946158c7d03a6006c1c180090fa62ab41728c2b06b2149429685eb05aa485c2da8541076204d406483d320de41dc2038e4081931f4c0d4900b1d2240048048e250146192c06443d385fe42e47588e5f218e40e432780a301910ec600481d8870f084432886d10d52008c1c1836b27a244040048387075617acb3143ab80120b2e01181d280e7002401187d3070a0a541c1801b059601cc1d5955a80e73e2c0398f5c875700243a383870657002401187d3070a0a541c18cd71f163d7428f82f106b23de2165c211052a006c1b5847b10ee19d40ae832b096a15ac2b7835906b612940b5852d0ba650247d18f5d05960fca1d4c3a91d320be474a43a985e20bfc74b43a7803605aa109c28104250e8e41b816a87430e8481382f120490e8617f82f920450e2e1c583a1207e0bec83f43a187160c041799058873b0a9c09f438b9e823c5417a8f208713006c004801115050e1e2a185d886fb3f7480382f51fd10dee50c837b09d213b450b437b9432285427f8bf686f300248e4436b86d60dde011893a86eb3d747bc82f91f7d0dae002891885c351dc0e1429d853a070a16fcc1103850b6eab7825c859b16749f942a18422) (ReplayFast.packedGroup 6 0x139c5f341df873e0e0a0e0c2e71355068e7d58f8105fe3d4a0c7c49f23a106360c68f05200e0c047f4418d831a3cdc17f8f1e831b0bf418190748313013414a801b00b21e4c3c783a31851058e73f811b1d71042e0608b28820713fc27c89e881b713cc274818f01b50136026805881b713cc2748bdc80ff00240e9402180fe0fac010826a80ff496403f40d5800a26ba03fc0d5067e01fa010c33701aa0cfc00283c900b24e2471f80210b6e16e42dd84d9066a0e0c00d836b146228b451085810a961cc41bc8163043200b4a0340d5837e03541bf80da81e3001451840db800a28c419b800500b20dac86888ad146a45a42678719035a28dc35c94a70772396c1628a2d14421b9c624915d251e077c0bd84072ade12e206ac1bf001203540028a3281ab0354002837f14690356002801b01aa529c1dc86dd01b60dac1ea40db8b02040c3a885d30cfe056c51640d5800a0f243ba8009146e1f4c1a7407f87920e0a02cc0590012006c1c4826880b3004402c801b14f1016e011838280b3016c00d80050792016403f8b050706035492c8b1281ab001471f938909e613e42dc8b0b161255c4586407f8036001403f8b1300b20e6c1bf8b110b7a1d5c0c4877d23aa1bdc3d4407f8036001403f9225162101fe00d800506d61dd41cf83bd294e1b9c1628ae503be086494783d50e860b6a02dc00d0036289202cc01b00b2006c004801116d901665b3800515a1000602d860b000200341e6807f00b2141423791e1003a428444d895680b3000400296e100b6182c00683cd03c6041400e804902fe0f0400e81c1038a04f40448059214101feb70805b0c160004002800d17da01fc1e690ac80ff1b74371820d17c5000602d860b2dc201fc0c680d500b6182c00086dd041a042c2de81052dc220f423d80db06a60e4476d857b0bde037445781432b5621fc162825907022bb206dc1e301b5000602d860b146611ec00084f909d203c2000c1e300b65b8403f860b01b6041423d80dd000206360d18105031a00720d1c13d2ce1000608b81a7218a3b6c75481430002226c41a81a3217d0e060828117034e3aa40a1800100ee20d492381a397f20b3c80f418da42e0e0a06ac05b0c1601fcb7084d7146901fe02d860b00fe175c3ba805b031a0de424780d5034645d416283808347016c03f80d5091e03741bc818d0bae1dd423d822b03f20e041ee822b000a045c0d18ead019a028c3fa912d04de308c34b90cd07b21bca0d1c1170dee1a7437f84651d5e068c0664465822e04142328eab1dbe033489c88c088cb04142f582d704aa56cc33882b9258a06dc88143dda06a1c0437f90312066143c9e695e6870303742f5847b096616a42d883dd070240d437f86f7206648c481b4381800a045c06687f5225a028c1c08c1b21690f762d885a91d5a1bfc37b8eab24623aba1c0c5b10b52045c2f580cd007a1fd43fe87e707021284866910307b319e40829021117a3b821c0c6470d81035600d80d4831b5b840c68b2905aa0634b708b29079a016c39983790f2d0c3e1db836e81ab0de406e84a901aa1e5a0c6c00d2dc228a206ac5af0bae1e2439d84b32d4a44ca03fc05b06f20a1c649830e80b75b8406a804f0092016c0e4851100fd016e02d80fb800a03ce0068aa080b7063407d80f316421a0c02d40f381e6035402b931507010e4659c86e316610e0616283dd070103ee07980d500ae4c540c680fb16520b141c0c1f915e103ee02b804f11060f641c883810bae0f7407d8b21107a2e3c207932d11fd0f7602b804f11060f642eb82c506f207e42598aef15ea11b423285b919a62b9a1eccb25058a07e457643ad87ba28da1c8c38111aa46841c88b29169e2d148f995bb1ee62c6a1c8c8dd239a23544478b8f16962d0c59986e30bde1624265438186a62d142728b3486a713e42748b30831b03cc06a80570915042e5a786e31689035607980d50a1e175c0f185eb06f2122c24784c902c616a423883d3075a113437980f481e703cc3e940d581aa175c1bc80dd096616c418740fb898200345f340d58216035407d818d04ee5502085d13312421f4c0f183d302160e0421587310ba60de406e835304a20e448ba43818e6210ac2e9866303c6126c1a9917507220ecc3a84353803e07dca03410b83c644cc49087d30e62551c21585d30a4a198c2f583d9005e082c0c5815107020d4c1d040f581ea1bfc08543538c5211c41a943e7855a0f9a26ec67d0351135e002800d17d5133e868871929390d3eb18918e83871f2c1a7407580ea070a264c805038505960b281c285870b0c0e144bfa7ba070a203c4070385027604e81c2850b0a140e140138026070a1fec3fd038512f626b81c2897352bc0e1417182e2070a1edc3db0385043e08781c2843b08740e144b58fc6070a254d3e50385124e66e81c2891f53240e1448b89c2070a244d33b038511f6b3381c287630ec40e1446dab1e070a235d18503851116a8881c2833f067c0e141018202070a013c027038510ee87481c2837306e40e144398d8e070a14ac29503850a5e14b81c283f307e40e142018402070a149c29303850dfe1bf81c285130a240e1428d851a070a148c2910385037e06f81c285170a2c0e14287850e070a13cc279038509f613e81c284ef09dc0e140d781ae070a0fbc1f703850a7e14f81c2886b))))) (q (q (q (ReplayFast.packedGroup 6 0x78c29483db0ad6044a020c52500164cbc0f1856b06460cbc02082a503f901062b5832f0a560894203400b81e2006c020830b001635ac35c820303c614a4070824d046a364c6898675035203a413c856281d30acc19140e181d2002c07881f7004603840b086bf1731058607480e101e207dc00580050d7e2baa074c0f1003601040fb80e91ad6008c0b08ba1000a2bca0b0c24b203a3062074c0f100820c2c13985ab01e2010400d83170b321e74145829703c614a40dc80530ad2158433a8160801703c4020830b0ad60c8c19780e9054a002a074c0f1003635ac07880410616006c133856b065e014c21381e30ad215846cb829701d2058622f845907de0d2a074c2670ad60cbc19185ad0b5214ac0b082b10176029c6c58c451832366c631803d0146092c6118c0f03e50106078801b084e078c10a80e9001605a4801829705a211546448d8b18c6365c6c780410c8e2304240937110750b4614b82d081d303c4074800e842b03c417585610ad2117c00d821485d705a4078801b07e20bac18a813b196d0c560f1852b0ad2158418a845a85d714944e180f10a4a008c0fb82ea81d30384074431581120402175c2c705922e720b4c0f1001f006c00740f183c605a417580490ad21584ad9845907ba0a1c1f7800b03120c5400488e501e10fbe2d685a90a56022409980bb005d03c601181d901e10f7617595b3009205a40f1852b0ac20f7433087ab0c361d4c9e0878b005e09dc0fe43dd85d656cc80942eb91ca0bac0b483dd00120624143800b01e20f7414381890ac215a422f865703c61eac1bf86870ac614ac29482ed06460acc4c843dd8ac215a422f865703c614a42cc83fd11ca0f72175c2eb0ac215a422f865703c614a42cc83ef07fb1eac3a18687071d0fbe47282eb07bb14941f88084861f16b42d5830e85d7008c00485ad16d6074a078cc35199232f424380f082d3008c02785690ac205a422f86932b2905a69d985ab0ad216642b095b308b204e4149816903f6404c3d5879b0f96076466486ff198905a6027820b0ac21c72078c525186a32f46688c750146033a070c5a90b3205a425981e30a520f6c01180f10a1a143c21385690ac21a1c070845e82d30a4c01180f10a1a143c0ec8cb681c3076465e847b03c61494295804905d605a46628c750c8201041f78871225a0f7414b80e12006332400588c118a10f762d485990966062465b40f18b52166425582970959021604280f1153d0f667eb8ce300050eae0a8802e84db0eac13684ed16890f56295814f09490f2618592c0875709b44ed43a9a222024a1d1c37b19850e261c48b0687370aa414e43918f7e12f21c6c1bb29250e260028a24870f0dac1c34333875e0cca1c0d64504210df63e591ec805b0094016437385de213a102c20505350d9e3448d1e8303060420642a18e1a0a82036c1e500d901d61bf807483d307a438581a8833715ec0cd4361885a0ff2175c25905d507fe0bf81fe86a7001451740b581be02d219dc0091a92375c0b58151281d0a861b386b280c7018c150416382c604840938e60823f259475c811f1c2102d60fc8094806f307401b80b48667213c1748dd6816f02dc0f382a1070a0cca146c379095d01b6057806d005d09ae1e78298806f307401b41c78012074c0e340e3941e00344e940b1898a11e2001c0031bae00240c48fdf016209ac380837d004624d47a440b19bae062405e829f1bae000c0c48fdf0dee3f84058823505523f02058c2af1d7e0ab41548fdb1f820f2c19d40039bae0bfc17881891f861924001826b007602c4812823f0dee515482d882910460abc3fd88451d962344064c005231502c66eb818904ce0a7a001cdd703123f0c17882ff0006375c64d802307063154146800905de1bdc0ae905d20b61db43d88d8d06e5000e17f82f11bae06247e1800318aa0324380905d20a21e1c3c880b101c604ec7bb40039bae06247e1828d06c21a7411f8649004611ec1a983830eea000c6f843539bae002417f82f1004603741a9828d06fe0efc0ae435383aa3dda17cc2f905fe0bc46b242f99a0a0bd4671426b875209aa14acd8105f2339a001c8cb119a44b488d8e87000609ba00cc337052a00641d581891f6a1bfc7dd42958012008c3c687d314520024550838306d6016452089250bee2a7a0e3c059066e1f840b8cef50dfe3bda00cc7470e860eac011801901de05c40e382e50705071e02c93cd069d05c6385822b0312016400d9121071a0cfca248f6d1f7656cc12a8e17052a3d92077c18900360dac0b587b3100e22d40a8854302e200ba021c0431f15006607786930d121d1c3a1868f0756062400d836b004600640b58c07262a1c942a1838306aa05940b88d8d19ae3eec87c95e08033008c3a183ab0456062400d8059038e0a1cad9825506a6152c1c1833f070200647c543819dee380477282951dcd0d4e02c834f866e1f8477e4337800a0cae0108a1e81df1a3c1d580590036166429285a10b5216ac3d5837f01de05ac181ccb319620bcc63a42db85b61bdc37f8f3d20aa0bcc83d42dba0f20b6c1798f3b0df23cfa16dd0530df2415a14ac05f11510266213809884d73a1417a8e8e84d33ffc2188e22841f083c3de420d9a363a1a081c00906560084081807881573e240558f6e819f00f401191710a6221ec3fe80cf000a) (ReplayFast.packedGroup 6 0x504410a835106b20dac00484b9021e134c035407980de00c434987490e86003c011826706d6002403c838313c61f4c1a88215017e4ba426685730a5226aa05fc0bf07060d5c026801b052d0316081851d034501e603780310e921d0c007802300364ab405f815102bd01be018863d0e8601640078c9b00621a243a4802304ce006c004807900de16743c8870f070605740b283be80f31d0c007802305b100c63a48743003600c402d8791018a01e40a6831280f3003c3a18031018a016c3a4826700b2006c03c8273019501e63a18031018a016c3c8874900f1032e0af816b002e14ac98a814b0d3d03161338023001e1d0c3a4803100b61efc02c801b0012326c14080b1018a17ac16a92410d2a49f42268453031a09b42458216818b008c0078743017d02c60bf80be80f3006c0a883128063008c004803106fe1f4a037c179062501ae1b58059001204042038db527c6433c0c6403184ce1d0c018403980f213cc037403186d607d2007c00f0046002401881d30bd61d2401c801b018a56c400b9687002a45d414981892b66008c133800902fe04bc3e9879106fe0a041768573248218c434a8443028606d407f40318e86006c06291752b62014c898800f022e00c414982872b66008c0c48059001201ac7758f671cf63e147bf8f890146033a035c06b1df638543f0824b000a2882035c3011cde3b9c77b8ef101461a7424380cb0ff21ff443a87e722e5003e01c802304ce0dac00787bf03820e0a007c0090046076400d80c522ea56c43a4801700720a4c0c482872b66008c13380090fa61e441bf828105da18ac34a806b0bd605fc055845324fa003c257837b129d01ae00b801b05da18c431582812d0e0054ad98009032a03fc22180b101a214042d186f300d60c9415f40b18a32179c93e83250b6a0c9c05882ba81ff12bc30c856d08324f2a062c03905260624143801b2b66008c02c800904aa07e408586930e861d243e98791255a074ca04816b226603140818fb11de63e041808faa818b00243e987910d26052409f80c5070203fc9ab8514818b00243e987870e860adc9fc80fd018a0baa085c0390046099c14a86710f7e0e0c1b582e707fd00e600d803900a656c412a836b005a261201cc29303120a1c02c82f100b61dd43c682470716311c051810b000a152c1798c1b107620fc89687ef0ff600e416b42f380b20a4c123818907160a1c62380a30d3a0be417d82f305ff1a4c89942f9807a0be217dc05903120e2c1438c470d3a0a4c12380a3003645d4ad8803105e60be63238487119d0bce8368f1d05f640f2175c36b00121a4c1aa957308ea1452085d17b05e2016c3c682eb0036008c00487bf0a96042c0c3c18715aa2cb465f84c0830f01640c382f316f24344877923c85e701644928be885e30cfc3a182eb85260624143801b2b660164123838b188e028c34e95e3107620fc420912d10ea1fbc3fd87e700720b5c7028f230066048c8b980cb1e3a11ec24284c71e3d0b5e02c818907160a1c623869d0526091c051801b2b660bac17a8e03049600cc09182d685d723d40198123019611ec2428487120e131c799403980b20a1c6238293048e028c0c4838b003656cc476803905d60c041798e37209e092c091917500fa095402f900c85d701641498247007206241c58287188e1a74051801b2b660bac47a906d0246032c23d8485098e241a175c0390146006cad9805905f640f47199175024608ac16bc0c7000a4502123c247118d09ce17c827284cf008c34786570ca2194c32a82d704cd0b6602c800905b10b5e31182d700b2002416882d983a6000a16bc01b001204bc3e9931502d5099e13394ef145104be3df812f0705099e05f80ab80360b541e2812f2446016a001c0ab04ce3d6c17882f900050b4600d82d1258102fe02c800903a602fa168c357052f280414f429580360e32139c2951aa1033e24380ce84d705ec2b9418186d60604017426785fe0bd41ec4247848e3a5c1798e98848f0c0417d8e94842b0d449a741d182a22612007c00f13bd05be2548379047505a62e885850012581c1be8723071d05860038a0682270b1c008410da1c209fa078c1e303ce0a72074c4170f160252071c10d0a6d0386187828081ab1e0c3b940a7848e520a020c6b10d4a0a72008c0d5004626ea007c00f0082004400481d923320ce401089ba808301041a28041001e002406a89d301c6495c4f340418022003e00487a1079a276a005c00b00ae149499785a90a5214ac2cc800f0012006c02c802305260624b52804106fe0bb40b781d9060501060058525001e006c149818905ae198c29485612c39003e292800b265e078c2d485290b321584020800f0892008c3a186872daa0f6c26480e8801f010400580570a4a4cbc0f185a90a5615a42b5856101c2118400783791022101c06b81d11312029a007c00b0a4a0384007840b0df9003e020800b0cc614a4292873d062e003a070c0410a4a002c331852901c203c439e40e181c203c618b800b0a4a4cbc24e800e81c31494005932f089612740f19175092609aa020c5610ea20104292800b0a5214ac07083c905da03c4205800e81e3002c2cc852b008214a407082ed0a4a112402b932f0b52008c2648d970e0207fc0e78cc081d3076466a40e180160b648a3917480831494005932f0082)) (q (ReplayFast.packedGroup 6 0x3dea04ac003196d020e211857300e219f203ec00306f20a72030c003045d00fe1c2832c806700fc0018f9500fa0184001909b024e3a840908ed1025239240228033283611ec163870309fa428c981839308a20964849896b1fe901f6011803303b1018626c83ec809f000c14e403f802200ce0018033215200fc04a86fb013e426a01fc00302ca00cc01f9019057a053c00181651da2018401990a928e620d440186fb21360a240ae800302ca3b4408b8ea1027e028401183df23ba03da01fc04f00fa000c75081651da200cc85481170df600fc84d825510c6109c22a8e49010656a203ec003006642a411586fb007e426c431845502be3922027c003006600fc001804f006642a40788d971b32095432b86750d2a034c1c286fb08a6426a019c00301e2365c6cc8033203201f407d825505520acc11881fd2112161c0278c8f0046034c065811920ca092c1c292791c910466001874320ca0f2c0d281f103fe183a07dc003214600cc80c80fb055205c40fe407d800600cc1cd90188067000c0198f9480ef054c0a6831c8067000c0b28ed100c201dc09e8e49046e5224001807702763a8409e8e49006608dc0b28ed100c2045c03e40838fda1fc43fb8849037a046203bc00300ee03c40b28d971b32020c0a1809503fa012444d844708ae15cc0b6c2770709020e001909b00ee05947688117026e392411b80dd02da05e47fa8289205a22f43f5808282f308dc030803501021fac3f69157104618920b6c00303dd03be32981e880ef000c7ca8003214601dc724813d02d901de00181651da20b3c41a88030fe208e4030811700ee3e540bc8ea10286025405095a9047a03dc2139093034e44dc28880ee82f3000c0b8c13b02db1c0c84d41658006059400180fb025a07f484d82af0df642a20b4c005165d059609a8f9482bf092c832415d827a3e520abc0030272514c04a414f846a419207dc0031f2903be001802309d5032e00190aa8183000c18f40bf800646c202cc0030491010e0018da48043000c850401d80063e4a00dc0031f350066001809480130074001c0090046000c00d876b0085002601180030032008400280088043008c010400983be008c00481d300320624001805900360dfc2008efd01964eb40b540aba65a321202dc03b041900060e9800103b1010e001804301564f3402d40ab8032002405588b323320062055d2170031010e0558009003605ac02180031dfa076400c82d500b24d2c5198a311456232499e8c27000228b2055c0ab0086006c00c82d502d6000c02c8c8b1e4902ae00c800900f1010e00480590fc2006c00c82d5146628c451b81ad146a010c51092ad0031010e02c833523460dfc51340198006016400d800903a600640b5834e80330064010c337145100662c0852d0012074c0018059003600840ac80430456030400c8f5d017e3e8c0c483f31c5a3eec27784870b21006600481d3000626140a88f790032000c02c8fbf05ea3e2a021c0210006006c02183e128fa0672021c00903a602ac0c4805b0006160402c80fb01de010a07dc00903a6000c02c837505ce0b42055c5810006016400d87310baa4c54a04917506e9008600d80590156008400481d300063e2a055c54b00120064b1b4021815604bc07d814b000600820a5c1d3182502ae01080ab025f17b429780c08157001403c8003000a074c7cc87430c36305c52b4021825e0024055802103a65124126824b14b23ed2097c12f0bda0034188412f800a03042978aa0821f18ac31182f70849042e15182dd0635040e31386350da203c207fc7cb0012327c337816881e7581c14c40cb80361c6c02d40c5a4fa16a46d040bf8a8a1504a048374810b4444017407f88e20342035c65306b5014e38086ff213100fe85186f92151003e99792752265000e0118009018a074c001800f00b206240298171007e0c04079403f9f661bfc7dc40038006074401f805380a6031400c403f80a608640079124800700fc02980c5001e0994023801900b2000c94a816c807f02fc02d807300d6062402c803f1dee0bf47c2403f817e016c19f800f0c921bfc77a8f6b0d3a014c115803f19d63a1a035c189001e3d5437f8f5680a7031400780ff00d601fc065808500a609c401040538036014c0814085819601ac07f801b008e06240428103850e059c6c6815103d9021600d80730972363450081ec80d702fc02d818901fe03141b5800f00d617dc0e3406b818a00240e980bf001e008402c80f3066a4a540358aa3145212ec04240ff817e00243e940f39f061bfc7c2406b801201aa010c1570042295a067c5690a521372065c0bf00b503160bf8009017e24ac02d40bf8196031419580cb018a02fa065c3c10f9a002406582c500f1032e0628c6704322882062c01b019600141bf87cd00361efc06080c51549032e3df82d4818b2a2492b8a40817f1f341bf8b1500122ca43c6800f0f7e4a540c340b1855e0f9a03cc0f3145101be15290d68087074c021406b95420084525404d85fe45d2018c14f2851003e3a48743001e008c03780790062054c00d815f016100c6037807902a600c434987490e86003c0118009070601343e9838706ae0d64035856f0ad60dac14f80bf018a0404043807104b5031602c800903aa031205fc0590012037424a81d50206068a035c15302fa) (q (ReplayFast.packedGroup 6 0x546c062913703c60c2c08082670d0e0d82080d137018a198c0f18484818b4cbc1d19136813b050c008408580e656d2009d43b009604041d4801322260d4420283050c3e18840428277009d021604e836b003204ac07a83850f7e03143794013820250ec0098085021e04dcac98358821f04041d48018810b004c042928b100e152a009c3a90202012c04e83a92876012c048801302ae04dc36d810f035d02161d481010096021404e43a9ad161b94a1d83a38afe4a4a080c04b03c6198c005932f226e514ca19857f0882040421983a9074621340bf8385090e073c36d448783ae006c3c5854e874717942d185a50b4e179ca3883a287530c241d44433a26e4cbc2bf943b012210ca080d137265e198c0f1804b0912121c048808904161d64080443388661d42244d137265e012c331943303c607f42438091011210cc105951b04ee0a3a243d1370096198ca19932f00161cc42bf81e304ce546c2d282f70752059c0a69288875307dc1d441b58f0a09420d9c1b30369121634382f6836b06d40db81c483430f742748392821f0da408784f103410f1651a800507890ec610c81f708ea0ec41b3810a8903141c1b44479871a006a23ac27900810096024802505d20452236ce8b1cc60b3c7414189a5aa385a089c139022501062368041009e071c23a82bd04320d64089804f08da01040e38475057a08640c444758872506a236cd3b02520d62232cfa70dee3ea2042c01901ba04e402780b30d9203ec027801901660374364813908ca036407883090e0233243818faf0e861d241d7808488cb3eb43808fba86eb09741ba439d873a00ca22fc38d0011117696b82ca88af117c1b440db81b6068426f83d787ae00145a242d580c2096c1ac426d80f20e1a0eac1d504da10c416a4453848a0e0c226c21906b110b601086fb0195048e091819c884b1eb41c644238ec2099a206c6ff00650e7637b86ff045d0e5e0c6801d08620a1a120d0df265d058e0a28163002107d63de838c827f04fc0fa4233873a0a9c0fac397002107c6335823327dd07ae3808240831307d4206813706b207ac0f8803302760622120c6f7046d07d62068359026e04a20f8c0ad025304a4125823f03e904a6094824103e110361ac840d083302b420b424d803a093404f440d806610340c681390e0203ea20bc20d047e027a206c3590803092c04f423987921afc1e241898e0206241258e1e846308c411c8431045d0d1e0028023068e0f12007c6db001d0ff600c93ff038d022e045836887e710641b443f1a4fa0da21f7c58306d108a613e827b0451032608d81db0c9e208c02d88450191008e51680050791000601180008073008c01c438980460e2206dc02301b50fb601184988343008c0d0434d80460d321f3c02310790f86011892a861f008c187430980460c220ebc02303ad0f7e011893887bb008c59243d980462a721ebc02317c50f360118a9e8793008c54d43c580462a8a1dfc02315410e9e0118aa48737008c544439380462ca21c8c02316590e3e0118a78871b008c3e9438b80462b521c3c02314810e0e646825f06b10e0607884a705c10dfe1c2841486fb161c834400b8a4a002c899405980b211741b442498b3616bc124437ba69a0da21bac91106b10dce0118b6a86b714bc1ad8079804601e21adc2c506b50dc60fe81c70cba1b421b7c6bf0065073e01181ce86d30da40118a9886db0ed405f4369800a28aa1add2ad06b1076601181d886b3008c510800514ad052e011814a82d3008c514410f80462f5c27984f902d1000e001810e86af000c28b40538006014a0a5c0030295040e001810281c3000c07040f1800603c21a8c00329d50436001810c81d3000c074416f800605ba020c003008102d600180b4869f000c1c840e78006039a199c00306650d2e001921c868b000c3ef421d8006087219cc00309110cde001842484ff000c13f41cd80060732170c00305c10cbe001837281d7000c075432d800612fa04ec00301390a1600182848027000c009424580060912195c00306d90c9600188e88647000c25a431f80060dc218dc00309250c5e00183d6862b000c5554313800647c2102c00304090c460018dd683fb000c0fe430f80063d3a181c003105d0c06001964285ff000c7cc42fd80060e9a17dc0031a910be6001899885eb000ca7640a78006029a179c00318c90bc60018cce85d7000ca0242d980063a4a16bc0031d3d0b560018d9285a3000c80b429d80063fca14dc003213d0a5e0019086852b000c74d42938006425a143c0031f1d09ce001909084e3000c847426d8006362a133c0030f39099600187968493000c3cd424780063b3211cc003212908de001909c8463000c725422f8006429210bc0031d4508560018f96841b000c7a641f58006386a0f8c0031fcd07be001904683db000c84241df80063ca20eac0031831074e0018da283a3000c65c41c780060a6a0e0c00306dd06f60018e46835b000c83141a5800640520d1c0031d3906760018e7c832b000c763418d8006383a0c4c00320c1061e0018ece82fb000c6d341798006399a0b8c00306d10596001902882bf000c815415d800637ea0a7c0031d6d04a60018e38824f000c75241218006429a08cc003213103ee0018f9081ef000c14d84a3053901a620f80688197000c856409f8006) (ReplayFast.packedGroup 6 0x1ec34181bc82ef0de41428664825f0de409781718f960992097c36b038604ba0acc07300f904be087812f0cbe102400b87cb08fa4482097c379025e1f2c06a80ff290904be2f285d700fa04bc238876504fa084a097c10f06ba0de41b585850f960a6423e80d501e6448406f8359003e089c04b822c81870ef4196400da5ae04ec6fe4005800a04bc0064005800a030c1c3800d02b205c4006852f000a0e9a0b8c41102e105d696b83c482b35afc1e2412987a6435c0e2808b08b103c603981be8187003407880c32d7e467c0df817f1b9a0f040ff896f009201140cc82a304f20a7c21c834681e3121400640c382fe37340618359025208040ba40c382fe37341d840a58cea300a03cc59b0b5e099a006c00d0b8a00141df826d21a206144568e2b00f20bd49c481bf082248f41c74079a4b2001406183a7001a0efc2bb826d078a337c1c790d1115e21fc45691691c5622ac03c82cb030a17741bb80f10b8a14840bb81bf2b3a0d240d8926d0efe1a6c38885310e2e1c4c0ac80a507620a1c18e835906420b740cd842b04060ffc1f5875082ef001406183a7001a0efc2bb83c519be0e3c03c82cb06ee072ca0882f709d203ec0398203038e03dc05e83c9047231b2061c005001a0efc2bb826d078a337c1c785c52712030a006c005079a0efc136800d078a16040cb81770791003600283bf04da0f3400681bf24ae34441d34235882606fa0cbc00d037e065c2bd83f517923a049ae420d839e00920cec0db01f5063627e80fa8023108c0084171850606fa0a7c65d09360314a2641238936081a08fc1230319044e3388c0281df06bc1ac40eb82120512036c04f094e071a012c401004a063407581fd022603bc075806d1ec208d47c240ef80da1c047af82351f0103ae1158419049a063401281c72b660b8432880ef0ce21a940d482dd01d605c2077c06d058e03bc08f82351ec61bec7af411fa9f23e1a077c18d004a01b409982bc81d70cf415b8162815b27b404c4025815a009420b40b38166325a012c06d01d600946548235196503ae036824d0e9223da012c24d2b660c2402480250456027a012c24d00920a241cd816300c657740f3817b049a56cc184806d24820094075409fa2220262036c24d00da02b404f95b30cea01240f282892bba0a9413b837f01d5027e115824d00da02b404a809f2b660c2433a8657064e300c1ef8fc4818710440df40b9808a0e1404980d280db093433a814f009e19440f2822b017201b408f80410352071c0228067013e03bc17482dd062600bc06180d280db09340a7804f0ca2071c115867503ca0ac40b88041064e03bc0d48313082a0ba406180d900d902e6126814f009e19440e3822b0cea079405c8c03058e107c18580d301b2302c0ce83850f910676602824b1965053e126867504560a9c0a7813f02c6127c1cd414f85520a4412681290172119438086fb1f6d047e08f814682370ed40df40ad8802063204fc17105620acc113809f029e0934125823f031a083432b80ad02360672056c0ad017207ae0f5803282e30c0c0b881be8237046c0a28c030735127e00c8651180511061f9841f08810eee8aa83ba88c30e142304089811e02240e24499859603ea10cc1af04320244131449381ba0a3222dc3ef08b512160e48484891f0fd498a448ba22215cc04b841c89130fcc20f84d4890f0d7495a401181ba0042242c1051b3911a606e842688c30d442b9445b82ae181a22cc3d3005e0d4499b4455813a004408282ca88a30d5c084809c889f06bc18583f306d1112e1f984d0822f045cb444097822e025a104c1170411112608b8468888f045c2234093822e024a0ecc1170a31075e08b81d6839f045c0ec4149822e073a008c149002105160a28010828f051c00844238846004220fc41f0021023e04780108123024400840898112004206ec0dd00210d76288801086af1414008433b8a16004209ac135002104ee09d8010825b04b400841338266004209ec13d002104e609c8010811b0234008410982120042082c105002107260e48010810f021c008412b82560042083c1070021034e069801081b303640084137826e004207ec0fd002104c6098801084530d7411442f98ada24b2058c1e70161042e31c810a85df0bbc19d40d58bae0d5a016c70901a900ae015802c85cb0de417c400d801a0b92035c70900d5109e1bc881086970de41a54097884e025a223c4270a35100e21384028813109c204436988c20da2221c45906d1110622d8368887f14041b4443d88920da2219c44b06d10fd61fa836887f30fe41b444238a1e0da220fc50906d1023e0478368883b11041b4441b887e0da2202c43d06d10246048836887d71a1c1b443df888e0da21d4c44306d10e8e2288368873711541b44361889e0da2044c08906d10d4e2bf836886a310741b4432b88360da2185c58706d10c161b581a8828305041c341bf837e0e6a17bc35307b10bd61f583a681e30f7c002891681d703c4075417582fe05d2175c41f18ed0b9617b85ed082201cc1da832d05ca1604175940705ea17dc165847885ef0ed42088767262a152c02a832a835f1a4c1b4415786d2144c00840ff86d603fa0a1c5d706f2108a087c50d06d1040617b81b904cd014e0298032818b4cbc39880c50202015c982917482034cbc02b86632866)))) (q (q (ReplayFast.packedGroup 6 0x2a61ac80a7858a01a204bd47d061a4af2049c751083615ca002c0050341016e002805a811700141d64085800a0e22041c005024901fe00288d080fb0014063407b800a033203ac005146501a6002816880a7046437c8236806f00dc04e403187de15f4204402783d619c4029401183ae03ea001c00325ae0d3c1bc80270062152c03a872f00f601a406e809100320004008407b80f20de424980b5081101e627e81cf01f501d600192d706f201e42348069800a073c07d84ff146500c600192d7006203740b581cf031a123a018c00305ca05aa013c0050712000c96b834f0bae0de41b58359004e01a401882e5051a06d493f8c3f250245d402a830f005e01f40a8807b006500c600280270712000c2eb837900620cdc08682cd22ea0c42018c005004e037cad7806906b20e241a785d706f21cc43c18743290a0fdc018803300fa484c03d406986f21c6c132402780060de41b5854b004e0d2c132876504a20b34397829901ae037c1be80930812025a013c00506b20e2400192d7069e175c1bc836b004e01a41468427036a45d42388079061e01f414c808501e901a6001837900d252148ba82cd066d01a6002838900060de403e82fb0e8603d4016c2a906e9009e01382c701b9009e001828d22ea029a001c00506f2009c0168003071201a41ac8075051251f430d917502de1d0c05482da80eb01d438d800280f701ec17982a9122101ee00283e70dea0cd40d64075804e0014053838880d30014001873100d20e24013816b014d01a60028389000600b401385d706f20dac144866101c207e4034842300ea1cc420484b326ae05bc2d184710e8a1d0c14c82630552088c3eb82db029a00ba03ac069084607e40018661005a0a241298003004e175c1bc836b0e6210249ab811480d307e40168289004e175c1bc806926ae022a034c1f9005a0a24001866100ea01a42a5840880d3043c0344075800615140b5400380060de403f80dd067245d400c400386f209943e58005005a009c1c480030622108c144833900d310cc0e7811e80070de419b876506d6000c03480dd0672006405a866306fa0e82034c0050712009c18885d703f60dac0018101066e1d94034402d8bae0dac03e802d00f6000c19b8765010607ec03a80c306d60404034c44706aa01a2061c37902e1020e2eb837900fa01ec03c80d1041645d429980dd00ff0b1c1ac407b86f20c8c03f807d0cc201ec01681f9081201d401385d706f2020c3e5844708de12cc06b808b86d60e1431e408386d60d2c3b280f280ff01d42c28745022d01ee2c083790e625b5c24e81fc80eb0de406e81fc805b123c185810f00fa009c2eb837906d600b43b382df08fa01d418f85b103220344017928d06a2022c0fe849d08ae030c187402d82d610fc1bc836b005a000c0a1833700f21d941d085d706f201f4068820b2b62187c379839c805b00140878423005a1e0c0df843f00fa13642eb837906d60d3c03d82992ae601fc36e928d03fa035c164839309820e441ee85b9171e4e2443688ab071603b4aa68395025101ee3a1807d065601ec02b804908ad01ee3a18027000a0e241bc836b05b607f433c80d7022900b603e85d706f20dac1a5826504921d9406880f32519009e03d802708fa44840a9834b0eca00b41bc836b01060c5c04bc32b2db1020e016830a804f00b4185807b0f0600b4211812f010601f4013809702ee12540398280804f01ec041807d004e054c06ac0732241009e1bc85d7004e12cc23885a30b5201ec016836b0ae60cac14c409386d60e12013c12f010601f403d802d07f2197c202802704520a02013c70b00fa009c1b583e900e600142eb837904fe052c1c44083805a01ec2eb837906d60354070808301a212cc0ac928d080a10cc2d3815522420eec18c408381aa038403d8661005a108c385837906d6168c248847103520cac0fe8743010a115c33e80830092094c049415981c201ec3c1802d084604bc2eb837901a212cc2da928d087a10cc2f5837903fa098c15381d7027d03862eb83790b52002c25940d580f61e0c0168423025e035c06f809702ee125429581810501025e06f80d706d616b42d3815508c2101a016c07b0bae0de41b5802d0b620554890819306ca0d7c03e80d1251a0c6410f8210805b025c03d812f06f20dac07085ab0ece1d943b0802d2242054c0ac80d501ba111c0f0829882b303843b3807b2242005c32f87310811038603d80e10e6201ec32f8409002e015c0ac912081c301ec09785d706f21cbc0bf85a9050212cc06e80df045203840eb809482ff01ec1a58743069e04bc2eb837906d65b1c22380dd096611c414c817f03fa02140008890810b19e4156808482ff0de406e801882ef17ac0eb81d0812f01ec0978096822f073c00d409786f21d1c3a287310e5e11f4890801f002e102406a80dd022e073c0c4407b800a175c1b5800305be0bb400f80170712025c185807b02020df419c832f01ba082c08b83ce812f0dac00182df05da054c2eb8379066e16941408325028604bc04b8423087e15cc1d482f9039e224204bc5d706f204348ed836b00060b7c1768153002e007c19b85a5050201ec080840907661f5c19c80dd012e082c08b8262812f0e0c12e809680f700141c48017003e0b7c03d8657066501ee0bb81fb0cc60d6419c80dd012e) (q (ReplayFast.packedGroup 6 0x11bc2c2804b2daa1d0c05481f9035e1a241aa802f0aa60f94387406385c2081401782e307b601dc920405781ba0b840e3827700ae018c3a1804d05de011c042806100ca0e92031c5cf06c5018618a804c80af037403c82d480ab037405a84ae80a348bc338802918061d0c04383ab1679013e3448355035e1c3c2a984c2809744448aa809c806302840644027802a002c013804f0062012c04d8c8c8063005402780f500c6018401885e50bd20e3408e4031804e013c0058911044e005402b802704560df4031800b08ea079402a81a90a5215cc018805080ab15c42b4867b00a9018e027802700160912030c379002501562b9848b083a33cc10381092a69014600a80572226081c1a9800b03ca013c013822b0ae201c41b48329017205ec0e38063033d013e027800b004e014402a806d00c2005402b8027009e014402a806d00160df411583a3288a1494618809e80db002c036822b002a0a9c049806701320e8a049c037041a037202ac051002a015c1be8027001611d4a1d9113040e14941f5805503ca06a4392804d03ca0fac00584751816024c1c2810b0f650156028801500ae081c889852528760df4027802700162604116874306d64044049804d029a038c06d4051804e0054005804b00aa026c11687430099013e01380150016013c025809b00c1013e00a800b00ae009c115836b0bca013c103840900da149413b8c03070a1082027c585002a4b5c005847500ae0dac2f2841b07d606a4294857300a24d040b6804e80a3106c2c2800b08ea005402b836b0bca0fac0d485290ae600c60b6806c804f005402b80271056113423583590062002c23a82bb0582096c025944500c601441d783330109014634481a90e860d0a013c3c1004d00ae00a80570016012c015852500a202cc10382e1038e0d4c20e827707d10146292804b0bd60054005806d07021de413b83d3006202ec9208cf307d100c600a800e8057012c2f5801500ae002c23a8031288a10240f38277019e0d8420e83d30ae5009e226801500ae002c013803105560d64015804b288a102488980f50122129c0a481628057002c01882ab002a0e0c01580c726b100ae00a800b003200ac0e34027889a00540058359004e014403682ab018e00da028c00b004e0054028802b03d501460e382bd00a202bc64b812d02121b6c0ce402b85220aac01b4027802a015c00580270056004c1fe402b8016009c0e3807304ee0b8400c801500ae11d41bc84970ba6012c29280bb018256fc061811500560a8401785b50612201a061c5250bd24444252828f0375030605d85d30096476c08a836703d1009e00a8057001611d40598027017714ec29e804c804f035c06e84a70702012c2928015022a009c203911102920742013c2e9004e06a2059c04b002a015c103941b012202cc15e409b80a2012c03cc1c7054e00da02bc65b0caa03d200bd1e3037d005600a8433087a002c130801706b100c6027840b038d005e0058015086610f412240158016005401882850276006402b8055002d00c6005828500621122026c2fb0642021200ac00b002a013402881c6809b015c02740178032196c026854b0805005600a801700ae002c142801901764ad403c4015802a012c028803100160a1409f84490212353200ac1e7002a002c02b802f050a026c00c92b5027208941c14015802a015c00580c101a60062060c0570177002c142809a816b002c00c40578cb6048a018c00b00620a1400980b50136006402780d9090e04ec02b40b58062002c14285d10cb6081c201801700a201542be81c723f253fc074808501aa1f9204dc019009e014405940798272015e1c182a91121014e154838280630f14018805300661afc01140538016196c026c20700a20ff2018c2850017198c02b803f001600c4103801f06b900c6005803f016a030c087848102ae4cbc29783c505920e9c1e4843707b1002e005801f859201a2007c0530e061bec117400b807e003c00f85fd0cc6015c01880b522ea002c12c81370122081c204804d00f218c406040798ea21c94182404d807e003c00f800b0262198c02b80b522ea0244103804d220e102409b825304b214bc0e485e50186078c31480270cfa4a5427186b90516516c36e871101360e540b983c5070a157405d81bf03061914477910d234206acb36834c809b198c02b80b522ea00fc00f800b01221024103800f026e04c412982590bfa00c40f187510e4a031414583db0cee0af200fc66300ae00c4b6a8240801700fc05a91750cc6015c01885e5001601e498281af009a1a243a180dd281e037c00f814d0ae611442a940c18872031203cc0b5230e45d201fc0cd016a030c1c680570cc602d48ba81e300f200fc060407980ae198c1be80b522ea06ec2f480d10ea24c140d7804d0ba6551c03c9407281203741ea91e50189030605a80c30cc645d406880cd03c61d0c07082cb018103860dd85e9262655b4890880104424c2c29f818b04e9037e02b8663040e477c20440d1816a030c066838d06b6034201fc2fd04f608a41dc803e81a30b2c02b8663016a03341be917501a21d0c00e86ff0df200cc0a7821481a30b2c042875105fe09540158166819b02d48ba80570cc6002412c837d0ea5031e07380dc818b009c25884710609030e00180c4804b0b2c01240b583ee) (ReplayFast.packedGroup 6 0x1afc0198003003e006c0e483ed0eea01b41fd806307c610b40e48775027a117a001c0690592008c5dc87750bda005c1c68031020a03c401f80030ace48a403b82bf00d61d4a00bc0231772007c01780170dba008c35f815b000e00ca01ac65d00cd00b691180668057107c220812b0895006627880fa8023008c27984b70022006402a800101da015a00cc2190055004604480108013488401140058236002400c802d01e2167c2d8800505d606e413386e90531009e32d8063004d004e23a806e800f004c3218243000e00d437c82910e06085c0d18015052a076c4109157059e0aa416c40358142016a003c6f9006e00d4099813d1d7600dc01a81330026090c321829102f200ec02d8007055207c40ca4035806e005400982430df20a44029807f006a017c21884db1042455c15484631d91017e01b805302b900d614886f90026090c01b801500a601fc32182a9006a37a46fc803b00b6001c0f840358c86136c01a88290fe2025c040805f1cc901fe33f8dff1daa3b7473581610105014e009824305220a2c33f8098806f014c33f8037001d014e381809f048d004e355805300261be4148828b0e06026c8028e891ffa0aa47e380a500fe3b0a052c7030136014c04fc13101f5026e02986f9051604f47ac8053027a1aac009828b1ea20aa4029813d05220a2c04d8f4700fe39e204dc28b00a604f40998eb480a71be4145809b013e00540298268813f1be41458703013d026e37c828b0e06026c04fc0372009026e37c8291051619fc00a809b013e0aa4a1780a51bee38746f68e1900ff00f40ee807e814b19fc65a80a51cc63af411e8ec0814b07cc3f587ed22ae1fdc03f846c813f1be47ff8e231d8a3a3401e824f03e6525403f409b851604d41c182b51eb1026609a83590466097a029c67f00a5013e1f9804e8027004c32d805c812f248c02d40938cb6516c031837a800300046a6408d80020822044c00103b1004e0008012810f00041fe407b80020dc203cc00101b500e6000803880ef00040814073800241ca038c00122cd01be000963e80db00049e84067800241c2032c0012725018e000944c80bb000436840238002008a02bc57b028a02f464288af10fe22b444488ab111e13bc2dd846700aa4cfc24680ed0dba1ae40a3889501e901560558110806f0a4401b40518f620e32000c01f000100de1578036809f0fbc221404b86da06fa024c33f189d00fe10e81be80630f840df402f860206fa016c445037d00a61cf81be803310ec0df40098ece06fa002c2e7037d000e1db81be80030014001801900020024014801d803a1be410a402981ba0b8401485e9078a0004004800506ba108c36e8095003a006c0e684250dfe00cc24d818f072e0a1c043808d085e0c640df9531017e0efa014c001000a0d7423c401986b20004004824c80030064014800506ba000200cc029000a108c016868306b204ec170835d001204f409a801503f207dc206828b0bd206ec1a281d50032063c3d882b9043606cc165402d8052001400a813b026a04f4004842309b211ec0de82d7030e09cc214807b014201743fc87f5106244b43ff802d03fa057c35c883901f209bc35187e8805b0174145839d055203941684029800a005409a813d02760024211838301ee0aa400c824505ae061c14e803104e5006637c8230801300bc06e831b05c200141ab8423078a0024338922f005a006407b849f0ca209dc01482a90e86096c026808d00a100b601783c500121b7406e867f000a0d741ab842309b200fc0fe86b90e0a23748e6941307ae103c01687e8807f001401783c50012108c32b811303f2095406e82e104ee0ab4108402f800a000e00a80dd06721ccc001400981ba001400a835d005e08eca498775001100be3ba800506ba00bc004c38d001204f400d402f8ca20374170800508460d7401786890786083a017c65106b202944008024805b1624183402b804a0d62002c02b08f6037402a831b06f210d4007803f037e00b4005828b00b201240178021071a1ec437886ed000a09c40b281ed03460d0403d81ef0ff207a443a8bc9053645c477c81de800b00143818297079606b2010c1210e060082017c02b01ba0154016800b00b2012414582c300e201b4691800f05c217942e785850a5e1bac02582f904d600ba016c00f005a071a01fc02b001e037403981c701ba0154145800b058601c40368d2305c208740e08483056e0ef404e814500920b2c2f285cf0b0a1bac17c91110ae6054c017402b80ae03740318455011a018c02b80dd007e115412b808700aa071c34482d305c210e41aa82770ca20de40178065028a0b2c2f583d30366435c058802b078e1de4691838d009e0d0c0f4806080cb0aac05b406380ca0d6406e803f038e09dc02b82e100aa194422a8025020a0f4c03b806300ce01bc0174077820a0ab4089808880c7015c1ac8025020a018a032c35900ae015406e865108aa009404781051806044c33a806387820b0201fc0dd00ae00fc0248454807f037402a828b00ae00fc161807100ca1944031830b022602b422a407181fa5502031c0dd05c20a2c1028309007e01b40258d23005e018c1ac8097004901b62cc85a90959018e06e82050612012c031406581ba015c12c845480af03741708055087217942e78057001612b469185a908e6))) (q (ReplayFast.packedGroup 5 0x160028015034e01d4165801105ed0016000957d0002005403a800b003e000c20f85ef11560dac26c82f5001e004c0768004802b000407f80a8800300041e24013aad201a2007ce3f00d100368b58022801716ec0114007873201a2001c0690592008c003800b000613c403481c905e206dc1b9400b8002001c22e83c4800f008c00c80038006042422585a9000e0b8404e808f07a20fc2003c0030212112c23b85a907e60364185836b07d1000e00083c525ae000c01c8498800700040018359078a069c96b8024800700040038003003e00341e24007800e007c048844e800f008c0d384f10931000e00f81a7000604241658144800705d4000c0230002000c26c80070db61dd435f8033001e002c32d840b010d003e011800309ee001c26f84d9001e03ac17b400f80d2008c0008003000e1dd427b84f1017e1afc019806d08b6166c1f784d90c1a00ac00987b11759001e011836f0046000c27884f709b200043ba80070262003c0498489009e1944031400f8046000c26f82f6800f008c0038001000613dc27883ef09be1dd4007800b08820bda007c0870ca2114a003c023000613dc3ba8137002e019414880348007005c034801500061dd40038013001e0b24162865100de021c355835904aa00b2009c77500ca004c007400780060054000877500c61a9432e86590ca232ec08c8059003e001c03d804500c100563ba8026800700c4011802f011a00a46bc875d11de000c0118015000217942e387750c0604f42fd813b03a605f4149812700860d1423f8651110a060c038400380d200043ba801b0bf200a400a80770042179400182c506b2007404a83b10ca21d0c04280711976012417f40298042000401b86030052022c0654037809601a201ac04100de114a017c069005e0002018c06900020b240ab402180d21dd4036800100422eb4017c2c9067500862978001804600043ba86bf00660084328806f00c61a9c21681f507860e32016c23702ca09c40d181a5014600f419887f500f9008603487750002003c0108051071a0bc43788078800301a4164802300d200c401786bf00661dd4016805d0d5601b423a803500ca04fc08482c5000203ba01ac1390736071c12c8c028063008c35f80330eea00b402e86a700c604f4a49845e805f1dd4016802f027a117c01186bf00661dd402e86a700c6524a017c0230eea1afc019802d00c60072016c0230d7e00cc32c86510ea21604185865d002a000c02682cb00c2011c1cb400380d2000c16484848007000c3ba838d002e01a43ba82c9078e04140168073006a435c3288751009a114c2c094ce802f0dbc01140038046) (q (ReplayFast.packedGroup 1 0x2496182f4800f000400a8075000a050400f898f1156223c8d0800b05ea003417b8107046a029c003966d06b21b7495d400ba4b20002001c41f0005) (ReplayFast.packedGroup 0 0x1002a01d40028141003e001c00182f7046a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37127 : (runProg 6 (evenMask 217) (s37127,get4 s37127 0) p37127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h24 h30 h56 h64 h76 h78 h87 h88 h91 h92 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R Z7473 u64 64),(R u1 Z3 1)⟩,⟨Z926,(R Z4805 u22 22),Z926,Z926⟩,⟨Z1775,Z5962,Z1775,Z1775⟩,⟨Z2479,(R Z6748 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z164,Z3658,(R (R Z7765 u64 64) u92 92),Z164⟩,⟨(R u87 Z1082 87),(R (R Z4985 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,Z6184,Z1955,Z1955⟩,⟨(R u56 Z2635 56),(R Z6928 u16 16),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u87 Z332 87),Z3882,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1323,(R (R Z5100 u22 22) u78 78),Z1323,Z1323⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7192 u92 92),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4312,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1556,Z5301,Z1556,Z1556⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6564 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7356 u16 16) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7563 u64 64),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u107 Z1828 107),Z6006,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R (R Z7786 u30 30) u64 64),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R (R Z5016 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R Z6230 u64 64),Z1984,Z1984⟩,⟨(R u49 Z2699 49),(R Z7005 u30 30),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4060 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1359 u92 92),(R Z5148 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6390,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2972 u60 60),(R Z7253 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4628,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1599 91),Z5380,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2318 109),(R Z6596 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R (R Z7376 u16 16) u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z7695 u92 92),(R u1 Z44 1)⟩,⟨(R u24 Z1001 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1867,Z6060,Z1867,Z1867⟩,⟨(R u49 Z2525 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3784,Z7837,Z256⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5041 u12 12) u76 76),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2021,(R Z6270 u16 16),Z2021,Z2021⟩,⟨(R Z2759 u22 22),Z7075,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z401,(R (R Z4088 u12 12) u76 76),Z401,Z401⟩,⟨Z1477,(R Z5170 u78 78),Z1477,Z1477⟩,⟨Z2199,Z6434,Z2199,Z2199⟩,⟨(R u43 Z3016 43),Z7288,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z774,(R (R Z4744 u12 12) u76 76),Z774,Z774⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5498 u22 22),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2334 45),Z6660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7400,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R Z7735 u30 30) u92 92),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),(R (R Z4951 u12 12) u76 76),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1888,(R Z6132 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R Z6885 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3843,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1287,(R Z5071 u78 78),Z1287,Z1287⟩,⟨Z2053,Z6306,Z2053,Z2053⟩,⟨(R u56 Z2793 56),(R Z7169 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4184 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1506,(R Z5211 u22 22),Z1506,Z1506⟩,⟨(R u107 Z2226 107),Z6522,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3134 109),(R Z7316 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4768,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5766,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6706 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3324,Z7441,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7478 u64 64),(R u1 Z9 1)⟩,⟨Z932,(R Z4812 u22 22),Z932,Z932⟩,⟨Z1781,Z5970,Z1781,Z1781⟩,⟨Z2484,Z6762,Z2484,Z2484⟩⟩,⟨⟨Z174,Z3672,(R Z7772 u30 30),Z174⟩,⟨Z1127,(R (R Z5002 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1964,(R Z6198 u30 30),Z1964,Z1964⟩,⟨(R u124 Z2663 124),Z6940,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z3974 u12 12) u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1340,(R Z5118 u78 78),Z1340,Z1340⟩,⟨Z2082,(R Z6348 u64 64),Z2082,Z2082⟩,⟨(R u113 Z2924 113),(R Z7201 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4514,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1566 u78 78),Z5341,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2299 45),(R Z6572 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3189,(R (R Z7360 u16 16) u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7599 u30 30),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1841,Z6016,Z1841,Z1841⟩,⟨(R u113 Z2511 113),(R Z6797 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R Z7791 u30 30),(R u1 Z207 1)⟩,⟨(R u87 Z1187 87),(R (R Z5023 u12 12) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1989,(R Z6238 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R Z7026 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4064 u12 12) u22 22) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u91 Z1403 91),(R Z5152 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2978,(R Z7259 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5385,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2322 109),(R (R Z6600 u30 30) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3236 u64 64),(R Z7385 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R Z7702 u30 30),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z4931 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1875,Z6084,Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R Z6852 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3800,Z7843,Z269⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5049 u12 12) u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2032,(R Z6278 u16 16),Z2032,Z2032⟩,⟨Z2777,Z7088,Z2777,Z2777⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4100 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1484,(R Z5181 u78 78),Z1484,Z1484⟩,⟨Z2203,Z6444,Z2203,Z2203⟩,⟨(R u124 Z3095 124),(R Z7296 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z812,(R (R Z4750 u12 12) u76 76),Z812,Z812⟩,⟨Z1625,Z5712,Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z6678,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3300,Z7406,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7739 u30 30) u92 92),(R u65 Z118 65)⟩,⟨Z1062,(R (R (R Z4957 u12 12) u22 22) u76 76),Z1062,Z1062⟩,⟨(R u45 Z1899 45),Z6148,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3861,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1296 91),(R Z5078 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u56 Z2057 56),(R Z6314 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2829 87),(R Z7177 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4210,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1513,Z5239,Z1513,Z1513⟩,⟨(R u107 Z2232 107),(R Z6532 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),(R (R Z7323 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4775,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5778,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6713,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3337,(R Z7447 u92 92),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z7525 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4868,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u43 Z1792 43),Z5978,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2491 49),(R Z6773 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z186,Z3682,(R Z7777 u30 30),Z186⟩,⟨Z1131,(R (R Z5006 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1970,Z6206,Z1970,Z1970⟩,⟨Z2670,(R Z6945 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z345 87),Z4020,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1350,(R Z5125 u78 78),Z1350,Z1350⟩,⟨Z2090,(R Z6364 u92 92),Z2090,Z2090⟩,⟨Z2946,(R Z7238 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z663 109),Z4548,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1570 u78 78),Z5368,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2310 45),(R Z6580 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3200,(R (R Z7364 u16 16) u30 30),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7622 u64 64),Z35⟩,⟨Z992,(R (R (R Z4915 u12 12) u76 76) u78 78),Z992,Z992⟩,⟨Z1853,Z6032,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z7799,(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),(R (R Z5029 u12 12) u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1993,(R Z6250 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R Z7036 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z384,(R (R Z4077 u12 12) u76 76),Z384,Z384⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5158 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨Z2175,(R Z6414 u30 30),Z2175,Z2175⟩,⟨(R u124 Z2984 124),(R Z7271 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z750,(R (R Z4734 u12 12) u76 76),Z750,Z750⟩,⟨(R u87 Z1607 87),Z5402,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,(R Z7389 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7721,(R u65 Z68 65)⟩,⟨Z1009,(R (R (R Z4937 u12 12) u22 22) u76 76),Z1009,Z1009⟩,⟨Z1879,(R Z6106 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2549 113),Z6863,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3817,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1275 u27 27),(R Z5060 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2044,(R Z6286 u16 16),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R Z7141 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4116 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R Z5192 u78 78),Z1493,Z1493⟩,⟨(R u43 Z2210 43),(R Z6496 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7300 u16 16),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4757 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1655,Z5738,Z1655,Z1655⟩,⟨(R u109 Z2358 109),Z6690,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3309 124),(R Z7413 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7754 u92 92),(R u65 Z128 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z4961 u12 12) u22 22) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1924 109),(R Z6166 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),Z6906,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,⟨Z1309,(R Z5083 u78 78),Z1309,Z1309⟩,⟨(R u56 Z2061 56),Z6322,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u87 Z2833 87),(R Z7181 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4248,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1517,Z5258,Z1517,Z1517⟩,⟨(R u107 Z2239 107),(R Z6546 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z906 u22 22),Z4791,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6724,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R Z7453 u30 30),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7535 u30 30),(R u65 Z22 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4884,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u107 Z1815 107),(R Z5994 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),Z6779,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3707,(R Z7782 u30 30),(R Z191 u76 76)⟩,⟨Z1141,(R (R Z5012 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1979,Z6218,Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R Z6999 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R (R (R Z4050 u12 12) u76 76) u78 78),Z354,Z354⟩,⟨(R Z1354 u92 92),(R Z5141 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2099 u120 120),Z6380,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2965,(R Z7247 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z689,Z4584,Z689,Z689⟩,⟨Z1576,Z5374,Z1576,Z1576⟩,⟨(R u109 Z2314 109),(R Z6588 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,(R (R Z7368 u16 16) u30 30),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R Z7632 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z996 24),(R (R Z4921 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1862,Z6044,Z1862,Z1862⟩,⟨(R u113 Z2519 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7832 u64 64),(R u65 Z233 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5035 u12 12) u76 76),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2006,(R (R Z6260 u16 16) u30 30),Z2006,Z2006⟩,⟨Z2734,(R Z7062 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z392,(R (R Z4081 u12 12) u76 76),Z392,Z392⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z5164 u78 78),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨Z2180,Z6426,Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R Z7282 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z755,(R (R Z4740 u12 12) u76 76),Z755,Z755⟩,⟨(R u91 Z1611 91),(R Z5456 u22 22),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2330 45),Z6648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,(R Z7393 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z87,Z3583,Z7728,Z87⟩,⟨Z1031,(R (R Z4944 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1884,Z6114,Z1884,Z1884⟩,⟨(R u113 Z2553 113),Z6872,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3829,Z285,Z285⟩,⟨(R u91 Z1281 91),(R Z5065 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2049,Z6294,Z2049,Z2049⟩,⟨Z2785,Z7160,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4166 u78 78),Z459,Z459⟩,⟨Z1498,Z5200,Z1498,Z1498⟩,⟨(R u43 Z2221 43),Z6510,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3111 45),(R Z7304 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4761 u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R Z1673 u88 88) u92 92),Z5754,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R Z2381 u78 78),(R Z6698 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3319,(R Z7435 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z148,Z3639,(R Z7759 u92 92),Z148⟩,⟨(R u87 Z1072 87),(R (R Z4981 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z6917 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3878,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1316,(R (R Z5093 u22 22) u78 78),Z1316,Z1316⟩,⟨(R u56 Z2066 56),Z6330,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7185 u16 16),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4274,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1549,Z5271,Z1549,Z1549⟩,⟨(R u43 Z2244 43),(R Z6556 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7352 u16 16) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z921,Z4798,Z921,Z921⟩,⟨Z1770,Z5830,Z1770,Z1770⟩,⟨Z2475,Z6734,Z2475,Z2475⟩,⟨Z3375,(R Z7459 u30 30),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7474,(R u1 Z4 1)⟩,⟨Z927,(R Z4806 u22 22),Z927,Z927⟩,⟨Z1778,Z5964,Z1778,Z1778⟩,⟨Z2481,Z6753,Z2481,Z2481⟩⟩,⟨⟨(R Z166 u12 12),Z3665,(R (R Z7768 u64 64) u92 92),(R Z166 u12 12)⟩,⟨(R u87 Z1083 87),(R (R Z4986 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,Z6190,Z1956,Z1956⟩,⟨(R u56 Z2647 56),Z6932,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨Z1327,(R (R Z5101 u22 22) u78 78),Z1327,Z1327⟩,⟨Z2077,Z6342,Z2077,Z2077⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7193 u30 30),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z618,(R Z4332 u22 22),Z618,Z618⟩,⟨Z1558,Z5305,Z1558,Z1558⟩,⟨(R u107 Z2273 107),(R (R Z6566 u64 64) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3185,(R (R Z7357 u16 16) u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7578 u92 92),(R u65 Z27 65)⟩,⟨Z972,(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),Z972,Z972⟩,⟨(R u107 Z1830 107),Z6008,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),Z6790,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R Z7787 u30 30),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),(R (R Z5019 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1985,(R Z6232 u64 64),Z1985,Z1985⟩,⟨(R u49 Z2700 49),(R Z7006 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4061 u12 12) u22 22) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u91 Z1397 91),(R Z5149 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6394,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 Z2973 124),(R Z7255 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4644,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1600 87),Z5381,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2319 109),(R (R Z6597 u30 30) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R (R Z7696 u64 64) u92 92),(R u1 Z45 1)⟩,⟨(R u24 Z1002 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1869,(R Z6064 u92 92),Z1869,Z1869⟩,⟨(R u49 Z2526 49),(R Z6849 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3789,(R Z7839 u64 64),Z258⟩,⟨(R u24 Z1218 24),(R (R Z5042 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2022,(R Z6272 u16 16),Z2022,Z2022⟩,⟨Z2768,Z7076,Z2768,Z2768⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4092 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,(R Z5172 u78 78),Z1480,Z1480⟩,⟨Z2200,Z6436,Z2200,Z2200⟩,⟨(R u124 Z3089 124),(R Z7289 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z775,(R (R Z4745 u12 12) u76 76),Z775,Z775⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5612,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2335 45),Z6662,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,(R Z7401 u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R (R Z7736 u30 30) u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z4953 u12 12) u22 22) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1889,(R Z6134 u30 30),Z1889,Z1889⟩,⟨(R u113 Z2558 113),Z6886,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3845,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1290,(R Z5072 u78 78),Z1290,Z1290⟩,⟨Z2054,Z6308,Z2054,Z2054⟩,⟨(R u56 Z2795 56),(R Z7173 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z495,Z4190,Z495,Z495⟩,⟨Z1507,(R Z5214 u22 22),Z1507,Z1507⟩,⟨(R u107 Z2227 107),Z6526,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3137 109),(R Z7317 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4769 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5769,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,Z7442,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7488 u64 64),(R u1 Z12 1)⟩,⟨Z933,Z4849,Z933,Z933⟩,⟨Z1782,Z5972,Z1782,Z1782⟩,⟨Z2485,(R Z6763 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z177,Z3675,(R Z7774 u30 30),Z177⟩,⟨Z1128,(R (R Z5003 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1965,(R Z6199 u30 30),Z1965,Z1965⟩,⟨Z2664,Z6941,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z3976 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1341,(R Z5119 u78 78),Z1341,Z1341⟩,⟨Z2084,Z6350,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7216,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4516,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1567,Z5350,Z1567,Z1567⟩,⟨(R u45 Z2300 45),(R Z6574 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3195,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7600 u30 30),(R u65 Z31 65)⟩,⟨Z989,(R (R (R Z4912 u12 12) u76 76) u78 78),Z989,Z989⟩,⟨Z1849,Z6022,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3758,(R (R Z7793 u30 30) u64 64),(R u1 Z211 1)⟩,⟨(R u87 Z1188 87),(R (R Z5024 u12 12) u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1990,(R Z6240 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z7030 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R (R Z4069 u12 12) u76 76),Z380,Z380⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5155 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6406,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2979,(R Z7260 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4704,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1604 91),Z5392,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2323 109),Z6614,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z7386 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7703 u30 30),(R u65 Z65 65)⟩,⟨(R u24 Z1006 24),(R (R Z4932 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1876,Z6092,Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R Z6853 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3810,(R Z7847 u64 64),(R Z270 u22 22)⟩,⟨(R u24 (R (R Z1222 u22 22) u23 23) 24),(R (R Z5050 u12 12) u76 76),(R u24 (R (R Z1222 u22 22) u23 23) 24),(R u24 (R (R Z1222 u22 22) u23 23) 24)⟩,⟨Z2038,(R Z6280 u16 16),Z2038,Z2038⟩,⟨Z2778,Z7126,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4102 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),(R Z5182 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2204,(R Z6446 u64 64),Z2204,Z2204⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7297 u16 16) u92 92),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z813,(R Z4751 u78 78),Z813,Z813⟩,⟨(R u24 Z1630 24),Z5715,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 Z2339 45),Z6682,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3302 124),Z7409,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R (R Z7740 u30 30) u64 64) u92 92),(R u65 Z125 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z4958 u12 12) u22 22) u76 76),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u45 Z1904 45),Z6152,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),Z6898,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3866,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1299,(R Z5080 u78 78),Z1299,Z1299⟩,⟨Z2058,(R Z6316 u30 30),Z2058,Z2058⟩,⟨Z2830,(R (R Z7178 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4212,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1514,Z5240,Z1514,Z1514⟩,⟨(R u107 Z2234 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),(R Z7327 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z883,Z4782,Z883,Z883⟩,⟨Z1731,Z5781,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R Z7448 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7526 u92 92),(R u65 Z19 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4869,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u43 Z1793 43),Z5986,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2492 49),(R Z6774 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3684,(R Z7778 u30 30),(R Z188 u76 76)⟩,⟨Z1138,(R (R Z5007 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1972,Z6208,Z1972,Z1972⟩,⟨(R u124 Z2674 124),(R Z6950 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4030,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1351,(R Z5126 u78 78),Z1351,Z1351⟩,⟨Z2093,(R Z6366 u30 30),Z2093,Z2093⟩,⟨Z2952,(R Z7239 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1571 u78 78),Z5371,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2311 45),(R Z6582 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3202,(R (R Z7365 u16 16) u30 30),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7626 u64 64),(R u1 Z36 1)⟩,⟨Z993,(R (R (R Z4916 u12 12) u76 76) u78 78),Z993,Z993⟩,⟨Z1856,Z6036,Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R Z6829 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7802 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),(R (R Z5030 u12 12) u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1994,(R (R Z6254 u16 16) u92 92),Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R Z7037 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z386,(R (R Z4078 u12 12) u76 76),Z386,Z386⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5159 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨Z2176,(R Z6416 u30 30),Z2176,Z2176⟩,⟨(R u124 Z2985 124),Z7276,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z751,(R (R Z4735 u12 12) u76 76),Z751,Z751⟩,⟨Z1608,Z5403,Z1608,Z1608⟩,⟨(R u109 Z2327 109),Z6638,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3252,(R Z7390 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7723,(R u65 Z69 65)⟩,⟨Z1018,(R (R Z4939 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1880,(R Z6108 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2550 113),Z6869,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨(R Z1276 u27 27),(R Z5062 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2046,(R Z6288 u16 16),Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R (R Z7144 u30 30) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4118 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,Z5195,Z1495,Z1495⟩,⟨(R u43 Z2212 43),(R Z6498 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),(R Z7301 u16 16),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4758 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1661,Z5741,Z1661,Z1661⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3314 u120 120),Z7421,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7755 u92 92),(R u65 Z130 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z4964 u12 12) u22 22) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),(R Z6168 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R Z6907 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨Z1310,(R Z5086 u78 78),Z1310,Z1310⟩,⟨(R u56 Z2063 56),Z6324,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2834 u120 120),(R Z7182 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨Z1518,Z5266,Z1518,Z1518⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6550 u92 92),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3153,(R Z7345 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z907,Z4792,Z907,Z907⟩,⟨Z1756,Z5791,Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z6725,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R Z7456 u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7538 u30 30) u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z968 87),Z4896,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),(R Z5996 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),(R Z6784 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3708,(R Z7783 u30 30),(R Z192 u76 76)⟩,⟨(R Z1142 u88 88),(R (R Z5013 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1981,Z6220,Z1981,Z1981⟩,⟨(R u49 Z2687 49),(R Z7002 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1355 u92 92),(R Z5143 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2100 u120 120),Z6384,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2969 u60 60),(R (R Z7248 u30 30) u92 92),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4588,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1582,Z5375,Z1582,Z1582⟩,⟨(R u109 Z2315 109),(R Z6590 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R (R Z7688 u30 30) u92 92),(R u1 Z41 1)⟩,⟨Z997,(R (R (R Z4922 u12 12) u22 22) u76 76),Z997,Z997⟩,⟨Z1863,Z6048,Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R Z6842 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3769,Z7833,Z244⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5036 u12 12) u76 76),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2017,(R Z6264 u16 16),Z2017,Z2017⟩,⟨(R u56 Z2736 56),(R Z7065 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z394,(R (R Z4082 u12 12) u76 76),Z394,Z394⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z5165 u78 78),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨Z2195,Z6428,Z2195,Z2195⟩,⟨Z2991,Z7283,Z2991,Z2991⟩⟩,⟨⟨Z758,(R (R Z4741 u12 12) u76 76),Z758,Z758⟩,⟨(R u87 Z1612 87),(R Z5482 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),(R Z6650 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3262 u123 123),(R (R Z7394 u16 16) u64 64),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7730,Z88⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4946 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R u91 Z1283 91),(R Z5066 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨(R Z2786 u120 120),(R Z7162 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z466,(R Z4168 u78 78),Z466,Z466⟩,⟨Z1499,Z5201,Z1499,Z1499⟩,⟨(R u43 Z2222 43),Z6514,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3113 45),(R Z7305 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1674 u92 92),Z5756,(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨Z2382,(R Z6700 u64 64),Z2382,Z2382⟩,⟨Z3320,Z7436,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z160,Z3641,(R Z7760 u92 92),Z160⟩,⟨Z1076,(R (R Z4982 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1943,Z6176,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,⟨Z1317,(R (R Z5094 u22 22) u78 78),Z1317,Z1317⟩,⟨Z2067,Z6332,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7186 u16 16),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4294,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1550,Z5272,Z1550,Z1550⟩,⟨(R u43 Z2247 43),(R Z6558 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z922,(R Z4800 u22 22),Z922,Z922⟩,⟨Z1771,Z5856,Z1771,Z1771⟩,⟨Z2476,(R Z6739 u30 30),Z2476,Z2476⟩,⟨Z3378,(R (R Z7460 u30 30) u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7476,(R u1 Z5 1)⟩,⟨Z930,(R Z4808 u22 22),Z930,Z930⟩,⟨Z1779,(R Z5966 u16 16),Z1779,Z1779⟩,⟨Z2482,(R Z6754 u92 92),Z2482,Z2482⟩⟩,⟨⟨(R Z167 u12 12),Z3668,(R Z7770 u30 30),(R Z167 u12 12)⟩,⟨Z1093,(R (R Z4989 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1959,(R Z6194 u92 92),Z1959,Z1959⟩,⟨(R Z2652 u60 60),Z6935,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z334 87),Z3885,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1338,(R Z5116 u78 78),Z1338,Z1338⟩,⟨Z2079,Z6344,Z2079,Z2079⟩,⟨(R (R u56 Z2861 56) u64 64),Z7196,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4340 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1560,Z5312,Z1560,Z1560⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6568 u64 64) u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3186,(R (R Z7358 u16 16) u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7586,(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1833,Z6010,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6792 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,(R Z7788 u30 30),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),(R (R Z5020 u12 12) u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,(R Z6234 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,(R (R (R Z4062 u12 12) u22 22) u76 76),Z366,Z366⟩,⟨(R u91 Z1398 91),(R Z5150 u78 78),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6396,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2975 124),(R (R Z7256 u64 64) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4648,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1601,Z5382,Z1601,Z1601⟩,⟨(R u109 Z2320 109),(R (R Z6598 u30 30) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),(R Z7383 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R Z7697 u30 30),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z4929 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1870,(R Z6066 u30 30),Z1870,Z1870⟩,⟨(R u49 Z2527 49),(R Z6850 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z3793,(R Z7841 u64 64),Z262⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5045 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2025,(R Z6274 u16 16),Z2025,Z2025⟩,⟨Z2769,Z7079,Z2769,Z2769⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4096 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1481,(R Z5173 u78 78),Z1481,Z1481⟩,⟨Z2201,Z6438,Z2201,Z2201⟩,⟨(R u124 Z3090 124),(R Z7292 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z776,(R (R Z4746 u12 12) u76 76),Z776,Z776⟩,⟨(R u91 Z1617 91),Z5642,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2336 45),Z6674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3296 124),(R Z7402 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3606,(R (R Z7737 u30 30) u92 92),(R u65 Z116 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z4955 u12 12) u22 22) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1890,(R Z6136 u30 30),Z1890,Z1890⟩,⟨Z2574,Z6887,Z2574,Z2574⟩⟩,⟨⟨Z296,Z3847,Z296,Z296⟩,⟨(R u91 Z1292 91),(R Z5075 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u56 Z2055 56),(R Z6310 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2827,(R Z7174 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z505,Z4192,Z505,Z505⟩,⟨Z1509,Z5236,Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z6528,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3139 109),(R (R Z7319 u16 16) u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4773,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5772,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6710 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3326,(R Z7443 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,Z7520,(R u1 Z14 1)⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨Z1784,Z5974,Z1784,Z1784⟩,⟨Z2486,(R Z6764 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z179,Z3677,(R (R Z7775 u30 30) u64 64),Z179⟩,⟨Z1129,(R (R Z5004 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1967,(R Z6200 u30 30),Z1967,Z1967⟩,⟨(R u124 Z2668 124),Z6943,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u87 Z342 87),Z4010,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1342,(R Z5121 u78 78),Z1342,Z1342⟩,⟨Z2086,Z6358,Z2086,Z2086⟩,⟨(R u113 Z2937 113),(R Z7217 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4524,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1568 u78 78),Z5363,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2301 45),(R Z6576 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3197,(R (R Z7362 u16 16) u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7601 u30 30),(R u65 Z32 65)⟩,⟨(R u24 Z990 24),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1850,Z6024,Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R Z7795 u30 30) u64 64),(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),(R (R Z5027 u12 12) u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1991,(R Z6242 u16 16),Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R Z7033 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z381,(R (R Z4071 u12 12) u76 76),Z381,Z381⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5156 u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨Z2155,(R Z6410 u92 92),Z2155,Z2155⟩,⟨Z2982,(R Z7263 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),Z4732,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1605 91),Z5396,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2324 109),Z6618,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3239,(R (R Z7387 u16 16) u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R (R Z7704 u30 30) u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1007 24),(R (R Z4935 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1877,(R Z6100 u64 64),Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R (R Z6855 u30 30) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3813,(R Z7850 u64 64),(R Z271 u22 22)⟩,⟨Z1254,(R (R Z5056 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2041,(R Z6282 u16 16),Z2041,Z2041⟩,⟨Z2779,(R Z7139 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4104 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1490 u30 30),(R Z5185 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2205,(R Z6448 u64 64),Z2205,Z2205⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R (R Z7298 u16 16) u30 30),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨Z823,(R Z4752 u78 78),Z823,Z823⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5716,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z6684,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3303 124),(R Z7410 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R Z7752 u92 92),(R u65 Z126 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z4959 u12 12) u22 22) u76 76),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1913,Z6156,Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R Z6900 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1305,(R Z5081 u78 78),Z1305,Z1305⟩,⟨(R u56 Z2059 56),Z6318,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u87 Z2831 87),(R (R Z7179 u16 16) u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z509 u76 76),Z4216,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1515,Z5242,Z1515,Z1515⟩,⟨(R u107 Z2235 107),(R Z6538 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3147 109),(R (R Z7331 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z904 u22 22),Z4788,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1742,Z5782,Z1742,Z1742⟩,⟨Z2435,Z6716,Z2435,Z2435⟩,⟨Z3352,(R Z7451 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7533 u30 30),(R u65 Z20 65)⟩,⟨(R Z959 u23 23),Z4876,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1801 43),(R Z5990 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2493 49),(R Z6777 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3686,(R Z7779 u30 30),(R Z189 u76 76)⟩,⟨Z1139,(R (R Z5010 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R Z2677 u120 120),(R Z6982 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z348,Z4032,Z348,Z348⟩,⟨Z1352,(R Z5138 u78 78),Z1352,Z1352⟩,⟨(R Z2096 u120 120),(R Z6368 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2953,Z7244,Z2953,Z2953⟩⟩,⟨⟨(R Z665 u78 78),Z4570,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,Z5372,Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z6584 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,(R (R Z7366 u16 16) u30 30),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z994 24),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1858,(R Z6038 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7829 u64 64),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1995,(R (R Z6256 u16 16) u92 92),Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R Z7053 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z388,(R (R Z4079 u12 12) u76 76),Z388,Z388⟩,⟨Z1424,(R Z5160 u78 78),Z1424,Z1424⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨(R u124 Z2986 124),(R Z7277 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z752,(R (R (R Z4736 u12 12) u22 22) u76 76),Z752,Z752⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5410,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2328 109),Z6640,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u123 123),(R (R Z7391 u16 16) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7724,(R u65 Z70 65)⟩,⟨Z1019,(R (R Z4941 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1882,Z6110,Z1882,Z1882⟩,⟨(R u113 Z2551 113),Z6870,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨(R Z1278 u27 27),(R Z5063 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2047,(R (R Z6290 u16 16) u64 64),Z2047,Z2047⟩,⟨(R Z2783 u120 120),Z7155,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4120 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,Z5197,Z1496,Z1496⟩,⟨(R u43 Z2213 43),Z6506,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,(R Z7302 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z827 u78 78),(R Z4759 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1667,Z5742,Z1667,Z1667⟩,⟨(R u109 Z2361 109),Z6696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z7422 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R Z7757 u92 92),Z139⟩,⟨(R u87 Z1070 87),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1930 109),(R Z6170 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z6915,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3876,Z318,Z318⟩,⟨Z1311,(R Z5087 u78 78),Z1311,Z1311⟩,⟨Z2064,Z6326,Z2064,Z2064⟩,⟨(R u56 Z2841 56),(R Z7183 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4252,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1546,Z5267,Z1546,Z1546⟩,⟨Z2242,(R Z6552 u92 92),Z2242,Z2242⟩,⟨Z3158,(R Z7347 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z908 u22 22),Z4794,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,(R Z7457 u30 30),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7552,(R u65 Z24 65)⟩,⟨(R u87 Z969 87),Z4903,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),Z6000,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z6786,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3710,(R Z7784 u30 30),(R Z193 u76 76)⟩,⟨(R Z1143 u88 88),(R (R Z5014 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1982,Z6222,Z1982,Z1982⟩,⟨(R u49 Z2688 49),(R Z7003 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z357,(R (R Z4054 u12 12) u76 76),Z357,Z357⟩,⟨(R Z1356 u92 92),(R Z5146 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2101 u120 120),Z6386,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2970 u60 60),(R Z7250 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4616,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,Z5376,Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R Z6592 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R Z7373 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R Z7690 u92 92),(R u1 Z42 1)⟩,⟨Z999,(R (R Z4924 u12 12) u76 76),Z999,Z999⟩,⟨Z1864,Z6050,Z1864,Z1864⟩,⟨Z2522,(R Z6843 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3773,Z7834,Z247⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5037 u12 12) u76 76),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2018,(R Z6266 u16 16),Z2018,Z2018⟩,⟨(R u56 Z2745 56),Z7068,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z397,(R (R Z4083 u12 12) u76 76),Z397,Z397⟩,⟨(R (R (R Z1438 u12 12) u27 27) u60 60),(R Z5166 u78 78),(R (R (R Z1438 u12 12) u27 27) u60 60),(R (R (R Z1438 u12 12) u27 27) u60 60)⟩,⟨Z2196,Z6430,Z2196,Z2196⟩,⟨Z2997,Z7284,Z2997,Z2997⟩⟩,⟨⟨Z772,(R (R Z4742 u12 12) u76 76),Z772,Z772⟩,⟨(R u87 Z1613 87),(R Z5487 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),Z6654,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3263 u123 123),(R (R Z7396 u16 16) u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R Z7732 u64 64),(R u1 Z89 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4947 u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1886,Z6126,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R Z6880 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨(R u91 Z1284 91),(R Z5067 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2051,Z6298,Z2051,Z2051⟩,⟨Z2787,Z7164,Z2787,Z2787⟩⟩,⟨⟨Z477,(R Z4170 u78 78),Z477,Z477⟩,⟨Z1503,Z5203,Z1503,Z1503⟩,⟨(R u43 Z2223 43),Z6518,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3115 45),(R (R Z7306 u16 16) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u88 88),Z5761,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6702,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3321,Z7438,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3653,(R Z7763 u92 92),(R Z162 u12 12)⟩,⟨Z1077,(R (R Z4983 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1947,Z6178,Z1947,Z1947⟩,⟨(R Z2626 u123 123),(R (R Z6923 u16 16) u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u87 Z329 87),Z3880,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1321,(R (R Z5095 u22 22) u78 78),Z1321,Z1321⟩,⟨(R u56 Z2068 56),Z6334,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2852 56),(R (R Z7187 u16 16) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4296,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1552,Z5276,Z1552,Z1552⟩,⟨(R u107 Z2269 107),(R Z6560 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7354 u16 16) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z923,(R Z4802 u22 22),Z923,Z923⟩,⟨Z1772,Z5862,Z1772,Z1772⟩,⟨Z2477,Z6742,Z2477,Z2477⟩,⟨Z3380,Z7468,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7477,(R u1 Z8 1)⟩,⟨Z931,(R Z4811 u22 22),Z931,Z931⟩,⟨Z1780,(R Z5968 u16 16),Z1780,Z1780⟩,⟨Z2483,Z6758,Z2483,Z2483⟩⟩,⟨⟨Z173,Z3671,(R Z7771 u30 30),Z173⟩,⟨Z1126,(R (R Z4990 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1962,(R Z6196 u92 92),Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6939,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,⟨Z1339,(R Z5117 u78 78),Z1339,Z1339⟩,⟨Z2080,(R Z6346 u64 64),Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z7200,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4364 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1563,(R Z5321 u22 22),Z1563,Z1563⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6570 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3188,(R (R Z7359 u16 16) u92 92),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7595 u92 92),(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z6796 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R (R Z7790 u30 30) u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1988,(R Z6236 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z7010,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u91 Z1400 91),(R Z5151 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6398 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2976 124),(R Z7257 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1602,Z5383,Z1602,Z1602⟩,⟨(R u109 Z2321 109),(R (R Z6599 u30 30) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),(R Z7384 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R Z7699 u30 30),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z4930 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1873,(R Z6068 u30 30),Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R Z6851 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z7842 u64 64),(R Z268 u22 22)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5046 u12 12) u76 76),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2028,(R Z6276 u16 16),Z2028,Z2028⟩,⟨Z2770,(R Z7086 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4098 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1483,(R Z5176 u78 78),Z1483,Z1483⟩,⟨Z2202,Z6442,Z2202,Z2202⟩,⟨(R u124 Z3092 124),(R Z7293 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z811,(R (R Z4749 u12 12) u76 76),Z811,Z811⟩,⟨(R u87 Z1618 87),Z5652,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3297 124),Z7405,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7738 u30 30) u92 92),(R u65 Z117 65)⟩,⟨Z1042,(R (R (R Z4956 u12 12) u22 22) u76 76),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6140,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R Z6892 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1293 91),(R Z5077 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2056,(R Z6312 u92 92),Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R Z7175 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4194 u22 22),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1510,Z5237,Z1510,Z1510⟩,⟨(R u107 Z2230 107),(R Z6530 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3141 109),(R (R Z7322 u16 16) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5774,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3328,(R (R Z7444 u30 30) u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,(R (R Z7522 u30 30) u92 92),(R u1 Z16 1)⟩,⟨Z936,Z4863,Z936,Z936⟩,⟨(R u43 Z1789 43),Z5976,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3680,(R Z7776 u30 30),Z180⟩,⟨Z1130,(R (R Z5005 u12 12) u76 76),Z1130,Z1130⟩,⟨Z1968,Z6202,Z1968,Z1968⟩,⟨(R u124 Z2669 124),Z6944,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4012,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1343,(R Z5122 u78 78),Z1343,Z1343⟩,⟨Z2088,(R Z6362 u92 92),Z2088,Z2088⟩,⟨(R Z2942 u123 123),Z7225,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u109 Z660 109),Z4532,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1569 u78 78),Z5366,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2309 45),(R Z6578 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3199,(R (R Z7363 u16 16) u30 30),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z7604 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z991,(R (R (R Z4914 u12 12) u76 76) u78 78),Z991,Z991⟩,⟨Z1851,(R Z6028 u64 64),Z1851,Z1851⟩,⟨(R u113 Z2514 113),(R Z6805 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7796 u30 30) u64 64),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R (R Z5028 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1992,(R Z6244 u16 16),Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R Z7035 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,(R (R Z4072 u12 12) u76 76),Z383,Z383⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5157 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨Z2171,(R Z6412 u92 92),Z2171,Z2171⟩,⟨(R u124 Z2983 124),(R (R Z7264 u30 30) u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),Z5398,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2325 109),(R Z6628 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3241,(R Z7388 u16 16),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,Z7716,(R u65 Z67 65)⟩,⟨(R u24 Z1008 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1878,Z6102,Z1878,Z1878⟩,⟨(R u49 Z2532 49),Z6857,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3816,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1260,(R Z5057 u78 78),Z1260,Z1260⟩,⟨Z2043,(R Z6284 u16 16),Z2043,Z2043⟩,⟨Z2780,(R Z7140 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4114 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1491 u30 30),(R Z5186 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2206,(R Z6494 u92 92),Z2206,Z2206⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z7299 u16 16),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4753 u22 22) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1654,Z5723,Z1654,Z1654⟩,⟨(R u109 Z2357 109),(R Z6686 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,Z7412,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R (R Z7753 u64 64) u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z4960 u12 12) u22 22) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),Z6158,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2600,(R Z6901 u16 16),Z2600,Z2600⟩⟩,⟨⟨Z307,Z3873,Z307,Z307⟩,⟨Z1307,(R Z5082 u78 78),Z1307,Z1307⟩,⟨Z2060,Z6320,Z2060,Z2060⟩,⟨(R u87 Z2832 87),(R Z7180 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4224,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1516,Z5246,Z1516,Z1516⟩,⟨(R u107 Z2237 107),(R Z6542 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),(R (R Z7343 u16 16) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z905 u22 22),Z4789,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1754,Z5788,Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z6722 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3353,(R (R Z7452 u64 64) u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7534 u30 30),(R u65 Z21 65)⟩,⟨(R Z960 u27 27),Z4878,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u43 Z1804 43),(R Z5992 u92 92),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2495 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3688,(R (R Z7781 u30 30) u64 64),Z190⟩,⟨Z1140,(R (R Z5011 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨Z2681,Z6990,Z2681,Z2681⟩⟩,⟨⟨Z353,(R (R (R Z4049 u12 12) u76 76) u78 78),Z353,Z353⟩,⟨Z1353,(R Z5139 u78 78),Z1353,Z1353⟩,⟨(R Z2098 u120 120),Z6370,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2963,Z7246,Z2963,Z2963⟩⟩,⟨⟨Z676,Z4572,Z676,Z676⟩,⟨Z1575,Z5373,Z1575,Z1575⟩,⟨(R u109 Z2313 109),(R Z6586 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,(R (R Z7367 u16 16) u30 30),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R Z7631 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z995 24),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1860,(R Z6040 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z6837,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7831 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),(R (R Z5034 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,(R (R Z6258 u16 16) u30 30),Z1996,Z1996⟩,⟨Z2731,(R (R Z7059 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨Z390,(R (R Z4080 u12 12) u76 76),Z390,Z390⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5163 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨Z2178,Z6424,Z2178,Z2178⟩,⟨(R u124 Z2987 124),Z7281,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z753,(R (R Z4738 u12 12) u76 76),Z753,Z753⟩,⟨(R u91 Z1610 91),(R Z5433 u22 22),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2329,Z6642,Z2329,Z2329⟩,⟨(R Z3260 u123 123),(R Z7392 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,Z7727,(R u65 Z71 65)⟩,⟨Z1025,(R (R Z4942 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1883,Z6112,Z1883,Z1883⟩,⟨(R u113 Z2552 113),Z6871,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3827,Z283,Z283⟩,⟨Z1279,(R Z5064 u78 78),Z1279,Z1279⟩,⟨Z2048,(R (R Z6292 u16 16) u64 64),Z2048,Z2048⟩,⟨(R Z2784 u120 120),Z7159,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R Z4148 u78 78),Z455,Z455⟩,⟨Z1497,Z5198,Z1497,Z1497⟩,⟨(R u43 Z2214 43),Z6508,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3108 45),(R Z7303 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z828 u76 76),(R Z4760 u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5753,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 Z2363 109),(R Z6697 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z7434 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R Z7758 u64 64) u92 92),Z141⟩,⟨(R u87 Z1071 87),(R (R Z4980 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1931 109),(R Z6172 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6916 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3877,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1315,(R (R Z5089 u22 22) u78 78),Z1315,Z1315⟩,⟨(R u56 Z2065 56),Z6328,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7184 u16 16),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4272,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1547,Z5269,Z1547,Z1547⟩,⟨(R u43 Z2243 43),(R Z6554 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3179 u64 64),(R Z7351 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z920,Z4797,Z920,Z920⟩,⟨Z1769,Z5818,Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z6733,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,(R Z7458 u30 30),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7556 u64 64),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u107 Z1827 107),Z6002,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z6787,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3713,(R Z7785 u30 30),Z194⟩,⟨(R Z1144 u88 88),(R (R Z5015 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,Z6226,Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R Z7004 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4056 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1357 u92 92),(R Z5147 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2102,Z6388,Z2102,Z2102⟩,⟨Z2971,(R Z7251 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4626,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5377,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2317 109),(R Z6594 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3210,(R Z7375 u16 16),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R Z7693 u92 92),(R u1 Z43 1)⟩,⟨(R u24 Z1000 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1866,Z6052,Z1866,Z1866⟩,⟨(R u49 Z2524 49),(R Z6846 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,Z3774,(R Z7836 u64 64),Z249⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5040 u12 12) u76 76),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2020,(R Z6268 u16 16),Z2020,Z2020⟩,⟨(R u56 Z2748 56),Z7071,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4084 u12 12) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1466,(R Z5167 u78 78),Z1466,Z1466⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨(R u43 Z3011 43),Z7287,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z773,(R (R Z4743 u12 12) u76 76),Z773,Z773⟩,⟨Z1614,(R Z5494 u22 22),Z1614,Z1614⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3291 124),(R (R Z7397 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7733 u30 30) u92 92),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R (R Z4950 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1887,(R Z6130 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R Z6883 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3842,Z292,Z292⟩,⟨Z1286,(R Z5068 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2052 56),Z6300,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2792 56),(R Z7166 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z478,(R Z4172 u78 78),Z478,Z478⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨(R u43 Z2224 43),Z6520,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R Z7314 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1676 u88 88) u92 92),Z5763,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6704,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,Z7440,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3654,(R Z7764 u92 92),(R Z163 u12 12)⟩,⟨Z1078,(R (R Z4984 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1950,Z6182,Z1950,Z1950⟩,⟨Z2628,(R Z6926 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1322,(R (R Z5097 u22 22) u78 78),Z1322,Z1322⟩,⟨(R u56 Z2069 56),Z6338,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7191,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4308,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1554,Z5298,Z1554,Z1554⟩,⟨(R u107 Z2270 107),(R Z6562 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3183 u30 30),(R (R Z7355 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z924,(R Z4803 u22 22),Z924,Z924⟩,⟨Z1774,Z5895,Z1774,Z1774⟩,⟨Z2478,Z6745,Z2478,Z2478⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37127 ok37127)
