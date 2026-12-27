import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 1098981670956924988) (lf 57349)) (node (lf 57727112241161) (lf 14228488276) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 1135012667536113728) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957033582820) (lf 747672308155727880) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 79791760605869320014209030) (lf 10939924496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92487031301390908245950482) (lf 13422559304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 1004407180440879124) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 6567779561946705330196) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354269830) (lf 1144013272338382900) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953510041) (lf 9297978755151535980574) (lf 12953510041) (lf 12953510041)) (node (lf 1630359) (lf 1044951123436044330) (lf 1630359) (lf 1630359)) (node (lf 1139548161054572732) (lf 936838889694953508) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14563877001) (lf 138548666662936) (lf 14563877001) (lf 14563877001)) (node (lf 140200551833759) (lf 95669055324206) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 116011228299326) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 140749434142768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1153035866970128452) (lf 1597575)) (node (lf 1053936882281627786) (lf 11677925422) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 950357387037261832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194860933196) (lf 7674647250169005228040) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 2885787659) (lf 13087703092) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 138552290541646) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 950362886474530852) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041812513980628) (lf 7674647256766074994708) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114358941221000) (lf 1080947483116503056) (lf 114358941221000) (lf 114358941221000)) (node (lf 94905178124558541550600218) (lf 954849990474891294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 116012436029488) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 6936777503711955402790) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362330129) (lf 7822284261949826400280) (lf 4362330129) (lf 4362330129)) (node (lf 17248559293) (lf 131955221168206) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1098994320709419076) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 107759387836464) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994343) (lf 105565330604086) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468941) (lf 1099000913752653832) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192058063) (lf 8781587002582412951560) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482650996740) (lf 1335392) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16443220149) (lf 139654889193596) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632900) (lf 140752454975524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 747687701318516772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136283283) (lf 138548129792016) (lf 117110136283283) (lf 117110136283283)) (node (lf 138551351550132) (lf 864790088797028392) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056415) (lf 1004407182454145074) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 8560226090190170095654) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 105563719991326) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 9371765743541136310324) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 140753059438696) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 846774593728774194) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 131404458746023) (lf 1966138) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989720716) (lf 1004410478438940684) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303419314385) (lf 1098955282677366796) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671497351) (lf 138546787147816) (lf 10671497351) (lf 10671497351)) (node (lf 11437512784544503480342) (lf 783713203023888414) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974919) (lf 122606687453222) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 7674647265562168016932) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 1135039057157390352) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 954875276826345512) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 116011094081596) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 8560145027595900534826) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 13690830888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 1135006070466347060) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 6051198663690790535176) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 8781505966376422457404) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 1153055657642852412) (lf 155655)) (node (lf 57727649128457) (lf 16912842876) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 16107110496) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033566408) (lf 8560036922513145774088) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 84122371432581) (lf 864780748853870616) (lf 84122371432581) (lf 84122371432581)) (node (lf 133602945163411) (lf 139651399532616) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535388905489) (lf 116008409726996) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528305913909) (lf 9002749779680795328532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361882121) (lf 113260637044794) (lf 44531361882121) (lf 44531361882121)) (node (lf 12215287960) (lf 86869472133150) (lf 12215287960) (lf 12215287960)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 1153055656032239652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959644171) (lf 954857689203769368) (lf 3959644171) (lf 3959644171)) (node (lf 1144019871287656606) (lf 954862088592457780) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 1098994320306765886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457321) (lf 1044938474622779440) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3309923) (lf 1153055658179723332) (lf 1335443)) (node (lf 103915460059277) (lf 12080070708) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772262603) (lf 950363984107126792) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 7231970428395444469768) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 1597498) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 14228062292) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 950367284521107492) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1135041811574325428) (lf 7674692292762348781588) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 1134993975838244894) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007699) (lf 14160855088) (lf 1007699) (lf 1007699)) (node (lf 9408965512754617893054) (lf 1153019372282200102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509764625) (lf 900803494800850968) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1044957723055947856) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 1098992666072973360) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 116560447045686) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 1004384090159480844) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 9003056017858387312648) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 95117487743109) (lf 1966275) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 86867861372958) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 950357389050527782) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264484952) (lf 8560036937906308562980) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117110136283269) (lf 864770297587630096) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244535) (lf 131953475354664) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 116010422992946) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1098969576329019430) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 116558836432926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 864790092555223092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 134155384815724) (lf 15369543845) (lf 15369543845)) (node (lf 3309885) (lf 855781792983531570) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322848423588720623686) (lf 1098994316951322636) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1153054011731804368) (lf 8560136003903971360780) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892837521) (lf 810743601377476654) (lf 13892837521) (lf 13892837521)) (node (lf 16577388723) (lf 6715425577628246376478) (lf 16577388723) (lf 16577388723)) (node (lf 1777875) (lf 1099000915765919782) (lf 1777875) (lf 1777875)) (node (lf 14020088513050675347548) (lf 7674692301558441803812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546515) (lf 95667712540696) (lf 10671546515) (lf 10671546515)) (node (lf 34638307647519) (lf 131955623100456) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 1098994320172548156) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 9002893906963499352106) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 1966120) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9371810780636921724982) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 8560172059089269456956) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 9002947961154144174142) (lf 1106053)) (node (lf 10994736881380318601250) (lf 11677417518) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013001) (lf 950340894362599432) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 7010528434717234380808) (lf 7449960491) (lf 7449960491))) (node (node (lf 684626317392527492) (lf 1335336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1089970077883973778) (lf 16107798604) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12396644407632368042000) (lf 1099000914557960212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 112434676557187076642734132) (lf 801722100888240148) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3288473609) (lf 954875282128011340) (lf 3288473609) (lf 3288473609)) (node (lf 34638710399019) (lf 864777997927317534) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 122607492284464) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985975) (lf 1153014974235623462) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1302559) (lf 7084333434206809341976) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 109962706092090) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 950373883738456132) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 140750105313328) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3309929) (lf 1153055658985029712) (lf 872488965)) (node (lf 95119165653132) (lf 113261777895476) (lf 95119165653132) (lf 95119165653132)) (node (lf 1679437) (lf 1004417075240370184) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182190) (lf 8781496930589865377800) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 12148170917) (lf 983136) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 1044957720103157796) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 9002866873271107174420) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696767540) (lf 1134993975838441502) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007643) (lf 134155384815664) (lf 1007643) (lf 1007643)) (node (lf 141304224686273) (lf 846767996659007526) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 303139) (lf 83570937561112) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1144009971319914542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1098994321514725456) (lf 7047258149) (lf 7047258149)) (node (lf 3408183) (lf 140753058463792) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567662002214) (lf 138550679928886) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 114912724033677) (lf 1004396184787566604) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017742) (lf 666609713886167052) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 774698310208405636) (lf 16912449603) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857884217955877012) (lf 954857689606422558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 1004407181648838694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615675) (lf 846766893926055972) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230218758660702340) (lf 783705508053106704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356211759) (lf 105557411708968) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956932425629850) (lf 140752455090226) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 7010564482205951082538) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302198343) (lf 7822338320538517733428) (lf 5302198343) (lf 5302198343)) (node (lf 7986815079) (lf 140753461993582) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 1153029268692303922) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 12885688384) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16040730831) (lf 950350790772703252) (lf 16040730831) (lf 16040730831)) (node (lf 7986896947) (lf 1153029266142167052) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745353863) (lf 1135002771931029550) (lf 11745353863) (lf 11745353863)) (node (lf 12282290327) (lf 810734800788160542) (lf 12282290327) (lf 12282290327)) (node (lf 1777815) (lf 122606955397162) (lf 1777815) (lf 1777815)) (node (lf 139105067245757) (lf 9002857874867945439268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 105563317338136) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372719) (lf 16107110440) (lf 106115691372719) (lf 106115691372719)) (node (lf 1827023) (lf 140750105600060) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 1098971775352274986) (lf 3522847) (lf 3522847))) (node (node (lf 1035923583015338118) (lf 11678351406) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485877828) (lf 105561169854522) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 738665108900970504) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 8560226102284798001212) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1153052359242137662) (lf 1597573)) (node (lf 129204361732267) (lf 113261375242286) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 1004393985495842824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 882780298319101960) (lf 16846250155) (lf 16846250155))) (node (node (lf 900803498022609030) (lf 1597612) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538661834773) (lf 116562057658446) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595529) (lf 950352990869733412) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104664461525) (lf 1098959680723877908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731940489) (lf 138554572242979) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115755) (lf 9298077834343338311710) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 116011227922480) (lf 8120901657) (lf 8120901657)) (node (lf 141304358953151) (lf 936839987327270950) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999903581552459926) (lf 864774695634288664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575921) (lf 109962706288712) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 116011630952516) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 1098982770468175920) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 140753863868524) (lf 1409392645)) (node (lf 1433647) (lf 12080578612) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 122604674187272) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 1153025967338799112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797105876965343236) (lf 13826023502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573477) (lf 16913399932) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 1071979317867429924) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 9002947938064399990804) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645083369476) (lf 116557896908816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 139101174472885) (lf 131953072652328) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810635) (lf 950362887414054962) (lf 1810635) (lf 1810635)) (node (lf 1157564759124345024) (lf 8560145025396877279270) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1135002771931267118) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1071984268823871592) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 140753863868464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 13690830906) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 1004406080392364044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372022478413690945710) (lf 846753699786522636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918828891648401540) (lf 89620801339422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307581975) (lf 6715398556030482104350) (lf 34638307581975) (lf 34638307581975)) (node (lf 974937) (lf 1004417077253636134) (lf 974937) (lf 974937)) (node (lf 17114833147) (lf 1098968476816900132) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080579607) (lf 9298077826646756917264) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956079) (lf 900825483422728232) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389402717) (lf 1004410481660166204) (lf 8389402717) (lf 8389402717)) (node (lf 3260685) (lf 7674692304856976687146) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682161262724) (lf 12080021544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503843527) (lf 131953475715124) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 6936606350433440595976) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7231979464182001549372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 950357387842568212) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 1098955282677858316) (lf 16846348531) (lf 16846348531))) (node (node (lf 927828394321723526) (lf 918833290969448500) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 135802505322675) (lf 819741997492781086) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 950363986388828202) (lf 1827015) (lf 1827015)) (node (lf 1153060609606975708) (lf 9002866882067200196644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893333) (lf 116558433779736) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117039) (lf 810743601981456430) (lf 140200686117039) (lf 140200686117039)) (node (lf 843877) (lf 950373883335802942) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 855781789896425520) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 12886310976) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 1080980471687053376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757233557544) (lf 8560027915313891016712) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293521) (lf 1044938474891575356) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 140750105706556) (lf 90117)) (node (lf 26940786647049) (lf 1409120) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 954873078608461896) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 6936723444023752441864) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79791760605869320014209028) (lf 13087408144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92487031319405306755432466) (lf 16107765832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523123217) (lf 950367283447365652) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867093) (lf 6936714443421567451156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 100066497855542) (lf 1187857) (lf 1187857)) (node (lf 12953493657) (lf 864777994169171998) (lf 12953493657) (lf 12953493657)) (node (lf 2023575) (lf 116009886122026) (lf 2023575) (lf 2023575)) (node (lf 1153060609204125884) (lf 9002947946860493013028) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551768223) (lf 98967589699636) (lf 140200551768223) (lf 140200551768223)) (node (lf 942183) (lf 122608298065982) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 855787287454646320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1153049061109858372) (lf 1204363)) (node (lf 1053937981793255562) (lf 138550143057966) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1663051) (lf 1004400582565707784) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517260) (lf 9002812823478508863496) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 5033271307) (lf 12215148598) (lf 5033271307) (lf 5033271307)) (node (lf 33538661720085) (lf 139651802185806) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 1004406082002976804) (lf 132505178579089) (lf 132505178579089)) (node (lf 1135041812513980596) (lf 9002812830075578630164) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 86871082516496) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 9298113863140357341214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 122609505796144) (lf 1007709) (lf 1007709)) (node (lf 9445881521099733975230) (lf 7010564480006927826982) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509813777) (lf 864774699392434200) (lf 6509813777) (lf 6509813777)) (node (lf 140750441922748) (lf 16107536504) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 1098986069003108400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 109963377180726) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 140751649439752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 9002947931467330224136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95117487743115) (lf 786499) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148056213) (lf 783713199668396062) (lf 12148056213) (lf 12148056213)) (node (lf 102762089264516544363790356) (lf 950352991003951142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693419988264583272) (lf 6936723459416915230756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99516071190661) (lf 139647641436176) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351550124) (lf 900818886352863272) (lf 138551351550124) (lf 138551351550124)) (node (lf 1826971) (lf 950367285460631602) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 9002947947960004640806) (lf 3285391) (lf 3285391))) (node (node (lf 10773132748219717271556) (lf 109961766567966) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111747289221) (lf 98962489425972) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 130856044576876) (lf 15638241445) (lf 15638241445)) (node (lf 3178813) (lf 9002857882564526833714) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 983098) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1044957718492545036) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 140746883989516) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239175) (lf 98967590559796) (lf 11745239175) (lf 11745239175)) (node (lf 12819292339) (lf 783713204634501150) (lf 12819292339) (lf 12819292339)) (node (lf 581655) (lf 1071972720931880998) (lf 581655) (lf 581655)) (node (lf 1144052860663513322) (lf 9002812838871671652388) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10671562903) (lf 86871619387416) (lf 10671562903) (lf 10671562903)) (node (lf 34638576082975) (lf 1144026463994478632) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353237) (lf 122608163848252) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 855777394937020458) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120685952419553314) (lf 13825065000) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 100062001053750) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 6567707497755597504520) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 9002866895261339729980) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3473751) (lf 882809987817570366) (lf 155659)) (node (lf 10920940892388331929608) (lf 17047060606) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 119310502109321) (lf 116009617580070) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499205) (lf 878307490654584856) (lf 110510650499205) (lf 110510650499205)) (node (lf 819754100241744018) (lf 113263388508236) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53331750395921) (lf 122605479493652) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 1153011674492731412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3288473613) (lf 10939727930) (lf 3288473613) (lf 3288473613)) (node (lf 12886392984) (lf 1134993975837933598) (lf 12886392984) (lf 12886392984)) (node (lf 5973385289) (lf 140751649718314) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 6567806593440074252326) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 94568201322520) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287591070) (lf 1144013272942362676) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892581) (lf 1099000917376532542) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 103361341259824) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1098992666073202768) (lf 1597587)) (node (lf 103915460010125) (lf 105565196386356) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1004407179635572744) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 7674692286165279014920) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785684) (lf 138552693194836) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1080978823360118928) (lf 950373881590972452) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 846758101054357524) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 131951999516702) (lf 68723570860085) (lf 68723570860085)) (node (lf 679963) (lf 14966161456) (lf 679963) (lf 679963)) (node (lf 141304359002353) (lf 7010609516003201613862) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6510092313) (lf 918817893310365720) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 864786790262194222) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 116012436258896) (lf 7315726437) (lf 7315726437)) (node (lf 3326259) (lf 140751447654448) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585067) (lf 12214599734) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082829) (lf 1004392886252634124) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 1153049057083326472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787525) (lf 1335416) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460773) (lf 86869471985694) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1004400584578973734) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693419988130267224) (lf 9002758795676143108132) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 810731505810817156) (lf 79171279978512) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356244527) (lf 1135006070465789992) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056395) (lf 1071972721737187378) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 801734195516145706) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 10603986974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 9298023803242437673012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099005867796758692) (lf 17181597804) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326269) (lf 9002866889763781591090) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 26941189333009) (lf 112163071557696) (lf 26941189333009) (lf 26941189333009)) (node (lf 12322920488879407095882) (lf 1099000914021089292) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140753663492304) (lf 846753703007846412) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892968593) (lf 878300895061114926) (lf 13892968593) (lf 13892968593)) (node (lf 12819292327) (lf 7527082316872943042590) (lf 12819292327) (lf 12819292327)) (node (lf 1827033) (lf 140748629106726) (lf 1827033) (lf 1827033)) (node (lf 14020088513050675216444) (lf 8560136017098110894116) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 16106913832) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1099000917242314812) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 1153029268155433002) (lf 3440927) (lf 3440927))) (node (node (lf 127005338427527) (lf 983080) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 131953609932854) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 9002677715489687502856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 882808888305942588) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1044939574403203134) (lf 1138821)) (node (lf 10994736874783047434250) (lf 105564793733166) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035209) (lf 950349690455752712) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 7674611221371986198536) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379382255801213173892) (lf 548904) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089971177395601554) (lf 13691191372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858317001) (lf 140751649538068) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576213) (lf 846758097833033748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957257) (lf 954875284275494988) (lf 5435957257) (lf 5435957257)) (node (lf 33539064487979) (lf 9371810767442782191646) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 116011093688368) (lf 8120967257) (lf 8120967257)) (node (lf 141304358985967) (lf 801731996492890150) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10551960982613777399830) (lf 9297942723055982067736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 113261241024570) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 1004417079266902084) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 882809985133166640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1099005860212736104) (lf 1409359877)) (node (lf 103365704237196) (lf 116560312827956) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535388921925) (lf 1044951121154342920) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 1153024867827154952) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13624500363) (lf 13691543628) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 16912449632) (lf 12148170901) (lf 12148170901)) (node (lf 696403) (lf 116009483468836) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 1153025968144105492) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 109960827043856) (lf 46732801155093) (lf 46732801155093)) (node (lf 1423205656064114740) (lf 9372080983420424912926) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 104576584825608356753915930) (lf 17180549168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291885296) (lf 8781496947082539794470) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 319523) (lf 1144046256949018648) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 864786792409727022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 140751650029648) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 134148204101680) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 105015105904807) (lf 139650191573046) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301325) (lf 122604942131212) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855513644349823500462) (lf 1153002877862707212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918813498284261508) (lf 16913031292) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 94568603975710) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 950367284655325222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833459) (lf 855774093315014692) (lf 8523833459) (lf 8523833459))) (node (node (lf 954862087049461892) (lf 1080962876279521296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356211743) (lf 6442926120) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 950363987596787772) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 801734199408476202) (lf 3178765) (lf 3178765))) (node (node (lf 810742502000967812) (lf 139648580960286) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893181639) (lf 918833286473154612) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 140753462091886) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 9002947954557074407474) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369121227842846736) (lf 16107700288) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16040714443) (lf 950352989795991572) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892837511) (lf 1135014320159031342) (lf 13892837511) (lf 13892837511)) (node (lf 16577388711) (lf 1080962877219045406) (lf 16577388711) (lf 16577388711)) (node (lf 1728711) (lf 950357389318963242) (lf 1728711) (lf 1728711)) (node (lf 141304224719037) (lf 1153024869706203172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 138554572242984) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 140752455172156) (lf 2089183) (lf 2089183)) (node (lf 3277089) (lf 140748897746986) (lf 3277089) (lf 3277089))) (node (node (lf 1035927981061849222) (lf 12081004596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 1144019866924613690) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757368004648) (lf 6567779555349635563528) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440975) (lf 936852083834486844) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 936856481880997956) (lf 1138823)) (node (lf 783720904639398026) (lf 116559910174766) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8560226109437932765320) (lf 950352988990685192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 936823494652854280) (lf 15772246187) (lf 15772246187))) (node (node (lf 900803498022609028) (lf 11678277678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325524299827) (lf 13825212494) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 1004396186398179364) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 140747420860436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026940557) (lf 138554572243011) (lf 14026940557) (lf 14026940557)) (node (lf 94902964506261946789871642) (lf 927828392710619166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 122608297689136) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 1044926379994775590) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080579601) (lf 7379562404179991855128) (lf 2080579601) (lf 2080579601)) (node (lf 1441187619047702576) (lf 131954818515016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 122608700719172) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 140750239547440) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 138550545711156) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 1071972718918615048) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 7674728314962298044424) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887797105876965343236) (lf 14228414548) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 17047617662) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728659) (lf 1098994318561935396) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 1153035863748902932) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981059645284720644) (lf 9664462864) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 139101174472877) (lf 95665565057064) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056413) (lf 1004406082942500914) (lf 2056413) (lf 2056413)) (node (lf 141304291786944) (lf 8781505954281794551846) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1368227) (lf 98966650126366) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1135002771931463726) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1099005866588143720) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 7010609522600271380530) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 131404458746027) (lf 13825065018) (lf 131404458746027) (lf 131404458746027)) (node (lf 936861435992506508) (lf 950363984375562252) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363561) (lf 855760899175481356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671497355) (lf 1134996726899245086) (lf 10671497355) (lf 10671497355)) (node (lf 11437260579116744491030) (lf 783713200473751582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729111) (lf 1044951123167608870) (lf 729111) (lf 729111)) (node (lf 16980599027) (lf 140748494602276) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 131951059795984) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 131954280759336) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 950373883201585212) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 8560136020396645777450) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113556504708) (lf 12214255656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 98964100350004) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 7010393326728413020168) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 7674701321951836094524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32439284441139) (lf 112163608428616) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 950362885400789012) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 140746884481036) (lf 16577880243) (lf 16577880243))) (node (node (lf 927837190414745734) (lf 927840490224205876) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9076653868811560468630) (lf 819742000042917918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1004407181917274154) (lf 2023647) (lf 2023647)) (node (lf 1153060609606975676) (lf 1153025969217847332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893321) (lf 10201333784) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117023) (lf 819750801236213806) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 1004417078864248894) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 1044932977064558640) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 13423181896) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 954868682172563520) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9002749773083725561864) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 8781695117560772362300) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 9003083068043453907004) (lf 155653)) (node (lf 57727649128485) (lf 1966252) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 954876377143345230) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 7010510420318724866056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (node (lf 92487031319406406267060242) (lf 13422755912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412305) (lf 950373880517230612) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 7010501419716539875348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 1135007172595253302) (lf 1140957193) (lf 1140957193)) (node (lf 12886393012) (lf 918821190502924318) (lf 12886393012) (lf 12886393012)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089087) (lf 1153035864822644772) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 94568201011224) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 900818893063913524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942187) (lf 1071972722542493758) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 882808885621522480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3162467) (lf 140750642577476) (lf 1335435)) (node (lf 103915460059301) (lf 139649654702126) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 950362884595482632) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845590604) (lf 1153019370268934152) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155211) (lf 13087719478) (lf 1155211) (lf 1155211)) (node (lf 64325524299813) (lf 14227865684) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178546321) (lf 950363985986175012) (lf 132505178546321) (lf 132505178546321)) (node (lf 1135041812513849524) (lf 1153019371074240532) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659219) (lf 9664004112) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 131951999320094) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 127557509644336) (lf 761883) (lf 761883)) (node (lf 9445881521099197104318) (lf 7674647266661679644710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6510092319) (lf 9298023787849274884120) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 138554572636284) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 140751649931332) (lf 1990819) (lf 1990819)) (node (lf 3227955) (lf 140750642249776) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 61027123601455) (lf 112162400469046) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 140752454746120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735759) (lf 1153035862943596552) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112709673787531) (lf 1597536) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 86865311236126) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632852) (lf 1004396186532397094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7010510435711887654948) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108257235077) (lf 711647914015047696) (lf 117108257235077) (lf 117108257235077)) (node (lf 138551150149804) (lf 954862082686615592) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728715) (lf 950373882530496562) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 1153035864956862502) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927599102173218) (lf 112160789856286) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172896167502018) (lf 7379562419573154644020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 130856849883244) (lf 16443547845) (lf 16443547845)) (node (lf 3244349) (lf 1153024870645727282) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 16912449594) (lf 16040583343) (lf 16040583343)) (node (lf 61028197556295) (lf 116007872856076) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507124957392) (lf 1153019370537369612) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892722823) (lf 11544059962) (lf 13892722823) (lf 13892722823)) (node (lf 12282388647) (lf 9297942726354516951070) (lf 12282388647) (lf 12282388647)) (node (lf 974871) (lf 1071979318001647654) (lf 974871) (lf 974871)) (node (lf 2072701) (lf 1153019372147982372) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 10200875032) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705583) (lf 131955220398120) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 1071972722408276028) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 1153025969620500522) (lf 3424537) (lf 3424537))) (node (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 1135007169977466934) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 6936642379230459625480) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 1153025970828460092) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 1153029269497610302) (lf 548875)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 116009886015530) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1153012773199069192) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370117) (lf 10940039198) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089971177462849698) (lf 116561923440716) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 53331750363153) (lf 1071972719723921428) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187077582389300) (lf 6936723450620822208532) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5435957261) (lf 138549404860474) (lf 5435957261) (lf 5435957261)) (node (lf 12886376600) (lf 1144001175226892318) (lf 12886376600) (lf 12886376600)) (node (lf 8120901717) (lf 140752455024682) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544365527102) (lf 7010528451209908797478) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 94568201519128) (lf 10671579275) (lf 10671579275)) (node (lf 9371810785588483047582) (lf 100067101327414) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 140751649882174) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 1071960072789655600) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 140751447883856) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 109963242962996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772278987) (lf 950367282642059272) (lf 15772278987) (lf 15772278987)) (node (lf 69826438094895) (lf 8560136001704948105224) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1400971) (lf 13087801408) (lf 1400971) (lf 1400971)) (node (lf 11363716799950764670996) (lf 139652204838996) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1080978823360086160) (lf 1004417077119418404) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523817079) (lf 9002857866071852417044) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 1135039058096914462) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007691) (lf 130856849883184) (lf 1007691) (lf 1007691)) (node (lf 141304359002305) (lf 7674692302657953431590) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6510092305) (lf 954846690329395224) (lf 6510092305) (lf 6510092305)) (node (lf 1613893) (lf 95665565155374) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1071972723750453328) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 127550597431344) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 61027123585063) (lf 16107618358) (lf 61027123585063) (lf 61027123585063)) (node (lf 112713566560397) (lf 1004393985764278284) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 140746616045576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 1597560) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460757) (lf 1134993975837786142) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 950362886608748582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 1153012775078117412) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 79172890591248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 100062001020968) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 1098994319501459506) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 846770192460939306) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 16107421726) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1080973873811882036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 17181696108) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1153025970157371442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 113262583201856) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879407095878) (lf 140751649472524) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1990771) (lf 1153024868095590412) (lf 1990771) (lf 1990771))) (node (node (lf 11745353867) (lf 95668451344430) (lf 11745353867) (lf 11745353867)) (node (lf 12819292311) (lf 7600869293167915466782) (lf 12819292311) (lf 12819292311)) (node (lf 1777863) (lf 140752454991910) (lf 1777863) (lf 1777863)) (node (lf 141304224768245) (lf 846766897147379748) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10671546503) (lf 100065759117336) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 138546787385384) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 140750105501756) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 936842188229836842) (lf 3473695) (lf 3473695))) (node (node (lf 819750800901554310) (lf 16912449576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1144014369366736950) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1153002877594271752) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 8781532987974186729532) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1153049060707205182) (lf 1204357)) (node (lf 10994736881380117200906) (lf 109962840309806) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 1004392885984198664) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 846751500763267080) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 1597480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 950350791846445092) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104664576181) (lf 855765297221992468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44533509398537) (lf 112161125761100) (lf 44533509398537) (lf 44533509398537)) (node (lf 33539064487963) (lf 1080976071358775326) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288921) (lf 122608163455024) (lf 6510288921) (lf 6510288921)) (node (lf 141304358985919) (lf 846767993437683750) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 4362592317) (lf 116559775957050) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 1044951125180874820) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 936853181466918960) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 140753058496616) (lf 2483101701)) (node (lf 846771849111306380) (lf 12080382004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 1044957718224109576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538449985582) (lf 7674701293364533772296) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 17046683744) (lf 16443154611) (lf 16443154611)) (node (lf 1745107) (lf 122606553235492) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 1153029266679037972) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801122309) (lf 112159850332176) (lf 46732801122309) (lf 46732801122309)) (node (lf 1423205656265465908) (lf 112161729380392) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827037) (lf 17181597744) (lf 1827037) (lf 1827037)) (node (lf 1157564759124345024) (lf 9002857875967457067046) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 352291) (lf 10603528222) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9371810776238875213870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 127557509677160) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 17180753968) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 12885426234) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 950357387305697292) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762365821102) (lf 7674611223571009454092) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828891648401546) (lf 17046986878) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307680295) (lf 94568604172318) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1004410480183771174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833451) (lf 936838887815643172) (lf 8523833451) (lf 8523833451))) (node (node (lf 954862087250813060) (lf 864770301345923088) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956087) (lf 16106602536) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 1004407183125233724) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1153019372550635562) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 1409064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794375) (lf 954862083492184116) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 140753864745076) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 1153035865762168882) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 11215908654132681310224) (lf 12885884992) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16040714439) (lf 116008409235476) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 1153035863212032012) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968607) (lf 819754099167117364) (lf 13892968607) (lf 13892968607)) (node (lf 105015642841255) (lf 810734802398773278) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 950362886877184042) (lf 2023635) (lf 2023635)) (node (lf 141304224522429) (lf 7674701308757696561188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117047) (lf 139654083887144) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826975) (lf 950367286265937982) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 1153055656434892842) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707295297670) (lf 12215222326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527523827993837576) (lf 116554675683386) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 6936714436824497684488) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 8781587031169715273788) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8781587035567761784900) (lf 1204359)) (node (lf 1053937981860438178) (lf 11677728814) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8560262138234951729288) (lf 1004396184519131144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1126030764498567338) (lf 1044909887320358920) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 16107814990) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 122606552743972) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664330421) (lf 6936777493816350752788) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026940553) (lf 138554572824700) (lf 14026940553) (lf 14026940553)) (node (lf 94905178124558541550665770) (lf 9298086841542593069086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 116011630624816) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 1098969576328527910) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4362330137) (lf 7527136356769936703512) (lf 4362330137) (lf 4362330137)) (node (lf 12953575613) (lf 954875282731991116) (lf 12953575613) (lf 12953575613)) (node (lf 1990891) (lf 1071972722945146948) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 936856480001851440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994347) (lf 139650057355316) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 1071979315988381704) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 8560226073697495678984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1207006482650996746) (lf 14228676692) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12685058213) (lf 16912449656) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 1099000915631702052) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 140747421351956) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 16107307024) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971885) (lf 1135002771930857512) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810587) (lf 855781791305809970) (lf 1810587) (lf 1810587)) (node (lf 141304157569216) (lf 1153025969352065062) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 819754092120686644) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1099005867393450088) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 7674692309255023198258) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 14227767354) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769868) (lf 1004407179904008204) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192074449) (lf 882782497342357516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239179) (lf 105564055535656) (lf 11745239179) (lf 11745239179)) (node (lf 11437512784544503578662) (lf 7084333437505344225310) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 680007) (lf 1044957720237375526) (lf 680007) (lf 680007)) (node (lf 16980599019) (lf 6936777502612443775012) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 79172891050000) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148527) (lf 1144019866924613672) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 1044951124644003900) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 846770195682263082) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 475176) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1135006070466150452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 8560145037491505184828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92484965266054652776169490) (lf 113263120072776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 1004406080929234964) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 1153055654421626892) (lf 16846315699) (lf 16846315699))) (node (node (lf 927837191354318986) (lf 98966986227764) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953510069) (lf 1080963976730689566) (lf 12953510069) (lf 12953510069)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 9445872513900345000124) (lf 7674728330355460833316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268876937) (lf 16107372568) (lf 10268876937) (lf 10268876937)) (node (lf 105015642808479) (lf 95669054816302) (lf 105015642808479) (lf 105015642808479)) (node (lf 942181) (lf 1044951124778221630) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 97863783039024) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663433) (lf 13691617356) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 9298113881832055013440) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1153011673687425032) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 1153049060572987452) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 1153052359107919932) (lf 90119)) (node (lf 57727112224777) (lf 1409144) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 116556286394452) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957033582792) (lf 7674593206973476683784) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617462112403) (lf 138551887888456) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395977) (lf 1044951121959649300) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306045013) (lf 7674584206371291693076) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 26939175837705) (lf 112161125400634) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565331554456) (lf 927828389891883038) (lf 105565331554456) (lf 105565331554456)) (node (lf 1777753) (lf 1071979318270083114) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 1153049058962374692) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3959676955) (lf 900814493675225112) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656622) (lf 918833291573428276) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942147) (lf 1071979319612260414) (lf 942147) (lf 942147)) (node (lf 3326247) (lf 936852081955274800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3228003) (lf 9003083072441500418116) (lf 1597579)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 1004406080123928584) (lf 13893214411) (lf 13893214411)) (node (lf 1639378441399468108) (lf 7010609499510527197192) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 10403029131) (lf 1335354) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 16107864148) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 1004407181514620964) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1103514964915290292) (lf 7010609506107596963860) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10403094675) (lf 11543904272) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 86869472444446) (lf 35738222026805) (lf 35738222026805)) (node (lf 680011) (lf 127558314950704) (lf 680011) (lf 680011)) (node (lf 9445881518900173848766) (lf 801732000385220646) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4362280977) (lf 9371810764144247308312) (lf 4362280977) (lf 4362280977)) (node (lf 1614019) (lf 819750793585803310) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1044951125986181200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 1044949469739221040) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 34637770743847) (lf 113261912113206) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 950340894631034892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 1044909887589253128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552835723) (lf 1966243) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154581) (lf 864777994169024542) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771141) (lf 122606686961702) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543863466164312) (lf 7674593222366639472676) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136316053) (lf 783705503087001616) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 98962489376808) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1044951123972915250) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 1153049059096592422) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 113260301500446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 7822284277342989189172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 134154579509356) (lf 16443547813) (lf 16443547813)) (node (lf 3277117) (lf 7674701316454277955634) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 17046683706) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465414) (lf 1071979316256817164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663541456) (lf 7674692288364302270476) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745353873) (lf 11544060000) (lf 11745353873) (lf 11745353873)) (node (lf 12282388631) (lf 9371729702649489375262) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038938879508502) (lf 1098994318696153126) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329366077) (lf 7010609514903689986084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282175639) (lf 11543969816) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705567) (lf 1144027563506122792) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 1071979319478042684) (lf 138553297895628) (lf 138553297895628)) (node (lf 3359007) (lf 7674728333653995716650) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 786472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1144014369366425654) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7674512142180183867400) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 7674728343549600366652) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8560226103384309628990) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 100067235512366) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107668971721) (lf 1004379691844468744) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 765686706665242632) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 13690994764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632502259728) (lf 1098994317488193556) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 112434676543674628493180980) (lf 1153014973027663892) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44533509398541) (lf 927847087293972544) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638710399027) (lf 7600923336363444011038) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 116010422517808) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 8560054953404329705510) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 86871821664394) (lf 783709901938868248) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019320927797406) (lf 1144014372453990454) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990885) (lf 140752455188542) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 1098981670956531760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3228009) (lf 1153052360450097232) (lf 1089541)) (node (lf 103365704237220) (lf 112162266251316) (lf 103365704237220) (lf 103365704237220)) (node (lf 8634004080183119200394) (lf 950373879711924232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538450182222) (lf 846751503984590856) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1663115) (lf 13423108168) (lf 1663115) (lf 1663115)) (node (lf 12685058227) (lf 1966176) (lf 12685058227) (lf 12685058227)) (node (lf 1080978823225868432) (lf 1044951123033391140) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 1153024868632461332) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 9664151568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423172670715281460) (lf 1144046257351671838) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 614427) (lf 134154579509296) (lf 614427) (lf 614427)) (node (lf 141304358904001) (lf 8560136018197622521894) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1297071879068254224) (lf 954846691940007960) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 46734412161093) (lf 1135002771930955822) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071979320820219984) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1099005860212703280) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567662002218) (lf 12214796342) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 121510062301381) (lf 950352989259120652) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773255855) (lf 1153055654153191432) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 112711552835717) (lf 16912769148) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 1144001175226744862) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 1004406082137194534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523849851) (lf 801730896981262372) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087250813074) (lf 1143993478645350416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956091) (lf 1144014369366392872) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 140751649783858) (lf 2056347) (lf 2056347)) (node (lf 3293449) (lf 140748897255466) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 10604183582) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9298059832039456702516) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1099009165123027054) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 882803390747803698) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 35737416572945) (lf 116561118134336) (lf 35737416572945) (lf 35737416572945)) (node (lf 12322920488879339946054) (lf 950349691261059092) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 9002893890470824935436) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837515) (lf 1135002774548742190) (lf 13892837515) (lf 13892837515)) (node (lf 16577454263) (lf 7822230222052832739358) (lf 16577454263) (lf 16577454263)) (node (lf 2023641) (lf 116009885630506) (lf 2023641) (lf 2023641)) (node (lf 141304224768189) (lf 8781496945983028166692) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12282224791) (lf 10201022488) (lf 12282224791) (lf 12282224791)) (node (lf 69823216607263) (lf 139646433230888) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 140751649865788) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 1153035865225297962) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652258) (lf 17046683688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 9372080996614564446262) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 6125057697579801018376) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457357) (lf 1153029269363392572) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1098982770468552766) (lf 1335429)) (node (lf 96218878664843) (lf 112161863598126) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769540) (lf 950350789967396872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 855758700152225800) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803497552822404) (lf 1409187) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538661834789) (lf 139651667968076) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 1004393987374891044) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706483601589) (lf 81371108605972) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5436219409) (lf 113260637388878) (lf 5436219409) (lf 5436219409)) (node (lf 67624059232307) (lf 918821193455861790) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 104459175182384) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953199) (lf 855775192826642470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12819095703) (lf 9371765728147973521432) (lf 12819095703) (lf 12819095703)) (node (lf 4362592305) (lf 139649520484410) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 1044957722250641476) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 1044939574134423600) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 1099009158747635820) (lf 4630585349)) (node (lf 103365704188044) (lf 16107601972) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551710733) (lf 116007604420616) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 855758703239348232) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1206973497100812292) (lf 13825761358) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702859460787) (lf 1966200) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728707) (lf 1071972720797663268) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 936830093601931284) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 113259361976336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115557138605) (lf 95661404307496) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810643) (lf 17181696048) (lf 1810643) (lf 1810643)) (node (lf 141304291885248) (lf 1153024869840420902) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 417827) (lf 11544018974) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 131953073061934) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 127558314983528) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 140753461166128) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 13422362682) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769924) (lf 950362884863918092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9372026984762097385646) (lf 9002776796880513089548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 918828891447050372) (lf 17047249022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307680279) (lf 1144008873956327454) (lf 34638307680279) (lf 34638307680279)) (node (lf 729159) (lf 936839987528859686) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 1044925280483147812) (lf 8523833403) (lf 8523833403))) (node (node (lf 1237015) (lf 918813496874467344) (lf 1237015) (lf 1237015)) (node (lf 35738356146207) (lf 139646432919592) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321741) (lf 950367286131720252) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7010609518202224869418) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 11677319208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 9298113875234985246772) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 630578717843881992) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 1153055656971763762) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369129474381381648) (lf 138551351017536) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125297862) (lf 122605479002132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 9003056020057410568204) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206245867654) (lf 98966985719860) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 105015642841239) (lf 9297969747952281223198) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1004406082405629994) (lf 1728663) (lf 1728663)) (node (lf 139104664395965) (lf 8560145024297365651492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330573011789929414664) (lf 113259898847256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691307167) (lf 138546787581992) (lf 106115691307167) (lf 106115691307167)) (node (lf 12986944728738600517712) (lf 1004410481794383934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 846774590507466800) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 1409082) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1144052852273938490) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757367775272) (lf 7674584199774221926408) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539279) (lf 1153035866433257532) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 9002947964452679057476) (lf 1335431)) (node (lf 8633859947400709554314) (lf 16107552814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769480) (lf 122604673695752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441399517284) (lf 140746615554056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812045835) (lf 12080930868) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412517) (lf 13825409102) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 950357388916310052) (lf 132505178579145) (lf 132505178579145)) (node (lf 134705544077493) (lf 7010564470111323176980) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697043081) (lf 83572547584016) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 1080980469405351966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 122608700391472) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 140748628820006) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509813785) (lf 7600923333064909127704) (lf 6509813785) (lf 6509813785)) (node (lf 17248559295) (lf 131955086950476) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 1071979320014913604) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 1044942872669356080) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 12214288438) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 1098994316682887176) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 936823496532164616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1207006482449645572) (lf 786467) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12685058197) (lf 17046683768) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 140751649669156) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 1153055654958497812) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117108257235091) (lf 9664659472) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565801316524) (lf 1144009971319816232) (lf 105565801316524) (lf 105565801316524)) (node (lf 1827019) (lf 950363986925699122) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1153029267886997542) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 10603675678) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 819754094670823476) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 140753059340392) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 8560136024794692288562) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 12819226791) (lf 786490) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 950367282910494732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363537) (lf 936825693676109836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892722827) (lf 10939727912) (lf 13892722827) (lf 13892722827)) (node (lf 11437512784544503578646) (lf 7600842271570151194654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778311) (lf 116009617686566) (lf 778311) (lf 778311)) (node (lf 17114816755) (lf 7010564478907416199204) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691241495) (lf 131951059992592) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 109957605818408) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 1044957721713770556) (lf 8389369933) (lf 8389369933)) (node (lf 3227925) (lf 1153024870108856362) (lf 3227925) (lf 3227925))) (node (node (lf 56628540203047) (lf 12885426216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 131953475911732) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1152998479547695112) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 855787290541670460) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031319406406334308386) (lf 116561655005256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523155985) (lf 950363984912433172) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 738671705970737172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927837191354318982) (lf 107214464286772) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282405017) (lf 819742001653530654) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 950373881993625642) (lf 2023623) (lf 2023623)) (node (lf 1153060609606779068) (lf 8560226089090658467876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14563877013) (lf 10201530392) (lf 14563877013) (lf 14563877013)) (node (lf 140200551833775) (lf 95669055127598) (lf 140200551833775) (lf 140200551833775)) (node (lf 827459) (lf 1044957721847988286) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 1098976173398310960) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128487) (lf 13825835086) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035271) (lf 105561170116672) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461640) (lf 6272640657369000624136) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424597) (lf 1071960072790048828) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p36856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c3d0873f106a212c3138b778d1e10c48544b4b8bca07440dc828305020c4c5a54b3d8c1a173c3a348f18bde0b2c7218b351c5638fc37385b30372170c0ec8601056217342ec8e211c8206dc337860d12361d1e30f868d8b1220d443188248bdf0b2c7218b351c5638fc37385b30e06379c0e881b90bde38f42e1865b03ae076472082b10c1a388430f81b70cde048c41a88390e7e1d043d0875f05060a04189830f05a6384c71a8227073e3774185803902e604da2f7c2cb1c862cd47158e3f0dce379c0e88e1b0bda19945a082b11c4206dc33781230d1a17bc71a830f07260a0c1988b870f4117be1658e430cde2cd471586e70b66386c0dc8b77212e0b2c721866f036e2cd471586e70b66384c3a38313167a23c42f7909a96ef06dc11c825b04c2384c703831303fe1754470909a8d1b0b2c721866f036e2cd471586e70b66074470d81b916ee1a340ff884b109a381c39f87410bca1e8441c828305022ffc5a5c30f05a6384c71a825b03dd2d062f681d1173e2d2c20d8bc48e072cd471582cb1c8607440dc82c3173e07642e18e3d083638fc37387030cd62d045a58bc5979e17c45f04b4984c238d25a0c2c3166a38ac0e88e1b0e620e645a08bc90be22f12381c2c303a22f345a485f117bd1bee37d853b0e0542ae08580b6a15312f425f83cd1c7542961d383cca1470b2c7218b351c5638fc37385b30c4d1f7e1d283b50d1e1f7c422884ea0ff41fc1984b8790c61f0a59ac2bd0596390c0e88b9f1c7616e471f90a11bba116c21f8b87044a384c3a38b34a14306e4027822b03a52cd630781b5014210fc59a509380d207c2830c8650f35417e0f681ef0036165411142cb8596418411385c70372417c6ee8e3f03a2015c0e68e3b08b610fc51750618b8e06e4830508b84b238d2165c5c703720b2c830c2c503a90b2e2e381b9059608cc027905f858a0762165ce131c7e183c3a381b5059608ac5cf8ddd1c76028421f85b5166b417c10947479bf201a47098e1b037208e46fc823f03e2179472041d183a21d1c72141d1852a06e40e881d900a6379c0278ddd005e005459a8b9f1c76429415082a71c4238ac14582252126384c71f90a3014210fc109907920c1074659a90a5211606e48508e1303a237741158e2b062642a471041d1966a42847098e3f0b8e390c85181d10b52162c14a8b9f1c760e9485281b9007a028421f8621106a20e439f87410f161f7410983b5047237e425e84bf03e2379c00e81528ecf06e43b350a9852a0c4471a82e3051a0a2c33b81291c860a9c6f3483f87be0f2a3a4c749107d429e4318780a14b06d470990a18e8e2cd48508e42a1170a545cf8e3b037238fc3a38e4321462cd48508e1321160764017804f1bba028421f906120f20852845c7471c862cd48508e13214638fc2d98295173e38ec0dc858f214a37741158e2b05360a9c3738e211bce2ffc81f883521261cfc3c5908aa14b028421f905f04292e7e0dc80570b92076259ac7471c8638fc14a8e1b037241ac0ea81d31c76162c2e18011009e014c71e8ddd08b6379c21f8b9f05422cd43328e2105ca2c42851c7471c8638fc14a81b90c1618343078e411c2642840e9801304ba087a850c29503720894715829b054e38846f38053025207642c782908e8f38fc14a81b90b8e07540ec8015005e013c02b80531bba38ec6f387470c1e384c1128e2b0532418c710475b8bb218023a3ce3f0b6a10fc1d285c70c4220e441e87410e8e1f743ad83b5097a02fc0508e13044a38ac14c905d1c41427e142800903c142763a08784a137421c3078795105716243a4882aa133390484bc617015a088a3b9c8450ee542561cc8270a127384c70d8df9047a0bd471a509184e2423e3c088630f3142363cc8272a11708443078e3ea1131bcc35150878c1e08423c6c8650f194216091827ca1071d0c3d3508181420cbc107907fa0f21f0a83ec3a700ae17241e4507b874e015c2e483ca8ec71d1c3b1507990c61e2a230c1b70012016c14082d303e5116e230853908b541de215845ca0eb189405f9073907a41c640a875aa0df1d5c836c8530fb941ae0dc80570b92075a834c83920cf214c3bc50658b6e00fc0e550638cee0a4259ace0703fe2cd2830c753017d209e3a088270b11417e310878b10c620d23b3c28b051a00542c781da81ff21d43b340fd81fa006c07f505d8cee0ae43534e119bee38ac1518de69c1f01742ea81e49c0b2dcc5b8868316d137fe7028dff1c1e09047084e05a0ba381411e8e00a0bb091c11d8e16a0b702cc2a850598cee16fc350505790b2216c3e94dfb90ba1fae42487ea9bf3381c70d823b1c25182633086078c12162c3034deb83fe07dc6fc4de19bc237ac14e8dfa9bc30a8414f8de0a0ab10241fd8504a0a7185c32950519a3e34742824c5b98b63174282504f8ae60e34653504da0921942210c5050aa219e42d386e10d7d106e21084ed0835412e1d384cb0b8a0f32824c6150c261542823c8190bf321ac3fe45f78bf215e42fb5045884a1112821c42708ad195e30b82228cab195c2ca8654a0831af42d34bff8c1e187a588c26303e925761a488ff84f60b7a47ec8ff11fa169a4a2c5190d8902ae0558945164e06844ae4945834a06b44a240ab96222ffc0d18954814f029c0558550a07f04a4147503d8362071a81dc04d01a5) (ReplayFast.packedGroup 6 0xa0a825c5bf0c011d0e1e68e350392388418c8e1304aa1d0a6eec5c120aa18123e2c77710ca1e6c1394743879a38d40e48e210632384c1878e2b1c3608e40e88df70362381c16a81f704ba39042eb81e30f02218c41a87750f8a37745d28e3f0c1616dc3a147c583a237dc0fb81b100761f140e34ba5837a02a41148220923706c418c9086879b386c1e681d11bee07dc48d43cd879a246e12f8e068e87072471081d11bee418414f8e43053a379c0d881c7005e010c71d8e3f17c2412a1e6c239039238840e88df703621d0c7098e3f0b6e183c48d8295053a0a7c6f38e43079a09ec3c288530f1e084c0018007038e42640f0478583621de43c281c7000207821e6c1d11bee16dc0d88c2f1862421c1e6878f10c6214c3ba8785038e00bc0008043007607940f08e3b1bba17342ea82d3074e1714265904b08aa38f41e58155089a054c20483fb02f200a4093842092371d0c70990610eea218c132891b1c811d0e0e48e2104b639042eb87430f02218c41a87751c82072471081d11bee06c48308e3f0b6e183431081c70862010c5d2506183a237dc0d887c503892f3e830877681b306fc5e740d581aa004c06c50ad837e42b2857c5c50d45246e308891a8f8f21143e350ad82520aec831491b8492175c48d50a980de07c2851c3a5087e0ed284dd0790ee91f8640a87e0a133429c3ba50978b2a1802845c4550aa138462ed85a685670f5c01641c9837e07446fb81b1185e30c470d81c903ee08147038e3d05ca177c0f9801d00da0a2c149829505660ad42c7867b1bce390c01f85bb03961df4302881507be41543f08e3b0e070e9425f83b28393072417281bf0e0638442cb81ee9c2306fc1728293003a07b248ec1bf0b2a16740fa801d05251c0e0e4870300d23842381ce1b03920b9448e81bf0b2e0a341578e2b0e06097c71a4e1183920b940df81f28e071c0c1c9877720c209c26fcc2551c252d260e88df70362084c5ef861106222d24720491d837e08e448e8bcf8036008c0fa85970525247611c81bf123a01a40fa491d847216542f282231c8208fc70941c99c3606fc70381c9047237e41219098839306fc0e88df7036230bc61881c910c61dd43818e2b055e24740e3802f008600fc01d8e3b1bce37741d381290296054c0bf817909922f3433e867b014e1414035802c979b04a45bbc1bf052124760e88df70f8b16dc71f470383a237dc0d883250d1e390c15a86771c7e16dc0e281c71c22010c71d85c509961a9a347c1b10b760a940e241c99c0e386c0df81d11bee06c434781c9052a0acc15782b51bce38ac721803f03861de442988390e06384c1e683111c6a07446fb85bb1c7e1b9c5bb8e45073e2472381c1d11bee06c4715803f03861de442988390b761f1430b870316ed1f167158bcd1bba02b43e28220979b07446fb81b1007e070c3bc8853107216ec05482231c7e1b9c12e8b779c7e3904427c60d0c3d1f160e880b5046d1a3e3c58781037e07446fb81b105a62f340f085810bae001c72082130f8a384a0e4c1bf03920a2a1e6c78b0f0208441078581000e07920e4c1bf03a237dc0d88015005604a46f3803f179e0a342c7866d0cee390c2dd82a903921de43bd8853108a20e44278b771c5638fc1e6868f0dca39141d08340879b07446fb85bb097a12fc71d83cd17c310c43104b7783a237dc15485bb1c7e1b9c5bb8624923b099448e4bdf8362083a5e7c023037e38fc305860f179e088c7094bcf8c1e1834709825d1c812f360e88df703620b4c1728e0703ee078a5e2c51b0a092e965a58e3a970f01bc0f94b4b83a237dc14e829f1bce390c5a2c05520952d06429882e966b06d418883932101246e0da87810f16079400382128eab21943aa484d90ea21523e2c0ad04ba195a3afc75f10a61f12425c391060d1f7e37383328e8706cc11c81e305aa422a3a0c6190aa11cfe42988388597013c0dc82ca84eb423c13a4587874a16e425f83b485970af40ed41d18596390c59a8e2b0b0e0054017804f00ae014c6ee8e3b1bce0744381c6e71c7d1a4643187a08bdf0b8c18241d1897e16e40e88e1b037217bc19a83931c6a1a4442881231c420ac4171828a8d2306e4336866f1c420ac4171828e8bdf12fc3e287c70e821d0c3af87590272002c85545879c8a0b2c7218b351c5638fc37385b30e06379c0e881b9185e17bc39f85850b0e19bc71082b1173e076471d85c3097e010471e861f10721d043ee884d07661a442f88b450ac6135239fc2cb1c862cd47158e3f0dce16cc3818de703a206e439f8e2105622e7c0e98e3b097e01043ef868f087e21346ee8741044e20e45ff8e128e7f17bc1658e43166a38ac71f86e70b661c0c6f381d1036e048c425873f0f420a0c1408313061e0b4c7098e35073e246c2e185c91c7a38ec1d28b3d1c82096c48ec71b070d246e59a8e2b03a21c0c6f38123036e212c39f87a105060c4c70982cb1c8638fc37385b30372075c1138ddd0072214425e84bf1c760e9c1e685650e0224662a5845c90a31a3c09c876310a1212e1658e43166a38ac71f86e70b661c0c6f381d1106a212c34784bd097e38ec1d385c9079a10c485148f18f4a214c3c745ef8e06379c59a8e2b0596390c0e88e1b1c7e16cc37385ef11e238f45a0891b174a24645b9891d0562073c0ff8e211c0e19bc0918b3d1c82)) (q (ReplayFast.packedGroup 6 0x43bc375513990ae1b0289bc48107ed415e82b839aa16b06e485a466d8cda0e6a89ac5170be21b22899c6dd0db6169a898c49708ad44be29e854f0e011fa642d87e8a25b129488c512b82c6023c0c151298db20e0c88551278d5a1b5c1a791258d922154439c8750ada21cc38547a590a61e92891c6d70ada0d84359870aa24315cc32287210e4a1aec0758384a23f1abc364511d8be201dc1d783f8a17f147485f42918aea0e041484b9b819600b2261c4b309851d162f88b9a87ef0f441fb400f801e20543a250bf8d3a42fa268c4b50ac6134288dc18302ce0c1284fc3d3213d446628f808f0242029406b8051009a445e20c91158a02060a401c82110051fc643a87f0a2270dac881510b8ae6442a888c2e10f5e1f3a887c4db09b20b8271ec4b51c79160e25a8582a21b17c428b807707a2120c1fb510b8e56191c39251098aca1be2266c3bd0999441e70b8f1703f23b4a882c26903ba3c5a85fc4b50ac642fa881c1dd05c11e5e4248796a203159438050ff896a42fa877c6c510d343bc43450fda1c21b1287dc149028200b287cc5630e0143de2138550a1eb153422f50f38c8e1cf2878c6930b4d43be4358856a1db1b4434290eb86561baa874c6bb218b15cc39690c4a1cf12cc34184c4a1cb0afc18650e38a3a39023fec53d0a6a1ff2870c5f910ad437e04480850059437634486c4a1b71ab43c250d985be435e18f87b10f7721ac3dd50d589660ebc26050d38d9e20ba3d7c8750f5d434632590caa19f1b14426c84d0f5d43365a58854900b21d440284e6a1971ad435c85a689a3147426847d78fb21f5a864c87b0feb21243fa50c789461172862c6d90e45430e34e85630df9430634286c491ff1abc47f50bf828e134285ec0a7005942ee36d86fca16f13841fb50b58b860752859c0610aea0dcc5ef85e7031600b23b8c7d90ee142c62a786fca1530b7c3d9c85b0f651d9642d87648cdb19b4439509f8c8a11da844c57306f61c8c2a78198a0c31b8436f85a69c8b12e436f867e9c8312d47204e43879e1412720c56109a138fe25a84d09c7b0edc2664e3b896a133240fc821103d384e094828a9bf315cc1c186470e4d026e0b683d70a09026604c801101351936325864d0b4d379e36883290dd530c613d8fba97c318e431f85a697bf15d41b987fd82de06623dbc7d90f6d1e063c087fc970f205c5a5c87510e52d262b286fe907f15b435983550e1520be2b686b306da1c2a3ffc3d3083d1f9e43588688f4f1ffc375885b10d90aae13d82aa8f471ff443587e68f4309ec18f478b90b61ffa3c2c56d0d9e17a438588690f0321ac43b476f8bb21c823a5c8210edd1d0e40f882110bd19b643a87ce8bd31b3c37545e7831a06620e3c043038d160e2b083b7099d0f3603e878110c61d2a198c5e90bce1412148c6bb0e450a160dd85e9170d09f60dd830505e614142f490a8801316742d0812d052100163a18e1b0472072471081d11bee06c413e80091c0e001471e820520c21dd4431878b0f420a14141800b17be37e2142c27d1c3607446fb80051c7a0814830877510c61e2c2c2882e800b09f40e88df70362160c00285a90b82072c0218e3a800b386c13e8583079a38d41428e2b0726002470387430472072471081d11bee06c43c28de70f4e20fc00286e506621f0c431878b0f4500160e48e2103a237dc0d8866d050600140e585bd0b7638ec72182c7216919b60e48e210cda19bc72182c70d4520fe0d8857b0b0a42c23d3c27d0b060a1471580091c0e08e40e88df703621e9c4228791105e15ec0e580031692384c12b8e410c1a38fa417c27d0012381c3a1823903a237dc0d887a3842237e23c2c27d0b0607446fb81b120ca38fa3bcc2190b4d160e13e83cd1c6a1dd4431878b0012381c11c81c91c4207446fb8e3f123637e2142c1c91c420a14721866f03a237dc2dd827d0012381c2ef81bb0e861e142ef81c91c4207446fb81b1185e30c416982f105e609fc6ee87a71c76211402190b6850b09f40048e070582160a13ec27d1c0e06ec14282d30ef2177c3c2c06903e51de672281d11bee38f42d88e1b040a072471082971c560a7c721829d1bce0a540d886f3216a38ec02181c70ef2214c3c24583879a30c42c18e44850b09f470381c91c4207446fb82971c560a7c7218295079a30c414285df0b7e18042c182630ccd160e2ef86f3074242ca142c1d11bee38fc2db81c91c420a7c721829d1bce1d0c70d81b11c7a08143c288530ef21e9441781c7005e001402182851c76160c1d385c5099620fc2fa47859c3638fc71e81d11bee081413e8e070392388414b8e2b053e390c1e68e3504721e3c3ce8843123609c4709839104ae391472086650de618342e786310e0a1cd213ec1c91c4207446fb87431c360f3471a823903620b540fb827d1c7a16c42ea878503c6214c3c087831072218c43287750f46071c0028043050a38ec71f858517c22d2a13ece45039238840e88df7053e390c2df8e1b03ee0f3471a82d5052e38ac14e8de7052a1d0c11c81b10de6422485a866d1c7616f402181c70eea218c3c087a1213d002670d81d11bee07dc0e48e21079a38d416a8743047206c4830877510c61e043d081e1001209f285cc6910ee942de3bd81caa16b171426586a8a16716fc18286010d460bcc32d86750e521cda858c1cb000a) (q (ReplayFast.packedGroup 6 0x143428c89ac881f103c1ff8504a44f17742ed8504980f155426249af935e1454603522584ca11da911c5c70d4d48862df86faa43f1acc439c8730aed48762ba8573071d486e2aa91a6a4331434344855b234d485e6e686e71ba94856286855b0d121abc8d352138d0a456e367915b0e154846362920f8e8615da4cbc6ad0d5e265a5f6c6ad0d5e2fb2906c49d024135466608d73052e35423dbc7b710fd482e28686830aba469a155c32b055548264a29207a19a448a902d0ef21d9480e891836102ba09ec900c6b3215147fe357912306c209ec854d0a910f11e363c6879aa3fb0f4c24c841ea3f71a6c37d51f98e9218828fbc6470e4d47d6323872490e721cc40b41558aca115a0a7c155002a053a8f9cb4b230947c68d7846ca3df1a0c36251ed815a00b28f5c471095947a630b8257043d466e8cd846ca3cf1b5c1b2870aa3cb191423b51e38d1643aa8f0c3af1fcd477e8308720a3bb1ab436250eb8da243aa8edd06f076147661ba90610e45475e3f1877ea3ab1fc423451d387ba14128a3d1470981203e368880ea3a3203442f51cf901221e28e6c5970d45472e2e283c48f830c7c3e08870a39319d435151c787a611da829c25d20a54716212880ea38713bc2818182a383128c33551bf80a20f1a8dec54d08b946ee1e89084a2fb15542848487075e45f28dcc0e5005946de07680f100591f6603487d8a36b17c488f51b3a33e1c02821c495208545de3599176a363172485251af8fea20728d6c3ad0d0238ea8d5c381033146a624f84570a961c028d3d0fd0989469602883c8a313462443d51a388ce432438451a18a0606628cfc54b08bd467635d83810e51466e3fa876ca33344cc2a8519789ca1b128cac04b008a116a8c9c42908ad46462968708a31f169c8c6c42d0c7611da8c5c60d0b5617d43108829105946263fa846aa2eb1b3c35687088f471e8c260416b82d645d28c3d0cb0e41461636b90498d5a1c2a239d04908e610ba8c1c42b08b146061e884689c1f012c1e3417182e2383a823d047098145fe3d788fea2d71554344916aa2fb130c2fc88190aed45ee0b4802ca2f31ab48bbc6cf0e1545d6143812ea2e717141e45171a1c213028b7c42708ed1aa61e8846c8d4b1aa42c786a4979f40f45e78276a2db1094234516b8aee411c262516982d204ba18bc317101d44fe85c8280a2771aec39151218b820f22859d0b30d8144763418944a227015c2e481daa16713841f850a38c8a427e36c8720a10f45443905085884a119a840c055079141963be90710181417e1e98416a09f011c02584ce80cf019c2824e0f82d600b26f5c55922752cd60749120962305bc85944618376118243ac1b5210121ae28f913e90cb142c88e48638d66444a42dc23d166921662ba904e90a7126484f41c78b7a071a04dc5750135213e0de905e909316ac42748478b6a428a422c1fd1bd521060db9084906f08047074833836a421a410c1b120c907860d981e08fb306ec5884281836e0a0213fc1b704fd0a0e0db828283cb06cc0f241e38366078a109c1b50425083e0da820e842b06d410a4211836a08421d8c3a507610ece1d283b2876b0e941da41c5836207120e5c1b1039511a62b58468898b12cc26244c1896613022bbc5690aed1c2e2b6870a832715bc0c9470d8ada1c32384c56d0e1111be2b5846e88db15ac23644678ad6119a235c56b08d5070e0d881c28f831f643e04533904214ca406c82110191d36429874c8fb721943ed477790ca1dda414c865106d1fbe42487ee8f1321243c4480990b62022412c85b10b11eb642d87ac901721ac40547ed90d61fb2407c875101d1ee643a87b88f9b1f3442348158f9a20ca3f1c7cd0fc51fe640a87f88e9f20543a74761908a1d822c4c8630b11204e43188408b1320942c4481190521622299c8130a65203e40785329017204429944e79016139a404c80909cd203640684e6900f201c27341e78366079a8b3c2b50cee04ac173828e9c7b146c2b08e3ca2cb058c0cc470f8ada1c3a4a2c6af128913362b184cc8edf15cc3b7512b8a3e44aa885c6d92215179e2ba85e69c2706fc70945878082161a849c1bb212541762e3905ca0c706fc8314657837a195a0edc1b903b507660dc81d8878b0e9c1e243cb874e0f2a33fc4b90cfd04be25d812e83ab06e40ea41d78372075a0e9c1b903a507ce0dd81f283eb06ec0fa421b837a086a0f8c1bb03e107be0dd81ee83db06ec0f644d5896a1352267c4b5099d134e25a84d2885f0eac21743c7874e0f1a1e4c3a707910f761d483dc844706f4111421d837a0872110c1bd0441087e0de821e88ef15c423b47298ae61ca2390c5730e411c962b987249bef07446fb4e2183923882149c1bf05250a3e0df828e851706fc145428d837e0a3281fc1bf207d06662ba81988e4715cc39147278ae61c9a874c37521d1391635a8e44a2c705840c1511d891244728b0c3d50a09457e1e9849b083d4576213845ca2b74334362515987021ff28abc5970c0145562ac86cf0d5a44ea8a9c15d05c1133625a869909991dbe35c876ea2a31a643498be0a29f176c302514d8ae20f4c282514b897e34ba3eec6210e7f1cfc3ee51498b86180a8a3d0e10d8d451606d914381c200b28a0c41b083216fc2ee8600a27f129404781830a02107a89dc513227544f635786c4a277) (ReplayFast.packedGroup 6 0x34ac2db81c50eea1dec85387c7167e2d5c6638c9b211e0b5468882b50fbe34c2847c5730aea0d841af8ace993708e40f185d704ba34b25abc2951a5616dc0e28775214e095459fc0a90cae34b459f8b51a5f2331a59fc5710aea175c12681e500b6040259bcd3b045d2b0e2b98575166e2cfc1b38ac2958b2d44562835b16ad322e61c8c8b1b92366c625c4cb25b52dbe2b9873719812d8e2eb81e4929f4c0c98685730aea2d8c5678b6f0346253a5b1cd3b1896423c9868b63047205cc64d8c9d261e040c30782730f3a1e643a690790426000c003807b26154c3669d930d26060c0c98182ff10b22e9e2b98575174d4c3669d908f261a4c3e69d8cb4a61b326c2b98575261a328c19b8c9d261e0e24988c2ff26054c3e2ba8ca7261e0d6c1a78ac4a61f08e42ba82710f3241e44198367158d4c36192822ea11f34ec625822919463274847930d04aa325a986c239015215c42ba825904ba329c65c83930bae09c43ce909d03ca016c02e80f92617046460a508f993a02a42b8857526162d9c65c92f9192e090c2eb80fd0202040c02d908ea61315c42b99308a61732746588229194615c427c857509d603f408c811b182a107c65683ef07324c0c1818b58a613185c2f2865896cf15c42b986170bb219625b1c5710ae615d45b78b6701fa033408d8b6308fa32b2980c06101f134ee9818d3b26124c041cc830313bd4c26678822718a54c0669d82bd18b2089c67b4d3b8ae615d498089dd26060ac4162830305fe0e2415e85410ae614d469d87010e6e0c646c75303a6124c0c4f353098aea26d2980c9dd06264c041cc89df260f15d44f389b5033e4c161818964a607067c4b2530185623442648cc910dce322a97fc6e713d94bf62f29092a5f700ec0e152f98ae215d497c4d07847215c42ba823d1a0e4be6056806902014bde4db82dd92ce067c50142db85ba139416d40b9807a0ec483780b8a5eb00d481e52f38b6e4bb4834d0690c414bc62e792ef8b6249e4976c03b20794bae203907c8f1b184411f82730f1a084a847c273211e07922bcc5790b021882974c07d25cf1f8c3a852e5814208ec10952e38c5a1c32489c3d1090211a2488c913122200b2970c677051d4b7e022811925494b7632083d908ed46662b29198a5b710342e0804b07954b66047886b030617f428090a508314b5e28884810aed4b5628892d38ab215da59ec5ab16794b4624e8664a59f1abc2f886c6a59b21ec43e87f5103e119c26b8576a583147404481450305087610e8223015208da95dc04b0b8210341e44f51844e013c06b4f4b95624b044e74f0b8be22752760c5630aca4292700c1bd037606fc95d8f511e1609047a54df18b8a1bea6f7cdf1040a07fc1048dee9be337c410381fb1c0137c67608df0a597171c16286a697470054069474593aa1d145d152c9808e025a963c1fb03fe3b42769c1fb03fe3b4a7b0c1a3136d3d6e7b08319061e3d6a7b0cfdd06263d82962d2210c01192e325872d07453afe14f8ebea41f483c36452c3925e068c4df464b867627dc325833b067243a496189f49d83080476052c384f627ca960c19f12fd4afe5278a6304f628e2584caf516122bfa95ec35f1f99431601181528c970ce486286b90a0613bc39686d90e4a43a495e81bb03de07cc3258011003a008403290cb0612060c95a8152a57b4af4862833921d21cb494d833906764afc3968ee513aa3e040fb8f28a57f140c27781d30092014c0c152bda1d20ce418452bba57608f41238f12a5773de411d8f22a57338ec0a952b7809a054a3ecc5e50fb14ad62b186990df14ace39287270d724182958c59307914abe2ab8576a55b0dec94352ab8aae121c2bb45278a4e2022954c0f301de00b2953c051254b029406952a38152034a950c66b08e2198a574caf50d5e2ba294fc05300ae133a94ec49f0cd54a6671d92991c7d4a6e146867d0cf61c8a94cc05502954a5e0668232a52b1b3c36290cd0e114a4e89991c8a523191c393872509de1ae429d84cf1c7e1714830528f8022034a946c33103e9160e28d8582a5171cbc1bd83a2a513013402884cea50f05a48a25285a1961c9a941c0dd01c600b2940c6d10dd549fe05280faa1a31c8c8688724a4fb12643228668a4f7163c14652798bea20543bf52778dae21ca93ac54b08ad49ce0568656a4e313c4280841ca4df128420d526d88ae152c8844aed833e26ea575caeb08fa2bb2935c1a3123d49a62ce86a6a4cf1ab490d526582be47fa0b4c18b02d20662931c6b305bd2c2613d8b08a3af475c1d85261894a04828b4c18b22d1497e0c3832b0da2495292ec35f02be49140c387b50e96064a92dc5f500fa1d3c418525983161542255c4710955495e02280d2a2f71094235416d82da45ea92ac27b06be435c922525382ba05644de52518d5e1ab4529524f89de13c484451d1a3a21b22926c53d0a760dec8d0924b86f61c8a924c6470cc549160af9244a48f09ec1af832b1f75466e8cd8192a48b0d7c47f52438ab24812920c6af241548fe3708728a47b097410d523ba0ce1d5a902c685240948e634292378656455291ac5970d4d076e2e381da974f48cc56ccad915f30dbc1b28af895b32b641b38ba6a46748c41b0836d15b548c61b4835d06d62c32914c513245148be02a90a4a45b1c3c86686c8a4571ecc43c9122a453)))) (q (q (ReplayFast.packedGroup 6 0x3302678cca31a2a07dc667494f8072253a674cce10dce33a266ccdb70dce36f266ac06503e132e60f781ed0bbe019461a4c45998207dc1018ced188a326e03281ec98cf0194631c5df03e1317690b8d7298b735cc162921698a708bc5b3930918a331446298c97040a3372629c1ff03ee32c2628cc9d1a4e07ec6634c4b8a8214d437f4b65992e090c65c4b398ae215cc5ba8b390c5a2d9218bd307062d0f1e1ca83971a290c5e1e389de862b0c5418b4c3d8aea2702567c9cb035a248a3e2c1a1034a24ea1e3c3c70f8a4c445674b6f8aea1f7c4da47c58f8a2d7668d83991aa92d4691d80b6959f15cc2ba8388958b00842d3494fa0e202da3efc1a513cd1f162b98575158a15cc2ba87c5158e0d9c5ae47c58ae615d41a6834f159d1a3e2b9857517562b741b38bb4878f0af41e3833d066e2dba1e3c3c70d1e070405a8230878f0f1c14a868f25f61dd485383370f8a1f7c4a78d2d1586331c59bc25525f12b0e02e8b62929f15cc2ba894f1a36096c1c5494f8fbe097456147df8ae215cc2ba82390716346c91887df1a5a185c32c93090b9a4c7c66347df847209345a847c5878e0a5434792fb0eee1e6c19b85730aea041c3e28239071608e413b8d670fbe49cc6c347df8472090c97c8cd0878f0a5434792fb0eee1e6c0e08337016a253c1188b37078e02743ef823921292cde3bb879b015a042c59b87c5185608e4122865718792cde2b98575071608e413943c78d1e02d40e08b37046202b414a92fb0efa41c401d80bf037a14d42758431087a10fc6258d93074e4aec0258da918a20f7c1e383c90b8a38fc03090fa98a34bc49778daf0baa195c12b8cd8989710fc2188c4b07be104c2038d9725e24bbc6cf85d50cae095c66a4c4b8ae20474254494f8d1e00ec14a92fb0efa41c459b894f0eea429c2b884f909f613f42758c1f19e2312c05f8431087a10fc6919051080e12a408180b69897027400390950472097412a8c9b1a5931261b1836516252cde69582950d1e4bec0e08337016a08c408587770f362cdc6e282730ae615d411c838b2612360c1208ce0966f15cc2ba8273047209141c58d82929f02d40e0820d04611f7e08582728d1f0a544a7868f066e2cdc3ef822918a21dd485390791892314c62593131871314e6788c631a35312e62887770f361dfc3a4877520f208a46bd8c4b0c1e084c04e85b704e61884081843101a600449814c4ba6263072624c29518a21ddc3cd8c4b262e3122628c1b1038e070c98781c4989735ec624d313183d1f7e6298c490eee1e6c62d8c512632317498b8c4b0fbe319a98cc5730aea09641c54c5b98a613e427d857309fa15d4275931918b60e2c11c827104e60684991c1ad13954c6611e9317872e09c2981c5710aea027400180f90386040c3e24b37966e314c59b8295129e00d40e1877520f2429c34783370ae215d41148d2b19e2318c68d93030472091c98b8cc6a6070a5401a81c30eea41e448d82af1a21318e2b9857526060e2a59bc295129e00d40e187770f361dd4853868f066e2cdc63193231af715c42b9857504720e2c645823d04824c626b3c5730aea34ee1ac835706962c32645c2390ae215d467d823b262e3342631c4f909f615cc27e857509d631440888273047208f41c58c5a966f08a459b8c6718964c8a59bc7df1916318c12e8b668fbf15cc2ba823926120e2c626824118b91a3e4a787df0d1e0a5401a81c30eee1e6c9918239264e1f7c3478295129e00d40e18775214e1ddc3cd8d3b045e4c8c11c85710ae615d459b8617261219642e682770722359c6bd8d8f071a0b4c676931f80ba079a6bdc617047215c42b986590b9a19545b38295006a070c3bf88150cbe4c7c6c18d7f1af616dc992c3ef0be94c7e11c85730aea4c441c64d678ae615d41ac8357159d2cde3ef8b370d1e0a544a7803503861ddc3cd8d67073209da98ec5730e751a3e69d868f045d4c4e2b88575014a4c7a645cc8b189a095c9844c8b8ae215d42ea81e500b602b412e81008d1f2cdc3ef894f1a760a5411b80a90d1e1ddc3cd8c8b04724c4c84a8c3ca62702a411c8656a12b15c42ba806102011a3e0e2868f0b6e358a645c271052a15c42b9857507220e5c64583991ac6359c6aa85b70c2e4c2432c838d038a333c2e682d30eea429c0f14c8b872e0e646b3825b1aa92cde3ef894f052a15c42ba909526262cdc054932526524c7413880fd01f209640308c2b0726309a347c1b1038e070c0e2868f007e16c464553298472090c2b8857501fa4be408c8c18a64b0a5498985710aea4c9411c8243265203f40818276a6534be41cc8ccea64f15c42ba810301f94c9614a93132647044413953218c22084a98fc11926014c760818272a4f316c42e7927903894c6e2e785f4a633331498bc069014a040298ac10301a54c4e0d8879d20ce071c0e181c5006a4c3e01f85b10b76322e2db8c8b1b6d42563ef894f1a760a5462c822d189642543ce90671893070c62481c498c30e4439d4c4b8472090c97c8c4c989316ec63585b118c616f46308035007e303c6258c48a61b15cc399530b8ae615d41c547df9a761f7c1175303a6060994696530384721844109800704be326e5b18cc68fbf1f7c68d82591935423e032802c9937346c2b9857507162d5e17e921c967f0d7c5d847df966e253c14a8c531a2a) (ReplayFast.packedGroup 6 0x21646e04c598aea042c491893b17ef067c48f4bef9a3634c46958be78dce2c2a5f2c41301292ece29f8535081a4aec04c8607166703348634b0b8ae615d45998be517ee0db45854b338ae615d45d98bef06be2cca5d9c36706c22c025b2c5410a7e18f430e49118a6a14fc22f8c7d18b235ac6b189111ab12d7664885350a7e0e9c22f8b5d1b9231ac6d1843f11692d761d386e71b3612fc45e475fa0fe20ca1e3c3c713260c5c633875f05860b1c2b98ba90e6e15cc2ba8d8f19820e241758b648ebf319c1e389930ae615d43af8ba90e6e363c1c482ff17ce2eca3afc2c518ce0f1c4c9831718ee1b943af830b17660e645ae82eb19e11d7e15a82c513260a542b9857502e60bfc1c48d551902329c6a08123007e0e6409b875f066931de63383c7062e15cc2ba873718ee0bfc1c48d8e98ef15cc39b830b18ee0bac6c74c778ae61cdc69185730e6e33b2633c3c713260c5c2b985751a2a346c1c482eb05c6331c6888c67058a0b1c6288c9d18ee07e40918c1f20a200fc14a85750dca1a7496d8d1f0b7a072c3bd87610f8e04dc19a81ab033a272a633cba9242d2d465a881ca98b729c4629c19f12e130f62cc81eb00592fce64e8c1f040e349a5f4c5df03e52f9e1cc8d72878f264c1e38be69753150429a870093270cdc19e899317522f9e2b98c3d177329e41b38a54975315cc1cb905096cf0abc17d499393260af42ba8573066e0e2419e831705d62d9a5d3d09b03952d9e2b987371af52d960fb8cec922312fc21f89109327264c15e8ca693270c5c14a82bf055e0b046408d411b1600fc33781230b76072c3ba869105020b4c68d820503ee080c6bf8cd1185621662ef806503e5093630782128497092c19b8317052a0af415f82af0582093450985751b3e26e2126c5750ae60e2c12682d310b2329c6c58c811a8216ec01f866f024644fc0e548598aea2ea442c836f06ca2c0a42cc5730aea2c4c1b18bf2849b15d42b9838b049a48c45d38ba917d109366538d8b190235042dd803f0cde048c0e587750d220a040ee8cf719a1092e18b824d16ca264c12581ef03da2ee42ef8065243a4c0a125c859058a0ac44c98b65049a092c18b85410ae615d429a8b67071a0e7c18186fd18892d9e5f38cd103fe090c11d8d7f1b0e2d9c67d4be78ae615d41209231174e333c665830f17cd2ee61228b571a0d2cfe0cf897c93272d9442c824d04960c5c5dc82950a6a13ac15882c5058638fc4c98b3f19a2362c6408d4103fa07fc3378123185635fc96d8d77008212fc2dc8850932715cc2ba8992977315cc2ba81ef03da177c03282c51772264e1c685410a6a0c0c1cf86fd13252ee659f930296cb0bf45b249938aea2ee4572819f132531262ba89cd12fa067c5574c458aea30664c089d1033e2aca5b2cc1916ca0bac3478b5c98330bfc5d9c57512e227040cf8a7096cb216427d84fd05624c2c17d4859849a0c5c6298c1919e2216417e82ff188a07dc5b283990aea2eca622c317049a216417e8c190ae615d41c5868f19a1216618b824d1832314c2b9857510b207dc6728c45071a3122622c24d062e306442c81f718a633946228c4999a2091459f4859862e093460c8cf118a62d9464b8859188a2cfc6534859a5e22162622c39f1889306660c81ef03da177c0328c49196230561048c14989308141018cb898330bf4175868f194e08141018d7f18ce30aa410c03b03950936126824b062e0a542a085730a6a34dc39b87011a560b141638c53193a31dc69685b7104218343bf87490c3d1a3e2b985751752359c624868e849b093468a82fd04960c5c2b885731a5a195462982b11a2234dc1cf87311a360c3c5d38bf696af17940f7424d85fa37146638d37073e346c1268b3e931f0e7c69b47c9a0e21f2239cc13d02d5092e4c78c1904961b949868d3684971ce45ab824a8e73263c60c87390dca4c346c74739931e092c6e285710ae6306432a8d9304960bf459f424b8ae215cc4c78c190caa1b9439c8c5b2616374c6c78d0d04960e4c347498f9a2a36a49858d5519ba322c4c74da99a2a0bf45ab8cdc99ef01a40f64cdd9aaa2cfc645c241047a333c59b8cf698334be418b8da91b8a322c84a82fd16ae4c0c59f82411832082466e4c8ba12a15d42b88c8b01f9364e120824519c9322e18b8da91b8a4be46d782c518ba0c5c6d48dc525f236bc1628303073e198467481211b26089c1208c8aa5f30c5c6d48dc5198e425460f81f9193a0b1469892ef8dce34aa84ad313212a48ee05682329b8b01a417e81ec9b530c5c6d4930b2476316c97792f91b8a424c2ef85e50cd2047498183930d1e09146835303985608246bf52f99b1e4bc61c982410d1d4bbe37285730e6d37166628dc519a1316e91d86e5062e15cc59b80ad212a36bc39b8c5aa4771b9490bc57320a31cdc69b4dc58622359e6e28ba99ace2ea26e2c5730aea1a3c5818dbd86de2fca6dbcdaf198e307c0fc8c9c9b5f36bc0fb81fd182936be60c8203192d36a62ba857101f9367e0d28a1c9b2f18343104ba98ae615d45d48bb106b62b6a5d4c5730aea0d341a78ae6931f1b942b982fd0e6e263a59fc5730aea2e9c5738b3f1751364e2ba8a1d1b0725a40cf89b8931f0bf417f898f0aea360c5d9cadd1766067c4c84d83865235ca4c7c57517562b6c0ce898e9af733b469b8d2383ee)) (q (ReplayFast.packedGroup 6 0x1312815c5ed083d3f261bc864a9f830d9c93b4f63a09e060a75bc8690d852ff619686850dd52f2e8158eb7097e406a5e3cbcb0d0a1a0c5e34bcb97961a245fe431186223d8c7e483131fbd0c461888f5d061e3d4a188c31906223f02877c3a9096e1412867cf9908fa29f285cc883035a231284dca830be227a284ac573096a158c36c80a6a0ff223c0d288c4a0a3030c064802c9f5b147409f91629f3311ec2438a9a9f2723040d2888c9aef14346bb4acf8f8a2b3a7a8cfb50cc23eb276bc4e909ee060a764cf9d1cba10f47d04e519cc212fc7284ea78b1a16543024e9582c204ba749cf9f07323fa2704ce09072e0e547c28f8f097e3a4a704ce0907323e6474a84bf1f2538267538fd9097e3f8a665c4ed222932e60478ccb197137be20f84191b9317048524dc580c2011404a4daf8db2191c39587209b53143486e4da390ee1eec18f4d9f8966156c4054d9b917622f401647a3914a228c01640838f460fc2040c0810002020a361c6c309b21b2a6c9c649238d363e356855f0d0a0cb43c24d8b90aa361e5a58ce89af71c3c864917a9aef45c4365480f830e203a6b5c6af219e49126b3c165010e060a66ec5170ab60ebc3448cdc9ab30d3c1948d589abf1aec35a828e9ab31ab42ad86830f0935562af83af19c135061a7834914a514a629490488ca3166c0dd81bd0b4219441334d31834e34b60d5893a9a57081493c4d278d5a4a52691c51324cd347e0c392549a2b15948d44d118a2645aa4d7d229135d2b6656c8705246531262aa8c489a1b1b3c41f4d0781523d4267dc16f2355214e2b98852838f06c40e34847807a211a678c67b0b3a165c329867d0e51133628d84cc99d31b5c1a7904899cb1ae435a906117c21c925e2c4b5178933863418cdda1fa1302239c48107a2119a057c551015e11ca66cc6ad21de17a2668c4251225333e3308120999716642c8860518ce18023d3c68b0f4d331e284855d0d061e9e3d384c4998b0e9c2d185910a3a133c71d81470d4532f635692769923153c37f4c67894a3242422cdef18ce211476482031c1132e61d383a90a3e107265ac8c50346220a06bc019004e034406b8cb189460552651c21d045d32762b984b70752317635d8c5c992f12540aac3a707560552648c3a70752023c28f841898ef127463b4c8b874e0eac2b2845e990311ec8f04c7d8a3e4b6263bc3ab07524792635c33d0df5319e6f78e1d1dae07e478d4c5d82ce141262cc84d248931262848576988b126482f431d8bda198a18dc31d0a620c6a620c5d90c26169a61ec0ad247930e62bb8b870e1930d628c9207223d2e361b68367171930ae321863d0b4d23ce0088013020123be47788f30b4d309e0cf926a984718742d34837836620da5f9d0b905052ece5d98bf2983f16340eb4c1d8b86013c0eb4c158aea26dc607c1a514052fbe84d92fa97cf0bac5d4c5df03dd2d963378282966f08144ea4ac58c5219924c9c5c30092075a488c9110ef9263e21e89fc92231d3c03d48218e9e1df23e1c19d136d0f1e2dd8820862f068c538424b862e0f1c17e891104960b143e18daf0ebe2eca3e1c24b058a24441e382fd062e307c64e8bf303f21d7c66344fb8d221f0c197424b878e0bf44c98ba90496263c5f78d148497264c27d823712220f1c17e8993062e092c61381fd0412333c6af875f8bbe2b12125c54309f60b0c27e82b1025e07340dc8ba912220f1c18182fd04960c5c3af8ac50bbe30f412f80dd1902082462c8c0e958b01a40f9475f8ebe07f46748c448ebf310461c86e7188913ee5d48911078e0bf44c9824b072208e418b8295166e06e40e782b1044e2f9c10484fb03fa332c6678cc519c20c4c674875e89f713ec2a0867f078e0bf44c9824b158a357c2ef81f30c0200845b285a6958b13ec2a0867f17520f1c17e89930496305462e8cd9261a177c5b28ac503e530565d48c7697cf309c6208c1d1872308c37383130ebd2cde6d7822f04a62cdc1018c27185631045f38c38966f328c59b8ca697672ecc61a820319612ea64c98ba89767081460a4911878e0c0c4c98c7d1222150429a8c4518921bf2488cc7d122234c44c992ef1a292d765248a5d06c22ab2488c3c706060bf42a1824b062e13f44888c670372073415882c3025e018404880dd005a15d4585c887111e067c462491199161b941e382fd1616216463e83031326092c2a184fd0a6a13ac1cf930d18d6196c0dc81cd05620b0c5d982671c7e04bc10b822700c224445ae802c99170f1c1818c8b18ee31263988c48991731f44c985350a821bf463bc3c706063112585c3c716160e7c63b825f049531de18b8dc103fe33b2585cc7718fa0f1c18182fd04960c5c2a184fd190207fc6488b0b194e322c6684c91878e0c0c17e89930496150c27e8ca3199e322e0dc81cd05620b0c0978c8a96174c4c5854c4d8bca07ca59bc5410a6a089c65e870117ce32d2585c31718fa32040ff8c4d16162cdc6284b0b8496085c0de8c7d078e0bf42a08543132613f429a84eb039a0ac41618e3f025e1c045858ce916ba423a626c3c706060bf44c9824b052a150c27e822d0372073415882c3025e322c626885b1989322e03281f30122037461e4c81878e0bf44c98d5f1afe150429a8cd90e022c2a63bc1c118ed31f61628c77932631ae989823698cf33040fb820519da) (q (ReplayFast.packedGroup 6 0x29ac515938114e54f1e3f390eba1d629529c0c6850a3a22b44558559278e2904357938124214f1e45688ab0ab2144c0b392c1278e217c40f8577090e11f45348a6d011e037c07293c99f5a00b29e3c51d13be059c9608685115a22ac25a86c30d8a40142f686ad14d229e4252808f10d615cc20f841b1f5a0f5415983bd099241840539260a7874f0c9e2cd5514e5440e0af836922054f0e9dc8d55276225c453588ab115a144c2ac851d277e217c40f85772703121c23e8a6914da023c7d69380a7831a1489e53bf85fe051c4ef8a41223e46d42f6886b14d14ef622d93bb819a27e29dcc19f2761474628c86af23a14ede39187210c8e0e129dac583058e38f29d8cd5514e12ed61b18bb498a7355462953ab8be22d6a88bc5f113bd203e28f85590a26482c670921102620eb423c9116886712cc34285590a2610ca401d0ed0be23ada219d0ed086a219c4378819101e200c2bb843326e91e9e2ae87a6a6fb12841db8458a6e301840164d55a6fa0ab69cc93ab034a292c1568aa50a1a1574341913d10ae1f9c6f38a5e855b06946aa8a8f06a60ab40a3858313ce2a048da88552762297a6aacd5506a606949b8839b27670ca452f5371834a057c1a987cf01fe297c0c381929aab157c3578191159e06949b88aa50a1a35549058ce1150204c41d6851f011e2abc6659379894a10629b8c39903223e4c83f8acf034a0ab40a389e714062abc52f851d02be0d4c35781870da24dc486c868104f238fc29e8e95276221548da8a811ace4de28dac51723694ec60c3815f275f03fc0c953ad894604829d5d39905fe0ab260fc451237d087e02780a9044e307c10f53a98d06379a9d3d0730c414e962c8802ca7471aec1bf90f2a743038c8284497884e125c22e539f8b62072a9cec2830afa072a8f7c50d23dd4e5e03480f6a70b4a240694059877e413c944929f00b14da613489e8a37711ec8dd42ada70a0ab49be50058be21b0a156d399055a1a140d2900526d24e5c43c88250d8617b43e285170a1a2a945478a8124df0edc047926ea00b06948028ab4a72f0d6c9095005a70a06945599005034a297c94bd25f14950f861f091d0a00b069494b86a5065a1a141c88341154a297c804855d069a43b47f188710e360dfc17587d7200a287479a824307354a5e9cc939b065a1a1415693970f8a128c0d283910682297c4f38187069a4a5c36185ed0be22a041db808f08354a5e36888550f720c84106929714054e6e0d28aaea28338f41db808f094245029ccc19d034a25ea9cbc1a5151d4e562ae8de6a72703340905391814a04829c7c54b0a764e361db8456a7171564908c51324214e263239362a70f1a24361519789b6465a156d3850f8a06940ce8a5f156625ec1a683290da2157c3428bfd10da21c43d688250fae1f7c361839b0be208142f68aaf15020ab4098886aa15f133c8578e3ea70b069451a5383894a19aa9c0c4a507a6037c0728419077e00b29bfc9d704de24a29b3c4db26cd4df60d28ab2a6f7023c8288120a6f34144930516d88fa45b29bbc3af26e94d962129364a6eb14342ad84c0a2c31af48b053738736081436153718d5e0ca46f3886710da21c43d788250fae0b8436181ff073542ce28b90b2966b1cac59a4daf8db21cac6d783850e45126e1e9849b1bdd3f362af8de69d673f34759829d1df5451e34d86950b4d17fe3b785fe8fdf14348a344438fde110a9b7c84513a94db683e822ea167130440085f90fd6215c859536b8c3610ba9b4c35b22f14d9e4129196a6cb11fc23442e785ce14128d6c1cf045d0ace1d482b28d9720943f486cb235a0fc29b1c6bb06fe1ca29b0c6bb06fe47da9afc6490cc94d7635d87208f4f04cc3d3535b906e01741e653598d061baa9abc6b90e5143ce39190f30e514d5636c872b0dfd4d4e2c993518b4a1a8a9a7c58d044608c29a6c04f24d547362c591cca69716442d186a2a6930cc40f953478b22166430050ef8b32168c35f90eea68b368421f8dc6a687164c2cd8600a683162c91751a78a1a469a99fc0a5267910d62b781870da210d299ec06101ed49860479260a363015c8d8533b8be24cda99ccdf107894cde35686d706ce4492962c76f2589425e2c69096a66b0b0c999c05303b14cc605280f6a65f07b40f7806d06614cb639983a2a65702cc111532987ae2f12993c1b9037a08b298bc6d7262d4c663969268a62f43348245121880a4482988c0430b7a0ecc987c7e10efa071a986c5bf239a1802985c6750dc54c260308090a60f0dd489d4b4f8d5e1ab45a74d278c5a349a981c05121490bde17c82f70a094be635d8726a5e313ac2a852ef8cee458a407c56f101d300e286851718052d4e92f8b52a5b3109423e862d259a1c3a94ac81f24fb11f495751878e5e461a8dcc0df237149e65cf841aa4d7171c0ec52138d5a484a8c3c645230d49a636c86fea4cf08bc36e821ca4ab15c41e98bc4a47b1cbc1d152338be2156c1d78d76a30f214c93e854b085a17f48c3523188fa411290bc5130aae1a2482346e98dd2219a903c36510e547860e68236a3571a0c82351a986ce46126c9c4991b2545c62458872a2d707a42f54d9f8d9e21ca21ac7e70bf2157c2868683098210d46cf5047890e0ebc8238576a2c7171c35146e9969645e221ac4350dd144fe24592aea22b163493450fd8d12) (ReplayFast.packedGroup 6 0xf7c21980ff098a29cc04485650946327422d854b08564b6c5cf83cb0b8a1c0419f82310cca09749a743f5978a0c1491988dd02fa10cc262923301fe055446e851d00e2145c2b28e41099e1a041d683f5121e32749d586c310ba1fac1fc847908b932762b290c6921f03fc26293ba87eb0eb448791170a2e1b0c6fd83f4921f10a4213853f074e12d41e783d1121e327246ec8dd27851d0e3448c490e86401246ec0ff094623740904c9d82ce14741e085050d6e410246ec43301fe2f140aa8517098a03346d789df11ba29e25e2d3c3098a10cc07f908714f2055428b89df11bb17c499b8a548a534d4443b4155a78632741829233278a147c04790e7086603fc64e84a302aa2374262856f275e2904455850d02be2f145098369210e29e429489dea10f1b64395878a993b237491980ff098a10cc0b393c5011e147c17f8183026232746d793cb14e136be19f9380993b033493048dda46603fc28e88dd22824f1246ed233086642fc18284c5246603fc21985650946059c960851d278a023c1db8fad0832115c21588ab056503fe07f84c514e11b2e27b8165217914c61ec850481ff131453588dd01fe47f4262921714dd03fe2628a6b0d9647f426284870aae32742898577102e2d2c07f8a7914820db4417815f0a62064a64ec5130aae47f42438577098a10cc365881b0db220942b18513148244f43408a730e561be246ec4c51b5e28aa365c4c514d6155c262923323fa10cc3658a790d5a121c28985771036209488b86c88d97158c28e8167096a15cc35d8c9d0a0a0f3c46e8a6b0a26121c2ab85770d96206a46ec6d90ac617c446e8b5b0e56421c37c46cb8a3a1b2a8fec4c523fa29c29dfd2270c0147f69df91fd27894f2e5378a7914564f1e3448d22a3fb131453584c514e648cc047851f098a29e48fe8a54a5b3155c96c51fd8d5a155c2898fc123fa4cda9e2c4c514d14efe2628a71277e131453553bf9b5e4efc9e1c4c514e54efe9df82d306094efe2628a4108661cac36c86bb0e422cd431493c30aae144c9df53c3898a29b29dfc47d22f646bc2bb51518db21cac95a9151277b39145f04daf898a36bc53853b98be24ec636b90949b5f36bc28b9233098a40ac5358487255e206c41291b513bd40ae17f8a408a53218c3d7852910aa0f3c815911ea1cf058409e81829b5f13145398433098a48cc9d7850d1b5e29e435690e6a3fb17b423e91fd14d9439e9d782ff14d629c452a8a410ab63f040af912308fa21f4536874b21cd36be21984c52466064485f8daf09de13fc534808f094a107c20c91c30bfa48ba6d7c2ff1b5d4ebe85f8a6ea7031b643958b48a4df02d49374b358db22cd29bec6d90e564ad4672537b9c7e135428d907c99cb339439153518f760c82919c4c518b507162db81c4a35729241d78a448a531ab43da87b3101a21e42945173a4ca2ad2892c25d0cc920ee3e3883aa1f31f343c347df899e45cc71f44c5898a1f7a3b7c34d06b6299a262c76f098a17c428b81a5156a4cdc52f50958d5a44923b7c1a50ede2aba24bc565019a125a3b7c1a5086613142f883df0e56425452f8a35069a43e43b79015060a0dfc50e82691f6143e62b18565154a2a3c34492328edf1cac36c876f0c0a16fc37c509588661cac0d29399098a17c40c88a5f069a425480a82ff24920e1284ac72b0db20f7c3b78605244241fe19e8a02978b023c2528bc5024203740718b9b22312f1604780e3094a0484629937b019204f463e40598a3e051402c44e5837e06ec17d44c5a73206446aa81a514be061c1a684c520fe3e4c55a86ad19d221e443e887f104a1d2c3eb84e51496057c0c944e5811e0bfc4f38a35064e36a41cd8aa504d246ac7d68a0327422872262d3991aaa069452f808f03223e4c2628a4b09ca2a946b58a35178a2a3c6298a02978b06447c984c508662f142818daf155d2f16218808f0a3e060c16390f9155d13962628433217e0c12262c4330db2297c1a68187011e0bfc2628a8f155e1cac5a48c53067d1316047851f02ce060c09882ff146a2f14552850d0d1248642ad84c509ca4ebc3fd4bc58d76059c2b9808f1f5a4b045e282b3212a46aa937c12108f211a28d5d261155d43e6252872b18d64462875d0cd1b5135ae28686891ad535560d28a80958707f45614c5389424e4a40ec69d21f1203e52d847d14b11e2e88482c116911b063f5881c8867355453b8d5514e610cc9d88c531aaa1e2c534911714aa128c28686830aba203c3b4885710321b0496b8a6d09ca439e0c380eb03260d8c509480f8aba17e426083ad27791e2e9c093b11aaa314c28686830aba023c28f880f1482059c17f8183145604c4873878b10da43aa407c683101d314e6aa938114de4f1421984a318a646ac6aa93b1148229a49378a2b24be2952937ca410d5e156428993bf13be215442f87af103e440c96b8a1301d629b2629c583028a051c71e926f18a616fc9a851ab82ce4b0417f8433094635549d888ab1456277c2ac868518a629a480293c710ad314e28e8561096a160c1db808f271e04fc20c84f90566029c215937c87e70f4423d83f288674ec46298d55270210cc5358a6f23562904341808f101f1abc4074433a702314c6aa8a6b1aaa0bfc5158a6f086629528d5c5590a2629bc8d58a68a7034ee46aa897098a74ec49e18d5518a6))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc20d810109fe17b48fb86a511ee28e45498abd257e2a7c554847d0d163f4a476c08f18a60da418081f30a3e060c91783030c02211420d847911bd23a618181d9045e0c0c0478c530a3e060c1b4922f02a6008c09493e50602126c09888e9094a106c2f688ef11da0e7c397816911ee293c51c89cf157a491c53148f78a264944364885f103e23d4570880f2416490c51948f58a264abc57248ef8e6223b633383a30c2e099411148e9811e314c28f818306d248bc300811b0835237e4ed93eb13d5236e1b4808f18a6147c2c9859b002e00a4852830311b6054c0c148db811e147c280927126f2180246cc6af24850da65798acd094a023c1b48fad18a60c0c18088df1196227c00b8025003e236c46c87a291b706f40dc822e91b31abc19d88d924ba229a46cc8d92486236a46fc301060616942d081bb0b36164c0df80e701d223a448188fd1216237c48a891711da09ec23e81dd1e4923a607480e706020c0c00b802511de23dc47488f511f223ec9ea835d0d5e4b6448048ef837a06e411783010b42166c19d839d07424594333854f0cb2492c3558907248623bc4824907920e2424486847d175923be2d285a10b36164c13d92431c0223ba579c8c106d12b361b481b90376166c2c9808f0c022114448436999720da23b4c8a9114a0d7c4474369811e3eb4629851f0ed203240619051056624740a393f106d20cec2b193e3168a4e84565c22f0e021b741114369811e3eb43b4905101ca0c0448e81470192030c1598c5306d22b2c5668af314962acc51a925f14bd2bf62f686c895e72b942ab851315e629445238a27084a1a142bb938b102e13848ea4af38aae023c28f86af27d6129420f85ed15d3144c9074ae5952a28bc52286850d5e4e2a566cacb06d2023c7d6876920a2039428f891d028e032406182b30602314c23c841f250617b4566851315c61abc36488550f5e2b9423e8a1709ba2782572ca1909ba278a571ca4708fa2912570ca9508fa2a82566d3e914952b2e1b4808f1f5a1da482880e50a3e24740a380c901860acc9f8830118a64a0c0708acb08f2107c20c80690bda2d145668afb15e22b845948ac903ba1a1478e8ecb0406382a566caeb159a156434286c310ae1f9c8768b0708fa2c12566cb1d08fa2c62565c08f123a147c56584a5083e106403485ed168a2b8c5748b0115ca2b340ee8b0895d3144c2ac85771036209436486c30d0a2ba2571cafb15e22b845948ac90d0a07747a14acb93962c545968513255e206c4128afd27822bca1b4c51f011e3eb43b49051123a051c06480c305664fc46299283060212d4047851f01c22b2c1b4932f03de177c5d989ea86d3059405a808f0a3e046c0728419075a27ac5278db7217a28840af836922061ec43da87ed0e96064c2928a9f156248c45494acb860212d4047851f15962bfc58b8ae303ba2c6c99781ef0bbe2eca58dc11b01ca2c6c593847d1613381c76382031e311da60478fad0a3e4984090847927ce0c0c1808bbb25064fcc192839d07420a2c94393f519ee1da45658aff16122b8c0ee8f288ed30c0418192610ed14fd618193ed86024fb29f9c233015a0acc11b93f1973e4fbe0ec85c308394fb65268aaf27d72ae4357938b0d0a28da986c0ad04452eee047851f077e4b040a284d3261a49c25d6c68527151da652693eb175a2eec1af8768a7d70da455e8a630ed31b440c390f10ed21eec95f831ea7d328d492e8a5ea7cf13342b18059217e0cec9f2c1d9046d4f8e047851f02361062973c5af07da020497383b0a7b708cc0e94bc18d5a1abc5e053d58602058c1bd81990a9e289c4ec8a370e5e37149ea93db14194f86437881f189123ae436882523dd23a607380e111d623a401653a583724e940ec50159f363cf40ff81fd03ee405471c8efb27bf01249eec5c303b14f6e0ee835d1e794f66056821aa7ab0c049ea8a36a7af12ec25a8152a7ab01a43ec81f30bbe198a7b1c51d028a3d8a999c67705194ad60658120a1e3061c0af835f032520de36c872b05211f6e2b192b521e21be2167c2cf26651e0e2d7883707621f6c3c153d3846e014c0ec82330b1a02b412c8222a7a3004c07d50ff8a3a43fa9e7c69d06721bea99ec119014a0244016933d03163a525c3cb8719d111b63f88b4b08d909460ee8250a79b00e405b53cb858a49aa9e2c20525d94f0e25f82a917a14eee35982e0a0bf124c82f51c58ad6155c8e253af8ac61b6437c53ab872203fa26ec6af2205119626e846510154d3e35d872888db11b423584e1232114ae2958192a6571c3c864846ea65300c42d5843f259f0fb41d842f585ea1f62921c5132485445e28b92ce9b8b0de488b4c078a12301a260c5090981300e2898c029acf04646e2491d8a3e359a129c61b2655036617a825301b22474111521b8a1a486a8ecc6bb23b148ce214861ca3fb198422d453f8a7e14128fac49f08b945061ea8416a22f1cbc8fa4c9d8a263272863c5fd218d43f627882fa86df0dbc8bc50f78ab243b2863c5fb0b4d42f63559328a10f15642f45041893e115a6d7c6450e79364e344913c993b155487e44c18aaa13025e2c427092a1172487c49f0cc923762b890f687870f0c26744c5884e364a219cff70dce40b21fcc4270926471a1fac6bb06ea1c9a0aac427092a479207fc90f07ea48cc46e8bc502aa) (ReplayFast.packedGroup 6 0x456a77ecd291a261b9c6974ef180c2011499e4ee3a5ae18b440b87f1169646442394edda1924212765c5630aa13ab61d68681098114ce36884b30d0614cc43793949d470d6496c46158c2a10ba595c55708fa2caa74ec54d0a7a12841dd80cb08b13a262b291b29d0711449534e818b864efa167c5c7059d382e2d792ce9213175c30882491211381e356870e9c0b0d6431686ad245937560f78b5726ad36a62b0938c9b47401c7af82491e6d2c863568b209b1b157434190da98bb1cbc9b042ad8dca0ab2128c26b04a1314e11689f8966309640b44b2380d209540f64b218d12469a577cb2115dd2bde25c8b7690cf37ec88647bd8da21a14196827b0d5e1ef42928bfd240a219c26d917e8f7b1abc18f90d926ce1ef257acb2115e92bbe5778af696432c8c598868b16412c8e34286891645308e83780be95df1a0c5774c018ae631725fdced31e2d2f2638c850496a316dc5a84bc7978e30045fd868b17911b2e0b086ca97eb1ab46d44ba18c5a2e825f9c5db20aa181a5f6c6d925892fae31d91c697c70214047817b23a52f7601a931f213240f213ed32f05e209f25edc5b725d92f665ec8f010b6a3bf25ecc5bd0b6e406a319c2430c652f5631691890e112f4e3f88b4b210a13843844bc3808e054a5dfc3d123352eee1bb83a2968b1b5c1b0827b1b46448a597cd8d265e3cf2596c39d07423e6a594c87710f221fc3dd87b30fae0c6c59482da965718b421292cd25c51fde14887718a9e33ea295c56f0fe61fdc40487710a552ca611d839a964f01bc0f84b25897214123e0c6d10f821baa58fc1dd0f9e1ebc16d4b1d84ca19a2236c46d102d2c6e82787de9633031c067802c962f05bc0cc4b1586ca4ec2584c47d255e471440b4b05a69e1aec97e82fa960315ec2c28bf303952bfe38d82650ca92bce12a8af18bbe424a575c4b7097215142a38c2295cb17041e54ae188720fa41d843c5880a0f12036c4f105e201b2567c78f20ce1e949ce4acd8b824c0a142c60f042901b614281f300da141248bc40d12090c5e48b87c5062e24c248bcacf13810a965708917159a0a9414b8ea295c724ac51a81a313752b865708ae31de20a8476e4ae385320a9c7714ae19d023a0c14d8e88959b245c74e829f1d59245e15482a3053a3f0a48ac01b00260242486c6730cf60b4220ac181082a0262485c66f0501075e00d801303e2085c0eb47878f0e1e54484c1e5000e084a483d2a725be106202ac055223124162e086049207147c159802d010e1062480c37b0c9523f6030927e91f70e041824059811e147c2b083b70b06128402c8419027e0acc062918291f30e7418348f785c60a2a09bc123026d23d60fc82031e3d23be47788f51d160a6477248f585460a5c75248ef9de63abc14e8fc491b738cc1f68fee85770aec81f480f803a008c07d4435802200740a9891c86d332e4180830300aa236c1b4808f18a6147c21a80c913ce23d40988153003a203c47788f7177e2f6c5e98bd50d5e156c47d8af1250e0d1c47c48fb860623bc02a808f18a60da446d84350192279c65c88f5026223dc5e18bd317aa156c1808bbf17b61abc28f8153003a203c1af88f997b6482c8d3901517ba1a041ce86fa91ef0c041818bbf17b62f54357920b17ba1cc45ec48ef80aa023c6298a8f086a0da446d8cb911ea04c402a830111dd23d6047851f123a060c0b0905091df23bc5588bed24322a92477c0c9255a2ac44778be3242a2fd2477ca4b139635ac55248e98656298a46fc28b1c2604ac0c1443591b60c0c65c88df067623a4930830100aa10d459248e991d244aa21ac435181123a69e9928700a608da46fc0551562023c090830324c211e49f6480f83e64d04407449b824e063a21ad3e917d5015646d8cb900aa05840b2905124c22adc289808f18a60da446d8cb900aa05940b090510252048423c926102ce15dc40d8825154e144c5268d93060628da094c5550aae2a3202ac369011e314c28f8183060204a400880130192014c02a9261024211e4407823704620cec1ce83a1011e0c041818435044616342ca8601108a237a21ac08f0a3e060c09883010606039c24d88f515ca4fac40c89bd14a2292421a8a3e89370c04181849b149e273c531835f2029203e14281f30bbe107224dc9eb13b627644f2921513c104a640781290b1a023c629851f06d2126c0c1813106020c0c65c88db02a6007401188e911de129433293830836040412e83a1173e08ba477cc53156e28dc5268a91242a2a9a474c023250e039c1ce93d30446046c93c822e901f0c0c180808f0a3e060c094858f0b1a162c6298369093604c465c88db0bda170c2fe85bf02a6007401184bb024e07cc47488ef06761bec476839f02d2203c4e68a37156e2aec2898d11266e2972407c8f715c6203c878877110fe448c55d48f795d62cbc5958b1f162a1ab490c48ef885e159c2a886e3255a23bc571880f146e273492e8ab691df2adc9f58a271a222922476c33b0e5a1bea474c5731b6e23a43998e051ba923a62a0853506761c02094c3010606023c28f818306d2314c91781d902520f5420e84190bda177c23c88ed244e15cc6db89eb11d215542ab8b6091db12ec0a948e9969e2ba2094c30303b2023c629851f03060da4917849b02620c040a9801d004604a4474833b073a0e840b488ed094a)) (q (ReplayFast.packedGroup 6 0x64015802700421e8c447876902be0f442b590f10a561dac29389129723144c36b92068b232e445c48cb902c615d400c85990b220084181830103b243bc0f9851f030218147874cb9804e00843978cb8a19b0dec8b24f0f908a225265cd1a701f523ae47593a88ecf11f43b34c918652157428686d10d0632425c4cf0f21722e2465c888697132e2445650b9a17222b2787cf0f1191411e0ae91d09e770d3c6c64f0f9162231478788b919a3144493e88170fe23342787c8ad1e1e42e2792c8b51962234a787c3a7116a2264786c4a3019a116a709c34f2129300625b83a90a3a3002675c51d0ac6133a65ac49f1b51324637587e722712e6613180fa972b14248234b93833e223a5c8ccb5111d1be62a786f8971706b449c4b89835623125c2c51d099d2e0628e927896ff151c2a0850496fb144489b4b7981962cbe04581208c6f14f464846358c6a160431b498da53e4f724c5c5631c750b2635d873a83a7014c16481d29313183c97249878ab24f848f147458e8a0ddc50f4985835224e2473c0a5251e49fa403ca15142e0ebc50d480582a600449e847458e8a0ddc5084745900a0ddc50e874506e60ddc1bd830311ce1cc44038a2491cf0d1c51286d7144224a44eb85132092425443e85ed0be2207c50a929d227e285a403ca0f224621dc3f38a21144643dc50648058e8a0ddc50e87e592d206a449444e7835225a21f9c47b07a212cc2ad83af100e201427387ed0fca1fd41f947458e8a0ddc1bd8347073e28842898a1f142228944eb86d7212a17b42f893831429239628688e3a24643346c947678d0248423a2c37714390d1693d81d885af37d40fe8ec28437086c07389f084370b5c4ea82d30472086c67b87670e8a0d14431c72f14090d160ee8f17074205a41a281dd04720b4c07493d91e1a483c11f8f231e760a4c2cb92f88ecf275410d82d3047233dc0ee8f3d0e8b0d744fb421b93aa0b5c1a3837b04360d164c28b9702ba218c3d9887922ee1e2a10dc37b14160d1c4ea81dd05ae1acc89188790f660b840ae898d047227540ee86b3068e448c43c87b305c2036c10d82db05ae057413c882506f60b4c2ba91b5130e262c3c58f25131212d428d932f073e07741ae8f291e223cf4189839d1e6d0b5e3a292ed01ce036c4ea82d306062de40ee8a070d5e0b5c633912b011e498409880e119ee013490588e5068a238c46c88e6868b036c04788e50dca0b4c01683451f5a1d9c5c448e591ca4f245ca42d7a5da0c0c4ea80e716f2077450386af0e8a0b4c2ba8b7d17062e4407491b50a2e2e4c42a885f0ad60f443d78b7f05ae484c5cb872f06f6493c59742d785a6492c16b8cf7172e20343978cea96ff0b4c16d8347249605a467b8b9705161cbc7944b7d96fa07741ae8b8104f62dfa5c0cb850a2e2c549ea8b8a96ff0b6c3d78855236a27ea5bec5f117322e4446c8b848e8b0c0c4ea80e725da2de40ee86e501b6086c1698b7d0e8a44ac7098b7f1e523c441a28f37062627da5bfc0e716f2036c10d839f074227dc9078f228e8b181c3a28f0f1e8e0e7c79c823d1e352df607382d319ed2de65bf8b7d170223645bc52ed941224043c551f181d2195246ec56511b93a7696b83d123e11e2e9768a091406281450584a3140e144c3c589672366039c39889f70cd627c42f68b148f17281c2898a0b112e039c4f8878b140201644fd89f71e162c523c5c8971132128c073878b13e6281c50584bd1d3a27e4398866b267a442433380e90b7e176435392f98b3a196274ec6890d5a144c3628855169633a44fb478b9416281c97c889711321e2c39889f913ee33a443c88250356259c07382ff13ea0e1c4ea8199250e46d474e89fa8f17225c44c878b267b128c2b2854b0db6115c33586670b82310297cc16f02c627d44b392f9240627da97cc9f3140e4be439891b2a5f3145435992f90d021b1442a8b4b2607448c4fb52f98df60ce48d952ed9406282c4fe80e713e227dc36b8365165603a44ff52cf90f61fd48dd52c5883e106c1dd82b2a55b153422b52a7870205bc0cc854f274549e60a384d2a4371a24357921aa4e3058c0cc80e7070d40fe23d83f387e601c481f41dba53e076a041c50b075e11ec1e88082a4b312ec92c526f8aca410a15dc677057549a60ae8862a4970dac1b08b7ca48f06a44935231814a40ea916c1a3124d486635a828c9c1700dc70552158c7218728ecc37525f218fc8ec4f358bfa19aa790c4a108b93a362a781988ecf09ec1958f21051a384c3b386771d1a3b0c1548f34a41f07741ae8f0d06263caa762c2051d893c8e0ee8f22a31307748c451d58356259a8e2c2eb16ad46ce0d589f880ab129402a51a786f637146fc91a18a9e468286bd0d705b5466e0bf81790a0946460f78b570d72427a8c4c27b1e470d7479151838b2e1812618c349186145fe2b19268a2b70abc146512188a2448288cc5c12349440e28282f3269143b628e8e3a8e07010438141e780ba175410081e6a1b7018c0bd809096cb048c5b250d992561a144a04851897e0104091866f05422142864c73106761bfa85eccf116ed413e67d854f233905b60b68504a07f0f44212926f20891c3636b870c88db11b4624501b8e621bea7e1c51309023d0c48987f10fea205c43d85770a4641227a1c5130d5a14b429088729e4b144c780c6830d5a) (q (ReplayFast.packedGroup 6 0x56a023c0471a12056c5c181c1097212d411782c104621a9c2c99138826f018404a404782b62e0c0e08047023208c2023c03f008e34042d882a9039604dc67e87030922330c0238d0102b6012c3bf88151706070425a85f707960f7c25845f78b2644e4118449182b6012c0dd8065012a101c67f8491096e12ec0ad804b03760194016809d008e34042d881cb0efa41c405d85f68e07056c02584b50862383c85284070b26340c67f843d0bef44e462744b18b6207ec2fb4137807e011c68085b10552072c3be87e10ef61d840ad84bf0e05011e0ad84b525b633f402185bd0962011c63981370ba2342425f82a903961df43f087630e071c0c1ef809902e604ea2e8c2c11041011e258815b02fa011c984413799ea2e0c0e0822d02b6011425a92db19fa010c2de82a303961dec3b084b122724c240df8173026e33ca258cb8303821744116815b0962047467f44b182b617440a68c73189e12d496d8cfd0a8a14dc23c843b08b212c454682c122ad053625a84bb02fa011c0a645d182b62e0c066811f0ba233fa383c4bf0b0e1c0c2438aa48ba3056c25a92db19fa16f40218b830382340c1178439178631cc25882950582072c684877d0fc2161a258c15b096a4b6c67e882127863422248d139021a313a0adccef1836124467f8115006a080c8d787770f361dfc40a877d0ff21d3c60684b10ba234041f7815b0ba709dc0d580808ba3306c2488cff022a00d410191af0eee1e6c3be874f0fc22e0c0e084b5097613cc2748d0304622b8467e82770b8201445728391079637bc0b980cd029a456a248cc1b0ba20f7c2e98d010922306c2e885d30e0d17465c181c10462306c101811b0fe634042e887071013197425547079a0211e460d8035040646bc3ba90a70a8e12d4682848f1986342c2ef806917d207c43308b6905d64d8c5b58b7516e2155467c870715d11fce1018035235e1dfc40a85b1263634145a88cc30bef17542fa45d39706070460f82308ba310c42288e5f19f9124632e8606891f090c561415b822a080c01a85b107de17d42fb848f00fa020424885cf0ba6174428c842502b620243f9846ea35f40f40e185bb0b620a5468488211a01307e25a8c1e973b12fc21f8b9c978712d425d82bf1785469e15f913e8f070fb43c151a3897212d4353515b983631cc27b84e9030605d46988970904312e425a8820970733bc4ea8b831a160e844fc820503ee080c6808cc318362164175839719f12e0e5c18b371a012e0e5c18cc303ee27525c1ccf513aa080c60d885905d60b9467c8cf307260a5c18789f905fa2e0a60fc3df07da0fbc67e8c1f19fd455e25f8d0895cb12d40288ae522420f7c67f8115010144fe02693d6a273011425b84bb014a4dc289bc4e925e143562b0845ca04310f46cc450b8a16435273dc4ff0e3e11da73ace751ce2408421e90249ceb39d4816843b1cf539d621c843f1ce943be1c2935d071520862df86a680ff00d40e1882100fd428e84e883897bb175c5ee4e118d6e384272eca711a6334c44bd81ad123d39467288e5c97331a0c9bb4b51814a046c2388069173101b6281806c89bf00ec5a8446589be11923c1c0370f05421601b92e6a083029491d4ce18aba338272fc0431cbd22c608988b096f312845bc48518b722142041c55b01053f0637092149e831cbc8d34ae18b6a2b825cac55717290ed62de83b49e4b09848e24b6585422d92787c2e322b53a0e08d8e8297d7046499f442d885a2faa381c5b90e053c2639590a29dff01249e540b381664daa63bcc770031325e64b801898fb129463e4ce18a1a338276ac51921813b1e06682369b2714346c94ebf8aca41021dac04307693a2e0b192c1250d397e2de91d7038d37b61c38745071d366e13192fc997316dc81e42b7856e32c6096906299172abc62dc97d035224f25c9ca3512d606a44954b91853a0a8478443c38ac20f0a5c4cb8917223b540ff8efe972307ec0fb8fa697133d0478c82051d8d2c2e75f8e8a922705a45bb48d7a0ce22e62db92f4916b147c0468182916304440828e5e913b0974939476993b2077451343dd87be0f72387c70f2732316a387c9c112c606ac4e5452b8b1e455a293c6d90e561c9226cc6810d062e0449c414b874e1a04342868311422e0445e40d781fe0c5a00cc0191151024e31683590e1d01d61ac8d8c805711f42ab84d909c215dc8d79084804f155c21292cd17a61c2440b84d90aed008625f8eaa8033233446488c50a4e2e241d380190756168c01580270042221c29585530aae15542ac8769116a366c46988831916410439880d71162024c9e7833b00ea2ddc0a588a11c66389414c8dec8a57149c4438b89117214ac0d488828ed71ab45c8452b910e00640158027004214ac35586af0d5a1e8c46b83750e5e1c8c2a78cfb172514ae295889d01ce2c2a2c8c5ed212914ae1d3852b1162129428983a91616164446b8b91162a0d9423e85ed116a105c658851b11a63c0445e4591894a0e9c1d583a90e5e49349278419082e04642f6845915d211f445a452b89022ba42f888948a4f2e2445c859118ce231428988b107a2120429388d70d5a14ac44e87691f82039c44747698aae1564792452b8d5a1b5c5c8862d0a42468a293cc671162144c00c802b004e008418087a30d5e149c48088d30ab20c0c90293d48a4f) (ReplayFast.packedGroup 6 0xbd46664215801e0abc10a43c7807600e46374215842a321405a8537041a151411982cb19110a0e2d58620842b14dc05a854508ba083411989fd042a356c21e8d60842b02d429b820d0466151422e89fd001e0a5410a82b105050cbe21d9020850700e405084b50506043c21d843d279a32cc6cc8db50eae4b6c8338c370406070a141c4b51b4e36ac65584df087e041c6c892db185d085614a80b50a6e0834119854508ba27f4007854705620ad43808a09042a36ac3738db0842b00e4050810f087a4f34659875720ce4e7a007c00f041a31e410a82831a8a02d42a285371a9208cc165c45d131d0a0e007829518f206d410a8d3910b634fc6a7827f88e2197c57f4215807202841658214836b003c05081b51a9609fc63c41b5856202840da8c6f196e09fe01c8282836b02d410681b5052a003c19782af045a12d415a827f13aa07dc102820319ce336c60b92db140212fc669432f8142352c6648c9f029a07dc5f741b584fe06d400780a1052a00e419782b1056a0abc6b28ca11ad205342dd8ba6865f02846a58d39029a1e3c8338215852a0af41608c9f042a353213fc00f01420a5463c8c8d029a0ac415a878f18de323c83383c6842b16ec0e541b5801e0a5442d81b51a7e083e175825f19ed06d625c84bb05ca0a4a007c00f0626083c0508295042a31c40da8239047e4bf4646420f81420a544ee820f04d609a49e687c9065d083e050820f10ea1e4c137894e842b0a540078313014208ec0dac20f0f221f1c1cc832e801f028414a8215063209fc01d800f18f631fc160839d191e16ec0e58775214e41e40a68c8d1e4a31c40fb823b25ca160413281e305a60e1c38d8c92801f09fc01d80a1036a0a540918593029a1e3c3c990670f4a070c0e5820503ee15f42bf85bb0502003c169805b0ba20b042dc45d1999a2fa46ae45b99b762fa4673459384fe16e401d80a1052a1f3401d80a1040a07dc66d8ccd0ba2164c67345b984fe00ec10a831901420a542dc8d530582164c6c445b984fe3c942dc47cd85964bea2dcc03b01420a546b282c11b9e164e2dd81cb05970b2c3be42618bca09840fa44618bae078a13fc0a104fe164c3e68611029a1e3c3c980a1041a06d405a8295057a0b1463d8d690072048c2308d57046641aa230c66f0f4a0e942dc800f104e173423047cd842a0c6415e8d531e4a35922c9c27f042a0c640508ca1194a0bac1ce8593070e1f3411f87d9196d1f365f38caf0e0a1e543f18cb68f2b18440a685cf0f2a1f34318459384be329213fc215014209fc64a8ca118de0b0401c81231976164c3f98283196d1fce18c8ca5047609946f687e38e3632fa2c9c23b01420a54169890b21061e441268cb28b0b07fc657427f842a0c640508295057a0b1463d8ccd1ad2048c11d827f05a6242c8418791049a358213fc2bd199a00e4050827f05071f8c0a6427f9aca08ec6a98d6f0e3609946f6421581420a0c10a827f057a0b1463d8ccd1ad208ec5b288f1041d09fe64a8ca118de08ec160820f19761e3c3d28b64842b028414a81c100760854091827e85070a0c050829504fe00e409182150b0a32843c782c10f4a2d9465d4585841e08e497e814d196d08565808acf042909fe050829518f631bc160803b191e16ec0e5877520f209fc0a68c8c85070a0c15e8c7a8507028401c8593024600e405082950506161410a87e385961e4a3d4c2bd18491d8e01c90aa84ff41e43488215041e161411d827f05060b4c09187d918e1164e3d482cba0e242aa147c4b9096a16fc37986a0845702d429b83ad0a8a117c25a8c37173a30420a8c6e71849053611f9320808f011c64c814d02a208ac15e93de8457011c64c8151029a33bc2a284b9096a12ec29b8d01045633f42c98c4f1dfe34245e182bd18e612fc681845f087e2d845e881ff0542330c67982e5051d08ae0238c99029a17243b1822b05951d8e25a8047193241ec0a884072362151429b845c82a3053467780471932151425c84b50a6e306c15e815102e61d8c68082090b26313c68181070fc633f48d8907b08ba127c25092cb12be254c49c86891a111f8e21f90848ec7011c64c814d057a306c3b18cee82a3011c64c814d057a306c67781510ec7170c2e893dd1a1242845cf9335005e313c67e8c73020e340c21f85870e071f8c3ae80c082a3011c64c814d057a306c6778d010412164c62781071a0616ac0a88cfd07da4ca421f85f78fc220f441885790be905460238c990a8a12d425d8537236241ec02b845d02a2127c2508c731242254c09989388b27011c64c814d09230af4850414d808e32640a682c319de33d41cc8047193205341628d09056233cc2488c7289f713ec420449199ea011c64c8d030dce16cc0a68295096a214419a8cfd0f9646c43a484310c4d09d6247824303fa09d20a6c4b909762ddc6798cf5008e326425a8593097212ec5bb8cf30bee313c0a68c1b008e32640278cef27ba3404104849082b712d427984e9083a107c22891b0829b33d40ad8d0319ea011c64c8547096a14dc77f814d173e34243808c7319fa1b9c25f8bd68bef12e425d8b7719e633d40ad80b5046627ca2c9c29b25963422248cd0100e2011c64c84f309d22e7c67e841d07da2d0a0adc04719320a6414d8c73059e34220a6c049096a12ec161817d02a1011e0238c73029a)))) (q (q (ReplayFast.packedGroup 6 0x3c023877f021609cc121823904ee137c09d88150efa41c43bd87610eea1a4415782c1078a336c6058c7119ce332485585cf02462d9404f85f30a6604e21e2c2eb109d0b2e21f8431047212d42be83c504862f9c66940bba5e602ec305809d044504ee14a8039036e0f1c15e81c30efe20543a4877b0ec206d425a82cb1b0231fc6c285810b6e183430f92f3086210f46bc83c51afa34ac2e785f307be472c7078d8918521a0c0ba813a859706d414a8039036e0f1c15e81c30eee1e6c0078047072e09c40568239048a090411182cb19c516066c08d851aea16dc11544df807206dc05a84de8aff041c0604393807206dc05a839309bf08dc4ea4393836a0af414a8039036e0f1c0e1877f0e92275440a833709be0e4a230c24308c115f625a8431087e36741e2c5c10789137e25a8dd11b9616dc306822b0c423694218843d0b820f146d943938a8e13d439084b50cc636fc6e88dcb0b62173c424860d0c4217cc5ad8b6916aa35645ba42bd836e06d415e8caf0072003c02380b5042a08dc65b85cf096a0cdc65985ab0c1a0e4c26f85f3105a2054414879f045618841398ca9086210f40838cab1826101c70744df821624944eb80e701fe26d21c9c0ad0472090c1118c950597165484942bd836e06d465982bd078e12d41658a05154e0cf455c8cbf051e32ec3418ab6859732dc3068cbf051e198465d8cab0b66043c21e93a701810af665980b50a8a14dc11b8cbf140a19841658caa836f00e44f58537057a00e42a389d5039e06dc1c982c50e010e4e25a89e509721a844f682858d06371a0dbc0390a6e0af414281b5052a151c25a82b1058a1c0426f83931b9e36ec6a685cf0b56048c4f289e9112627b43328479036e19c49c589e6836f06dc3068827105620e43d5822b05021abc6704393a5fe359469c8d5d0cde06dc25a83930d06279227dc2d30615137e6468c8718f631e464781b70cde1b9c1c9c8e116790bd66448dc7097e3662142c03913d202d42c98285065e0bd46c886611b490bd605a8593065e10fc6d586611b950a1605a85370a8a164c22f803913c108564ea8039807207f40fb81b5016a151425a8537042a31bc1428cb7182632cc96d845f195216d421f822b107241b42c38cbb058208dc4fe4215842a0c9401c81ff03fa06cc0da800f008e0ac416282f51b72351c6dd85d70b010bd629b8547064a1c0405a85450b26117c1c98c3705ea30fa1c9c0b50a6e15142c9845f0a8e0c9438084b50092264c1c98c891b8e366425f8a8d065e372c6d584130c110e4e0de84b709760bd46e78da1048610fc50b821726e10bd60d986e70b66234454a843f1b3a350c2eb860d0cde1d1a10ac03903fe06cc0da80b5057a31ec6b08d651aba0ac4162860d0bae164c69c8d691aae19bc2d984bf074a20443f0884680730bd410a80b50a8a12d429b8039236241ec2c9845d19b6101c1048c168073085466f8c71007206d46718cd30b6a10fc115883d20e2042c06042f5842a31c401c81b519c60a5425a8c95040a080c66d8c1725b6334c2de81cb0efe1d2466f822b8c1a10fc3104215801e011c579822b0afe003c023857d04560e4c17a81b5001e011c2a384b509ea085465b82c119762c8c0f482eb05fa1ca4652824513e2286c5128a1314420cf41a78683175d085601c8295040a0abc1608d47042a36ec09187750d22242c1698b22872708ac17a800f008e0a5426f85df09f60e4c59144fb994208146ae439385a613ec17282eb193e0e4c65244fb85a6081417282eb1a8e35f41c9c30f072613ea2bfc57f040a080c619457f9826082465744df845606d42dc8cd503de137c2dd82eb0afd16ee1c985d10b7632da2e8c203187616ee17e8245142516e60078255008d137e26f8ca08b0b27d4505836d136d15fe65282031851137e1018c2484570bd40078047037a02d42a284b50a6e137c2bf822b19aa16ec10b81d720d6171c22f82bd1ac235a45ce8d56845715fc0078047058a16146128c3f044a41ac1158c2c8b0b15fc007804704120af45798d5c8aff003c02384df05ea06d42c282c5037a12e425b85b90b4e075c2dd8c3f0afe086484945bb896e12ec024908e8b7314dc2a383250e0202d42a284b50b92073c22f8a01141227f49a284bf0dce36622c2c209058a16145798dba8b0b14dc2a383250e02041c57985848b27151425a8537236241ec202845c8b0b12d46da82b10dce351c4288ab91282365433284a32361137e0da85cd0bbe137c1048db905620b1415e8d471b7606dc2c0c66f1aba36ec2a385370e0236d430686e70b66187c468868c89bf177c0da85470a6e137c61d8c330f520c9415882c5184230fc0db866f186e1c0437388d1167915fe25a906b140212fc61644df801e011c0de84b7097615fa17ac00f008e06f425b84bb09be0bd42ef8c87041230442bfc04900ca47b217ac00f008e15f4608820905e915f612a8cd489bf31bc10282f595e6321a142c1f70b0908b62f282570cae006c0f841b5801e2274023400f801e0abc00781b5052a12e425d82b11942216c65282e3052508569cf81cb0b7636ea0dac00f055e0a140e08215036a083405a822d140a197c6e542858076070400781b50142083405a8295097212ec2db81cb0eea1dfc83c874913120a141268bff047a0a4c15782f506520bf462942f59aa6) (q (ReplayFast.packedGroup 6 0x27c1558a2912de297c5308a63057a0c0451f42bd8d0a1cbc36686af271637ac23c832507461c7433342ab813e02ec2a782ab057a0b2c8668393078e26f452781a30d0a43dc496886d104a27d41b48a43200a276a1e3c32b0d9a09ec46c89cf030e0d7c18f87bf078b1d2c878439395624a5c4e542cb857a02ec155812512f625b446c897e857b027c092854f06ea33ec15e8887110a258c4be872f18ba47644b4858b06c625948499014857b0c0404f42ab813e04944b582ab013e28e451b89d90a9e04944b590cd05960af450642cb813e227c4508a3501761abc39786e10d9a14ec1bc864723ee4a141d184ef036a0c9451986831bd50af651c89bb09ba1ebc57189f310aa0da48da8a2c85570c04513409f813e153c05d8a55145629d453888d9148233ec0dbc0d71381064e0cf89bc82b306a44974125824a06dc51a412585560af40db80bb0dbe1b6455889cb14be056492f8a4b0596049435185bf03262aba1a9c19b1275064e52f81870a961cbc62e83f5143a18a432283631536064c3b687f50cd611e45df917b150232d4547412585960af40db80bb14be2ac44e5925f14960dd435d8159118a23040b986df0ae60d4c5e68aaf0e5e31748ec83f50b16191409284f121260bea1a9c0bb14be2ac492f8a4b0dbe1b6429d90af09aa146c5408aaf06ea061c46288c10e5e4a448ec83f5143a0f04314864506c62a3c54d8f99177d0b2e0db80bb14be2ac419585190d9a1e9c55242bd836e027c53841b782e602ec04f854f036e29d452a8a2b11b2290467d870e836f06dc57682ab8ee205cc18441b78a2a05cc0db819f061202ec34285590a9e33ec4df90f710de21b440f88250aee1b0c23c85ed139a1cbc33541b7836e153c67d81731e9506de05d8a63065606dc2ac86df0db2153c366853b149e067c4e7837b057a1a040cc84f1215e04c415587ad10da1baa15ec1730a9e14ec0cc816909e24a620dbc1730612153c0db819f19f626ea0dbc0bb0a9e06dc0cf82bc836f14542a786cd06561e9c0cf8cfb139102ee36c80bb13020b2c0db432f833e2742165cab30db2153c0cf8cfb13a10a3e0d48940836f0c2405dc6d914ca027c53b80bb0a9e43344e881b706ea294492e8abc836f027c36c8a77036e153c86689d101761b341808abd14ca294468f8325074506de36c854f013e29dc86689d101761b7c2a3853b0ae61c4455e8ab30a260c0455e856f14ca0a34528815f06be09ec6b586af248a34f455587b50a3a0a3c0bc8e43101906d633185c10b7e38ea092c58b0a8e14ec94c8e3b003a04941de91d281771b6451d409f8db2027c51d809f017628340da82cb0a9e0e0c8b241b5813e06c61978a3481771b641c88341013e003c05d81b5036208e437081b70e2a401c9868f5f047e3e420dbc2cb013e28d40db832f834a26ea165c0bb109506d61a58351177902ee2a78cfb013e28e415689ba813f0e4404f854f19f60c1204fc09f01760b2c4df40bb836a027c19686d907220d04197871506a606944e788d9137a0dfc05d89b8865f06d404f86d907220d0436f832f06a72ac41a6c2ad13950cbe19681a5139e1a1487b8fe310da21c48b188250fae26d49b98ee6860f26fc0d28a5e827304e47974215a1be060a0dac54f036a33ec10a83910e1d04ce099897a850b27dc1a589f0842b027c142821505970ab453142bd99f626fa147c51d215d0a161a682158a9e06d467d809f065a0e441cb82150d0a273a10ac6d906823e3c36c83410dbe14ec35286a322c617142df84bd0a3a42bc0be821484ef3d6c7df42159f1238547688f8507da081c98841b5868e027c19686d907220d0436f854f051a06d410a8c31109645944de4215842a06d44df4215868e0e442a7819903bf058c18341c38fb23cda0dbc54f22c906d61a9834d147d06c638e87131fc9027e36c803907220d0436f8a65013e0a34528834904f63eec38a8fc4813f1b6404f80390db22994511834b07220d0437080bb0e261c547f0930d14460d2c7ab823f1f0502ee3708fe505d61c749868da2813f1b644f6837f013e1b642a780bb1282068458b89d0827708047c44139840e3b0a05dca6500720e441a080e713a20d34051cf2b1f0607dc0ff81fd1dce3f749ef8e26813f0dfc36c8a6500720e441a082e5013e274405180ff1579028e36c8a6506fe0b9404f89d10342250204fc9ed01ce09544a0826f1f063ddc18c8f4c80730c9c532400f865228a2006c4bb15ed002e10a84df001e011c1c98295007206dc1e382bd03861ddc3cd877f0e921df483881b5037a02d425b84bb067a002c085827704e608e40068121015a0184016804b01820cbc6d58dad1b222f64115400d8a6e02d42a2845d09e611dc25a8939127a1994147800d12b202ec1428956801b12d449c855b016e24dc4978941127e027c051856b0a65002e09d800f008e0a5401c81b7078e0af40e187770f3606d408582730472002c6e18243078a337a005c295007206dc1e382bd03861ddc3cd800f008e06d408582730472137c09d877d20e21dd434881b10b6e04e4855809d001a002c15782c1078a088c6a58dcf19c6182c337890b03be162209cc1b5027600e414a81b7078e0af40e187770f36003c023877f0e92042c139877d20e208e405d82cb088210dc2db860d0c3e0a5401c81b7078e0af40e187770f36) (ReplayFast.packedGroup 6 0x6a443c8939104a1ecc4f29269236a286c4708a7e83ab253c0ea897911e228020eac1d51309253e0ea893903462722490ccfb0a9e1cf4148488798ee221a479c4a3019a04840be88f2922b05a48db48f389463c3489588f29217004c11148f391e6048496d889d0cc923c6398833b06062eec47848f3a0f608c2478c56521920cec36e86db2036488c65148e186ee212246fc56506764c62468c7f30461228625180cd066e1fcc1194893860628ca443c4a3250e022495a4885819e478243ac0cd0461216e7868b9f1d8d21468d685a6909f128404793928e132b14384484b818a2e6a424cb79250d20b62288236900b06ac53747d9834624e2392c64707061c92388c08f0e211c7e12f9092876b4c3c1da4535801e28aa24dc04f27b900e61968038801f003c51d41df82de077a130c6af15d107b628e817d1635074e11081d306021cc41d183030df607b43358663093a3c9400c849b0fb214d429b8563222a098438f86a304ca1964480930d11e608cc9ed936e8e3f1c7c3f1c6730d7d098639881d30df6088418187d90ac644541d1830103da198c9a68261045e096c98647d984421cc418181d307460c040f6866b093a006424d86630dfe4c6436e82650cb11a8e0c08be289371cc433186fb0b16165c2cd86430c7e1a9c2b1851d0dfe0e3c0b1882c83db1cc40e986fb03aa0884180849b060648848a78605246a17742b1851d131a1bfc9998b7f02f21f7c2678051046e23bc4f941d589361cc425191c1101a1a8a0e9c1d506761cc4110839d060205f432581d313aa1f6407387e301c207b23ecc5851c722cb41018efa8f5b0aa47bf41d58e620884181833b0f5a20143318849073a192c08e87d913aa405442281d501ce1612424c3010441201611083010e62088424d8303067642d41ce864b0fc627cc402828d104f163c8c148058b0a3aca3f1c0e727b2086c4138b7a8f5b088419d849b0e620c0c3358667101a3a9c1ce83010c961d7c4ea90150b0a03a43c9c0e70cb11a8e2b28605120a16fc936449b8442319c28f808f24c202943d680cd01961a8c24d8183123a058444b802c8d471eb4252873104420c0c5a4938f1009126e24d8731094a1eb433391c10bf6088493080cb18ce1a8c48080e70cb20e742d092868d47088493087ad019a225c098849b044249843d680cd0e620c0c2528f350cce0c048e0875f0bf6147c04788df014a319c02c9133086a442408086811f9209944ea89f30f2640545c687e315a5126e11092610f5a03343988303094a3cd48e085fb0602147c04780cb0aca0294633857101d21a8c21383d3076e21240bc8153093644fc01484209093060c0b0889723711eb61108369225908863d6833b044208bc39886fb046603249e5484180ba175492d426193aa21044248fb103f6081c78f82611c3d2126102820303ee392c1308f4690833c1c76d820903fe37f47668261823e01941d182610cd120b694986630bc617845bf4829885e44da3d6c7ad07e5209e11c8ba9104e3d3c78f82471f35209e4138f3d047a3c42413c23b04823d921d4c3a9075611dc00c43f387264bda110c3f30e620882410c47d138d1ea65228a43148e020c52441ed83da21121f9c33b0e621bec34081bd0f5a1ea418491fb0d2a0b1434e8ec7046e10dc05488110cce198c23c84a5093a17b4753930d01ce3d2c410856d0d5a1b1c42b885f0bf2207c1f981290aed0fce1f989ad135626a4285c55b0a150fce92983f290431eac55a43f38f7e2a6c54783f315011ea6398833b0df61eb47e48c77061247ec34a82c517c21ea46514811837a1fe432b480d8cce176433546fd8ac61b6c34986fc900b1cc45a491c10db6488435386fa8ff3192400c8c2a8fe7227433347cd8a964b7489941d5a16a075433192a10f93162c2c686588f5b1eb41b883730e621f243e6833b0df6410477f93cb0022032490681008f9b1f343d647c98f5a0dc43e487cc8fc72b5c56a8d2315a11f361b992f68f931cc419d8c4b0c6e1bec11782fd1946445412986dd0f8f12d476542898b4a1adc144802c8f7f25e44e4819f15490a26144867e8f5b1cc41d1833b21d21b943c592f68f571eac4e94221815a22743d482208f57067c4c141db8a3a076a3d4c6670cc6129475347a7884e4b723c9c793172d076e2b1911303b6262a3d2c56309a91e4e56b8b8f04f64af23c8d2270c091e3e00990c48ef7170c30047719b36413a3b6c06101fa03ec0c6916512291d861988cd48e97008c5d1473f936a279c4f581910dca06940cf873f260a277a3a3c9e7034a277a39fc73f13b227744ed88d913d91cfe5a38b4d16da2d4c56447118a3e457a375cf0d019a128c763823320f6094c86a46e1901e2012366c68317291a8e21391308d1b0eb426046718e5631aa312c355243d18262da85870e7e18922e8ca39064e298a2dec1ad124d16ee134839a8b7309740308471023a16022c3c5b5007a0ec22c0c0ad01f515f62d88207207915be5358a8f035625d2299c56508b9143e018935a89bf15848ae42ed85da141225bd2df1c6510de4d792290a12143c4d843f5a532053a1e3c6df0dc219349424393843627d215ecfe5057a3f1218cc1bb037a099a165c6df0dc22f8494242ab84f60aaa15ec3191ebd0aae1ae81dd21ad04e69a887b0824b04e470140bb83ba3c7a04fc0bb024a))) (q (ReplayFast.packedGroup 6 0x161e1ef8c0b0b6a161c3f08c2b184620f47fb80a118523d7a615c03d021e10ec8ed80c0984700f461183b09853104c2dc8ffd164e401a578c0a125ca084c79b823915e11c0e01e843f0e06161a612c11d012904de0248136984317648a4422b9fee00c408385b5087e03043ab875d20da1d24705822b1ffa401c32e8471094d02e61f380b8983f03048398d96817310ec2d780b898370fbc1f48ffd22323fba60bc43d1521304e49983af1271303605a9003046e10fc5f34c0b887a10fc7fb8bfd880e3fba5f7c43d17dd2fc62dc900697df042449a4be7a0fa3fba5f0c86917f92e0e1ef84a8896f363449c437188e2414a0fac37112f104e609c84b701ce28740748a9b01c2297c7c88b8314e20d2c7f281f507020bac55a8f370c5a2f820fac1c31ebe4c3444e81f497073e441d1837b06e62ad40e1862d170512de49d8f910216044425b4be3a14e42325f0c23b17052f66022930883eb165480381f504863cda5ebcbd71a82299c1aa8a3e97af295453c836114810d465eb835114220d245074bd794aa284c1ae8a4097872f0c5e8cbd106960d645334bd194220d3c5124bbd91b63ff21a8c34b06a228fa30cc61926190e3e07f8a748273272c09c8bbc86c7043c08a84b6827304e41b189ca86eb27ac58b89ec86e325fc4c18b1713010d8e5588ab514be1b5c0c3836723523f9443b88790f761ecc190836306e23e44525815f1a3e4eec51a830313ce25ec0ff8c3486c72ad452f83671fca0e3c50e8f9104760bac79b4139955e04e40e98fc9127628747c8826b13cd04e65578ab314be272c558813906ea31747f28363143904e60c386d114960d7c7f28379143a279c7c884dd038604e25dcc9c513860ebc4e44ad9952e0ebc544438f871e3f9456c8a6706be294a0e1c23b047e070a004c0090aa11dbe3b78bb89787284c52a836514f12efe4e58bbd81ae2ac25d7ca750d062bfa5d3c6831d6d12de25b8e6c97472c5c49f474184a61d025cecbf101fe2c0a5cdc1fd1d992e5e78a8247848e3d3206bc19101ad2e3e2138da8971b1edc9344b839ebe2dee44e900693530d944d446fd8dfa0a347e24b7590ce4012568c49915a249525b8c62d08fe35ea3fec37d02c61ff47b18ac896db07dc7794b6782de0e0435d8b668387070c8034b6b813e4e225b2cf81053a3b6a5b0c5f121292d76074801896b716ec4ea4b53827a0a1c8b44b4d83ca43e43184b47855e45a25a1cf811e5208ec7aa48499092215259dc1dd05b52cd62518664965303349d64af584d2415c8da48d1819a2342577d0572279009e23e802691d7157447546338bae18ca561caef15e903160628ac28073162c91a400f8072003a593c5ab1b2d2c6e2ae93a8962f1434780406d89ee01b2580c1d3166911d612e84748afb00d42be4587887e161a15cc2b925dd2b8601b8ae08b6316c49e24aff80aa29ba1e1c51d07852bde0289120885b12642164ae58c7e18e432280190b4d2b5e1ae8b288d9713f43654ad58b9e462a3dec3490f792b4e16090fe85670acc20f42cd8b060b3471e4ad189fe1adc8c74acf8d6a4eda0a0c38302824a42049c62d259e024a564c37d12292b168b482149587128c83b49b18bbe36da298c5710d7a14c24d7c42b0b060edc24f813f120511ee212847a842b058c06d8214935b1cac8bf4141829205048db43c7878e434223dc47b23010f0e0a283c288eb01ac23a8580935704fc0a291b6877f0efc26949a98c5a4b3c971498f8c5a00ac751498d827e3a524c2d1011d5a49ba4afc499085a4b748a3495981ea00624abc50506622c9a4a9c37d162d21263d787b91091254619e8b48929b2534136826f167525364a882691299253e1c187d981ea05a4393c019236d13c627784f10fb1075639381d50e5123c622584530aa122f6117849b0465224e117934d04651f6674687228c9f165c3ec464d8c9e0064326484985b608ec18d47d98b3a194a110c53d22c9075636c873c80ab088402a89c914ba07545468aa9154e1f6455589010602074c5528aad16ba494449c85570a261b5c8b847d99552088452e88bd1492224c552405580aa2a9455381d30fb1015602a88f1127101561108aa7154a2aac0ea8a8d1552015453f848725aa206c41288bd109123c60d18aa491c34a8c11748bd86020882450c517212921264508a488f7f027c9834221954a1efc5538979155608844c247bf954a1efc52e8aa9109228cc195868522aa2a9c3978aac909329743688aa912f21efc55281d5151a157c21b82fd1492067c35789c9154e1cbc5ae8aad035221cc49c847d01d22a623dfcaa512f2297455488bd14660cac34288d9248645543df8a490d56212455648bd85fa29240ae819f1392280419b86af074627941a3837b0e8a077455682e10f6e46123e6c49524de37c43e648bb8d9e4252424c16f21110b2e1658ce483ab10c45528a8d14ba0754553480594fe3f0c54c41d5900a25e40ea8a6f034a27245c588f31401201640281d590920c0442481d515562924554889391b2224a450d1b513c921264bc88a1033e27240b78849155a1aec3979088909322840ea8aab12f2067c4e4855915521ab44c28373117622f407380e91092286c54c8ee314fd22864bc81d5155629243df8aa911b228cc47089850e5e228450048e1949207545558aa9117622f45568b5d22ee) (q (ReplayFast.packedGroup 6 0x24603d8f910b0e2ff202fd0031ffa10c4228805f023e16ac7c8843101223cdc0ff85d5049a3d7c11389d4812301246b78d7300ca313404a809102ce10042088c2e80bf3fbc8018ffd1f2235b46b89007057a3cdc12181ff0366173c30683a50b562b5459383eb07c620d441c8749214e204c2c48b410f3e11840f286310d621b4c2f9827106aa017c8e79048857b047c024900300ca025404883df008316ac593883920da05f40204043807601ec06a8043057a176404e891708b50af6021807b01aa0af4333845b081a181a15ec07b00760124209822b80c23092021c07b0076264c2e1900301aa10c406682271ebe183c021809d1fee3bfc99a84152012390475785b325b618847f7883920da1c1a04ec4130455010e7c8803b00f6264c06a80cd00863fdc33381f0808701ec2098d6680773e4406a84311de6010c7fb809d1ffa0af4736810f007641942d842bd9f220274021866b1fee01ec08c81f0849b183c11d91f90f0d07c608b893c83970f7c04a409da0063e440218ff71de616dc03d80d508620274736823708b6043c01d92db0182307c2b087570eba401c22e90670e9210ac5ed862103ee183c79b91e91ebd02768018f91008601ec06a91951de616dc218809d1e6e07dc0e5900703e23d7c307823b0c4220d441c907920ce09340018cb883e330f406a80cd0c2e02a40de8f9103ee01ec6b78d7300c211d412e8beb21b6105444a89e91ace4c24282802d218e05f433d9168839707dc2db8d97048620d441c90a720ce2d8c0008cb8813b177c6cd807b19aa010c3338255045e2812021d0031f223bcc06a8431008639b411b803b03e23cdc0e58ffd040a16c4979877d0c1a183c83890071ebe02fc04e91e883e300ec7c885b700f6035421881f719721dd43bf90790e92262415e41cb80f6104c779803b0b6e035421880650bbe21640f8823905d60b947f28fc5050623bc0e587750efe41e43a4891b057b365c5f88f5e850705f49644043a0063e4477985b700f6035421884511fde010c1418ffd040a32e43bf8749164e1884803860f0b723d7a141cef30086400c7c885b705063cdc0fb8cb90efe1d246cb90070b7208bc4ea428380ca2f920ebc3df0c0d01ee1b18e331f2203542189003057a39b4018810701821d5c3a9875d1682427483c874905063d7c2548ff708b6015c2bc857f00f63ff42d58209264901ee736803101aa10c408380c10eba1d243a98757213a1d3483c82831ebe12a47fb85791ade35b46b88d730bda075c79b805d03fa4c7c03d807d07ca411c4f541d7837217241d386170bb2015c12b8ba903ae05c47088ddc8aff400c8038d970b664f2c80442838c1e2bc41418ffc895310c42548b7a895f19742ec83708953365c2478b270b6a3cdc7fe8fef0bbe101448242bd857a12a4502866b183a0d8a254cf911c660af47fb811501aa033449e86671c663e446cd8f3703fa249215ed00306c638cc7c880d5086211447f785b5057a30747fe820911b617dc70542bd81aa11447f785b506c638cc21882271ebe183c15e8ffd0fba382a15ec36301aa3e4471982bd200e170c32e875a857b11447f780370b6a013c0dc84311b2e20d441c90a720f241b424783b11c163cdc1ef8ffd0bbe170c24d8c1d0c06031c11384951ebe006411f883300d21d7c38f802d050e0af21b1ce331f223bcc101803501aa10c48018cb90efa41c41b1857f1cd90d8e06a84311f22400c77985b71c6600d41018cb90efe1d243bb879b06c63fdc08a862104e6182c3078239043a3d7a1b1c0d508623e448018ef30b6e38cc01a820319721dfc3a48d97200e1df43f084511fde0ec470583df1ffa0d8c08d91ea86c71974310860d200d04e60d289cc826f27f423e89fe81ab035473690031f2204dc7fb843d182e27f4335880d046e170c09c92bb1fde161c302413981aa39b48018f91026e3fdc21e8c170cce38cc6cd8f3703fa278209bc13702720474719422b8cba308209cc479026e040c06a8e6d20063e4409c836304560f7c25287031fde10142e98ffc84570354736900304562f9a1b1ce6d0062040c8018f911de616dc1018bdb0efa41c43a780b7000e01ec0d58bce826f3e4406a8e6d200604dc7fb8363087a24d209bc8091c663e4406a8e6d200612a411b92eb1fde161c09b44a9901238cc06a8e6d200627f421f8c0b1fde12bc25492bb2541202606a8e6d20063e44018810717de24d44938ff7087e30341198fef07be10147fe85ab0412210449e8f370932198c03482570b01035696f80d48ba708244f440d59f2238cc06a8d071ebe013c952811b101207f479b8d9b0ba520268018f911c6603546838f5f009e4a9408d8ff70206174c6cd8f3700ba08ec60d827307be1e743cc874d20f201f4001824c8ba73e447fb8139200e199c11f8a91143e11f40758a9c81ab38cc7c8900302723bcc10188b90efa1ddc3a7879b01aa046c0818f9118460f7c2e940d59c66400c7c88ef3040622e43bf88150efa1f8406a822f0152034c0288fef15c23fdc619900710123ff446d84b116a23cda619ce33040622e43bf88150eea429c2db848f1e6e2bcc7fe88db263530be179850480830ec40208eae9853436c04a84010822440a5f2c045023e2f9260dd07d18363fbc01b92e915c117d611d85d50bea20543c34c239f223fdc60d81150ba5) (ReplayFast.packedGroup 6 0x21a44e484b50a3a1cfc997910482970b04289834d161206ac0d68b47068625e40a582ef064a0bfc45288a306a2283c10a8bdb10e21f5c2dd89da8297058c3688513064a1abc1a48deb11d61a040a58823110224a426c89390a3a051c87f8e41030614f41578935009604bc49292a90b7624dc94a87d490471b4419286af1bd6052c34088eb17ce286c35788eb0692144c55388f301d22a3454c927d10461f5c2dd89e497cf058c28e8147042a2e049608e4122564ac24bccb09069a144c16081ab035a2d1c4b4897916ce25b24bcc34b035634c436885590a260c943578deb11d61a044bc80e912ee2f2441187d70b7625925e4d27d25ae25d471e8972968f0c94508896f1152229c497821505fe297451f83510d062bbc13489dc85832c240db8b09069a29545a3902b064a1abc5f38c1712620b4c0b18a130ae612d428e814715a6060c29e85610582326c0cc8a6b13be2e04030848b03ba012c04a840707fa2f247a24be78d5e22b44558325042a305a5a3cb09069a2d1c5208b678ee22d9a5a3c971035224c452a86d11426144c19286af06ba21a46f58aff0d02277c0ee89a70f6a1ebc40f8855236a29a471e80e90ade49f453642158a3a051c5a38214869b2f9c1a68b0901ae27425f3cc1b15662c245f38c1b14be039c1c188c11a62253c0b19165028622d429e854f13ce2a0456990f30be22a943558c9098372f9c60d8c1d835a039c4a04c1b97ce0e0c5848325035a039c6989165125e14f42a78ad321e624e4355886897cf2c2453b8b0907060c945f391650a7a153c56990f30d56295460bc86915fd2f9e58480e710d70f8c498434d98362f9c5848c17069a156419289bf0da20c5c17f89bd0d5e21a46f589c90d02051c28e8e410e7e27144e680eb138e11f457485ed0be221aa488c5f11221306e60b81a50699305e58481b6981b128c3334c0b94ea2ac45fec1a5139d2fc61a585ba90d721ac4e14bef869a29c25f3c70f16130c0c1e341b59b8a06d429d8cc4878f0cdc5018967140a1cbc0cf89b703520f1c49343bf8352280a0a4c1490a360efa1e3c7f707e50c662598b08836b191c1bc83190e5e191c6e2837923ee0f1c29d81b48ca7445401c865297c31a2457f4ba79cc62e9c7da48078476201a5edca3f163629225d3c43f1f492dee7278e25053e37f2190c7bb064123461a18f0d20f62342434c6830aba47bc434928086431b5c1904b6384de0e6a5acc13d1d292d3689e82ff14991cd61d0873496830bfc4de4b2781fe2b1a4ccc99922462652578cabf14c60d9c4e74467879e119a488cba7122126a636b89a895bb0d9c1b28adc95c32b8408581111bb52b8672d81051c2d14a636b852895ab26641b08994933b2674166899a934f1abc8a942ef85fe24b2176c2ef05d90ef61de8ad0934b22c470d810d1bad268636786ad17c243024c9c9791e7625ba48dc9a7134a36344d0491986b626e2488c55d26b1242e536893108fe29aa484c075142923f65108abf0c5a2a7a03aca89150a2a1c03a8a7e91df1574341850d19b120ce1ef86048ba7174c41948db85e230ba0dac4ef036922560d58b58907b046447e43e39a620f8c4b848339fe238ac1f68fe6901308ec1208f568c4f01240ec4589802a0a2a1f1c1a91cb90f661f18d1283a3074470a8e5902123e1a138c4771cf60f648ef41e58b12079478a420784e23b4470a82071f11188e1078fde87534f2c02b83a88af7188c2bd86268fc301741f247dd8e4248cc86547878f0e24f23cfc6d916911e1e0d68a7280cf00d448888b880c7018c0334415882a436c913477f809249aa383c69515c91c0e29e92ac8b1307942c48ed08dff0c0c64546338c661bfa358c53b123118ce29d919e8c0714f48de45f7929e0c5a2f9c383062d1756226908a84933cb47ac82491fe9174e2e98fe907de38a22e9c3e707d238b2092c1250ba607ec1008df48ba73bac71681f91e5d173e36d9221188116c64f68a2303ba29422d5c1ab130116260fc8e148b0f4454485457fa4d6242c4494579943e4da453940978036004c04b44dfa0fa137c83d43eb8af24dfc1368269124907461f581d08af3284c4ef826b126112a65d78a7688eb3ef4774829d1d5105b62ba816c87d704540838e6687cb175c5a640c18e7e27b205ec0bd0006030202fc0ad00bd0f8e0058c5687530b3c1d4408394d629a4536808315fd0ea616292cb19d60c320e8cdd9021e07421d3c1071cd50e960ff8e0286c735a46ab84bf18f50b5e83c8908857b0194022811f185109c61388df504123baa138c205040638b2126c93d04d6287a0f2c2d7040607dc70141b3822e3fca07cc24316c503de2e785d71e5d035654e8481155d02462db9069117101ee1ef83c880bf09549cb4043820603da020c0a1017d00ee7c880d50862400c0218ffd00be3fdc335803b1cda043c02090071b363cdc0ff89e8808316ac5938c1f107a000c83880bc8077400c0218ffd0b563e4401d80d5086201046cd8f3703fe17541268f5f044e30f2020d003200e183402f83a900863fdc7c88ffd00f600ec02481b901aa10c459380a50232018441a8749005a204c3cf80411e6e07fc121863315aa120c139404180c2401c02484311ade35cc04a930907be0fe428f8161008203e49a48fef16a62e7a02fd00301aa01ec01d804300be39b404880490455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d486142d180ea0b4219fc075067d0d0603a83408cab0f0c4d7414192b20502304cc970f99168e10088408513168c144450f8402143a293c43f0c110d0e11f8794867b0c9c61841f983f22f7219cc0f50e4d0afe03a926712a1024e996807580ea024c83f4215868e442c1a8409380ea024c10a81a5067a26da10ac075067206dc049c093035a085403a833d01ce249a10ac075067a024c0d28215136d0abe3368ce8842b01d419e89f7012606b403a833d124e01d40498215035a0d0c15f8837067a42fc1578b010a4e27d450089fb13fe1abc2aa84810b573c2c574452780ea0cf450342bf864a2f4415f8929128624fc674887f0fae16ec492434380ea0cf450242bf80ea0cf4372878a84371cac36c90ef0a4d085603a833d23aa024a0a5d27d12e9024e03a8339067a27e203ac2151566052c03a8215158101d62d5821500ea06944e840758b56085403a8c1d144501d62d5821507220d0c15f821b02960c9432a8941055e222c47980e9157a01d454a8aa10d5a024a32ac1ad0b57085453b8303057f0afc10a85aa857f085453b8655042b052c10a8ab5042a0afc60b821514be085415f8325156229c4674834f10fe1f5c366893b16c6279a366c21515620afc538834f19d221fc3eb80e714e20c9450e85bb13cd164606684a30c050cde1b0836715f50afe19b8215140508860d289b6842b0afc10a8221096f06944df42bf857e088410a82cd835a24ba15fc2bf055e052c11083911116085410d8a5d0686295c4798a590d9a298a15fc221042a2d02110c21514aa0cdc4fb82158296085411085e90442052c61982150f0a0afc4458b3e857f088410a814b167e052c61982150f0a086c1578737157e2ab454482bf0d9a2a5a110cc33029629e410ac14b18661cdc11082150f0a086c17f8559034a0d3c36889bd139e1acc289859110e5088644482cd042a0d3c3c28c330da2156419284b702961cdc10d81ad04422b4c49f892d0a7a144c312909522ca11e42f68b1c896f06b425b893e859b1e1410a8c330436052c157888b01ce1cdc1a786d10ab20c9415f89090a220b343568d8d10e6121c54642cd94422a4c07489a9153d085661981b718661e140a5821512620bfc53a85130d5a1b442ac832514822f5c891887310ee123424587e714d229ac84382cd175d08560a58c330e6e22b4455878504360abc10a8a69057e2bfc5d78b9514d5222e073822091130bfc3c2cc330e1e1e140a589b30f0a30cc5b347858f0a34c4619886b0f0b22241a78559064a06ac4bf86ad0a26264c674878510fa1a0440f8bc9188122260a58c330e6e086c4448a7501ce1454368855914262f0c3b5859188f21642444c21b029630cc39b86d10ab2268c356851311122b544ca899910e621e423c88250cd617b488f48899866268c28986ad1116222410d814b0e6e1564192816f01ce26441b2876b23ce246c23c887d103e19ac4068c3d133a266c93e85fd15a2267a597c0c9165d31060748976987b4b5c074899e98670c0c19b8c331877491c4b34c33866e0bf41f945918b2219aa617c9d30346250a614d123230a293a612c9b9034624a2611c6590cc930864c181a91285307e93e92d7152e2de45444c1b84ca199256ec34f15b92cbe2528b2e982f2fbc5584ba1969646a47a5421b84362aba5a3c53d21e9088617f8ad3070e088210dc21b1571195619b8a088437195417f821a8cab195439ac97d035629ca32aca610296322c10d834d01ce03a432a8337143e0dcc5a383650e6a2e8480c473582961cd25f3c0db16ba437a5edc92901ea24da5a3c21b02962d1c0d582ff13052d9e0a58a78968f052c53c83371415086e10d8a60968306ac4b74b3f835a250a4d9c1ab1305086e0a5821b157625e44d98ab6961306b449e49b39192231c0d289cd069e0c946c681ad154e085449e45e9834a274a0acc15912dd0d3659f89cc8437086c19b8a048437086c0dbc1b714e9086e10d834d066e27da1a6ca5504370d3410d86d1029615641928a731366448c43b87e70bd21a0455b935900aa1bfc5ae8be712f926ce18189b2933b052c19289a3133a246a10dc34d14e60cdc10d9246869b290419b89f482970d340a58ab092f306ac4be434d869a052c4bc8af5835a24fa4bcc34d02962af4503897917fa156446688cb055e08545428aa90a222bd440b881910361fc43f687e9156e23cc0748a93153e0ebc81f4af58a2215dc2438ab711e62a4a4bcc34d02960f1e0d5897e869b0f1c181834c91a327440d18940914b3a5c7d084bf1f65214e1af8a548fa706f48f643c7878e0d360a58a74865f258c0d4892285df25bc0cf89be833b0cbc4c0414b833a0bfc0a582ef033a2c241a68325143a2acc46088c51496279c52f83510d5e07742dd88eb0f9e1f4c55287af0fe2209428e814709ba443c170913d236a272c271868115022abc10a90ff1c8224ec29c8a8f10a64d9454d419d96120d340a582ef114a25ec0ce8b67139522961928a1d12f6292c4f3835102ba1abc2dd81dd2221208e44e823085df2c240a58a70858346d42f8807710ba1e2410542bf894623420a5c34d064a052c15f8a6514460d2c0d281ab035a27444c0894105fe0abc5288a8715ea27b215fc14b161229da157c2bf2255052e1a68b090ae60b040a5870f01ae2d044dc89bf06960c9416986af070a) (ReplayFast.packedGroup 6 0xd8493b81171f051f962ac8179065628e451e8bc10a26068c1b092771376121407a8a308f7f250c496836115f51dfe531892f14ca28a49288bad034612144df80f514b50b66184809f1b8a298455c809f1b8a2adc05193d515c5028e46c8a4c80e7028c16c830105fa2acc50e8a5f146a25ec558851900e60e843df8ab506ca484a039c0a305fa0b6451a8ab315621a1449d830112f601cc50e826b17b223044628e151f1e0cbc3bf8b11008a08da16cc3010fca2e4c16c8373065d2e4e18082fd064a0e843df8b1d172e09ac5fb8b2c963b298c5328a67145226be342915485b30c0417e8b1d17262e5c1358c0905b226ba604cf8317ef0d946104b9792860d9457d4b938602056258ec30105fa26a404f934f049a24f40ac8b1d05b23e0c1978771113a2e5a58ec301135f06a44c042d986562e4a051c0a305b20e744adc93b1496287460688d184d60b560ee82d48edb33dc79b42d981462acc49d8a4b143a303455881dd04d60b541cf8f9117b20c0c4bd8b3f0eda2ad216accf71e2d028e051807507420e7416a8b1d06120b6467b901506a6256c56a8a110b63288c46c8a2082f3294451f832b144d028e0518347073e05e41bd87450b6209ac57d8303181116c67c88cf71e3e16c40ee8a3f065626bc1818a2682f305e458e82d90606139c1358d8289cf2fdc49142d985b209ac5088a23141a26e492f8a2085b32504491893f125e497c4954179873e3e4419788d106062b8c19592c281470b640bc80a30606302413584e69813302448f40a3963a0d4c67b80a2963b24b41358a0e8147028c57d826b1422288c1958a0c95f725044a1893f163a24aa4adc26b06ba24ba16cc17905b20c0c4d78cf706a63c5c0ee87e486a70d4c1ae836b14cd0d4e508836114490b661a98cf702d20a2c16c8a51147e294c5078a4f144e0d9458e42d985b23c5c7bc85b103ba4afc5128b1d14190b6616c8f151e260c3c533836b14210b660ee82d91422289450691ff144105e691e817915f6256c5968c0d949628741ae8a5e95f7093416ac39d074201d45968c0d06a605a41458f81257e494416a8cf71e3d0d4e1a98afa981b027c94d8dd50e463e0478f86ab257e0b562d882d50a26156451f9205144d2f665598a5f065628d23b6c37b065d05e60bc8aae8ed3292c50e8a5f231228d20bcc179049a1db4645830326661ccc8e68f8103de0e8c95f8f1f1bda49442d88769248629823b6c17919160c0c9a986a5269647340f7904b176e0dec86681630a7a062c7b1876d279621125dbcc1d12791f7655a8ab3149628743db897a82f305e412687dd191526be49688e9835225b23eec3030e660e8c7c88ded0fba2af44748a388fbb3ee467b8f1f0b621a143b4417982f20dec1cf87dd065e0c0c445c9cb1566292c52f8a3524be2ac23eec24d065e0c0c7dc8f9111a22b8c195868514c505e664581790606027c6ea8bd922ca14f40c689af00aa222c4ad87dc91172b545db888b127926be28e90ed173e26ba5eccaaf146e24f455b888b11a2068c5d686af13792ede5ec80549117122c548417982f2322a3eecab11566292c50e868303ba3c720bcc3a30ae60c0c04f8dd502f21f748b2816902c61524145888b00aa0c0c56a8bb7173e1c0c23c8aaf17b31554606868917b1303655e898714c52f6690886af14992ede422817d05492b569ea8a2891174d0c3039347123610d458c82368fbb027c6ea8ad5146e24f45db8ab31496297c92f89ca82f312d428e85611c8204fc3ee817d02f2222a5dbcc2503462f644de4b9b85864dea4adc95b176d23d660b8c0d11ea2e6a613d3cb11c130760d189cc86db273c1b68a4e982f30346fe81f71c19303670f88f51db530264a0892d125224fc59f894286eb0dd44f74bdd92fa2ae450f8b3f1499256e135895a97b31a940ee826b03462b0c78e4bc98d5a3b521b6c15f06da48048694b67833e25b23dbd26906d61edc8bb4b3fa4d20dac3d9887922f10dbe0cf896912da0dbc3db84dc963b144c9094af98a2e2d821a9c3530a2630bc61288d115f2484a57dcad315612be61b58af895ab1cbc6048ad3927e068c4e7428f851e2602568ca4b1396137450e43539376068c495432f865e309c1a9897a865f0cbc4e549afa70a08da32ac58d0b2a1952411c0cd1e1a30345cf8822920b128c786866b101a0edc48249a98e5e1efa3bcc2370466073c3bc485180ea21424d1c17d0241267e23e9210933b01d41fc856524de109c32083b912be44cc380499b85fe49c21d5c3ab1969221603a8884933344ac09f8c6702c64b048a24995a256036c0a1813d2285264e1a0873d007523864708236932347c480c469f8df618dc34f88928edb2544954876c92b3144c58a495186ee245248dc6070a3e3a02486c04927492426073916502d233dc29e854d01c203a442281b9173e4144090845f094d23e67b180549117211491386010b1a328a3eec2cf173e014c95c46a381122d742ba9165250e1524074859b0b4a1afc351469f8c32094c98687c722291a5e71e8cb50d2e1a7c2a5825315ca1f72444cf0d076e1baa420c53d2161207603a858d039e328a32ad061269e185c11743ab87561952304c60916910f8e08183e28f9b01d447c479582322f620edd0bf03b51e1603a881c89fb01d45bb406d89fa01b2393c07523f51b3603a890c8cdb)) (q (ReplayFast.packedGroup 6 0x25ec50e8a9b0d0a0c8c693419d833a2b045118aa10d5a0d9496c8a950b222ae20cec0190ab2067444f8a3d141a28c494386ad1dc628b45978a36833b1564289801902de43dc921886f0d561ab440f84e51546307c943419b935242f4582417981463d2c051814902f2066c5598a35156a25ec4e58bc9174221520cdc19d11d22bb4195868522aa1eaa0bcc0a3061226a455780a3061226a41a640a3829201cc18083690402028c0bc80e70336292c5138a4f11a629420cdc30102b208040cd8abd156228e4510832b0fca07741cf839d0ed9066e1558ab3146a066c55a42ab8a260aac56093b9150d0aae28986d111b228f45b08a2c82f3222c16c851324a20aac0bc924314a10b6655e92bf06da2afa155c6af0a2605e49218ac124ca27420bcca3d13764cec51640a3860208040398369029205e407390cd06f6036c0c58cf715aa03a414580190ed206d452788a314a2290c34290df1d16028c2f88b290f5106d613d8f230b6105e6180820100e60da40a4888b02f2289c5278a5114861a142ac880282f305240bc83011116080416c8abd1472273c368832b030e0aac51081b5156d0b6603983690d5e0b6451d8a8713a2316489a42d98d5e01cc2ac88d9145a17c45748a37090e1cbc4118a2e82f30c04100807306d2015416c8a4f14a205e452186d112210b66180888b00aa1554100807306d20b6455e8a39257e273c195868b030e0d7c3e042d98d5e155428484b30ad20b6451d89bb145a1a0c670815f0be20f8490842d99ad623644e8414980e6297c4ee814906060bf44b782ef05b2067c07389be85df0c0c03a88a9114e01cc177832f86f64a1c126c1cd019208da0a4ca5f14ca052451480730612298c53089a9163a299c19286ad10b62eb452c847d14b603a41774149945201cc180836914c628fc52b86af175a121c5308a5910460e8442d407380e6279c0a48073035224920a4c073049a05244ed424d865e093403989e706761cc437d868112ca277418189d913d6144c35786c510aa1ebc5a59245224626d448089ee849b01cc126432f80e627a2126d305029208064f589dd13da27644f388d913b50526180896480e7052417e830300e60cec37f87310e4e31ac34082c50d3a1a5411b822f00aa10dc05488110cce198c23c85ed049a080427383a30a320cbc0d48bbb1562292c50e92510d8e21349344519927e482449643a394c6297c92883a289cf25ec4bf89970747155457443238a2a1464558424d92020cba100cc211569055e4b1897306ce2be20a4c149061201cc19d815706e60e8c3988c8a82af0cbc0a4c0730602161c19d8149047208041d183470e8a139c0ab86fb11261a04106825b0cc617b412689cb14962ac451a8ab5030e491413d86d70f621eec191424d95a6494428986c710aa2d2c8c28c2e84030c04398839f02ae058c0b491650a7a03d400c8651236e3d8c02a8a610402292c5588a3511ca2ad2100cab724a22934284855504022aec36b836110e6121454e42019256238c4a1415789ce2b8c5db89cb149645cc558414980e60c042c3833b02920e8c90e869e82930c04398839f049a256c0ab814902b21b5c68d8d190402158c28e932f127a3c5c3bf816302d23d8c1458f79257e144c84a8ed3213613340ec477f8346309446889bc840309340ab815902921b5c4ad80550a121dfc0b1816919ee179c1458f171ef24afc84a82011da6426c70b843512191dfe60e877e8b0f01cc2c3833b0ac64c622c3c07311be3f2419d88ed1126161c613477f927e24b44958d6b1245139e9618a5e89bb25b426e896885b3298c4b78a6514ce284459f8a3e85ab0d9c1b089bc851f0d4c1b28a0e8293294c0a48a2483370d848ff84db242505661a98a0f06ca294a0abca11147e05261a982d480e7055c0398ab31276297c0a482fd060228d45ec897b15621a1428c8159156a1ab4477819b23ba481402a89cb10ba157c3f58a8f155e03d454d910d150232d42a6895282b30bf44d48aae8293055c52588c114be231449d8ab300e62ac40ac8ab522460d8443c8b17104a01548da8a81051e0c0c4bd920903361a040a489ca851f2ac45598a5f1496448c43c8825146a1a148cb91fe82b3055c039815905b22aba0acca4b15621abc4608a5f1566222c5ec8309219a058c4a7886911f1055e0ab83010efe0a3c18082fd0f7e056427381a911d3260c91c896a8f7f250c49f892f21b248dc495477f86020bf44d48c5a89cf06a44bf415780e6055c181828f00e6055c3bf830302b2139c47486d10ab2308489183610d6621e40d4882512fe07d48da851312e621cc19793b501ea122c2428a8a89cf05644a18883127e24b4440891f06c230d490484e7162e17c43408055126605260a489508eff01cc0ab82d90dfe055a16cc37900ea48f20abc15705b20e7419283090efe1efc4d78ac114a228ec0d18b45162227424d7c3250ab21f945138a39147a2f04289836124ee045c59647e58fca293c469d25124851f9646c827b17250b6604f8dc514c22adc55c80a3146d055e16c83090efe1efc3f28ac114a2234c55e8a3b119e448c0d191ff10f227440ab882506ee45946c9891511f314f447c47e58efe1efc3f28afb06ee068c6178ae3135e273a57dcafb14724afc5278b93957e0db45a28b11830a459257dc5590a2649449218a27147a) (q (ReplayFast.packedGroup 6 0xdfc09c9151043507a69be81391d161e1a037c06f11b5076e5398a37064e2982054c51d096a059c35e859b0b32162c19b90bf0ac602a418082ab03b6458491383310a0a178c1ed81e909a243b409f817d210200b4422842b03da158c25a86ef014e15440588231067d07b633189e883d3059c25a851d0d7a076c28285e301521bcc913866307b60cc48b090bf0ac60aac19b89e9060214742cd8599108a05f404a81e9158a0b8c74541e98cc627340f1c0d71562069453a41dba17e158c15583010152173416986e503b61bcc0f481ed0bb2373469b8cc119da374c2db860d048607dc30f90a303c507b6628819283d317942ef86631a6e0cec66041dba17e158c155830109a205f419781938aea27ac5b780d7158d02a605481db0d7a059c28e84b5060207b419881e90bbe0bac3478ca703262cdc6bf41ed81520c040f68c1513f107b605481db0d7a0cdc0b3851d0ac612d48b092270a0a178c1ed89d5108a02540f68b35140902a635e859b0b32162c0b3851d0ac612d405484d121da1c0409f854116fe45841ed908116324cd411b40a980e6165c85f80a9075208dc1a2931300e6147485f90ad22350d16449851d096a059c29886bd068a0bec12c823700e615d498980fd1b6e27ac5b78b26868b16540f4819c81530cdc25a851d02ce458435e850507b6166c2cc8563068a08dc11780a9005a04fc3ef80cd012a332a1a2d0bf0ac60aaa19dcdd309f21af42f58dc103d2081459c43378ac6059c7b1432f93622eca177c2ef00e6282418082ef21d20bf603992f70f1630ea0cdc2fd06e605bc0cc854f02d2039c074819a86471a0c3458a3885df0bf4177855900e626a44fb89f3140e282c28986ad24090c2615c84d285df01cc50242df8a2a14444b9415982b20d4c51f42d98ac243b216ad33321760a32160c5470a82489c89942ab8a3a2e7c94f926b21d90a3e2498b8e849b167c32a41f58e82088a0cfc6e921ed06762bf8ca28327346c68c895682f3143484a415f9f020c4c7a7415d8aae48420a5c1dd029309ac16040a38aaa4842049c1c31ebd01ce039809303a62abc039809303a6028c0a48a610296039c1b980e916ba2aec4638ab7143e2a7494385130d5a0d9458a92d921362de4548414b80e6024c0e9814906020d320a4c0730126074c55780730126074c52680730126074c4f480730126074c051814906060d34530897d02ba052c1b0912310f21ecc93493bb0e8a232450f88c7156e245461a81cd1da5052e03981d3157505260a480730126074c5574149814601cc04981d3029227744f789db13b21b5c359836104f61c2c901887912ca1ecc1b482df13d6136c0af4149814601cc04981d30292294c0a5830914a628fc36b807306d2039c527828f0a26057e84d9094829701cc0e989bd16ce28fc0398369149e144c84d9336829301cc0a480e7061201cc04981d3014629841b4814b0a26426c55d93371399052e95f89cf157e2bc40af86b3215230a20a4c0a300e6024c0e9814916ba05e46f6814b061105e6039809303a6028c0a481dd0612028c0398b5d0126074c1b4860702960e7c67b8f4721362ada0a5c1d306d2181c351890882930d4c5308149144a28344dc86b304f6057c91582de829329841a981dd146e2aec13d922b05b5028e039809303a62abc049890100e6074c4f480a306060d32051c09321d2028c18440c18b120d12051c0730126074c48090e90e5a3f248c88a610c960d1c19d836917da293455b85132136273488f8f4702be21540ee87af11fe2832049c0730292028c18182fd0182052c073815902f2024c4c089ed14a22b0455e8a23171a46120bcc7dd13cd024e0a480a305fa052c03980c101ce056403a809313ae0dd44f589ef169e01544f4888913c2055e96c80e913c5024e0a480a305fa052c03980c101ce056418180750126293c5298a0f24a22c5c02a8bdd1112291496c80e9148d024e03980a30182052c0738303012625fc55f87b71441024e0a580a305fa49442898559029201cc060830300ea05645ae809302ae064c0bc839f0e8a07743db89a70f6a1ebc40f88550aee447402a8905152e11f40748aa282f333dc0bc9286832701d41264179837a226c9078e0082af260c4b481f5111225d496c8c408127024c3a2897d0f6e2aea0a5c0a3018201cc03a928b01d20064463832e8183028c17e8303029201cc060817918320bf418186d102962ac452587dd156a25ec4e583370ada30d44178187162e17c443b887900aa2a043d993b501d6269c5478a9b03fe157c212880b1a660e7c68b414b85fa052c191819305fa067c4e789d3167e30d416a9185137217c458b887d1386015440f80eb276a271c93e89c482971b4417e83031306258c4bf815705aa2e841b7851301d607d440b8977276a052a0bcc0a305fa0304181814918320bf403a819d156205e41bc923d155d05e64e58a4b02f22b420cec2fd060601d40ce8323032601d40cf89cf05560de491e89cc8557067c447888d0ab226e41ae81dd134e1ed43d7881f10aa15dc8da911d139a270c02a872f0d2e461c41089c4833b258c4bf819d06f248f44be419d92da13740bcc3c50f69028e0a4807301460c240bc80e706e603a40b78bdf02d2153c0cd819d157e2ac451088fd153e1b5c1b28b2b152616443998990833b06745598a35156a) (ReplayFast.packedGroup 6 0x2adc2de8a4d0b3224f42738a830d5e42fc553855521362ba42408487153a125c54845bd8b560bfc51b45ab955e1b6414a85ab161216c68ce838102c6039c0b480e90c9e2ddc58245ab852a169e1c883048b3f1c146304599835a2aba2c4c2c3058a134a099c1331469161e496827b125d032e065836e85af429c16b4059830e016200cc01922890b0600c82c08b0b00643bc457f80322b122b6c019163114a600c88508a33006495444f980322672273c0191329139600c9282877b00641de44dd8032173a138c01904e1131600c92b282db00640b6443780321ff2210c0191591102e00c89aa87f300644af43f38032212a1f0c01927790b2e00c82ca87b7006474543c5803238421dfc01923710e8e00c9146873f0064365439d80323bc21c9c01912050dee00c87da86f300648634377803241420b8c01902e10dd600c919886e70064949436f80324a1a1b6c01922650dae00c90de86d3006487d43678032432a1b2c01920c10d7e00c842086bb00642d3402d803200b21adc5c1050908de11b805486af2b745da8b12869b34c4435434583562592197c74713690c0e68e914b18e900260068008833f32ac6568550803f01cc00f88aa8053156428989a0803f007c467889f1182229c0d2888d068a067c18188a30f7a232a00fc32f113e231c46088cb111a06b444080e9114e007c46a88b7035a220428985a10b360d1436b8ce9212a21f42f6881f24fa22cc3c98b34803f06f40148017004a06ec0df801f0e5644a441b88a711361e8c13d8b42833f23540cf88ca868b0d241a788d50606228a19fc16705f50cbe0d288c0863f01cc18243038d7606ec0df838102de0bea157c327055d0c065c88b0a85fb4c9c02a422f845e015216ec1ab12d50a1629d927484a300643e942358e5619aa119d0ad179a19f4380401980e608cc00c888f01d242e2119c8cd01fe220c0d088ac84431e045cc421b86b241220f6c511255501ce039805483a708cc02a41b59d9e3b641508e7e835308d402a419b83362b6c5d8835b1755066e0cd83571b79066e58683591605056613d83270d12364c4248aee826f144c65e40d18d5a4372049c6ad21d646a202cc3670a52461202ac09312ce03444fc87c301a227e402c805501ce0a12068c05501a226dc50182ef0725034616e809380b2015404980d113f204dc1808584826f039c180815881a3024c5058059069e27da049c093136e034460789f881a327dc04989b700b20d7c17e409380b2015407389f713e20d741a589f5033627e202cca05140e016450182ef13ea1abc289805503a628242ac8093240a27da049c05913e60c0c02c805514060bbc1f940599406281c4fb809313f2015419f80d113ea069435789b7026e06ac4758967140203a402c4137940a282409b81a881a327e48d9896701a2088209bc05516024e0409b40d1940a034450488370351034602a80e713e20ca45ad87d10fce43dc17f89f2812727e40d581ed141227e40688a0b036a27cc02a81a5136e039c4fb833f27b2281c289809313ea20dc5024093864e27c4169827b04360e6c502872b0125086e3e787d50f72207c2bb85250a460c7a100cb1f0b7507b64fc80d1141606d44f9896700aa226444b81a5136e27dc4c38a011d160e044fa88d9140d06d64b3822100aa226444b82ff132a281c4fa89fb0d5e06d450490bf140215542d541b58ab216aa068c0d113f106a60d4805481a3088419781b5068a03420dac7050f1601520d4c78b044103462ac8d9e80ab281c50181ed124e086c02a8a0b01a227d412889b701ea27dc0d481ad12ce27e40b190cd06060dec4809089031633dc4f982011abe06d2128d22d1405034602a8a0b0436280c49387f71ec1015650189271ec2280c02a89f505de16f44fc4055843603444f889f722460d8443e881f1406249c0d6805506ee27e2068ca030a2627dc891887b10fa1e5c40f8a0506d6280c0f689270352259c07782510aee31249578553140227f41e180d117890946501892703da122c24689fd13f60fe4314825113a9015650189270352259c0b181ed1132225c0b491650a7a4aa47b180551892123408989fb011a38e210dca030a26249c1a689fd09164abc40b8b4b043627e417789f506ca4c0c50543658436218c4fc434d940616f41a643539b5e1cda1a6ca0303da27e417789f5069a27ec1a98a09140a1cbc2628a0b13e20a3c1b58b1700a90d4e1a989f8869b280c4fc8927091a0d3450483538e6228121a6c9f905de27d428992d3103620948da89d48677465496242fd860227d20f6c92714063d8449381ed13fe280c242821b140a280c4fc82ef13ea27c444c889713ee0cec505912310fa207c1a68c490dca280417e856312a2058c7b1434d85de27d44fb83610d6628242ac9277068b144c503433b9e8227e20f6c92704720efc4b38a03034626dc50385bd03d90cbe3568a06843716f450141ed924e27fc4f889f913ee280c17789f50d5e0d7410d8a0b1202282446c81ec8437121436b8f4317a901664ff8897090a120409b892700b227ea0f6c30313e5015602a89f883d30ff4205850482731b648748c0103da04e44558a7326fa20dc9c481e9043507b636c90e918021aec55788370e564e2410d8723118207a6171915082731aec0b3813909ca0e047c94139a1d230040f482e30702)))) (q (q (ReplayFast.packedGroup 6 0x238477f888f0d7e237c03988e1009206e425d81d311c6023c043802d042e0faa471c8e127be13cc27484170092047498448e180e61afc76b830c91bf12d463a8d13060634bc1538a328a4f01cc06584b909760d045bb86e511aa237c470860f0a4d23866238c690542315246fcc891b8e0a846a448d59b42320c1508d4291a719742fd8aea911f013c27984e927de1f860dc91388fbf151429b845f037212d425d856d08b22474161843488b301cc2a385450a6e0d3438784a101b6038422c46bf80a64f5a35bc97b08fa25da34ec2430fc1169e3ef8a7b091a24d22afc55f15650a9616882a503bd14c60a38b8485f30be435f43f382d21462123c2471f050b760138a2a83bf009c34e41b1816608ba013c1b10b4e007c0658027147a28d40d6888f1255009e51a82dd03be1c142988a31004e05bc00f80e707b628a45068bd114660dbc0cc816914721b5c5958555002204dc51783f308f2180a298c8d314690ef621683bc804f28d401388d314610ef625a851b24aa14c435b83bd06f23112013c8d507020df451a8a3d14521b5c50680cb0c5a009c51781ad0caa24aa266c3b71c7a3afc266869308520d7246ac3810e61234e07481de917b06ec45e47b78b1a1eda2d8c6d90b6123460399270875301cc1d4489980e624823b6d3db0351087610e822e8beb00dc3b642af869e0aba07fc07301fd0dce00f837287e306ec44c43d188fa17c41d7851307a20fc42aa87e9103615da0dfc1bf0cee0d72262c1ff0be9085610a8bd684e309c426248cda36246fc11b48c9a27a24b2462c34f14c50cee0098017002a0cea45ec80f113122ee66f8ce70dce3332456ce331c9e1b9c72648a99152398408b8e72915304340858fa8844308848bc48a3855a27aa44fcd3b1232289244dc933124a24fc4a189410a2e17c445d4899814a01a4016489780ba0f34247489389de43f2447c381209e0dbc0b4889d00220ddc0e9488da0ce32e2445c5bf0f2122267b68e55087e3d9a442c51d21da420471f48838cfa1b8a43ac1ff1d8921ae13e817f061921a611d89d690c70d943944821835a279a3d6c3e70b5e30aa1abca8d1272122c23f8c04853f467439b429d80e60c5a0cdc19b06ae2b741a5873515cd06d60da829d1d220a7c74c429d853a1eb240ec8211039216e03a8f0f12250ade8b38677056e3c3c0cc4851813e0a42427c0692519213676d8fb9053e3e02425c075025a0a2a424c2e505c6099a420cb651d3520be039870e905b01d418248038d760bea180c3011dca200c7eb48238bb2177c133482190423be41508ede90430aa414e8fca903b3a7c742829f1d611f963f28f031dc20a8474347e58fca3f4c14e8eb890173c1475d829d1fa9200e1548ea48ffb404477a829f1f8d1f9614f82a91d41067e2a8819f1a8a0a7c6d847df8916121c49947dd94da1cd44e347db92461cd4498438f8e6a0e3a3e9cab701ae125a3e2cde11be51f0e09f802c8e6b06943e293ab1561032e03a8a35019601d434ec0731455032e06580751471032e06583910681032e03a8a3700ea06b449580cb01d228c434e8a3d0a2628a41a791850dae21f484a881f0bda49f451780cd0f7e2cd444e82308d3b032c2898075013e06ac0d6896b125616c4513869d0e562c0451886ff145e155c93e847d102e09843f885ed0cc64e0c31491bb14591a7603a8a368b6320dc2d840cb834a032a0efc1ad1255032e03a89ba81771efc05d80cb0e361a7447d40cb8176159406680cb00ea2e7c22f854d03be066205dc7ab01ce1efc0c887351242366c4f48a1f092e29342bc80ba8e6b1f0c3d587348fa34cd40c140cb913a032a3e7cab3276629c2065c1b90196074a3e1c7ab155d1f0616181528f7f1eac398469d80ea03345a486fb0a96159434e845f1e4241ea3dcc16b070d1ede2ca842906e91ed62e186648f63162c2c68c228f57036c07081b90c3e015c01687a98ef22e7a3d1c9b315691e4e0d589728f1706ac4bb478794e229d45348a6d1f8629e23c0c073068111662ba9259037200b41f9805708b11dfe016877985860ac48b4476d8b5e0fb42d147699cca394c1508e7c8e8f3a6c7c082a11f711d164e28a8f0e83069453547338e0a1cc60398a7314c22aec399873100ea1cec3a08ab9065200ea3a0cabb0b322abc49e87330e62298455b873b035625f46748879104a144c0d289cd0e821a045a6474180ea21044cd4733869e2982398c599155e28dc55b8abb127a06944e680e714c215e4157419d870e0f6a02ac19d00a91cbe4278054849b093402a456d8ada0152396c88500a914a629480548e172ccc02a46ff90460152375c8e100a91ba641680548ce319c402a46cb965e0152351c81d00a90afe15f80548b23164402a469f9652015234bc8bd00a91a3e44980548cab216c02a465190ea0152327c8f300a9192e37580548c3f3c3402a45eb959601522e7cec700a917369b6805486ef0ddc02a45bd98d60152125c24b00a907360e68054844f089c02a422984520152067c0cf00a9089611280548433086402a4217842e0152063c0c700a908c61188054839f073c02a40c381860152064c0c900a9033606680548b0b161402a4175808a013471781751d550dfe1bf913a8b570d549314497892e167e0398a72892f167c55d89cd092e0e4439e449780aa231c55785ab146e) (ReplayFast.packedGroup 6 0x14de29b8aad170e29722c9d38721c232722c3c0cb13a6272c9e389c889ef17042e1858f0b1a01d400f80cb0bda0e8427b858706f20d04395859313be29d45348a710e861a245ca848114d649bc53645938196164c9c3885510ae217c5a585f9103e16c455a8ce914bd16c60658689097a15542608c49035a011c2d8847d25ae187c53d45b18e6a16c45dc926f0fb916c60748aa319d2296a2c9c7350b1a2ac44e78abf035a011c07380e901b6088c5108a9f0ca2263c549458787421f4c2c1c3a100ea0c322aec16f100513de1d08075061a0e8427b8aa90b8216fc87686f5068113de1d085c10b7e163c2c68075003e17b42ae84f706f20d0418686f50e5643b460186c90d5a2ab227bc3a1054601d427b830c8abb0e8403a885f103e0c341d082a30b8216fc2c7858d00ea007c27b837906821bd4876853794fe2bfc55281ed035a2a3430f893889ef01d439d873d02722bfc27b87350b622722151c07507420c1214cca4103ba284a14bc2971d420a8c770429785320a5c74345279f663a5c1508f7c89ef2a945c58afe89e702b40528230816302c482d419389e601cc85687810de60b1c87282cf02fa064c10c84f7062e09541c788f5136913de182801f06fa095412e82ef0cc616fc1e244f3858e1e0403983050de21bcc1bf873089db1a6434980a906b9136e0d6892c86f7032c4e589c9139e486c4de4263a0da211a0c9c78104620b1c37886f30326199c131811b21ca007c18280a9246248cc1bd42638de6064c33185bf0cce0b1c3c78039023640ec24f860483271bdc37986f1234e0b1c00f86430c9218f41bd814f0f1e4adc0be812709220c144a983170dfe18542a8819304c636da26cd165062d116600f802c80ff0fb403f41bd837206f4117429385a21b3414943e18aba35da1ecc6810b79048e0d6812286e719d41b9839181521a9a1b1c6ed0dc50cfe27784ed22d50cae551894308fe2a5a18dc4ef09fe10648a743138a3e0aca181c3651f820d9c39041239282048c4a142f594c627742f88a5681471ab405142ef860a0cfc1864047808e250a16dc82113bd0a067fc87831fd508ee10e81898c2e08ba0c3c92f0652056e039893082a70cac52a415180c200b2091c1a507220d344918151024624b46868879104a0d540b188810ab21b3c37283910e0a054c49c81470a3a060c49f889b011a144c89e85830c4a1a0426c893508f238fc1fe847d0a7214f449b9165244a1ee428c4153925a0d545d1415185fe048e0138029127d011e497804701960c940918923125a161c3599123168a0d8443b887910fe14bc0c480730f7620943d987d712620c6c4ae8ad709b6138c16d839b17b64cac3c681ff223e24fa091c92f008e032c1928187168a24b2023c92f008e048c49c893f12761424065893101a3362c0684123808e048c1a6804700ea007c0658931127e0abc21b83ea82471f6c023c2ef1275002e18182c5056201d414a823b05ea015c0a984b5236210c40dc8545097614dc005849f23ea1c2c77e8227008e0f6430783131ad234e463d85b3024619bc31088350d220a04169913907e2054445d815b03fa1cfa189c6e71b623534189892f022a44e40a8400b85ea0c0c03a82c50562054c25a91b1037212ec0058451044e03342b680471dfa0d8c1eccd611a9236ac189892f022a44e461b436380ea0d8c6d886e71ab50d8e03a893d022a01840a8400b86060b1411d815307b2223c3738d2906060b1411d888f02a60f64373800b18c90c0e5cf82f484770bd402b84b509761f020adc4bb11760ce411d81fd13ad054e25d84b502b601d417a805702a646c424885450a6e117420384f709d2060c22c82f482b7056c25a84b92595056e17a8057096a46c42a3815b27ba0ac488083e106c6343c1818d1286c712d417a91b102b61724039854722020d8c1f080cd037212e427985d90a4e1fe41f5452785ea172430044f395d617ec55c43e185ea12d48d885450a6e47d455c415b85ea172403984b5236206e42a3910102b6101c5cf82b109e6243c33583e10e6d13ce17a84b52362151c8808ab882b70bd425a91b10a8a14dc0ad91f505ea01cc25a91b109e613a420f84a102b61cf469a8c4318da041c4b04459896a11648d84363844e164a181c227008e0c4c53242f58a4e0b0c17a415182a230fa17ac527058a0bd435f87df1a5e149c03a81cf009e06e427984e90606107420c8c3f11a60ac40238d690976353418983f119ce07f45aa43038fc21afa17ac52705ea0c0c03a8d130a8e12d429b87011a521b9c55542f58d7e1f7c027852700ea06e42a384f30a6e13a417a8d57039e1c046cc86e72272106425d84f309d244e41f8841d185a334c46988e485eb1afc293807505ea0d8c46f42f58d7e1f7c027852700ea06e42a38537039e238438082f5097e1b9c89c84bb09e613a420e84191822234c1f88c7111cb07f45b947df8fbe341a470c6bf11bf149c0dc8227039e44e403984b509e613a420e841911a6237c08d893891bf2da41378bf8911f31a40058d2e87b301d41ec46bf8a4e1f7c03a85470a6e1c0425a86bf151a2aac4478c65001634a2447c88f087e36843738d56911f315c3738c688d7f149c46f86bf111e149a46fcc69111f002c18146bf988e12fc62f4527911e238446f8225008e3bfc35f83df0a4d238e039834c91bf)) (q (ReplayFast.packedGroup 6 0x187c39a80cb026a0bd45318ab1157e273c54985090aaa1b5c1a780e7225603a48678873153e23f401542f5846201d45cf872b008e187c06586f30dca00bc34482f51cde395c73b85b517fe20e4836834313c217c41d8434388720ebc73984a515b2028c54042f5813610fc21e84411f4635dc80f93751ed2197c25287fb0142409c17a8b4b19d20d0a04dc09b0af50a661d087d2829b160c1c486f30262134411883a1019601d40a68fb303222e7c4528aa914ba0abc556872b154d064614c80ca829b1bcc09884d10742032c0a6819105332f8453a4191829a1bcc09884d101960e5c0c88379008e06b43488ab083230de4379813109a244ac83d80cb054201d400f802f032205a4805901317ce0a6471b41af8a6e2aa20c8c7bf225641ec18f82e31ea6039c17182eb1f9e201c793414d832205cc379802f1ee240cc73c80a102161d8c3a9875920f21dcc0a681af206e0e5c80b871b1e4a011c7a480e703fe21a21c4c6f30262160c26883a101960cac18b838f1382272c4df89cf0a121a247d9839706f2274c98b91dc86f30e841abc72b0fa502ee05d934f0f7d0cae4e4873514dd0b7e4e1873514d10aa6422832e815f02bc33241e780ba0f340f3429987da12fc53f4267835a29520f1c51b099a0edc2fd914083930c9c3d041c18356297a093d2b7024e40ec46e86e0833f0a644ef417f828a1f0a060c5b5087e02fe310809ba0e602f2041c4bf127100be1d08083017e026c01782e30f9a212c3c0872b11a20e22017c09b017e196c041802f074201d42f687810dea1bbc395830500ea0034060817f0aea02c407382530012088a0bfc20d064a016439a89d31396273c4df8513224d016653c8a7514aa01644e0412f93461342060c231109203040f189d31396273c4dc8959137d03060648075003e0dba04dc0c10136020c413885a81830e8418b409b817e196c33080830a0e00bc1d083410dea1bbc395812f062e01d418282e9061a059c28f914d00ea0c1418681670aea0ba428f8505080617ec6ee90ed01360b8c17280c10aa23afc0c6817f04ce03ea0bfc047019608a457088a902fe0d5c195890b0d1223120bfc8b1039104be25d84b909f903062ba82e90a3e059c2a28ddd013613cc07d88490166186c5d2845a817f020c1d080750e76027c06085ef017d030627b875a810713dc1d080c10e7601d404f8083060a1d6c8ce40838742020c18b40c181060e8418b865b0cc2020c2ce8507005e0e8427b8075018204bc39b86f50dde011c0bf85df0bb60c141be82ee82ff15d403a801f06ba01d400f80cb043208c45759233014e495c918817f036a04543f2417f8f8a378471182a91bc503060cf81630aea196c33080830b3a141c01783a109ee01d400f80cb025e1cdc37a86ef008e0fac0da817d02fe26948d380a70f220de406581b5018226920cfc1c101070e8403a80830619066e1c0855c81070e843e983a1010604be3958340810719842ce8507005e0e8427b87370dea1bbc041870f09ee0e8401785070b3a198439b86f50dde020c2f6812f033613440db8735137e273c4e986d71806384a0cdc7370dea04c44d180cd110a067a097c3a109ee00bc283859d0cc2196c39b86f50dde020c03a801f0bf60de4182842d02ce066c10c80e3046218741bb854d025e04fc098819f833e0e3c4e0419f8e6a185a0cdc08f0196066c1c5881d0ffa268c066874521260e3c4e589b508fa441c56f8269161d020e03a801f019617b40418379061a10b489580e7133204c44d180cd033e297c55a89e7156229c450e8269055d067e065819f157e23f454f8aa908da11f4549419f8b26144c52e8aad162a286a041c07501060c320bcc2df219e4abc0d58817130625fc8f9896e810701d407380e901b618147538305044608c405485ed00ea039c5e1865101b615d4065864f0c4a020c0bc90cf0fca16cc0cf459d8a0e0e8427b8075003e167472287370dde19fc1e283048d231a24552466f95522014556465194be2ad45588a810dae2282283c3a10de60d02058c0a701610fd628383f48c4b1654074842e816302c411846178b0e273a30aca21143a28647e18a148b67049c95b452786ce1ca2283c51f0a36053a060c229246640ea017c075005e141c9ee801500a603045bb8167116a209a283c07527ba005401785070a562dda283c075038212449ef8cce83830e841a640bf8e524d3c90c402f805e13dc99a408394ea2bfc3448082805f0e841a086f3074201d4186830502ce16cc9ee8337173e12448fe80cb005e29ac53a8aff14e2485c45a8a68805f0e8403a830d060a059c2d9872b27ba0cdc5cf84910cc24f7c2f6802f0242011c05f8a5d13ba09bc72840bf835a2ad4558834f038100be2f68075173e12441d0830d060a059c2d991fd27ba0cdc39581790dca1984017822527be032c05f8527072e032c30a850714ce297452f86ad0d1215545e5843b0fdd185655881ad024224fa283c0cb03822ab455a86890aaa2f2c21d8d76838301d436b90950a0e446a05fc5b30cc202fc05081c082f32a4c52c8a97151a0d3c36b8178838310f444440bf8b6602fc3a9875d20f21d240e045b38c0e002c2d941c18cc2196c2bd843f087a3b247b3814d203902fe0e080b7017e10fc21e88d50b66198476481071bed16ce98e891a8b6300f42da843f20e9) (q (ReplayFast.packedGroup 6 0x1d40be82a2807b00f405a809b81de08c201ec0b5001201d402493df03b22e7c2d4809b007a040c05580bf023a39d2055c103014240d481280b9023a40b2020c00901963ee47d285b10d160a3a01ec09b0142012403a81d90b522e7c93593df0012032c0208fb5206a40e481280bd007a1eb405b902d0eae41b411583df029a0eca020c09b014201d45cf804924d602d400480cb0c1e02ac7dc8ba71f4a00f42d88263008102ae04d860f001201d40248b9f03b216a4050858b021602fc21f80ab17fe20d483c8213131208e466a8f3e8157002403a8b9f009249ac814810b00e6007c0658685008e2554055894f129902fe30780be817b042c7da409b809201d45cf926b01de00240658f73055e3dd47b5809b01de00240858f4e813702f404d82638eae1a2c13142af81de00247b98431087a10fc7b792eb1ed50896077800920723dd473e822520510a6607780091d7a394c75a8e8f044b183c08580c081df03bc112800906420abc16f889d05310b7e1548073064a002418b808f0c0e0b7c08e8666864b0abc1548781044a01cc03a801f0012032c192830502fa060444e8299066e0df4171857f07d6210219bc1630aea45940b480610a9206d4128808d11150c96077822500120c8647a82af113a2bcc14c40ef80e6279c157820d00120c944f589df13de27741a780ef08f22274333873285bf19743f942af913a01d400487810db24d7418f42a980ea0a8e039830c853300243318730851f00f4423906f016d0a2603a8bc70e6a2b0a029c05327b9054e0a98a768453165c2c7836d220106de39586fa836b14f437c409381263bda0c8c6930d320d720bcc06926610536344893e826b1c6c1c6412f8446195c91f40939e7207dc7cb406f8c52119a02cc64925a100be23e84810e8a1cbc16f40098f0200bc00483a106f21c3a017c00907421c3c004806f041a0e841928059001201bc114820d07421bcc06583250e6a04d44df89d3069e273c289814d01de03440238479025e0caa004c3a1105a0024175806f00120df411283a10de600bc03a8093108a0b8c1868075003e032c0be8181036a15fc1f5409380de002444e8347012608341d0802f064a1cec332847913ba27ac4f789df13ce03be674813710ee14941904009801201bc44e8093074201d400f802f01ce1f641a68047066e1cec3328479029a0642004c0cb01260e845e186f300de08942ba86ef00ea05bc0cc854d0dea02b41118009103a152444e81690452007c017873b0cca11e4077817d10d6211457089e713de27ac4ee8047026e0f6c2c8812881df0e84049873b17861bd43798075069a0fd407485910f0e15bc3d1817907121852049c06f0dde0a8c44e919c80df0e840378093036d02be1c7831681270e840378a710b06024c37786f50de601d400f802f015e24c414c83790e760aa423c8485091612343328a6d14d629a4213864101de18ec067845707720a3c21a828906b90aa603783a10de6160c53a837914f21ab452a86d714e201d400f819109a2051421b813f1786284c7a18bd50a3229b20c8ca7914ea29c457f819101450a6603783a1015e24c42c183571482295453880cb064a29e45eb8b4522461acc0c285250a5e21ec8b287f5070e03d4536848508d2135c93b40af874201bc52a858300ea007c04980c906de0de453c86d7068e03345358a7101ce284c0748b2b14d901be03a806f07420c32037c3790e6a024c24883a10dde1bd403a801f005e01bc4e982a30e76053402380c301920334057836f05d60dac42289ee829b06b409a406f81260e8403a806f060a1cd44df813507421bbc37a802f029a1cea037c13501260e8437786f50de600bc151873b00de05361a1849100ea007c07380c301920334074836f05d602bc1b5884513c2275c4c789e2815f15d425d818b023602ba037c735092201d400f80cb139e144c06883170656030c25a84d1027e14740bf836b05520cbc5d9806e826b1bcc5588ab514be0d3c06582af230a21e44128bf5154a134439a89cb00ea007c205814d1439024e37a8075019608c414c81350126297c55a834f07162ac48c28879104a2fd41558aa487170e8439a89cb069a039c50e8389956a297c0658ab1055e053613489e6812704d414c809304620e840a6873b069a0e2438787a3035615bc07480e712de25fc2ab86b7178604da1c4c7350f5606ac4b142f58a2a144c4bf414d8e6a0e8437a8075005e1cec17a8343029a0aac5e180cb0e6a01d42c380e924c20e2409084791a2219ba1c4c0e9009204743d881d8829b0534073858685eb01d417a82ab15510d0e0d6804685eb1cd44e781ad008e1efc9308a9322fa2a1209ac3a10e561f4c14c82f5035604d217ac72b155d0a6604982310b060e8452a837914f21b5c53886f5005e032c53a873b0d5a053457f8c9d1a221fec23c8b4b0e11053603a82aa8127024c2c141358e5625f2049c23105321cac379813109a20e84065813514ea05340238aff14f229c452a80930d5a270407387bf01d22f0c5098a6b25b229b20a6c1350de604c42688aff07421bcc09a8a7505321cac5388a7901961a240518479115104d614c872b019604d40d68a5f15622ad44f3826f055d04d611880750de604c426882990e562e7c39a8047026a272489581ae826b08c40a6829900ea04c43958b9f008e) (ReplayFast.packedGroup 6 0x251c039825901962522055c0091dda3e2c117820503ee02aa077c03112510316004857d038e3fe457b8fea81370af4798403380662aba018c09b006200de0398aaf14e600ce0d281ab092e25f2018c0091f1600240188127006606ec6cd86650bbe03bc6318be915e61c7c073822f00e63f7c24d839706ee0a1c1888b9c806300240188feb006e38bc08184a5018a400c7fc865f07da16bc7c58fff04122d7c98d88310e9e01cc44a8080806304040198105023600c2080c009006635846b1810108120fec09388db17d1049e0348032806300240198031024e3fe4077c00901dd00c60048031094a41f411b41278bda00cc082cd9b0cc900de08e8009006e00cc332811901df2bcc0e940379b3600ce0048f31006638bc08c800900623cc40198e2f006e3fac95d80ef0cca22740e940ef8012047c9758236806f0024798803700123fe40198e2f1f16046408e8e6b0f5a3fca01bc0091e6200cc7178037023208da01bc009018a3cc40198e2f0062008408c8e6a8043002403993df1fe60eb421d809b0cb63bfc1618021151a2e0426a87a5105e0c2c29d829e8043002477f82c300424002019c009006607f47c54033801200c401980ef07be00dc7f5907d02023fe41f78ff3023608da080c009006241f488c8236806f002408185f507d23fe40628ff28067002401b803500663fac7768eab0b924cd2077c00900ba040c03e8751102a03bc7fc85f50962168c7f58eed0b5a2e7c162900081df002408190030012196c7ff88971f15032e1cb8fde818b00243309002806300242e780a100121eac0dc84a3019a187c2c886b10062032c7fc92db0ac21e1441780c521fe0ae40a38e9506d5032e00487ab006203340e9861f094617b43328061015a0974080882f0e22137a018c0091f1603340e98e6b00e6128c7f99003020638bc01880af01963fe433283ef04ba366c798850f03ce090416981351fbd032e00480af0cb62bcc7ff8f3104862f8c24740af801207f410480ab9e622bcc7fc40a18012195204dc009200501d617f802680a701cc39e404780120a5c23a400f8a6a003c0a94041801208da01ec009045d00be28e9289073d0026039882d0f02014c2488047007a00bc15480410262470c04d8195068e03a40b181830a3a44ac83d812101b601cc00480cb00ea214417187bf0f0e129c0d780a10e8e089415084bf1fa1028603a86f10dee4454414409b80ea039c0b1807300121e040cc8169036a418c1d482ef0b2e424a029c09b015501060178047001201d405588510082039c04d80e90e6201d45cf849100120a6402993350f92198a04dc047005e039c004807510a201cc5e1803d003e026c06480cd06de0bac47a89e713d6275c4f789e10d5a055a020c0ef00123d3c1548047005e039c0b9857500e6040c01e800900ea3a6c7da8d3510d6183c0578491173e0b3c73180a1008102be70f8f1f00ba23d40338eda815701cc416402f80e61c3c004807318162efc28980ab015e1e044df8105008e00f401792af139a1a7c3a241059382205c40d8b4b104a33a44e993af02721a0489e89bc805f3eb428e8075020a051423c8073177e01d400f802f27221f74072802c820b01cc88d40af80e620bc1a08075015601cc0658c0b177e144c4e489c1137e03444e9809f007a0024057837b137a04c41a48159238626e439082650e4502be03a80ab00e6032c6058bbf0a2627244e089bf01a2274c04f86890aaa011c01e800906fe4d7431480af0fba02fc3a2869f0ca6442205fc47d00564842057c0ab139201cc4e08bbf1816032c28989bf01a2274c0238b01139902ae03980ae808f02ac03983170012011c3fb882c815700f400480ab0216041470f40ab815600f40048ddf0222398a058c26714bd02ae039849111c600f400480cb062e058c0558183017e0adc8b480b1024e033c0ca83f11d6613c44498bd6824f02c40398491015600240658317007a238c05f82b710821a040b181830a3e14740ca800901963acc1cb8aff14d629a45ca8a70816301cc24880ab0012032c18b803d11c602fc15b88411dae15d43c086f10dee02c403a81630306147488a9137024e10bc07a83ea824f01cc24888e3062e02ac00480cb007a02fc15b884122d21e043788ed70aea033c47883f1101623d408b8924817f01cc24888e301560c5c0b187810012032c03a81b50602066447b8f0f0e9619f488440ab8f02124401e8009019601d405592312212027c36d8047179a21340888b7a815701cc8d383170aea1e0437884910dee02c403a8193024e01cc248803d062e064c8d385750f021bc437b80b1207610c40268075003e002425e84cb01560fcc45e88f5017e2f0c77d83b5201902fe039831700ea002405f40ab80e60c5c03a8193001202ac05fc7f7060902ae0398491007a0024023838705d623d416d403d80e600f408c80aa817301140528150815700f405c8045015601d400f8305062e108415b839c817301d4186803d008a02e486d80cb001202ac248830100ea007c0c0830505c60ba4052913900c2359c016914d017b05a498040b9823200f6055803d0012032c03a80730136189c77f8b9f0b1e39f43b4830d030202e442d84d3036a0a2205cc03d01560024729807501362e7c7388eff1cfa12fc06587690c4e163c787807303024594269832a8157))))) (q (q (q (ReplayFast.packedGroup 6 0x191432380031b3600d401fc03f0012016c10483a480b7002402d81fd1e6e196c797405b801238cc32d8e2c807f00247c88f151c2a196c09d4003800600247c886450c8e366c07e80351e6e38cc01f8381113a3d7c08881c3128d00fe0048647007e3f92001c6450c8e000c32f871b1b3600d402d821f13ae00246ff892500ba2024041405d8012091c78a405b801200d40e88924806b0024030883d0b02074a018c00916da3e42003c009258e3e240fb8eea800700240018031046e08bc279809101362bcc1034003801200c411d8009006208bc02f803502e613cc11b87050002024403e800701fa4cc4231805b00063e34718811100cd000e004860d0bae000c3178e1511ae210a003c009006208bc30c919d000208dc02f84f3012201f403982230c1601743328ea7060a10b4003405d801213cc11780310446182c30c919d000208dc02f809100fa00d40b9807300ba0c14003c295000e10c4473405d8012182c2c68073046e1c140008463085a125475391a5060a0a540e28775102601742eb862e80bb00247188ffb1fda017403f405f801200d40b984f3046e00c41178001012a024402f8080812320f46b3842d0445020600480951e6618347618f151e6e1c1470188b901221dd43be88130e9e0444033894b0102016c24380fb1e5a118c33080f70c5d025600486451b3620f493f8f371e2a3b0c701805b0cbe019c041c1151e5900d60048237006208bc0008795012a020c01a805f99ee017c30c919c806b002478a8ec3006a380a04ac009046e1e540188073000201f42db8083012a3e3470a84fb03f1025600480351c62090c4eb40358b6e00d4088891f179e06ac4a54083801200c411d407d80121c147798ed11bea01740018eef0e363b9c01fc24113ad000e30680028063002438280010472191c0de823700fa02540418795013602740188ed11dde37d4306869c806302ac0048e311bca18342eb803f006218c2055c07300ba22e43ba90a709f6078204ec00901363cdc7998f151d86380c30688b901221dd43bb88130f3618d4318827301ee11fc3308f2c813700240f24083801208bc12c80830a9e01cc26c409580120954117407d809a01f2041c647001201cc11b81bd010601342fb4083801201cc1a681bd00fa002411b8045238617cc394407d80e617da018c88d1085008600481b6800f16dc83481c48007090c1f2400180e600240008fff0006001c7ef8265001200c41f58f8a800f00241cb8f8a8007000c0188930800700240008fff0042400c32f803108e212ac256843107be01f4776822f046e000c25785b908a20494003407d801200847c580011ffe01f42dc8e2f044e0e9a03ec009004200c40008fff2006197c25581d308a22d4479880a51f1609fc7ef8f5d047a11c421881bd00fa0a0471780bd017101f6004802100023ffc7c5809d022238ba010c00903663e2a003ce5f1fd5000e00485e516a20dc40d440018012020c7f980031cd60434004800100fa3cc2000c009000639ac0108f8b048609cc3ce879b213a1d5407c8001000e02da03ecf8b0012000c010803103a609544a382450c45000e004809b044e020c0108629000638bc03e866513d101f604180aa8007002404d8f8b044e3d7411f861101063fcc0278021022a03bc3c682730006001c3ce87990e9a41e416b807d04223cc41f7825f07e23fe4188849b050e1d7a041c009010638bc7c580210062044449240838012025479880611f16020c7ae861103a6026c024822b17ca0f7c2038ff91fd616bc26240958012020c0e98d611ac60af2041c0091f16026c1138e6b001201249e59001006208ac9848411080e05f47f58eab09a6042c04140218012026c0108e2f012a3e2c05781d2812b00247c58009009e02940188d611ac608240fe8ff91e62170c24d806917d20fc42ef933505e60bc40b58605081e415438180d28043002404d81b90062018402480950042029405c8f8b018a3fe42098009013600847c580a5037202e40628ff9044e02aa062c00900620124984816100c2025428f8d611ac607fc798820f269205a446d83d3260102ae004809b0062012498481b90172058403080950a3e18a46b08d630b86126c201840d244e04f428289070e060a1474a92330cf60d72010c09b01560024735803100924c2403080950a3e35846b18f8b03a609440b080c51e6207fc7fc8415081a1dec7f5845b0041031612a876081570024018809b00924c2403080950a3e35846b1841308023fe47c581d303fe3cc446d8b228137002477680ab018a032c7178061046e00246b08d6317ca3fe40fd809a819700241018f8a818b002411b822f1f1606f405580311ac2358c08080c51e6201a40bc80cb017215b41f88e2f00a201340ba81111fd6247c0b18183126a22d428e8c12819705e40b480d9015a45a42299230818b00240808237018a38bc0658bea818b002411b8f8b01563bb424790990189032e0048101037a3e2c11b80cb1fbe13cc11780ab006235846b180ad08a6495a065c009068e0e5c0658e2f017205a45f54101801208dc1178f8b037a08e412a82591e623f7c1cb80cb1c5e02e40b4909100123e2c1cb807308c2214c56340cb822209d2056c0ad032a07d2055c0091fe618a40558f8b045e032c332803103e1032e0048ff300622bcc7988243022e) (ReplayFast.packedGroup 6 0x9d60398075225220dc03e83511496287453886af118208240fb8a8f0a2e1cac5528159004e1c9c2de86810d2a142c57285f910ae0c74363407d80e601f417e827100ea09d45328a5f061a296c53081f70412296452e83d1017d0c365808a60861701cc536430180e625c217ec07314a909d613a8a5e829301cc05f819f029109d6530807304ea0b3452a427580e6295403a80e914b6120413880750a2e4b4c40b87f105e211ec13a8a5885e309c403a80730dca4a9c178855925ae039c40d882509b60bce8da80be85e308e407381ad17b50bbe070837700810b7e039857884e32ac457a80e7040a2ac42ac8075156e03a454f92d704ea205c54987f108f508165588075157a2adc39581f704122a4c5548b9505be1a042de85d084030944009812e80eb0bbc1028a8504022a1c03a8a8105de270c10281ad01d224ca100c073040a2a0c4578201041229fc28682ef138620dc52186af03ee29ec2ad9129142a08543958a5702b2077c3938a8103ea16f429c86810d2a4844572847904e2433a100c20115110bbe6aa8204840308145428a81034a01cc17786ad1502144c4578a8314ae2a1c4e18ce910f2209410082dd01a206ac53f86c5035a25cc340893309a2036c070817e8403295c674887d103e2a041008973217e29fc0d68c491266193c07490cf14f50bbe3828a810dca01d44e180e9024508060d58a80833b077405840d580e60a448ce80030e7901d654089c30f262a0406a819d14862a240148074833b01cc06a8a89150222bc37282d306aa2c5c0918a7f01ce067206aca81115e035453f851d05de290c0d6893314ae039c19488d90692285401381470afe02fc13c820085df22bc1c083db035a24ca06aca570d062a0428988af14fa2c6c437886d035a207c412893324fa4b4c89e8a7b01aa290c1c0888685b7205c55b8ab10ff6232c0d581a512fe273c89580e9133204c42738a9f1552301c93e85550d020c8c54984c3157a0eb40e140bf80e60cbc4f482ef13ce06b449280bf13de0b6c4eb82f113c6263c4f082678f56099a178c2ef13ce06b4074892485b70bbc4f381a5136a06b40738924817f27a417789e7068a01cc17789e713d6144c05f820903ee04a44f289e105b6276c357832f035a44a449289dd042a275c074815913c6009c23e92110d0219c216dc073106e0cba05fc0bf05fe0bbc4f6889113d6276c16d868313ca147434080bf028e39045c089e7034a26d40b181ad124a139c07392c10d460f2216dc2ef13ce1564289913d10ae1f9c6f389dc817f27b44f589e713b202fc4ed88d913b902fe03982ef1122276416d89b513da27ac342832d013e279c2ac88510702467431483530006278c44380bf13c10b6e16d82ef80e6277a16fc3df08620ebc0f8819285b7228c4f642d781fa032c1f4817885ab01cc50942cf80e6264a161c07313be01dc33081270be229d215ec0450092010215cc07314ed08160398a68836f001c0808205036d0ade03983e2855f064c05783e901790a2e0398a6a8423069455840d581aa2a0a02fc9e700e6017c1c18ab514e2297c1be8a4b224621fc3eb8879104a0d1c49d8aaf055e2d8a02fc073069a058c52f8a71127623048b281690fb203d402f8a9b156a0adc52582110286279c45a8a811562219c8da421180e60b741458210856f153c9c48aae80bf01cc29e8f63154a0614538805f14960bfc16e8ab103931434068405f80e629c41a786d70e0a20fc43b87bb0392009c0a188b500bd0abe039834d01da29c452f87cf064e009c558805f217e0bfc5528a4b0a1a44f488f86810bda08f48b2825904ca00f40e9890f039a034a154c07306150a9603980d6845301cc53a4009801208a2150c0090ba50a7e0048632837b00240de423b801208ea13bc00904ed0a6600482a4831300240c44297801222b20d8c00903610a3e00488cc851300242c24287801218da140c009169109fe0048bbc84eb0024325424d80120932139c0091d11099e00485ce84670024119426380120bf212fc00905a90156004805484bb0024880424980121bf2123c0090dd5091600486e884870024124403b801200ea103c009040d090600484dc847f00243cf423d801244ba11bc009130908be00486088457002434b422580121a3a10ec0091aa1084e004876c8423002419e41d38012074a104c0091359080e0048da283f700242f541f9801210ca0fbc009270107d6004935483e3002499c41e7801217320f2c0091d2507860048e0883ab002464041d1801237c20e3c0090439071600492208387002468a41b780123b0a0dac0091cd106ce0048f2e835f00247ee41a980123f620c9c0091fdd05e60048f8482eb00247f4417380121c020b5c0090df5055e0048fec82a700247fa4151801238c20a6c0091ff505160049006827700247ed41398012389a09ac0091fe1049e0048e2c824b00247c4410580123e3a080c0091e2903f60048f8681f3002473340f780123762077c0091c5503660048e588197002470a40c5801239b205ec0091fed02de0048ffc8163002479b40af801238ca055c0091f210276004836d1691019e3268066812b0584016409182d20fc2041d0bf09da0c12040c0cd11c501fe2c58597072101f6058892e80cf0d9c0ea405f93ce2ac454085f10ca1017636f8ace80b70db41b287368007)) (q (ReplayFast.packedGroup 6 0x4594124804b16a614620a0c00302b624ec2aa8943069e169c09b893e81ab056c85f8d3080070a74041815b12762204019892f01aa24e41048941014234c40c38513075624d40a08003033a3f34436904f02b106760b180a10a3612d42b9868121b243fc5c081470a7a060c8b2871903d105064408573075624d405082091282146c25a821521b2050417f8929125a02fc997819c842b144c0ad8fcd10da1fdc0acc82511910356497815b127622042aa8509060607dc41b9129126a0854496892901421abc0ac802701aa19c43b38936860724bc0ad893b006625040c38d310da2056c440816301422c6c663887102621f5c45a894f017e2fc4494410183ba0402041c0831279076e15281748107167c557830303b606ac4be81a501050c0e2cf8aaf118e1cc418189cd0066139c4bc4303a736167a17ac2a50141020e24b803a80e701cc041405b80e6016a033c07300cd067e039819e85e301cc3a242ef80e61d0216ec0730f710b6e03984a8859f01cc3e741db80e6076a10ac07304290b360398bee859701cc5d742c980e61dba15ac07317850a46039856e850701cc164427d80e64c7213bc07304f909c60398a4084ab01cc39d424980e60e1a114c0730709084642280be83f307e4818420580e61cda100c07306a1078e38e82ca801712d4005907a838b01cc40b8b4b038a05748918a54838b01cc4b8881b104a251434080210b3d066e03988aa82eb01cc4e0415d80e629e20a9cd11014104ee0478074801f01cc007412f8e0e19c2085c41b00e9035e03980a10a2615342a7853d02e6042c34d87850d0207d40c280d70316063409786d702761c2c0de815315fe0c2c18c8a6a82a704a4252834f026e06ac36590a507261adc4ba413b80e6028428991dd10aa2d2c8c28ce917ae24c417f83e2825f01cc52d8a5d14aa155416686ad0a9a14f4385899f14b1035e03980a101ae01cc050854d0a9e14f40b9810b0f0a1a040978591062d04be03989c90aaa144c35689c52422477423e8855160e361c587410b837a0fe2050c0a1153e08a455881ad034a24fc07489ce81ab00cc3958f09085a1c9c1b340a18452084405040bb89023a72050c0bb0142273c23188fd0c522ac403980330452232c0d681ab209e24fc4bf84e7060902864e780a1156e035408540a1956e273c0858ab1025e0284549847d02761cac11488cb017a40bc2e8863f0c720e8c338413b9562042c0508a9308fa02ec1148a21157a298c1a58329027602f438d815281432ac411488cb035a06ac49f897f09ce0282097c229139e042c55880bb14422afc1ac898f15260574097870d14c5057646585590aaa2af40f18aa8825f21f440f8b4b04522ac405d8a21157e263c549812f090a24fc1e38ab10452232c1d58aa90a120b6a097c8cb189215dc55483ab05e9042e55880bb0452288403a80330902144455f8359021611cc29685211871042e3f887f5102e21ec96b852325c502ee03980bb14ea2ac40738af481ab01cc53a8ab1094a2bd205dcab117fa08a202ec0730c8e4d8484f912903ea492402e86b90a7207141ae8219060501f621391c700e901e60778e35061e388202fc10b015500ce039803300fa01d403c80bf017609c428b85f101aa1f3c5258349223e218402f87d70b76287206ac073006602ec03a80bf00f201f406a8a5106520bc42ac8351141e16ec0d687d5125a207c07492d7148d035601980bb04e202fc03a85f10a2e057488f885f103e07b40d680d5152a099c4a040d580e601d405d82710a2e02fc2f8911f10c21f5c42f881f00fa0d2419482f10ab20e6c2dd92d707d603a450c40bb80e602fc03c803300ea0ae452080990ab208142f8824904c102660398a70812f2acc3de8a4a80f301cc05f80bb00ea01f4019815d040a01e435d838101aa05d404d82ff254e026404b812f023208c20bac0d502ea3a9c01e8255038d05d603980d5017e0a4403a807d0066057410280790d760e04103806505060b948b492a7040209da06ac0bb0ee20ac40cd40bb80e60a4403a807d0066057410280790702027c5b58851233a035432f865b000208ec0928135035e02ec83e817508720e5c145429180ea09d4102407980f209d62f880be840b01cc1388a7480f301cc3e78511001e081415c827525a6206c3f4827b06160fdc05f807905fe25c213dc645209d09d60398249891a120449880e9061508161948205091a12044a080e9154108161c0904f0fee191c32f865b14460d2c807415d806601f42cf815d06522ae20f8c6c116f905761678033806605742cf405f81ce017a019c1f102ba00ca0f8c07302ba1b6403e829103e219b416e859f064e09d412441f180e61b9410286d90522057484d827b00ea145c11f81f1204646ac88f885f103e2a441d781ed154909ee36c81c50bfd09d613d8a4c82bb01cc372815d040b081453a415d906e1cac0fb820903e201d413a830d03260c7c15a8a49151a1abc243815c856b07dc39583af051622cc2de81ad056a0b14163893522d20bba186c275106e07dc395807d00ea04a41888487061a2bfc52483270d5e009c0aec5bd0d020572188c275106e07dc395807d051622cc52283270d5e009c2de87270d021a549088ae508f2199a186c72b061a0c9c5ca83d9004d0c36039883714820ebc0108681098217e442b911713bd) (q (ReplayFast.packedGroup 6 0x860108082863b04c452f8a2924360282183c2d314be0c1c0d5896f217e0c7a18cc23d062d0c1e52f80330ab20c1c00781ab034a25bc4df81630a3a051c0c180a1027602fc2f880e904c2120452d430794be06b418380e71422040616980bf19ee09a40804317a2ca039c12441f783ee020e04185990b3d0c4e10a82bd099d072e03a8dc905d1040e08181ca8243040c5c140fb820603ea001c12100050ace15980028117022c00140a98152000a09dc13b0005033606680028623128c0014293893a000a08dc11b0005047608e8002823f047c00140eb81d6000a073c0e700050386070800281c7038c00140e581ca000a074c0e90005036e06d80028187030c00140c98192000a042c08500050226044800281bf037c00140dd81ba000a056c259015906ce0de81b282a30544149430f86e6472216ec18b05b9057e0af80aa83c71c4c0f1407f80fe473204ec1bd01390a7e2b2829e861b19d41b142f98cf60be2182c5a10f6d0c0e2ab855e845f06f411742ef87be0f2a03ac41f00e90bae20b807485d3106403a42e7892601d216cc49900e90b4620280748587101c03a42bd876e01d215cc3bb00e90ace25080748543102403a408b811601d214ec3fd00e90a3e1fd807484cf17ec03a424d877201d2123c5fd00e908de201807484530ffc03a421f881a01d2043c08700e902360468074842b146c03a420f87ae01d2103c3d500e907a600f835c83cf0bec17f8b7683c309340e340f98aca03e20eac36d02e501ae8d880570b923b040358b9e836f15cc35c8504822b09f43e3404b836e012c08a824683870ba417341b78096172476091b100d6189a087c41b00ea06dc0e1810f1c35070e1f383ef1c3106de20d80751f4e38741f48f9e8367165c25c8374833b0a2c2458098830f12342448a8e806700cc559415b904a05668da80a082af1dac050403395720ae40d68003034a274413382b9034a27440d6800301d22a8454a815700662b044c780e71445055e15c81a513a2233c0d58981035a000c0748aa1152a11f42529261017a0064273800e828344940e9413782060a7209ac51f00e9024e049887517f5048e0e7803c817b3eac1cc80bc8233086401e41158082033496f41118a261434552410f9f3a0fb47d340678a56095484b80668213107403a410785de271207fc49f00e903e636c817281df032c09b812481a7149c102408f811e034c07e810901b1034e08a810701f1023e06580ef021e03da035c2c5173500de50b8487143900d61b38204803300d408c8035017e048c0ac8019006e3eb406691b1011d00fe50e89b9034a0b5201bc035017e056c01b8159003200fc10f81bd02460334061806b03ce023e08d80d080d712941894019807e00dc01a80bf02b2087c0ad81bd024619841159391019a023c00c802d077e01ac05080ff138e034c28f8def028e2472069c9c500ea079c0ea89c90a3a1622047cfad027a46c463e80a1104e0bfc07f92cb0ef205d411481e1139100fe05f803f007a023c0c38206811f046401a405984c226f201fc035019a02fc0ad81bd024600dc113803f0cc208ac07384e5014203fc08c89c501d6439c7d689c702820a3c4e481d500e900fe01a80cd017e056c0de8123007e046c27280d11f5a46c201fc037006a016405f8123023e023c0738075014203fc2f889c71396120409a403582460a740b18575007e011405f8003006e06f40529257017244e46b381690a3e127c06981110cb6489c201840d22de05b401a8719084208143f181c2822304d408b812481a7359c24f81bd017217b43328c1b1b3620f40db87a920bd02462f880a0807f02fc0018123006e00fc028804d0122058c14e4091916a01d403b80a10be2049c3308110807f000c01b829d014a034c01f866101e500fe01b80bf012200fc332890f08a201d40ab826f0585024610780908247067447140f381e6048a0cec11b037a02fc0ad8037033a20bc1b786650f2a00fc17582a8833b06740de849b105e03843bc8376833b067405f8795040d067605f803d0f2a061e579809a82b70af40278159840e026c579803c82af032c0bc811301fa127c330807507da04920a8c2e905a1053617f81de8283147c417413787da05e2003c007036e06ca091c0fd0226032a088c2d701e7045c08880ee81af081c05f40d582a2055c1f6814c81a3106c15080748153129403a403187a601d2013c0310161000e001815b1276048c001815b128624ec440892f069e035401380d7123e02a449a8557034a248c0b180a10a26034409b89390b4e11f42b18f63010624dc1f980f5077a0922054c0a90141035e696815a8153000c0ad80d5004e250c497893b1102144c0688ce9127221e4471829d104a477434090e305b20f0412e823d06da4594054840b04910356001815b128624bc1a7893b11020a7406a89390aaa035c2b2814100ea0284674813711c621dc24080830bf224dc07a80f320862f1411b80510ada153c1f9813d05b90506001815b1276035449c85090aaa0a744a186d7069e220405086ad19d204dc471887908f2425428f88250bda1b143408083047a097427c91650d620cec60d80c7107a203c15940d78006056c49d892f01aa24e42848555053a250c36b834f110224d447181410a3e028409b847908fa425404189370bda035c07a87ff188a) (ReplayFast.packedGroup 6 0xe410a82ea8087001c0668043056e01fc18f4043819e001c2c5800d04ba0a141778b9f04ba15042a380c7000e165c2c58083001a00f440881e70bba176c151919b21c5001e0068565003e001c12e81d5050a17242e0803d003b22740f34007801a007c003801d08b614cc2148191058e015c020401d8aca003402181e7003a10a40c48b9f08ad0076006804303ce033c06680070aca020c0fa801f03220b1c00e926f0cb1007605081f503be4d7c192800f008e41748319333003a0b941534047858e007c095832701a23bfc15b817d008d010e2df8833000f020c0038247234604b40f481150ce6033415b80550aca00340418135003e091c1b68281022a033c1cf8043017e0284115822703be024c6ee8af31b6d024e007813505d2083c2b6801916620c9c0ed4043922e08dc29f8456800f020c2b281f503be003400f804303ce0504067934d044a02fc12b825b001e001c0498327063e0b2421081748283020c00681408087159404181f5001a007c0f3812d032219642b8926f178a109c15c824d037e07a406381b30b66063c02180cc831f45a428c4043831e0074021412d801a159488a82bd2325045600680818102116a04ec09d03bd00360068681017e020c07f8311092a02845ba8a9b035a0c2a07cc1350a3a0bba006c16b001a03fc00a400d817e077c0b580f9001a0244050825506221254330811504de057418586ad221a37ec89a412b81322bfc0ae8555034634443b5817502620b548b48338822b04947d7829b1ef5028e674800e813b0c9c007402381f209540b5401581f20952006c565002a08cc18981d90046003400a80ff05ce19dc1408541047e0a1c2b286a7007216fc8268320804700540118135056e0aca011c1d90dda005407f809d004609f400688f0813b010400a81d90aca0274051845f057a4172051c09d014607642e3801501fe19dc2b2801f089210a4215835d040e095482e81b7253e133c0b882ba814715942a2800b08bd02760ec86ed002a03fc2258023022a4172011c0cf018e007c2a48543025a4b842b68283014500560ec8cb1002a07642b280230a8e150436e86d9061a08cc04e84cf010608bc01c81c2813b008c0ec906302564ccc36e86d9061a005400f85c5013a0b0435e8b7f0bc60c82011c02308a202065cf80408047020c140801503b21a0418884950cc2008c05080bf01222dd4692826f0615008e18881d90142008c82e804111e215d4152932302e9008e2b290ad099d00560ec8677002a1a9c28e8083056e0c4200ac1d9002a1bb427584e90b8e32c44788040802b13ac27486770aca0a1c12f830520c600740118015010216fc0e885c7053e00f406682230642095c153408185021a9c18784c701020a7a0ecc565003e002407c825d046605ac5bb828d0dba0054139832f048a075412a86610cbe0cfc0ec81c684e705ac07c8273065f03fc12a42738aca08cc71f801f00122ddc0958015003a09742a0800d048a075417782c1066209cc06681d9054f040c1084245802a00740b580f9048a198412a424583be09142e480bf04e6033408180770122049c72482a71bd1091612285ca83874ccc831801d07ba070a196c04f2629009604680870059005e0128017262a098a0a1c163026a0cb4873818302860ce2196c0ed011a021c98a802d0ef20102183c13b060d01760de805c865714e42a58172838305940e040e385ea272a06ecfad01c60374016405d8e560172183c2b3060d0c96241848d15350c8e10380748643198c04142fd943a077452542fb8cd6020a169c1bd00b648cc29483670ce6002410242ab934a000a14ec89d08ed0a4e149808284ef0ca400741e78cca020a0acc0ff0cc9055601882d923c90416018815480970bac0258074814705c40e040299c0e0282007ca5f0052003a037c66900de0baa007c00f14bd01960328102801f25bc051800e815b09ec44c40a3835a0bf2044c0630a0a040c14e4085a7be0102014c1ab05f9003e17e8159147e0bfc1698a1105fa28a405080bf04d200a452e8689010a003c3528104810b297c16982fd02b228fc04489bf010a299c35d816719f60e043b8883703160bec0f380e919e1021617e8159147e0284514802914ba1a240b38a5f0632028c5fa8a5908f2215c066845b0bf21a32014c2d305fa056451f80a11452297c45384b50a3a02244df857504ee0c8453382b5005200cc2b182ab0aea0b4c50882fd017e09a4042803d015a441a190d15907020aac0f0410b8152042a18ec0a901050c663568557164233740988316860f033400142d385a6039c4df4085823a0212169ca5f0113069417e408585fa02240428a29017e04ec0388a5f02fa02842f882d314b612045be87430fd6297442e90e30d024012169c42701d226fc1568033019a14ca044ca5f14b204ec2888557090e15dc40b87f105fa06944df80e908f6296a042c2fd114e297c0ac8a3f096e02140448b5301b600b2163c5c505dd0706107850482b3297c0d681c112de05640198a5f060e29742aa80a1034a1abc4df924123de058c098885f062e207c96b80e914b5056652f8b41058e297c0d289bf02c60b4c52c831703da206c4128159017d0c5e09a813b03050b4e52f81a5137e0b4c06681f7062e180c143831104a90b1e52f81ab12de297c25b830714ba0c7416982c70632)))) (q (q (ReplayFast.packedGroup 6 0x824041412f825e020a0ebc7b5010507560fa808283a308d404141c396d6020a0e0c725010506fe41b80828373463404141b7a6c2020a0d9cf51010506a68218082834737e404141918e56020a0c7c6610105062632f808282eb197404141738cb6020a0acc647010503fe322808281e318f404140818c86020a017c6670105008e035843101e205cc3728007052a049c01180ff0cc201dc0578e4d0102387a011c0f102e6049c0eb80f102e6049c003824b00d6004c15b81bd019e114c06381350452008c84b8053209600bc2ef93cb007a23d40ac86ed073e1412093c083000e0a54372806b086203fc03b80911c3a049c723808184de02042bd417380d603c40198083092a03fc048807708f203e41378e1f0cc2387201dc03b1f6a1b9c7dc40f18026033c0358137010603fc078810282cb004c067806b00c2040c0a0c0ff010503ee135826f05a9014e34d8006802702fc035813702ca00cc0a0801301fe0b7c398800f00a603ea0b8c19f035a0bf207dc7f7015633dc194819f1e3d004e009801b892a020a009c06b00ee04dc0b280330282021c23c8b47002633ec05085f101f206b450e814b1495004e03b80fb0036004c081817081f701dc02b80fb002205c60198205052e4f2c02041658282021c2b2845f04a6074a0b0c13700d5054607a8136828301ac0a08136811b023415b4141810e01ac5a381d3056e09648b2405f80be0312049c01301f5018e031810280d7024c03540f9861602640f892d4819b09dc019405584fe1c6c02a40a99f4a387c1f68fb080ab01540d7409580c2036c0b4802c811303a4039c2f502e901b609a813b05d101ae066803580d6116a017c5db0c01003604381e7017e021c095800b023202a400692bb214a01ec25a82a1051e00bc01a81bb06ba019c03681bb096a37745bf85730496077c151831f05ca19fc10e80730409019e1e2867b0ce60a6426482a921fe0c7a01ac28f0542002c08c8db711ea06f401e835d00b6085c0338505006a19cc760817280cf36dc28181710552070404a402f8152021c095800d214a12d403d92bb017e002c2cd85df04ce36dc47a825517e6019c029871526c60504760802f0551003605480bf010e04ac00581511066075c17785db0f4e12d4020800d019a092c1928077056e001407c817b01110546005803d042e06f405480bf010e04ac08c82a1043e0a3c0ac81510c020d740208667019a113422a805b056e0e7c0b08575026d05862828551006a19cc11e4151843e06f4005803d017e021c09585df02a1056625d84b9005a0d740f5815184ce23d412c80668153002c054414784ce020a068c32901a105060058259046104e67d6802c825b0d9c431412b8b82079a08ac6730d41042614c81510cf62dda06ec163056d034e0cd81ad1181030e46d932e81530144020408780163a0c020406b8016010202bc06101f5002e0058b9e807f0264240830a803b0b64041400b803a021c0058009236200742e4805700f601ac0dc80a100660b341528175035a04ec06e400b803a00248d885c900ae01ec10a806b01a6002c10f82d1014200cc05f81b91f5a1f441668165054a00fc016817504d206b406182aa8017034c00491b1003a051c2e4805700f60854035824b00160bfc99780bf014200cc16682a5007e05d44de8269035a077409d8f1f1996014c054807481a70074043c163001246c40a385c900ae01ec10a81b90306021c3bc80b904a2074a00ec2b700390346050803315fe0b6c1f040098012005400ec0570039024e1888082803b20bc0dc80e101b61dfa00ac2b7001306e40048093010e087c09d82c3002a15b42e4805701f2092c00581610112020c0f385e10b9206e4335805b0e2e081412e82ff0fc500560048093058600740dc845d0c0610ac01282b116b1002616280930012003c0dc80d102ca058c0b0856d002a00ec0b58033059e0ca40ba81a30566000a00ac01500a503462e4805701f21f42049c5c900ae03e406840098b92015c07c80d10126015c2e480f901fe002432d8108801303fc004809300ae007412585c9001606e40ac826701a6180c113839f05a63772069c24b0b92002c0dc85d50aa2074c214825304b2034c059c3a304b9002604980570b9203e40dc80b305de00240ac826700b5002602b80ff0d62089c2e480f903721c4c32d861302560c8c18680090a51024e02b801d0b9203e40dc811501660bbc07f80930cd60904095409380ae172433380ff01260bba095c54f00ae00742e480f90496002c0dc861303c6220c98586e316b243fc33c82ef01fe07042b686b0822b015c00e85c901f206e408a8667113a074c1cf87d0822b015c2e480f901a203fa084c0750a021f4200ec44f08aa15842b280830212154c0e9811525b6007208ac1d30066172402b82ef001e0eb40478329113a2bfc0ac85ed01420b2c6bb41098b92015c177830681a30bbc059d3cb266a3902049c2c521fd020641d833480ff02647ca8f9b091a121432d807d0615015609c83ed0351011e30680c0808704843308108807302cc0e9401f84a60a72006c0830b2e162c003801f101a00340f38ae5040900364068595000e0814040849b063e2dac0e34007822a003404180070aca031c021826703ce190c0238457057a00e45cf81fa808f001c00680830086081c133832b089a) (q (ReplayFast.packedGroup 6 0xee002803b008e2a2c54b88b30046014406d80e701c2285c1ac862d005221ec43e87f5103e0a440b1805b00c605fc18b84810d51018e002816302524b5c18e813b062e000c026802d027a0c7a02dc00502c622cc011800f00b605fc54682ff014207240ef405b862e3f0c0504051800a00ec0834047800a00ec07482f08077011c01185e90046011c01d80eb113e0a4c4178f9300a207b440b8b4b00b5014600280e501be00c409d813500da000c03a805102722b3202dc0290c52206c41280a10a261ab457e81e68077011c01d8023034a271a023c0e701d2016c01d88b71546011c05280e100c625dc0b18317009a05fc0168a99027a077c18c80a080c706ac0114047807628645518487008d016e01d855701d22864551800f00b6121c0ab405b80460c74001813b0f15011e2ab803f82ae003a01dc03f004606ac41780e7007500fe23e855719a20c7409d8003016a00fc2bb8513014100fe668847d0aae205c40c87f10fda45b482283cf075a01b2011c00501320224011830b00b60a2c2ab8047016a0284289927d102e20643f887ed208a0eb401f8cd100da0f3c8b6403f800a0224185828b01320284289927d1036209401f827105e60c7202dc82f000a0264145805b05260c74668830a80b7001404c828b00b63344074830a80b7001404c83010a2a0a2c01f827101d20c2c93e881b104a02840e2805b128a085416d405b800a0264074828b06021454185927d007e09c402d81c50065016e002803f04e21abc14580990aae011c05a830b0046109493e8ae92422205c40c85ed0fe21fb42228447075a1b9c00c806e80a7448c0074047800a02fc01f827105160264023831d03da056c40d4047800a022404c830b051600fc0018cd102760aa201fc0a100e6003c01f815d01ce0b5404c80050516155c3b580e9004500fe002807303360a2c3fb80e7209e06fc1c081db013218a40b9889d06060c2c0f081d3107a002c05d810a80470014011403b92d2263c4c14035806a0c9c19481df006607349e585bc806b02bc05581fd0161008e145847d0615006e1318288802705140c980470189004604b809880130ca401940058026001401a40078022024a002c013000e0bec004800500361c6c102401b80d604dc15b81bd019e1f6400480130476002c38191648013004c0f3800781060014019801300d6002400d800702c2014c2ba81170bb234d401d8917232a01840818022800f006c05f8005006601ac0078117021a001c194801901b1006e002801b040a00fc029c013005d00fe004818102f6004c03581370aea001400d82051b66489c48b80bf1f561c0c07d82650331006e035813700361fdc0b9904e8037002442c806b0026034c09b80bf003646544a7401b802601ac07d81711e31002605f80050066004c0358009040a05cc0b0803f0036003c029838301f62ea407e8f190652067a029c0130012003c01a801b000a08142b981bd02e602fc01985ed00d601e403b814703c604d402d812d0e5248cc27a84ff0636089c10c80c3075a0af4068809a8037006c007403f85fe0e0404f934e8037002405f80050066004c003803506520062004c0a1017e001401985ed002601ac004801b0d021b0c42a8b4b005e18a48ba803f02263eaa01fc0fb04de05640ae401b80d600140198013022607e2004c00500660a5c004813503c6051c621816102c615d4009801b05d2083c011c1e30026116c1428703004615841e183130a62029c09f84588047001482c86a50d422d642d2856c8037001415e81151bb900260b080bf0bda002470f4015834e25ea004c06b00ee001401980fb04de03d419280f8800f02640b0806b056e058c2ba800500261214246830b028e0414018813501ea01f410282b5113a03ec69a807f02be0be4282400580d6005400280fb017d00160098007037a00140f380f1010202cc1b6889d0245001600a8013006a02840fb80070aca06f403580050012089c15b8285035202fc85f9193016609bc0888823028e00fc04c8aff02ba003c1a385551979001600980070e5a092c2b2806b0232006c04085db028e07a400680bf00ee0c9422b82b7000a1514029401b837a001c0098064802b004c003872d049606f400a801b00460464031806581660d6c1b64063802601ac2ed814703d202fc03b8325056e001469080538302018a011c013000e1cb42b280228037004c003872d0aca006c011c00908ae4f2c195401b838e01ac0098035000e0054063856503f602fc15b805303ee1654214883308ae0ad410f82ff1752092488340158026079c0de800700d602fc00a81dd01e20204059836d050a073c091824d045a0c945c4401580d6004c01a80bf056e079c0fb81bd000e0bfc5ab801b021e0054422401b856e04dc0be80b905ba05a2009c06b0026033c05f8083004603ec0a0801b000e0244093806502ca063c78d82ff02e1059600980bf0036001c01180cf057e4f2c0b54127803601ac05f814100ee008c07d8127031e387a00dc06b017e050403b801b004603ec01981f102ca024470e41f1817e01dc07d84790bda063c07c8277015507ae0d68a1c81070adc035407f80fe020a02ec05d0105010e021808283d31e9c0414105820a020a037c06f010505560aa808283c7091c041410b8216020a0eed35f0105076e13d808283b3) (ReplayFast.packedGroup 6 0x11fc54d8015003202840188009000e2ad41ac804b0066363c0a64015803e000409a80148027001400f8013153600c400881b9000204dc2ba88c1001209b411c80071f56348410282b7026a058c025850503c6051c1e280bf03de0bf478c4013800a002400f8007156a0d645478013000100460028009003e001c55a8359151e000423c8011003a2a6c009c62d16e2138402340118142007c0038ab50a2e004455280a3000a002400f8007156a0d645478879104a021c00c851d23ba1a044c58b810066363c0ef40118022001400f8007156a2a3c004835904420ebc2ad8479118622fc000826d19d2086c014852d0daa1b4c31580130a1642cc4008b3d0885004e04386870d1220ac3e5833302f10046002801f151e000443c87e900250026004801f14390026000801f000e00241678011040a017c0004011800a04dc15b816301da4c54022804d01e6060c07a812102690026002801f000e2ad4000800f069e02848c288790fd204dc15b80ed001222740068a8f002e00440ef90bf02862a94009c865017d004600782b7026e0724552851d0ac6102c2674009800a00f419681d2800f028400280090006003c00c8163002200040098381037e02b482787f70bce00cc0c4800700ae4c54194808e802700140098009001e080400880010036076401081d502221a042a98023151e2a6c5258a1d154a15ac212913d04da12cc42a8aef0f5e0c5459d80be8047004400fc1ad0001006e0088001035a0044004800f00660ca452581011439004e0048003001e00640b180110ae6000407f8013026a00740188155003e14e42a2854d03aa213c282916500661c64194820303d5004e0088001035a00240008a4b0026287200cc2b70001004e0a580be8023000415b80050032004413880a10132144c14580010012067495788170f5e155c2b482d50ae6003c09a80130402007401880ff02aa007c2a28423017e4cbc0cf82431676335c18a4019802209c405080010012052416a4013800a004413880a10132144c14580010012067495786af102e1fc43d7830b22da138c0cf820105c10046002828b0002067400180a10132144c95788170fe206fc056830b22f618a48274009800204dc050805d006605641c1800903be027c0e187290d56003c92180108013000400480dd00250026002838301ea0024000801702b2153c0c6818b0e5213bc27f86b50d72003400d9315008a013c0268043023204240f385bf06b9004e1c181988013000c0d181c107064682001c13700030014011803b0002000c0048191014200cc16682ad0ab22714417851300e204ec0f68487017e206c2f887e9216e2ba2004c0050006000401d8023002602ac0048033105e0bc409d8303017e028413485f1059a0ab44dc8487036e0162009c023019a002600280010076008477f92df0081000e000803b0046003c001800906520c9c01981df004206f4393812f005e3bfc08f804080130024002803b00061fdc00080230276039c05580bf193609a401380b1063e3bfc0508037142e287450781ff0b7a0c0c1304003800a003c01d80e9000215cc011819100660ca400187150e3600641318041023a018406d81950092075c01c802d097615442b38009027626340bf851d00f60c22004c03b00060e041544003800a000496f800104c6010402480948003003c000831d000600ec01180130322002400c40138076000400981e3028e014405f8023006a23d2028c1bb00d207cc6cd871f06ca4d3a009c02300020c7401d81d1006609dc000810b0016035a000c0010026014402a8193031e00640014055800a0152028c005002600040288055810e170402d807a80a3008c1cc80550075004e000803b0046004c1cc805100ab018c7d24051800a021c005805b042201ec6cd812a802700040098179024a032c04383ef01f9004e011801304fe02dc057808707de02f2009c023072e000401d80a104ea07940d780870e36079a000c03b075a0144009806500aa09fc06a80010c1a03040358019036901ae1d6827f07da006407b406580260eb401d8023073202a4031c1910199004e01185ed00c6004c1cc8e1f07d202f40ba81b31f6e1834060811b1cc5004e03183ad055e05d4000811b0025018e011803b0322063c019800304ee0062028c023072a0e5c05582d7031e03ba01dc03b00a2038a02dc0c900050146002803b11822a3c55a802301d2036c07380e11536287421283590c5a00a443c887b0eca1fd43cb846b08de11ec23c84e309ae0144064802d02d2001407080db00762304016819700462ad40738a1d06b203a454d862d005221e43b2887b0f2e2a3c3fa847b084a11ac23c846f09c6135c02892df079e1ecc43b85f900b6018c16e8369154a156c26183ad0142042c2f68e0480c70014011803b01ce2ad450e835901d22a6c316802910f21ecc547887b0fea11ec212846f079e138c0cb80e101b6230401684bb0eca1e5c235847909ae01440ca92df00c601940e58135029d01960028575042a05b417480750bb6170400584c903620bb41af4063a2d209e42d582e31495016e25d8575156a04c418b82dd22d204cc13c8aa50b56085417b8a4a80a303a454d8ab501ce2874316835901c2036c460800300e204ec045897b017e02540168269049e05dc106813105ba084a023cedd0051))) (q (ReplayFast.packedGroup 4 0x1c01f815c80170024000800b02a20c2a005c001026e0014004828b001621ec43e87f5103e026493e800d89ae45b2005c0190012001c0068817002218a40054011800a05741458bd30dae003a006c0090132001c0ae819b1892003c57f9123086e09c2005c009000e0574005805304e1002e40c800d01da003c00287f100120a2c04c85570032002c09a800702ba066c36b916d079e119417482eb030a009496f87390109002e0008009026e03d4185800500120a2c66880988013000415b80050002002c0c38011001209b407e809d003e004c17f8a4a802702fc000800b0012052c050400b800a0044004801f000e2ad41ac8a8f0002004c23f8a9b0062005400b8a4b0016012c0198d0d017e21fc3eb82cf16c5002e002801f002e292c00c8015151e0004009847f153600c400881b90ae22304004826d0472001c0f18147017e0d740d082fd0972272c0b185050fc6002c00d831e8017001400f88c1151e0004009847f153600c400881b903c6051c1ae8015097215c400c80170342272c0b185050cf6001c3f182e90016019c9178298803702fc05085ed00e2245c1058b810f12044442e911e802f001400c8015003e2a3c000801308fe2a6c0188011037215c44608167002e078c0a383c5164a0d7200bc0050022007c54780010026) (q (ReplayFast.packedGroup 2 0x1c004815d00260c2c316828b00022dc4015809880070014004819b000610840b780130022002c00080990242023400c8437028604d40c18aff03be04c40a9401381420014003800902ba1ab4008800b003a0a2c04c81ed1036209489a80be80230014004819d0001002e0028009051602642ab800b05aa) (ReplayFast.packedGroup 1 0x280090516001c0ae80130616000413886b3002202642ab800f22460d8443d92770fea0032000c009000e000c16a82b5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36856 : (runProg 6 (evenMask 217) (s36856,get4 s36856 0) p36856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R Z7792 u118 118),(R u1 Z3 1)⟩,⟨Z999,(R (R (R Z5096 u14 14) u22 22) u78 78),Z999,Z999⟩,⟨Z1870,(R Z5786 u124 124),Z1870,Z1870⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6794 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z166,(R (R Z3978 u14 14) u78 78),Z166,Z166⟩,⟨Z1278,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1278,Z1278⟩,⟨Z2054,Z6204,Z2054,Z2054⟩,⟨Z2946,Z7191,Z2946,Z2946⟩⟩,⟨⟨(R u71 Z352 71),Z4466,(R u71 Z352 71),(R u71 Z352 71)⟩,⟨(R u92 Z1445 92),Z5256,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2239 107),Z6430,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3209 u118 118),(R Z7475 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4919 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1617,(R (R Z5428 u22 22) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2495 49),(R Z6614 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,(R (R Z7642 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7822 u64 64),(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1889,Z5986,Z1889,Z1889⟩,⟨(R (R Z2757 u22 22) u56 56),Z6833,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4140 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,(R (R Z5176 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2088,Z6314,Z2088,Z2088⟩,⟨(R Z2993 u124 124),Z7242,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4747 u56 56),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1490,(R Z5300 u124 124),Z1490,Z1490⟩,⟨(R u45 Z2299 45),(R Z6470 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,Z7513,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z785 16),Z5015,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1664 92),(R (R Z5490 u22 22) u56 56),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3553,(R (R Z7669 u88 88) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,(R (R Z5128 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1963,Z6024,Z1963,Z1963⟩,⟨Z2819,Z6871,Z2819,Z2819⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R Z4170 u14 14) u78 78) u112 112),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u92 Z1346 92),(R (R Z5192 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2176,(R Z6348 u64 64),Z2176,Z2176⟩,⟨(R Z3073 u64 64),(R Z7399 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z495,(R (R Z4766 u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5342 u84 84),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2320 109),Z6504,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,Z7552,Z3322,Z3322⟩⟩,⟨⟨Z883,(R (R Z5063 u14 14) u78 78),Z883,Z883⟩,⟨Z1774,Z5597,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z6688 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,(R Z7701 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1192,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),Z1192,Z1192⟩,⟨(R Z1995 u118 118),Z6076,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2883,(R Z6980 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u71 Z331 71),(R Z4307 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1385 u28 28),(R Z5230 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2222 43),(R Z6388 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),Z7438,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4899 u56 56),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,(R Z5391 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2360 109),(R Z6586 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3417,Z7607,Z3417,Z3417⟩⟩,⟨⟨Z957,(R (R (R Z5080 u14 14) u78 78) u84 84),Z957,Z957⟩,⟨Z1838,(R Z5650 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6749,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z7773,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7796 u64 64),(R u1 Z9 1)⟩,⟨Z1008,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1008,Z1008⟩,⟨Z1877,(R (R (R Z5863 u56 56) u112 112) u124 124),Z1877,Z1877⟩,⟨(R (R Z2680 u84 84) u124 124),Z6801,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z178,Z4082,Z178,Z178⟩,⟨Z1296,(R (R Z5164 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2062,(R Z6218 u118 118),Z2062,Z2062⟩,⟨Z2962,Z7200,Z2962,Z2962⟩⟩,⟨⟨Z366,(R Z4526 u93 93),Z366,Z366⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5265 u93 93) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3232 u64 64),(R Z7488 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4960 u22 22),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1621 u93 93),(R Z5437 u22 22),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2505 49),Z6622,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3512,(R Z7655 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R Z7832 u64 64),(R u65 Z31 65)⟩,⟨Z1129,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1129,Z1129⟩,⟨(R u109 Z1924 109),Z5998,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1327,Z1327⟩,⟨(R Z2097 u112 112),Z6322,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2998 u124 124),Z7259,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4754 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1523,(R Z5305 u112 112),Z1523,Z1523⟩,⟨(R u45 Z2307 45),(R (R Z6478 u88 88) u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3263,(R Z7521 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z795 16),(R Z5024 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5531,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,⟨Z3560,(R Z7676 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R (R Z5132 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1970,Z6036,Z1970,Z1970⟩,⟨Z2823,Z6876,Z2823,Z2823⟩⟩,⟨⟨Z285,(R (R (R Z4176 u14 14) u56 56) u78 78),Z285,Z285⟩,⟨Z1350,(R (R Z5203 u84 84) u112 112),Z1350,Z1350⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨(R (R Z3077 u28 28) u64 64),Z7406,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z505,(R Z4789 u84 84),Z505,Z505⟩,⟨Z1573,(R (R Z5348 u56 56) u84 84),Z1573,Z1573⟩,⟨(R u109 Z2324 109),(R Z6518 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7562 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z907,(R (R Z5067 u14 14) u78 78),Z907,Z907⟩,⟨Z1780,(R Z5614 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z6696 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3603,(R Z7708 u118 118),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1206,(R (R Z5148 u14 14) u78 78),Z1206,Z1206⟩,⟨(R Z2018 u7 7),Z6094,(R Z2018 u7 7),(R Z2018 u7 7)⟩,⟨(R Z2891 u88 88),Z7004,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u71 Z335 71),Z4370,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u92 Z1390 92),Z5235,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2226 107),Z6396,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3179 u64 64),Z7455,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4907 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1589,(R (R Z5404 u56 56) u84 84),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6594,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3462,Z7616,Z3462,Z3462⟩⟩,⟨⟨Z980,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),Z980,Z980⟩,⟨Z1850,Z5671,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6759,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,Z7777,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7806,(R u65 Z19 65)⟩,⟨(R Z1064 u22 22),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1881,Z5962,Z1881,Z1881⟩,⟨(R u49 Z2694 49),Z6810,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1305 u93 93),(R (R (R Z5168 u14 14) u56 56) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2075 u56 56),Z6228,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2972,(R Z7227 u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u16 Z370 16),Z4626,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1468,(R Z5274 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R Z6452 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3238,(R Z7500 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z724,Z4969,Z724,Z724⟩,⟨Z1625,(R (R Z5455 u22 22) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6630,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3522,(R (R Z7659 u64 64) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7842 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5120 u14 14) u78 78),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨(R Z2809 u56 56),Z6853,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4156 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1335 92),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2102,Z6332,Z2102,Z2102⟩,⟨(R u43 Z3015 43),Z7270,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z459,(R (R Z4758 u14 14) u78 78),Z459,Z459⟩,⟨(R Z1541 u22 22),(R Z5310 u124 124),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2311 45),(R Z6488 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3305,(R Z7535 u118 118),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5048 u112 112) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R Z5541 u93 93),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6666,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3574,(R (R Z7681 u64 64) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u7 7),(R (R Z5136 u14 14) u78 78),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1982,Z6052,Z1982,Z1982⟩,⟨Z2834,(R Z6905 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4183 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1358,(R Z5216 u22 22),Z1358,Z1358⟩,⟨Z2204,Z6372,Z2204,Z2204⟩,⟨(R u45 Z3115 45),(R Z7425 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z509,(R Z4823 u124 124),Z509,Z509⟩,⟨Z1577,(R (R Z5363 u84 84) u93 93),Z1577,Z1577⟩,⟨(R u109 Z2328 109),(R Z6532 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z7580,Z3359,Z3359⟩⟩,⟨⟨Z928,(R (R Z5071 u14 14) u78 78),Z928,Z928⟩,⟨(R u43 Z1789 43),Z5626,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2577 49),(R Z6706 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3615,(R Z7717 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u71 Z2032 71),Z6178,(R u71 Z2032 71),(R u71 Z2032 71)⟩,⟨(R u49 Z2908 49),(R Z7021 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u71 Z343 71),Z4415,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u92 Z1394 92),(R Z5242 u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2230 107),(R Z6404 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3191,Z7459,Z3191,Z3191⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4911 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1603,(R (R (R Z5412 u56 56) u84 84) u124 124),Z1603,Z1603⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6599 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3467,(R Z7628 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5088 u14 14) u22 22) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1858,(R (R Z5714 u93 93) u124 124),Z1858,Z1858⟩,⟨Z2648,(R Z6781 u88 88),Z2648,Z2648⟩,⟨Z3680,Z7782,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7816 u64 64),(R u65 Z23 65)⟩,⟨Z1072,(R (R Z5108 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z6822 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4132 u14 14) u22 22) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1313,(R (R Z5172 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨Z2989,(R Z7236 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u71 Z380 71),(R Z4713 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1477,Z5290,Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z6462 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3244,(R Z7506 u88 88),Z3244,Z3244⟩⟩,⟨⟨(R Z773 u80 80),(R Z5002 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1639 16),(R (R Z5476 u22 22) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2513 113),(R Z6638 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R Z7665 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7851 u64 64) u118 118),(R u1 Z40 1)⟩,⟨Z1148,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1148,Z1148⟩,⟨Z1955,(R Z6016 u118 118),Z1955,Z1955⟩,⟨Z2815,(R Z6862 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4164 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1342,(R (R (R Z5188 u14 14) u56 56) u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6340,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7281,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4762 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1558,(R (R Z5336 u56 56) u84 84),Z1558,Z1558⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u112 112),Z7541,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5059 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R Z5579 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6678,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R (R Z7687 u64 64) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨(R u71 Z1188 71),(R (R (R Z5140 u14 14) u78 78) u93 93),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1991,Z6068,Z1991,Z1991⟩,⟨Z2839,(R Z6973 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R Z299 u78 78),(R Z4210 u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1377,Z5223,Z1377,Z1377⟩,⟨(R u43 Z2213 43),Z6380,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3134 109),(R Z7432 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u43 Z519 43),Z4881,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1581,(R Z5373 u84 84),Z1581,Z1581⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3376,Z7599,Z3376,Z3376⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1827 107),(R (R Z5643 u56 56) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6722,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7769,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1254,(R (R Z5156 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2049,Z6190,Z2049,Z2049⟩,⟨(R u113 Z2930 113),(R Z7032 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u71 Z348 71),Z4438,(R u71 Z348 71),(R u71 Z348 71)⟩,⟨Z1399,(R Z5247 u93 93),Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z6418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3205 u118 118),Z7466,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4915 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1607,(R Z5418 u22 22),Z1607,Z1607⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R Z7635 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z992,(R (R (R Z5092 u14 14) u22 22) u78 78),Z992,Z992⟩,⟨Z1863,(R Z5775 u56 56),Z1863,Z1863⟩,⟨(R Z2654 u56 56),Z6788,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3694,(R Z7787 u118 118),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R (R Z7793 u64 64) u118 118),(R u1 Z4 1)⟩,⟨Z1001,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1001,Z1001⟩,⟨Z1873,(R Z5802 u112 112),Z1873,Z1873⟩,⟨(R Z2677 u84 84),Z6797,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z167,(R (R Z3980 u14 14) u78 78),Z167,Z167⟩,⟨Z1279,(R (R (R Z5161 u14 14) u56 56) u78 78),Z1279,Z1279⟩,⟨Z2056,Z6206,Z2056,Z2056⟩,⟨Z2958,Z7193,Z2958,Z2958⟩⟩,⟨⟨Z353,(R Z4502 u124 124),Z353,Z353⟩,⟨(R u92 Z1451 92),(R Z5258 u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2240 107),(R Z6434 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3210 u118 118),Z7477,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4920 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1618,(R (R Z5432 u22 22) u93 93),Z1618,Z1618⟩,⟨(R u49 Z2496 49),(R Z6616 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,(R Z7652 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7826 u64 64),(R u65 Z28 65)⟩,⟨(R Z1094 u93 93),(R (R Z5113 u14 14) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1890,Z5988,Z1890,Z1890⟩,⟨(R (R Z2758 u22 22) u56 56),Z6837,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4142 u14 14) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R (R Z5177 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2091,Z6316,Z2091,Z2091⟩,⟨(R Z2994 u124 124),Z7246,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4751 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z5301,Z1492,Z1492⟩,⟨(R u45 Z2300 45),(R Z6472 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3260,Z7514,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z786 16),(R Z5018 u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (R Z5503 u22 22) u56 56) u124 124),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3555,(R Z7671 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R (R Z5129 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1964,(R Z6026 u64 64),Z1964,Z1964⟩,⟨Z2820,Z6872,Z2820,Z2820⟩⟩,⟨⟨Z276,(R (R (R Z4171 u14 14) u78 78) u112 112),Z276,Z276⟩,⟨(R u92 Z1347 92),(R Z5194 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨(R (R Z3074 u28 28) u64 64),Z7402,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4767 u14 14) u78 78),Z499,Z499⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5343 u84 84),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2321 109),Z6506,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,Z7555,Z3324,Z3324⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z5064 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1775,(R (R Z5603 u93 93) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z6690 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3598,Z7703,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1193 71),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1996,Z6084,Z1996,Z1996⟩,⟨(R (R Z2888 u88 88) u118 118),(R (R Z6981 u64 64) u88 88),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4318 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1387 92),(R Z5232 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2223 43),Z6390,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3153 u93 93),Z7442,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4904 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1586,(R Z5396 u84 84),Z1586,Z1586⟩,⟨(R u109 Z2361 109),(R Z6588 u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3418,(R Z7608 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z958,(R (R (R Z5081 u14 14) u78 78) u84 84),Z958,Z958⟩,⟨Z1840,(R (R Z5658 u93 93) u112 112),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6753,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,Z7774,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R Z7799 u118 118),(R u1 Z12 1)⟩,⟨(R Z1014 u28 28),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1878,Z5899,Z1878,Z1878⟩,⟨Z2681,Z6804,Z2681,Z2681⟩⟩,⟨⟨Z180,Z4084,Z180,Z180⟩,⟨(R Z1301 u93 93),(R (R Z5165 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2064,(R Z6220 u118 118),Z2064,Z2064⟩,⟨Z2965,(R Z7201 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4542 u93 93) u124 124),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5266 u93 93),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u43 Z2244 43),(R Z6446 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),Z7490,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4961 u22 22) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1622 u93 93),(R Z5442 u22 22),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2506 113),Z6624,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R (R Z7656 u88 88) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7838 u118 118),(R u65 Z32 65)⟩,⟨Z1138,(R (R Z5117 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z1925 109),Z6000,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2805,Z6850,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4150 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u28 28),(R (R Z5181 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2099 u112 112),Z6326,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2999,(R Z7261 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4755 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1526,(R (R Z5307 u56 56) u124 124),Z1526,Z1526⟩,⟨(R u45 Z2308 45),(R (R Z6480 u88 88) u118 118),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3292,Z7531,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z796 16),(R Z5031 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5532 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6658 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3561,(R (R Z7677 u64 64) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1163,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨Z1973,Z6044,Z1973,Z1973⟩,⟨Z2828,(R Z6877 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z286,(R (R (R Z4178 u14 14) u78 78) u124 124),Z286,Z286⟩,⟨Z1351,(R (R Z5205 u84 84) u124 124),Z1351,Z1351⟩,⟨Z2201,Z6360,Z2201,Z2201⟩,⟨(R (R Z3078 u28 28) u64 64),Z7409,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4794 u84 84) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1574,(R Z5350 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2325 109),Z6522,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7567 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5068 u14 14) u78 78) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1781,Z5615,Z1781,Z1781⟩,⟨(R Z2574 u118 118),(R (R Z6698 u64 64) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3604,Z7710,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1207,(R (R Z5149 u14 14) u78 78),Z1207,Z1207⟩,⟨(R Z2020 u7 7),Z6096,(R Z2020 u7 7),(R Z2020 u7 7)⟩,⟨(R (R Z2892 u88 88) u118 118),(R Z7005 u118 118),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R u71 Z336 71),Z4372,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u92 Z1391 92),Z5239,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2227 107),(R Z6397 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3181 u64 64),Z7456,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4908 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1590,(R (R (R Z5408 u56 56) u84 84) u112 112),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6596,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,(R Z7617 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z981,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z981,Z981⟩,⟨Z1851,(R (R Z5698 u56 56) u112 112),Z1851,Z1851⟩,⟨Z2626,Z6762,Z2626,Z2626⟩,⟨Z3656,(R Z7778 u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7808 u118 118),(R u65 Z20 65)⟩,⟨(R Z1065 u22 22),(R (R Z5105 u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1882,Z5970,Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z6812,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z189,(R (R (R Z4127 u14 14) u78 78) u84 84),Z189,Z189⟩,⟨(R Z1306 u93 93),(R (R (R Z5169 u14 14) u78 78) u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2076,(R Z6230 u64 64),Z2076,Z2076⟩,⟨Z2978,(R Z7229 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z371 16),Z4628,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1471,Z5276,Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R Z6458 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3239,(R Z7501 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R Z750 u7 7),Z4977,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1627,(R (R Z5457 u22 22) u93 93),Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z6632,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3524,(R Z7660 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R Z7844 u118 118),(R u1 Z37 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5121 u14 14) u78 78),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1944,Z6010,Z1944,Z1944⟩,⟨(R Z2810 u56 56),(R Z6855 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4158 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1336 92),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6334 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7271 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z475,(R (R Z4759 u14 14) u78 78),Z475,Z475⟩,⟨(R (R Z1544 u14 14) u22 22),Z5312,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u45 Z2312 45),(R (R Z6489 u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7536,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5053 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5546 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z6670 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,(R (R Z7683 u88 88) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1185,(R (R Z5137 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1984,(R Z6056 u88 88),Z1984,Z1984⟩,⟨Z2836,(R Z6916 u64 64),Z2836,Z2836⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4184 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,(R (R Z5217 u22 22) u112 112),Z1360,Z1360⟩,⟨Z2205,Z6374,Z2205,Z2205⟩,⟨(R u45 Z3117 45),(R Z7426 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4834 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1578,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1578,Z1578⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3372,(R Z7584 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5072 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5627 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R Z6708 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3616,Z7721,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (R Z5153 u14 14) u56 56) u78 78),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u71 Z2038 71),Z6182,(R u71 Z2038 71),(R u71 Z2038 71)⟩,⟨(R u113 Z2921 113),Z7025,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u71 Z344 71),Z4416,(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R u92 Z1395 92),(R Z5243 u56 56),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2232 107),Z6406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3197,(R Z7460 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z565,(R (R Z4912 u14 14) u78 78),Z565,Z565⟩,⟨Z1604,(R (R Z5413 u56 56) u84 84),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6600 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3472,(R (R Z7629 u64 64) u118 118),Z3472,Z3472⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1859,(R Z5716 u93 93),Z1859,Z1859⟩,⟨(R Z2650 u56 56),Z6782,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3683,(R Z7783 u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7819 u118 118),(R u65 Z24 65)⟩,⟨(R Z1089 u93 93),(R (R Z5109 u14 14) u78 78),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1886,Z5978,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z6823 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4134 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1314,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2082,Z6300,Z2082,Z2082⟩,⟨Z2990,(R (R Z7237 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u71 Z383 71),(R Z4715 u56 56),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1487,(R Z5295 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2270 107),(R Z6464 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,(R Z7507 u88 88),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z782 16),Z5012,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5477 u22 22) u56 56),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6640 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,(R (R Z7666 u64 64) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,(R (R Z5125 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1956,Z6018,Z1956,Z1956⟩,⟨Z2816,Z6863,Z2816,Z2816⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4166 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,(R (R (R Z5189 u14 14) u56 56) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6342,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7282 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z485 u14 14),(R (R (R Z4763 u14 14) u78 78) u112 112),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1560,(R (R Z5337 u84 84) u124 124),Z1560,Z1560⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u112 112) u124 124),Z7543,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5060 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z5584 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z7697,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1189,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1189,Z1189⟩,⟨(R Z1992 u118 118),Z6070,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2871,(R Z6974 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u71 Z328 71),Z4246,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1381 u28 28),(R Z5224 u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2214 43),Z6382,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3137 109),(R (R Z7433 u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4894 u56 56) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,(R (R Z5378 u56 56) u84 84),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3378,Z7600,Z3378,Z3378⟩⟩,⟨⟨Z934,(R (R (R Z5076 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨(R u107 Z1830 107),(R (R Z5644 u112 112) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),Z6723,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,Z7770,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z3884,Z162,Z162⟩,⟨Z1255,(R (R Z5157 u14 14) u78 78),Z1255,Z1255⟩,⟨Z2050,Z6198,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R (R Z7033 u64 64) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u71 Z349 71),Z4442,(R u71 Z349 71),(R u71 Z349 71)⟩,⟨Z1412,(R Z5253 u112 112),Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z6420,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3206 u118 118),(R Z7467 u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1608,(R Z5419 u22 22),Z1608,Z1608⟩,⟨(R u49 Z2491 49),Z6608,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,(R Z7638 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z993,(R (R (R Z5093 u14 14) u22 22) u78 78),Z993,Z993⟩,⟨Z1866,(R Z5776 u124 124),Z1866,Z1866⟩,⟨Z2660,Z6791,Z2660,Z2660⟩,⟨Z3707,Z7788,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7794,(R u1 Z5 1)⟩,⟨Z1002,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z1002,Z1002⟩,⟨Z1875,(R Z5838 u112 112),Z1875,Z1875⟩,⟨(R (R Z2678 u84 84) u124 124),Z6798,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z172,(R (R Z4050 u14 14) u78 78),Z172,Z172⟩,⟨Z1280,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1280,Z1280⟩,⟨Z2058,Z6210,Z2058,Z2058⟩,⟨Z2959,Z7194,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z364 16),Z4506,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5260 u93 93),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4955 u22 22) u93 93),Z618,Z618⟩,⟨(R Z1619 u93 93),(R Z5434 u22 22),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2499 49),Z6618,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3501,(R Z7653 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R (R Z7829 u64 64) u118 118),(R u65 Z29 65)⟩,⟨Z1126,(R (R Z5114 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u45 Z1892 45),Z5994,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2759 u22 22),(R Z6838 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4144 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1325,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2094,Z6318,Z2094,Z2094⟩,⟨(R Z2995 u124 124),(R Z7247 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,(R (R Z5303 u56 56) u112 112),Z1519,Z1519⟩,⟨(R u45 Z2301 45),(R Z6474 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3261,Z7516,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z787 16),Z5019,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5504 u22 22) u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6650 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3557,(R (R Z7672 u64 64) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1157,(R (R Z5130 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1965,(R Z6028 u64 64),Z1965,Z1965⟩,⟨Z2821,(R Z6873 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z277,(R (R (R Z4172 u14 14) u78 78) u112 112),Z277,Z277⟩,⟨(R u92 Z1348 92),(R (R Z5197 u84 84) u93 93),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2178,Z6352,Z2178,Z2178⟩,⟨(R (R Z3075 u28 28) u64 64),Z7403,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z500,(R Z4781 u124 124),Z500,Z500⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5346 u84 84),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),Z6510,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z7556 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z5065 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1778,Z5608,Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z6692 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3601,(R Z7704 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1194 71),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2008,(R Z6086 u118 118),Z2008,Z2008⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z6991 u64 64),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4326 u22 22) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 Z1388 92),Z5233,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2224 43),Z6392,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3158,(R Z7443 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1587,(R (R Z5399 u56 56) u84 84),Z1587,Z1587⟩,⟨(R u109 Z2363 109),Z6590,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,(R Z7611 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z959,(R (R (R Z5082 u14 14) u78 78) u84 84),Z959,Z959⟩,⟨Z1844,(R Z5661 u93 93),Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z6755,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3652,(R Z7775 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R Z7802 u64 64),(R u1 Z14 1)⟩,⟨Z1042,(R (R Z5102 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1879,Z5903,Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z6805 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z182,(R (R Z4122 u14 14) u78 78),Z182,Z182⟩,⟨(R Z1302 u93 93),(R (R Z5166 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2067,Z6222,Z2067,Z2067⟩,⟨Z2968,Z7206,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z368 16),(R Z4546 u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R Z5267 u93 93),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u43 Z2245 43),(R Z6448 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3235 u64 64),Z7493,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4963 u22 22) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1623,(R (R Z5443 u22 22) u93 93),Z1623,Z1623⟩,⟨(R u113 Z2507 113),(R Z6626 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,(R Z7657 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R Z7839 u64 64) u118 118),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1930 109),Z6002,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2807,Z6851,Z2807,Z2807⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4152 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1333 u28 28),(R (R Z5182 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2100 u112 112),Z6328,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u43 Z3005 43),Z7263,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4756 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1532,(R Z5308 u56 56),Z1532,Z1532⟩,⟨(R u45 Z2309 45),(R Z6484 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3294,Z7533,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z797 16),(R Z5042 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1731,(R (R Z5539 u93 93) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6662,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R (R Z7678 u88 88) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1166,(R (R (R Z5134 u14 14) u56 56) u78 78),Z1166,Z1166⟩,⟨Z1976,Z6048,Z1976,Z1976⟩,⟨Z2831,(R (R Z6880 u64 64) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z289,(R (R (R Z4180 u14 14) u78 78) u124 124),Z289,Z289⟩,⟨Z1352,(R Z5206 u84 84),Z1352,Z1352⟩,⟨Z2202,Z6366,Z2202,Z2202⟩,⟨Z3105,(R Z7410 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4796 u84 84) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,(R (R Z5358 u84 84) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z6526,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R Z7569 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z926,(R (R (R Z5069 u14 14) u56 56) u78 78),Z926,Z926⟩,⟨Z1782,(R Z5621 u56 56),Z1782,Z1782⟩,⟨Z2575,(R (R Z6700 u64 64) u118 118),Z2575,Z2575⟩,⟨Z3613,(R Z7711 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,(R (R Z5150 u14 14) u78 78),Z1209,Z1209⟩,⟨(R Z2021 u7 7),(R Z6098 u64 64),(R Z2021 u7 7),(R Z2021 u7 7)⟩,⟨Z2893,(R Z7008 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u71 Z340 71),(R Z4410 u124 124),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u92 Z1392 92),Z5240,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2228 107),(R Z6400 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3185,(R Z7457 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4909 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R (R Z5410 u84 84) u112 112),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6597 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,(R Z7619 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1853,(R Z5701 u112 112),Z1853,Z1853⟩,⟨Z2628,(R Z6763 u64 64),Z2628,Z2628⟩,⟨Z3672,Z7779,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7811 u64 64),(R u65 Z21 65)⟩,⟨(R Z1067 u22 22),(R (R Z5106 u14 14) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1883,Z5972,Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z6820 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,(R (R Z5170 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2078,Z6294,Z2078,Z2078⟩,⟨Z2979,(R Z7230 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z372,(R Z4638 u124 124),Z372,Z372⟩,⟨Z1472,(R Z5288 u56 56),Z1472,Z1472⟩,⟨(R u43 Z2249 43),(R Z6460 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3241,(R Z7503 u88 88),Z3241,Z3241⟩⟩,⟨⟨(R u71 Z764 71),Z4992,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u16 Z1628 16),(R (R Z5458 u22 22) u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2511 113),Z6634,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,(R Z7661 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R (R Z7845 u64 64) u118 118),(R u1 Z38 1)⟩,⟨(R Z1146 u118 118),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1949,Z6012,Z1949,Z1949⟩,⟨(R Z2811 u56 56),Z6857,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4160 u14 14) u78 78),Z247,Z247⟩,⟨(R u92 Z1337 92),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6336 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7277 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z479,(R (R Z4760 u14 14) u78 78),Z479,Z479⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z5319 u22 22) u84 84),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u109 Z2313 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3312 u124 124),Z7537,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5550,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z6674 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,(R (R (R Z7684 u64 64) u88 88) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1186 71),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1987,Z6058,Z1987,Z1987⟩,⟨Z2837,Z6965,Z2837,Z2837⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4186 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1371,(R (R Z5219 u22 22) u124 124),Z1371,Z1371⟩,⟨Z2206,Z6376,Z2206,Z2206⟩,⟨(R u45 Z3119 45),(R Z7428 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4865 u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1579,(R (R (R Z5369 u56 56) u84 84) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2330 45),Z6572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R Z7587 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5638 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6712 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R Z7722 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R Z1226 u56 56),(R (R (R Z5154 u14 14) u78 78) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u71 Z2041 71),(R Z6186 u88 88),(R u71 Z2041 71),(R u71 Z2041 71)⟩,⟨(R u113 Z2924 113),(R Z7026 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u71 Z346 71),Z4422,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1397,(R Z5244 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6414,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3200,Z7462,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4913 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1605,(R (R Z5414 u56 56) u84 84),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6602,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3488,(R Z7632 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z988,(R (R (R Z5090 u14 14) u22 22) u78 78),Z988,Z988⟩,⟨Z1861,(R (R Z5738 u93 93) u112 112),Z1861,Z1861⟩,⟨(R Z2651 u56 56),Z6784,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3684,Z7784,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7820,(R u65 Z25 65)⟩,⟨(R Z1090 u93 93),(R (R (R Z5110 u14 14) u78 78) u112 112),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1887,Z5980,Z1887,Z1887⟩,⟨(R Z2731 u118 118),(R Z6824 u88 88),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z194,(R (R Z4136 u14 14) u78 78),Z194,Z194⟩,⟨Z1315,(R (R (R Z5174 u14 14) u56 56) u78 78),Z1315,Z1315⟩,⟨Z2085,(R Z6304 u88 88),Z2085,Z2085⟩,⟨Z2991,Z7239,Z2991,Z2991⟩⟩,⟨⟨(R u71 Z386 71),(R Z4716 u56 56),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1488,Z5296,Z1488,Z1488⟩,⟨(R u107 Z2272 107),(R Z6466 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3252,(R Z7510 u88 88),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z783 16),Z5013,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1652 92),(R Z5482 u22 22),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2515 113),Z6642,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7667 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1150,(R (R Z5126 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1959,Z6020,Z1959,Z1959⟩,⟨Z2817,Z6869,Z2817,Z2817⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4168 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u92 Z1344 92),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2155,Z6344,Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R (R Z7289 u64 64) u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z488,(R (R (R Z4764 u14 14) u56 56) u78 78),Z488,Z488⟩,⟨Z1563,(R Z5338 u84 84),Z1563,Z1563⟩,⟨(R u109 Z2317 109),Z6501,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7545 u64 64),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5061 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R Z5587 u93 93),Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3593,Z7699,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u71 Z1190 71),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R Z1993 u118 118),Z6072,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2872,(R Z6975 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z329 71),(R Z4274 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1382 u28 28),Z5225,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2216 43),Z6384,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3139 109),Z7435,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4895 u112 112) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1583,(R Z5381 u84 84),Z1583,Z1583⟩,⟨(R u45 Z2335 45),Z6582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3380,(R Z7601 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z941,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),Z941,Z941⟩,⟨Z1833,(R Z5645 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6725,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3635,Z7771,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨Z1275,(R (R Z5158 u14 14) u78 78),Z1275,Z1275⟩,⟨Z2051,Z6200,Z2051,Z2051⟩,⟨(R u113 Z2937 113),(R Z7036 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u71 Z350 71),(R Z4458 u124 124),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨(R u92 Z1440 92),(R Z5254 u56 56),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3207,Z7468,Z3207,Z3207⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4917 u14 14) u56 56) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1615,(R (R Z5420 u22 22) u93 93),Z1615,Z1615⟩,⟨(R u49 Z2492 49),Z6610,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3495,(R (R Z7639 u88 88) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z995,(R (R (R Z5094 u14 14) u22 22) u78 78),Z995,Z995⟩,⟨Z1867,Z5777,Z1867,Z1867⟩,⟨Z2666,(R Z6792 u64 64),Z2666,Z2666⟩,⟨Z3708,(R Z7790 u64 64),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7795 u64 64),(R u1 Z8 1)⟩,⟨Z1005,(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),Z1005,Z1005⟩,⟨Z1876,(R (R Z5854 u112 112) u124 124),Z1876,Z1876⟩,⟨(R (R Z2679 u84 84) u124 124),Z6800,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z176,(R (R Z4052 u14 14) u78 78),Z176,Z176⟩,⟨Z1283,(R (R Z5163 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2060,Z6214,Z2060,Z2060⟩,⟨Z2960,Z7196,Z2960,Z2960⟩⟩,⟨⟨Z365,(R Z4522 u93 93),Z365,Z365⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5261 u93 93),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨Z3229,(R Z7482 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u45 Z634 45),(R Z4957 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1620 u93 93),(R Z5435 u22 22),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2502 49),Z6620,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3506,(R Z7654 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,Z7830,(R u65 Z30 65)⟩,⟨Z1127,(R (R Z5115 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u109 Z1918 109),Z5996,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2760 u22 22) u56 56),Z6848,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1326,(R (R (R Z5179 u14 14) u56 56) u78 78),Z1326,Z1326⟩,⟨(R Z2096 u112 112),Z6320,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2996 u124 124),Z7257,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1520,(R (R Z5304 u112 112) u124 124),Z1520,Z1520⟩,⟨(R u45 Z2306 45),(R Z6476 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3262,(R Z7518 u118 118),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z794 16),Z5020,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5521 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6654,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3559,(R Z7673 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1159,(R (R Z5131 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1967,Z6034,Z1967,Z1967⟩,⟨Z2822,(R Z6874 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z283,(R (R (R Z4174 u14 14) u56 56) u78 78),Z283,Z283⟩,⟨(R u92 Z1349 92),(R Z5198 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2195,(R Z6356 u88 88),Z2195,Z2195⟩,⟨(R Z3076 u28 28),Z7405,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z501,(R Z4785 u84 84),Z501,Z501⟩,⟨Z1572,(R (R Z5347 u84 84) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z6514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z7560 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z5066 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1779,Z5611,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z6694 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3602,Z7706,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5147 u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2017,Z6092,Z2017,Z2017⟩,⟨(R (R Z2890 u88 88) u118 118),Z7003,(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R u71 Z334 71),(R (R Z4350 u22 22) u112 112),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u92 Z1389 92),Z5234,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2225 43),Z6394,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3176,Z7453,Z3176,Z3176⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1588,(R Z5402 u84 84),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),Z6592,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3460,Z7612,Z3460,Z3460⟩⟩,⟨⟨Z960,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z960,Z960⟩,⟨Z1849,(R Z5662 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6758,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3653,Z7776,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7803,(R u1 Z18 1)⟩,⟨(R Z1063 u22 22),(R (R Z5103 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1880,Z5956,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z6806 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z185,(R (R Z4124 u14 14) u78 78),Z185,Z185⟩,⟨Z1304,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1304,Z1304⟩,⟨(R Z2074 u56 56),Z6226,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2971,(R Z7226 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z369,Z4562,Z369,Z369⟩,⟨Z1467,Z5270,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R Z6450 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),Z7496,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4968 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1624 u93 93),(R Z5453 u22 22),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2508 113),(R Z6628 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3521,(R Z7658 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3795,(R Z7841 u64 64),Z35⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z5119 u14 14) u78 78),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨(R Z2808 u56 56),(R Z6852 u118 118),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4154 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1334 92),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2101 u112 112),Z6330,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u43 Z3009 43),(R Z7264 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z455,(R (R (R Z4757 u14 14) u78 78) u93 93),Z455,Z455⟩,⟨(R (R Z1540 u14 14) u22 22),(R Z5309 u56 56),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u45 Z2310 45),(R Z6486 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3299,Z7534,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z5044 u124 124),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1742,(R Z5540 u93 93),Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R Z7680 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u7 7),(R (R (R Z5135 u14 14) u78 78) u124 124),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1980,Z6050,Z1980,Z1980⟩,⟨Z2833,(R Z6883 u64 64),Z2833,Z2833⟩⟩,⟨⟨Z292,(R (R Z4182 u14 14) u78 78),Z292,Z292⟩,⟨Z1353,(R Z5207 u84 84),Z1353,Z1353⟩,⟨Z2203,Z6368,Z2203,Z2203⟩,⟨(R u45 Z3108 45),(R Z7423 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4798 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1576,(R Z5362 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R Z6530 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3357,(R (R Z7577 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z927,(R (R (R Z5070 u14 14) u78 78) u124 124),Z927,Z927⟩,⟨Z1784,Z5623,Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6702,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,(R Z7714 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1218,(R (R Z5151 u14 14) u78 78),Z1218,Z1218⟩,⟨(R Z2022 u7 7),Z6174,(R Z2022 u7 7),(R Z2022 u7 7)⟩,⟨(R u49 Z2902 49),Z7020,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u71 Z341 71),Z4414,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R u92 Z1393 92),Z5241,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2229 107),(R Z6402 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3188,Z7458,Z3188,Z3188⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1592,(R (R Z5411 u84 84) u112 112),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6598 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,(R Z7622 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1856,Z5707,Z1856,Z1856⟩,⟨Z2637,Z6779,Z2637,Z2637⟩,⟨Z3675,(R Z7781 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7813 u118 118),(R u65 Z22 65)⟩,⟨Z1071,(R (R Z5107 u14 14) u78 78),Z1071,Z1071⟩,⟨Z1884,Z5974,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z6821 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4130 u14 14) u22 22) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1312,(R (R Z5171 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2079,Z6296,Z2079,Z2079⟩,⟨Z2982,(R (R Z7234 u88 88) u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z373 16),(R Z4662 u124 124),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1473,(R Z5289 u124 124),Z1473,Z1473⟩,⟨(R u43 Z2250 43),(R Z6461 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3242,(R Z7504 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u71 Z767 71),Z5001,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R u16 Z1633 16),(R (R Z5463 u22 22) u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),Z6636,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R Z7662 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R Z7849 u118 118),(R u1 Z39 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R (R Z5123 u14 14) u56 56) u78 78),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1953,(R Z6014 u118 118),Z1953,Z1953⟩,⟨(R Z2812 u56 56),(R Z6859 u118 118),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4162 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1340,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u124 124),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6338,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7279 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4761 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1556,(R (R Z5329 u84 84) u93 93),Z1556,Z1556⟩,⟨(R u109 Z2314 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z7538 u64 64),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R (R Z5577 u56 56) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z6676 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3579,(R (R Z7686 u64 64) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1187,Z1187⟩,⟨(R Z1990 u118 118),Z6066,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2838,Z6969,Z2838,Z2838⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4188 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1372,(R Z5221 u22 22),Z1372,Z1372⟩,⟨(R u43 Z2212 43),Z6377,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),(R Z7429 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z512,(R Z4880 u124 124),Z512,Z512⟩,⟨Z1580,(R (R Z5372 u84 84) u93 93),Z1580,Z1580⟩,⟨(R u45 Z2331 45),Z6574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,Z7597,Z3375,Z3375⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5074 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1819 107),Z5641,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6719 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3619,(R Z7732 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5155 u14 14) u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2043,(R Z6188 u88 88),Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z7029,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u71 Z347 71),(R Z4426 u93 93),(R u71 Z347 71),(R u71 Z347 71)⟩,⟨Z1398,Z5245,Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z6416,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3203,Z7463,Z3203,Z3203⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4914 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1606,(R (R Z5415 u84 84) u124 124),Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z6604,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3489,(R Z7634 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z990,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z990,Z990⟩,⟨Z1862,(R Z5752 u93 93),Z1862,Z1862⟩,⟨(R Z2653 u56 56),Z6787,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3688,(R Z7786 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7821,(R u65 Z26 65)⟩,⟨Z1091,(R (R (R Z5111 u14 14) u56 56) u78 78),Z1091,Z1091⟩,⟨Z1888,(R Z5984 u88 88),Z1888,Z1888⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z6828 u64 64) u88 88),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4138 u14 14) u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1316,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1316,Z1316⟩,⟨Z2087,Z6306,Z2087,Z2087⟩,⟨Z2992,Z7240,Z2992,Z2992⟩⟩,⟨⟨Z392,(R (R Z4733 u14 14) u78 78),Z392,Z392⟩,⟨Z1489,(R Z5299 u56 56),Z1489,Z1489⟩,⟨(R u107 Z2277 107),(R Z6468 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3255,(R (R Z7511 u64 64) u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z784 16),Z5014,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u92 Z1658 92),(R (R Z5484 u22 22) u56 56),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3551,(R Z7668 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1152,Z1152⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨Z2818,(R Z6870 u118 118),Z2818,Z2818⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4169 u14 14) u78 78) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u92 Z1345 92),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2175,(R Z6346 u64 64),Z2175,Z2175⟩,⟨(R Z3047 u124 124),(R Z7292 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z489,(R (R (R Z4765 u14 14) u78 78) u124 124),Z489,Z489⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5339 u84 84),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2319 109),Z6502,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7551 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R Z5593 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z6686 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z7700,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u71 Z1191 71),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R Z1994 u118 118),Z6074,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2874,(R Z6976 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4302 u84 84) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1383 u28 28),Z5228,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2219 43),(R Z6386 u118 118),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u109 Z3143 109),Z7436,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4898 u56 56) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R (R Z5385 u84 84) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3415,(R Z7604 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z954,(R (R (R Z5078 u14 14) u78 78) u84 84),Z954,Z954⟩,⟨Z1837,(R (R Z5647 u56 56) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6730 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3637,(R Z7772 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z165,Z3886,Z165,Z165⟩,⟨Z1276,(R (R Z5159 u14 14) u78 78),Z1276,Z1276⟩,⟨Z2053,Z6202,Z2053,Z2053⟩,⟨Z2942,(R Z7190 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u71 Z351 71),(R Z4460 u124 124),(R u71 Z351 71),(R u71 Z351 71)⟩,⟨(R u92 Z1442 92),(R Z5255 u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3208 u118 118),Z7474,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1616,(R (R Z5426 u22 22) u112 112),Z1616,Z1616⟩,⟨(R u49 Z2493 49),Z6612,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,(R Z7641 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z996,(R (R (R Z5095 u14 14) u22 22) u78 78),Z996,Z996⟩,⟨Z1869,(R (R Z5780 u112 112) u124 124),Z1869,Z1869⟩,⟨(R Z2675 u124 124),Z6793,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3710,(R Z7791 u118 118),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36856 ok36856)
