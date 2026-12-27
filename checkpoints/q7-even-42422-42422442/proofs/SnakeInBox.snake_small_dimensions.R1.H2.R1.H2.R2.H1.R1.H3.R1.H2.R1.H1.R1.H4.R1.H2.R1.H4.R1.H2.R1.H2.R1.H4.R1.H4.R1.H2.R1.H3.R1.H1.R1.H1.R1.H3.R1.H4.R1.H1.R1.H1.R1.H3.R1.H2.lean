import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s28836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 16107044892) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 6567788562548890320904) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 6936804531906789441586) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605869320014209028) (lf 954870334929666092) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125925) (lf 1008898681950699560) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 8707664920497642422284) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 130855037943876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 8264898028930557345808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204069) (lf 139651802185806) (lf 7852204069) (lf 7852204069)) (node (lf 1810635) (lf 8707601874500905631764) (lf 1810635) (lf 1810635)) (lf 2056427)) (node (node (lf 10268876937) (lf 900803493190172696) (lf 10268876937) (lf 10268876937)) (node (lf 16980091053) (lf 1044957720103157796) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 7010609514903689986084) (lf 7852564549) (lf 7852564549)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 1135039055815114780) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967695) (lf 9002839845076273135624) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 9003056040948131495986) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379382255801213173892) (lf 138551552344128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 909355) (lf 139649520484396) (lf 909355) (lf 909355)) (node (lf 1777875) (lf 103363488743436) (lf 1777875) (lf 1777875)) (lf 9298276040563618513108)) (node (node (lf 14026940559) (lf 109960827043856) (lf 14026940559) (lf 14026940559)) (node (lf 466985) (lf 9298239993616737894484) (lf 466985) (lf 466985)) (node (lf 6510321693) (lf 7674647256766074994708) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)) (node (node (lf 10671579275) (lf 9298086838244058185752) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047702584) (lf 14161428530) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 93469628776486) (lf 7449927751) (lf 7449927751)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 107212584484888) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 927828389891932190) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 7674485122781442850828) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 9002947957855609290808) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 925737) (lf 15033172032) (lf 925737) (lf 925737)) (node (lf 6510288981) (lf 6789068429939049660430) (lf 6510288981) (lf 6510288981)) (lf 1144050661371822310)) (node (node (lf 5704491029) (lf 9298239956233342550032) (lf 5704491029) (lf 5704491029)) (node (lf 12416516248) (lf 950360685840629772) (lf 12416516248) (lf 12416516248)) (node (lf 1843297) (lf 104463537258516) (lf 1843297) (lf 1843297)) (lf 1148553160883421374)) (node (node (lf 10671579279) (lf 92363272028188) (lf 10671579279) (lf 10671579279)) (node (lf 1026937276495052932) (lf 1099005866588143720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 134151559610406) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440975))) (node (node (node (lf 10134610055) (lf 138549404860444) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 139648580960286) (lf 7315234859) (lf 7315234859)) (node (lf 1080987069898670280) (lf 90169349013516) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107241) (lf 107764756545596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 94567664820356) (lf 774698303697944592) (lf 94567664820356) (lf 94567664820356)) (node (lf 16308920467) (lf 1135030259721961536) (lf 16308920467) (lf 16308920467)) (node (lf 15101272217) (lf 103363622961166) (lf 15101272217) (lf 15101272217)) (lf 1121531563521802424)) (node (node (lf 10671546515) (lf 1134990677302804504) (lf 10671546515) (lf 10671546515)) (node (lf 855787295240175770) (lf 950360686377500692) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925351) (lf 8560054952304818077732) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 319523) (lf 113254932676636) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9002641686692668473352) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 103365502009386) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 126455112851618) (lf 1008919572671741980) (lf 126455112851618) (lf 126455112851618)) (node (lf 15772278987) (lf 6936741458422261956616) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930605) (lf 8707691962986127622194) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92919001325703) (lf 1144008874291871788) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460010125) (lf 1144006672785080360) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117540287063797563540) (lf 7231952416195958210572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 127557308317776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973577) (lf 9371702673355143708688) (lf 1140973577) (lf 1140973577)) (node (lf 7852236821) (lf 138552693194836) (lf 7852236821) (lf 7852236821)) (node (lf 2056415) (lf 6789149498030877360148) (lf 2056415) (lf 2056415)) (lf 68727329366077)) (node (node (lf 119307280490633) (lf 1008889885857677336) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 14161313828) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 9002857874867945439268) (lf 16443580645) (lf 16443580645)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 756691603112132638) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 8560136001704948105224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 130853829984306) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399556) (lf 954873085252239432) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 516111) (lf 9150593961442522431532) (lf 516111) (lf 516111)) (node (lf 1777815) (lf 8707745985290935238668) (lf 1777815) (lf 1777815)) (lf 1135041812513980628)) (node (node (lf 14026940553) (lf 116557896908816) (lf 14026940553) (lf 14026940553)) (node (lf 4362543129) (lf 9372081028500401651824) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 6936804515414115024916) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 33537050976269) (lf 9298239960631389061144) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 1062965522885083192) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 97867675353126) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1116979577060065310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716465226540187664) (lf 6567707499954620760076) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1080995317913796814) (lf 127555697705016) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887580933094851559428) (lf 1135030262339436640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362444841) (lf 17046683712) (lf 4362444841) (lf 4362444841)) (node (lf 6510288969) (lf 6936714440123032567822) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466164280)) (node (node (lf 954846693886673028) (lf 9372080975723843518480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858360472) (lf 1098994316951322636) (lf 136351858360472) (lf 136351858360472)) (node (lf 1585320401457315920) (lf 9003074038853966594068) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)) (node (node (lf 12819095695) (lf 1080956277062172700) (lf 12819095695) (lf 12819095695)) (node (lf 98531217785703672605851654) (lf 15839518828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 9002812842170206535722) (lf 136904835915977) (lf 136904835915977)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 756694358199435294) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898317) (lf 8855446048566051340318) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898621072) (lf 91268860657676) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919587536) (lf 9003074060844199149628) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5301739535) (lf 927820693310242832) (lf 5301739535) (lf 5301739535)) (node (lf 3825623061) (lf 1135043453861691456) (lf 3825623061) (lf 3825623061)) (node (lf 761939) (lf 114358739402766) (lf 761939) (lf 761939)) (lf 2056315)) (node (node (lf 31337759285257) (lf 8264852997332330070040) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 1062972117538930708) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1925315) (lf 6789203550022498926628) (lf 1925315) (lf 1925315)) (lf 3490073)) (node (node (lf 1368227) (lf 136347495432220) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 7010402333927667777544) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579047833768) (lf 8560172049193664806954) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1080980466318344220) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 8560054936911655288840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 103366038880306) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92918464454789) (lf 548928) (lf 92918464454789) (lf 92918464454789)) (node (lf 846771849111306380) (lf 9298167911833444024360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 9002839847275296391180) (lf 729159) (lf 729159)) (node (lf 8389566549) (lf 134154378182736) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 900799095143661584) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228276263) (lf 139653010145376) (lf 4228276263) (lf 4228276263)) (node (lf 1728667) (lf 6789167512429386874900) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 14564139161) (lf 1143997876692058136) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956063) (lf 1004406082405629994) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676933) (lf 114360215797796) (lf 15906676933) (lf 15906676933)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 107212047613968) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 8264898036627138740254) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 114358336749576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 8707709980683172020280) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 7449436199) (lf 927851479636181056) (lf 7449436199) (lf 7449436199)) (node (lf 1827015) (lf 114358605185036) (lf 1827015) (lf 1827015)) (lf 8121147495)) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 855758701561626632) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 9002839851673342902292) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 10478164998020038606860) (lf 10603446300) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 1098994320172548156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 103365233573926) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 1105927) (lf 1135014318682636312) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 8265042151815214858270) (lf 11611234443) (lf 11611234443)) (node (lf 114912858284177) (lf 9002677717688710758412) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 134152767569976) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 1144052856904466556) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583834157) (lf 1144027563506122816) (lf 7583834157) (lf 7583834157)) (node (lf 5973286937) (lf 93468018163726) (lf 5973286937) (lf 5973286937)) (lf 136905775554793)) (node (node (lf 116558434312324) (lf 83567178907672) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685041835) (lf 950349690858405902) (lf 12685041835) (lf 12685041835)) (node (lf 1013431976714764496) (lf 6789149506826970382372) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227913)) (node (node (lf 15100797081) (lf 11543085084) (lf 15100797081) (lf 15100797081)) (node (lf 15503843527) (lf 6124949611188743929864) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 8707691958588081111082) (lf 132506789388457) (lf 132506789388457)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1008895937332641822) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020201997) (lf 9150666011339979096094) (lf 3020201997) (lf 3020201997)) (node (lf 1990867) (lf 7010528436916257636364) (lf 1990867) (lf 1990867)) (node (lf 132506990739664) (lf 114361960628286) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 87420906365063) (lf 1143993478645252112) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236851) (lf 116561655005256) (lf 7852236851) (lf 7852236851)) (node (lf 680011) (lf 6272631656766815633428) (lf 680011) (lf 680011)) (lf 17114833147)) (node (node (lf 10330573028832560988168) (lf 9297915701458217795608) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575901) (lf 1004393987374891044) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 9002812838871671652388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 927851479636181020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 9002677715489687502856) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 114360618450986) (lf 7449960491) (lf 7449960491)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1080987063388209180) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644899552838074382) (lf 9002812823478508863496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 107764085456946) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 110511187435657) (lf 123158389325888) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763625100) (lf 7822320301741961707564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974919) (lf 7674692288364302270476) (lf 974919) (lf 974919)) (node (lf 139104933028069) (lf 134155988795496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 1080943082922835984) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245633052694) (lf 9372081009808703979598) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 9224371956932425629850) (lf 93468420816916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104664527069)) (node (node (lf 2080612379) (lf 131951596797976) (lf 2080612379) (lf 2080612379)) (node (lf 8523341855) (lf 1044951123972915250) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 130852890460196) (lf 15369543845) (lf 15369543845)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 1008885487810928656) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 94568603549726) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 134149546344456) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 104465953177656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 368657) (lf 1117002666804314176) (lf 368657) (lf 368657)) (node (lf 1630359) (lf 129751768203276) (lf 1630359) (lf 1630359)) (lf 17114800375)) (node (node (lf 1220629) (lf 8855446040869469945872) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 950349690724188172) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 8707709960891962720276) (lf 1843423) (lf 1843423)) (lf 140204310388927)) (node (node (lf 10551960982613777399830) (lf 1080950779503951900) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276696404162) (lf 14966816828) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642313) (lf 114360350015526) (lf 66528037642313) (lf 66528037642313)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 10939269148) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 6789140486433576091660) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211025) (lf 104466221613116) (lf 7584211025) (lf 7584211025))) (node (node (lf 79174300680324) (lf 9150269686876188377104) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583637521) (lf 1135023662652096576) (lf 7583637521) (lf 7583637521)) (node (lf 16711885013) (lf 7010591488410552565774) (lf 16711885013) (lf 16711885013)) (lf 136905641107641)) (node (node (lf 253975) (lf 954846689523630104) (lf 253975) (lf 253975)) (node (lf 16845873323) (lf 950362884998135822) (lf 16845873323) (lf 16845873323)) (node (lf 1925349) (lf 6567806592340562624548) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 15033680024) (lf 1116987273641295900) (lf 15033680024) (lf 15033680024)) (node (lf 40136939708425) (lf 6936606350433440595976) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 7674692304856976687146) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 1144021518340046878) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234829) (lf 94569274638376) (lf 7315234829) (lf 7315234829)) (node (lf 102762089264516544363790356) (lf 9002776796880513089548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 134153170223166) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094107685) (lf 139651399532616) (lf 4094107685) (lf 4094107685)) (node (lf 614427) (lf 7010501419716539875348) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 101715094462613) (lf 8264916047727113371672) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 1004406082002976804) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 8560118002699601379364) (lf 7047258149) (lf 7047258149)) (lf 3473695)) (node (node (lf 1026915284316102818) (lf 1135017065582231580) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107668906121) (lf 6789140484234552836104) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 127554758180906) (lf 15906726059) (lf 15906726059)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 335911) (lf 16643981340) (lf 335911) (lf 335911)) (node (lf 8560262142083443769480) (lf 6789149491433807593480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 7231952437086679138354) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432583) (lf 1008900880973791267) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059277) (lf 1080956277062369320) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206549) (lf 9002812825677532119052) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 134153572876356) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 123159530176596) (lf 7852204053) (lf 7852204053)) (node (lf 2056413) (lf 9002749779680795328532) (lf 2056413) (lf 2056413)) (lf 2072701)) (node (node (lf 12416393365) (lf 10201071640) (lf 12416393365) (lf 12416393365)) (node (lf 16912982188) (lf 1062965521542905892) (lf 16912982188) (lf 16912982188)) (node (lf 7852564517) (lf 7674692301558441803812) (lf 7852564517) (lf 7852564517)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 1144046255204073500) (lf 2751766537) (lf 2751766537)) (node (lf 113813078204559) (lf 101164197019656) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399415980) (lf 127555295051826) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7379454313395251101828) (lf 139648916504640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 516135) (lf 7822347323339725979692) (lf 516135) (lf 516135)) (node (lf 1827033) (lf 8707718963693170966540) (lf 1827033) (lf 1827033)) (lf 1135043461982863588)) (node (node (lf 9731940489) (lf 8855337954478412857360) (lf 9731940489) (lf 9731940489)) (node (lf 466969) (lf 9298276029010826690656) (lf 466969) (lf 466969)) (node (lf 8389369941) (lf 8707664924895688933396) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703804)) (node (node (lf 1302683) (lf 8855446045267516456984) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 14966734898) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6789203551122010554406) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 774708756306296856) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 954849988058808350) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750363153) (lf 78074720927756) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 114361557975096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944059559941) (lf 1080980471888609364) (lf 15944059559941) (lf 15944059559941)) (node (lf 532497) (lf 16107044928) (lf 532497) (lf 532497)) (node (lf 5973385289) (lf 6936642382528994508814) (lf 5973385289) (lf 5973385289)) (lf 2039929)) (node (node (lf 117108257235091) (lf 9372026932528314974224) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513960) (lf 950362884863918092) (lf 16644513960) (lf 16644513960)) (node (lf 12986944728738600517712) (lf 107762072190996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 12819095707) (lf 11274616860) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1099005867393450088) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 6789203553321033809962) (lf 136905372803303) (lf 136905372803303)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 138551552344092) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 8265069173412979130398) (lf 33538124898341) (lf 33538124898341)) (node (lf 1008921229322158224) (lf 6272640659568023879692) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192107217) (lf 8560226102284798001212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 79169132396560) (lf 1171471) (lf 1171471)) (node (lf 133052920774802) (lf 1144037459110920256) (lf 133052920774802) (lf 133052920774802)) (node (lf 16711885001) (lf 8560145012202737745934) (lf 16711885001) (lf 16711885001)) (lf 9187586568371679461560)) (node (node (lf 10671546503) (lf 1143997876691763224) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065187498) (lf 950362885400789012) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 8707628904894762926116) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 352291) (lf 116553870213148) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063144) (lf 8560145027595900534826) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 1135020364117164060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 7010528434717234380808) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 9002839868166017318962) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 110511187370119) (lf 109964249595968) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884133) (lf 138549740404776) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 7674674273965792755724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389599349) (lf 8781713142954398154832) (lf 8389599349) (lf 8389599349))) (node (node (lf 44531361898505) (lf 7822194185559232315408) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852040213) (lf 139652204838996) (lf 7852040213) (lf 7852040213)) (node (lf 1826971) (lf 6936723450620822208532) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548)) (node (node (lf 119309428007061) (lf 1080947480969347096) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 14966620196) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 103365099356196) (lf 15638241477) (lf 15638241477)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 7379454321087469649950) (lf 3825541129) (lf 3825541129)) (node (lf 8191291231262545068174) (lf 103363220307976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 134152364916786) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 909375) (lf 9371954890327439704108) (lf 909375) (lf 909375)) (node (lf 1728711) (lf 8781532961585907662860) (lf 1728711) (lf 1728711)) (lf 1135043461982748884)) (node (node (lf 936828446616682632) (lf 123154966773776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120705081) (lf 950349690455752712) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 7010591491709087449108) (lf 16980386013) (lf 16980386013)) (lf 1139544861982818492)) (node (node (lf 10478020865789331144716) (lf 9372080980121890029592) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1098994319904112696) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 6936804525309719674918) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 1134993975837982750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716473473078722576) (lf 6789068428839538032652) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1144046262788374734) (lf 9003074058645175894072) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9887652990688889487364) (lf 1135030264486920288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020234769) (lf 1008919572671742016) (lf 3020234769) (lf 3020234769)) (node (lf 8120967257) (lf 90169483231246) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466033208)) (node (node (lf 116558434312338) (lf 711652306021744664) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819341491) (lf 14161117196) (lf 12819341491) (lf 12819341491)) (node (lf 15101305049) (lf 129752305074196) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 105014031999119) (lf 1116985074618007580) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893181639) (lf 16376291444) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 97867943788586) (lf 136904835915945) (lf 136904835915945)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 900809546275553310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 9150593953745941037086) (lf 59927477723179) (lf 59927477723179)) (node (lf 696403) (lf 6567806579146423091212) (lf 696403) (lf 696403)) (node (lf 132507124990184) (lf 129754989428796) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301854223) (lf 1008885487810871312) (lf 5301854223) (lf 5301854223)) (node (lf 7852204083) (lf 1144050653250650176) (lf 7852204083) (lf 7852204083)) (node (lf 761931) (lf 130851414065166) (lf 761931) (lf 761931)) (lf 8523849851)) (node (node (lf 10330428896601853558792) (lf 9297870665461944008728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372394033306) (lf 1098994317488193556) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925283) (lf 6936777502612443775012) (lf 1925283) (lf 1925283)) (lf 3522841)) (node (node (lf 1400995) (lf 138546787123228) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 78074452492296) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 8707746001783609655338) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1117009263874179100) (lf 2751782949) (lf 2751782949)) (node (lf 100948774286038799349235726) (lf 8707628889501600137224) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 104465550524466) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110510650499205) (lf 1597504) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 9371954888128416448552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974937) (lf 101164465455116) (lf 974937) (lf 974937)) (node (lf 139104933028083) (lf 8781713156148537688168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957261) (lf 9664200720) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579666500304918) (lf 139654083887216) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2056395) (lf 6936741465019331723284) (lf 2056395) (lf 2056395)) (lf 14020088509751603462204)) (node (node (lf 119309428007049) (lf 9298059816646293913624) (lf 119309428007049) (lf 119309428007049)) (node (lf 516127) (lf 14161362986) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 878294295977984016) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 8855193846986918133790) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 9003056017858387312648) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 9002857885863061717048) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 7449436175) (lf 954873077803057216) (lf 7449436175) (lf 7449436175)) (node (lf 2023647) (lf 8707908114877520871436) (lf 2023647) (lf 2023647)) (lf 991351)) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 1044951121154342920) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 101165002326036) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 10478164998020038557708) (lf 927828389891653660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11953940565910645915652) (lf 12617146428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 104464745218086) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 1144003925751349272) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 8855337962174994251806) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 81373255860236) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 7231979464182001549372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743115) (lf 684626312492679184) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583670289) (lf 1008922871206674496) (lf 7583670289) (lf 7583670289)) (node (lf 8120901657) (lf 6936777490517815869454) (lf 8120901657) (lf 8120901657)) (lf 136905775554745)) (node (node (lf 1237015) (lf 900803493189877784) (lf 1237015) (lf 1237015)) (node (lf 12685041819) (lf 950357387439915022) (lf 12685041819) (lf 12685041819)) (node (lf 843877) (lf 7010510435711887654948) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 15100797073) (lf 954857684640038940) (lf 15100797073) (lf 15100797073)) (node (lf 13893165191) (lf 6272523563778688778248) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 9002839863767970807850) (lf 136904835899593) (lf 136904835899593)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 1080953531370700830) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234853) (lf 9298239963929923944478) (lf 7315234853) (lf 7315234853)) (node (lf 1728659) (lf 7231889365801174908940) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 127556100358206) (lf 1990771) (lf 1990771))) (node (node (lf 113809185431687) (lf 6198817656675055681552) (lf 113809185431687) (lf 113809185431687)) (node (lf 3422855189) (lf 123158724870216) (lf 3422855189) (lf 3422855189)) (node (lf 1007699) (lf 6567779561946705330196) (lf 1007699) (lf 1007699)) (lf 16980599027)) (node (node (lf 10330573028832560971784) (lf 9371702677753190219800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389140541) (lf 1004396186398179364) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 97867541135396) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 95119098552453) (lf 954873077803057180) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8707908131370195288106) (lf 16040960235) (lf 16040960235)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 1117015860944044060) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967755) (lf 97865662087176) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 8560226096787239862322) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261177481) (lf 131952334995520) (lf 110512261177481) (lf 110512261177481)) (node (lf 352295) (lf 116559775957036) (lf 352295) (lf 352295)) (node (lf 581655) (lf 8560136003903971360780) (lf 581655) (lf 581655)) (node (lf 139104933028053) (lf 130857722298476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059469) (lf 1116971880478670864) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544570589206) (lf 9150593983432754987092) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1810525) (lf 6789203541226405904404) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 1946378259) (lf 136349643374616) (lf 1946378259) (lf 1946378259)) (node (lf 17114325151) (lf 1044957721042681906) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 134151425392676) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 1008885487811190800) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 9150359766565317345310) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 6789041407241773760524) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 8560172056890246201400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 925741) (lf 1144024264971190336) (lf 925741) (lf 925741)) (node (lf 2023575) (lf 130851279847436) (lf 2023575) (lf 2023575)) (lf 16712130791)) (node (node (lf 1946361877) (lf 9150593946049359642640) (lf 1946361877) (lf 1946361877)) (node (lf 8120639513) (lf 950350790235832332) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 9002857866071852417044) (lf 1827023) (lf 1827023)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399822) (lf 1116979577059786780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 954873085387358340) (lf 1098994320709419076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487820840) (lf 9003056034351061729318) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 13086752796) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 131951999451166) (lf 3020251173) (lf 3020251173)) (node (lf 123709085524113) (lf 6936714439023520940044) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194665) (lf 7674728343549600366652) (lf 7584194665) (lf 7584194665))) (node (node (lf 774698310208405636) (lf 9297843639466133225488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583834129) (lf 1144030862041055296) (lf 7583834129) (lf 7583834129)) (node (lf 14564368537) (lf 7674674275065304383502) (lf 14564368537) (lf 14564368537)) (lf 136904835801273)) (node (node (lf 10268893331) (lf 1008889885857382424) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 1098994317085540366) (lf 12819259563) (lf 12819259563)) (node (lf 1990885) (lf 6789167521225479897124) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 15033680016) (lf 1144008871808172060) (lf 15033680016) (lf 15033680016)) (node (lf 57729259986953) (lf 7674476113383164837896) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 8560136020396645777450) (lf 136905372803241) (lf 136905372803241)) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 900827139132686376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 900812289283194920) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 93467883945996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 114362363281476) (lf 16443662515) (lf 16443662515))) (node (node (lf 927820697673220230) (lf 9297870661063897497616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4094107669) (lf 123159127523406) (lf 4094107669) (lf 4094107669)) (node (lf 1007643) (lf 7231862348601457147924) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 10268893321) (lf 8855211858086892765208) (lf 10268893321) (lf 10268893321)) (node (lf 8389107757) (lf 950363985986175012) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 8707691955289546227748) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 8412490009117514285188) (lf 13825064988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 8560027915313891016712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 9003074050948594499626) (lf 16846282987) (lf 16846282987)) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 16912449564) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 8560036922513145774088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 7674674294856513683506) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92918464454791) (lf 1008900885470511148) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884139) (lf 1116985074618204200) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470204565) (lf 97865930522636) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 8707908152260916215888) (lf 8389566579) (lf 8389566579))) (node (node (lf 9346855575561) (lf 9150341744470226436112) (lf 9346855575561) (lf 9346855575561)) (node (lf 4093943829) (lf 131955623329876) (lf 4093943829) (lf 4093943829)) (node (lf 1810587) (lf 90169885884436) (lf 1810587) (lf 1810587)) (lf 68727732084845)) (node (node (lf 14563877013) (lf 927825091357048856) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1071972720797663268) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 8560136017098110894116) (lf 6778560549) (lf 6778560549)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1135043453861691420) (lf 7046766629) (lf 7046766629)) (node (lf 131405532717199) (lf 7231970428395444469768) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598572) (lf 9003074055346641010738) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7379454317793297612932) (lf 139651063988288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 319503) (lf 8855392013067104190508) (lf 319503) (lf 319503)) (node (lf 1777863) (lf 104463000387596) (lf 1777863) (lf 1777863)) (lf 1135043461982863572)) (node (node (lf 114908697043081) (lf 9298059812248247402512) (lf 114908697043081) (lf 114908697043081)) (node (lf 991289) (lf 9372081019704308629600) (lf 991289) (lf 991289)) (node (lf 6241820701) (lf 9002812830075578630164) (lf 6241820701) (lf 6241820701)) (lf 1139548161054572732)) (node (node (lf 1269907) (lf 9298167903037351002136) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 950367285863284792) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8560090982201348735014) (lf 16040927463) (lf 16040927463)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 89620398735384) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 1008893184392560670) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843385361) (lf 6051198665889813790732) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 8781695115361749106744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 24740957921293) (lf 1135023667417153620) (lf 24740957921293) (lf 24740957921293)) (node (lf 925761) (lf 16643981376) (lf 925761) (lf 925761)) (node (lf 8120901717) (lf 7010429358823966933006) (lf 8120901717) (lf 8120901717)) (lf 66528306077753)) (node (node (lf 117108257235077) (lf 9298275985030361579536) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644513944) (lf 950363984375562252) (lf 16644513944) (lf 16644513944)) (node (lf 1585320401457348696) (lf 114359142055956) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 10671546511) (lf 954855485616750620) (lf 10671546511) (lf 10671546511)) (node (lf 5302198343) (lf 15571083368) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 8560090984400371990570) (lf 132506789404873) (lf 132506789404873)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 139648916504604) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 8855364983772758523934) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360086160) (lf 7231871351402665394188) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192074449) (lf 114361826410556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080514063) (lf 900799095143366672) (lf 2080514063) (lf 2080514063)) (node (lf 4094107699) (lf 1117024657037197376) (lf 4094107699) (lf 4094107699)) (node (lf 14564270233) (lf 8781505941087655018510) (lf 14564270233) (lf 14564270233)) (lf 1121531562716496056)) (node (node (lf 711652314142883974) (lf 711652308303462424) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065187482) (lf 950367283447365652) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1892547) (lf 9002776810074652622884) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 417827) (lf 123151745286172) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 6272532570977943535624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 104465013653546) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 1144027563506122780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053955576127045770) (lf 7231889363602151653384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590572) (lf 101167015591986) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 110512261111943) (lf 524323) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 8855446054063609479208) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 8560117989505461846028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131093) (lf 129756331606096) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957263) (lf 8855211853688846254096) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950965997588) (lf 131956428636256) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728715) (lf 91269397528596) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516)) (node (node (lf 12416393353) (lf 1116976278525181976) (lf 12416393353) (lf 12416393353)) (node (lf 4362592287) (lf 950360687585460262) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 104464611000356) (lf 15638241445) (lf 15638241445)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 92369580261406) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 8707745983091911983112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 7231970454783723536440) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 909327) (lf 9372062976718496792620) (lf 909327) (lf 909327)) (node (lf 2023635) (lf 107761535320076) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 3422773267) (lf 131951059927056) (lf 3422773267) (lf 3422773267)) (node (lf 3825541145) (lf 1004392885984198664) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 7674674278363839266836) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 756691601501437980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 14966784056) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8560118003799113007142) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 1144001175226941470) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123709085573321) (lf 6936642381429482881036) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 129754720993336) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9887652997286160605194) (lf 1144037461594194016) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583670313) (lf 1080977167783411776) (lf 7583670313) (lf 7583670313)) (node (lf 6510288921) (lf 91268994875406) (lf 6510288921) (lf 6510288921)) (lf 13872496543862660726840)) (node (node (lf 954846693886673028) (lf 756688302966538264) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341483) (lf 14966423564) (lf 12819341483) (lf 12819341483)) (node (lf 15101305041) (lf 130851816718356) (lf 15101305041) (lf 15101305041)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 1134999473395925020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 16376389748) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 6936804527508742930474) (lf 128108608430249) (lf 128108608430249)) (lf 3490133))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 9298167906335885885470) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 6789167508031340363788) (lf 1745107) (lf 1745107)) (node (lf 132507124990160) (lf 130854501072956) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 81605370651179753903570950) (lf 1080943082922541072) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094058533) (lf 1144052852273938496) (lf 4094058533) (lf 4094058533)) (node (lf 1007709) (lf 134149948997646) (lf 1007709) (lf 1007709)) (lf 8389615731)) (node (node (lf 10330573011789929414664) (lf 9371657641756916432920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 14161182740) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7674647265562168016932) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 1466531) (lf 139646432968732) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 6051198663690790535176) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 107763548586026) (lf 7449976939) (lf 7449976939)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1135023662652096540) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 93467615510536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 8560172053591711318066) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001325701) (lf 116561319460928) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062944631225090188) (lf 9372080988917983051816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729111) (lf 7010609501709550452748) (lf 729111) (lf 729111)) (node (lf 136905641320661) (lf 129757942218856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957257) (lf 927820693310537744) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544570687526) (lf 139654620758136) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1663131) (lf 8707628896098669903892) (lf 1663131) (lf 1663131)) (lf 139105067245757)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1040447) (lf 14966669354) (lf 1040447) (lf 1040447)) (node (lf 16443547845) (lf 9003074047650059616292) (lf 16443547845) (lf 16443547845)) (lf 3326257))) (node (node (node (lf 4630618117) (lf 107212047908880) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 9297915704756752678942) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 129751499767816) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 103366441533496) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 368681) (lf 1008916274136809536) (lf 368681) (lf 368681)) (node (lf 1826967) (lf 127552744914956) (lf 1826967) (lf 1826967)) (lf 1040503)) (node (node (lf 12013723795) (lf 9298086833846011674640) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1044957718224109576) (lf 4362543129) (lf 4362543129)) (node (lf 1040479) (lf 7674692292762348781588) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 954849988058529820) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 14161510460) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 8560172046994641551398) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 1144021517937393688) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 9371846796239801221150) (lf 15771984011) (lf 15771984011)) (node (lf 123709085573265) (lf 6272631652368769122316) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211053) (lf 7674701321951836094524) (lf 7584211053) (lf 7584211053))) (node (node (lf 95117487743109) (lf 83572547584016) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362412049) (lf 1080980466318344256) (lf 4362412049) (lf 4362412049)) (node (lf 15101272277) (lf 97866064740366) (lf 15101272277) (lf 15101272277)) (lf 136905641238745)) (node (node (lf 2080579607) (lf 10200776728) (lf 2080579607) (lf 2080579607)) (node (lf 16845873331) (lf 950360685974847502) (lf 16845873331) (lf 16845873331)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 15100747921) (lf 1008900880973791260) (lf 15100747921) (lf 15100747921)) (node (lf 8486430125394151096454) (lf 6567671468958578475016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 101166478721066) (lf 136904835899561) (lf 136904835899561)) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 1080971123556745246) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009357) (lf 9298275992726942973982) (lf 4094009357) (lf 4094009357)) (node (lf 1744981) (lf 8560054939110678544396) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 129755123646526) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124972175) (lf 711647910256951312) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852154917) (lf 131954818023496) (lf 7852154917) (lf 7852154917)) (node (lf 679963) (lf 6789140490831622602772) (lf 679963) (lf 679963)) (lf 16980599019)) (node (node (lf 10268893333) (lf 94568200896536) (lf 10268893333) (lf 10268893333)) (node (lf 35738221912093) (lf 1004403882979688484) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 6936804524210208047140) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 125905692598437) (lf 1008916274136809500) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668971721) (lf 6125057697579801018376) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 8781695107665167712298) (lf 16846266603) (lf 16846266603)) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1135030259721961500) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967751) (lf 6936804508817045258248) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399416036) (lf 114361155321906) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110512261243017) (lf 131954482479168) (lf 110512261243017) (lf 110512261243017)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 974871) (lf 8707709956493916209164) (lf 974871) (lf 974871)) (node (lf 136905641205973) (lf 134156257230956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956873) (lf 1134986279256588304) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 9298167936022699835476) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 6936777493816350752788) (lf 6510321749) (lf 6510321749)) (lf 139104664395965)) (node (node (lf 1946378251) (lf 138548666662936) (lf 1946378251) (lf 1946378251)) (node (lf 17047216286) (lf 1062965522482430002) (lf 17047216286) (lf 17047216286)) (node (lf 7449944167) (lf 8560054953404329705510) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 900806791725056030) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 6936615359831718608908) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 107764488110136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 17046683683) (lf 13624500363) (lf 13624500363)) (node (lf 532521) (lf 13825065024) (lf 532521) (lf 532521)) (node (lf 9076798002143725928598) (lf 134149814779916) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783987)) (node (node (lf 46731190542357) (lf 9298167898639304491024) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 1004393985764278284) (lf 66524816023577) (lf 66524816023577)) (node (lf 2089183) (lf 103364025614356) (lf 2089183) (lf 2089183)) (lf 1148555360443547838)) (node (node (lf 10551960982613777367054) (lf 1134993975837704220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1026930679425286276) (lf 14161576004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 127554489745446) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 1335324) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 136350046027806) (lf 4094009387) (lf 4094009387)) (node (lf 132505178546321) (lf 8707601870102859120652) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194641) (lf 8560172059089269456956) (lf 7584194641) (lf 7584194641))) (node (node (lf 94567664820362) (lf 711647907975233552) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124835160998084624) (lf 1080987063388209216) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933528)) (node (node (lf 10671562903) (lf 1080947480969052184) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 950349691261059092) (lf 12819194011) (lf 12819194011)) (node (lf 1876163) (lf 6936741473815424745508) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 15033630864) (lf 109955995140124) (lf 15033630864) (lf 15033630864)) (node (lf 57729796874309) (lf 8559919828922833928200) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 8707709972986590625834) (lf 132506789159081) (lf 132506789159081)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 1135014319756378152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059301) (lf 11274813480) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704738771141) (lf 6789203536828359393292) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764490) (lf 9371657637358869921808) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852236857) (lf 131955220676686) (lf 7852236857) (lf 7852236857)) (node (lf 1827037) (lf 7674584206371291693076) (lf 1827037) (lf 1827037)) (lf 2089211)) (node (node (lf 12416393367) (lf 9150359763266782461976) (lf 12416393367) (lf 12416393367)) (node (lf 8389107741) (lf 1004407181514620964) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 9002839860469435924516) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 1026913085091496068) (lf 14227767324) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7969930299079227113608) (lf 90169080578056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 129753781469226) (lf 16040943819) (lf 16040943819)) (lf 3309933))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92370185240710) (lf 17046683676) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560118010396182773810) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499207) (lf 1008900880973979692) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125901) (lf 1134999473396121640) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 6936804511016068513804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867109) (lf 8781695128555888640080) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973581) (lf 9297915697060171284496) (lf 1140973581) (lf 1140973581)) (node (lf 7852236837) (lf 136353669906516) (lf 7852236837) (lf 7852236837)) (node (lf 1827019) (lf 6567788569145960087572) (lf 1827019) (lf 1827019)) (lf 68727732084797)) (node (node (lf 101715094446217) (lf 954846689523925016) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 1071979317867429924) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 8707709969688055742500) (lf 15906709733) (lf 15906709733)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1144052852273938460) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532684431) (lf 7674692286165279014920) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399366828) (lf 129754318340146) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7379454317793767399558) (lf 13423370312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 909351) (lf 9371900847131911159852) (lf 909351) (lf 909351)) (node (lf 2023641) (lf 7674728317161321299980) (lf 2023641) (lf 2023641)) (lf 1117027414004498644)) (node (node (lf 14026940557) (lf 113259361976336) (lf 14026940557) (lf 14026940557)) (node (lf 4362543145) (lf 9298276037806919712880) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 97866467393556) (lf 8389369885) (lf 8389369885)) (lf 1139548160517701820)) (node (node (lf 1269899) (lf 9371954879332323426328) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1044957721445335096) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9002812839971183280166) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 107212584779800) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 1080950779504230430) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192721) (lf 6272559594774731063308) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 9003056044246666379320) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 80999653353768227677749252) (lf 1144030866671910996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 925713) (lf 16912449600) (lf 925713) (lf 925713)) (node (lf 5973385241) (lf 81373390077966) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 83572884127876) (lf 9372062961325334003728) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858360472) (lf 1004407179904008204) (lf 136351858360472) (lf 136351858360472)) (node (lf 1585320401457348688) (lf 127553281785876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 12819095703) (lf 1008898681950502940) (lf 12819095703) (lf 12819095703)) (node (lf 4899528711) (lf 1099008065611399276) (lf 4899528711) (lf 4899528711)) (node (lf 132506789404841) (lf 8707664936990316838954) (lf 132506789404841) (lf 132506789404841)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 139651063988252) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 9371873817837565493278) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069898670224) (lf 8560036924712169029644) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 127555966140476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43432789811215) (lf 9663905808) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825623077) (lf 1135039055815114816) (lf 3825623077) (lf 3825623077)) (node (lf 16711884953) (lf 104463134605326) (lf 16711884953) (lf 16711884953)) (lf 1121530463204868280)) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 1126004373065121946) (lf 1062965520469164052) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1990891) (lf 93469494558756) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 1351843) (lf 131948912050204) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 6936615357632695353352) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 7674728333653995716650) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 1008922871206674460) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 7674611221371986198536) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 9002857882564526833714) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84122371432581) (lf 1335360) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884109) (lf 9150593959243499175976) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 8707691942095406694412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 130855843250256) (lf 8389566565) (lf 8389566565))) (node (node (lf 1140957193) (lf 9371720687753653223440) (lf 1140957193) (lf 1140957193)) (node (lf 3825623079) (lf 136354475212896) (lf 3825623079) (lf 3825623079)) (node (lf 2056403) (lf 6567806583544469602324) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 14563877001) (lf 1134990677303099416) (lf 14563877001) (lf 14563877001)) (node (lf 8523358271) (lf 1004403883113906214) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 107763145932836) (lf 16443613413) (lf 16443613413)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 89619861569552) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 7600815249972386922526) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 107761266884616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 7674692312553558081592) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 2886000655) (lf 13422362688) (lf 2886000655) (lf 2886000655)) (node (lf 1728663) (lf 8560226075896518934540) (lf 1728663) (lf 1728663)) (lf 8523817079)) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 1004403881100640264) (lf 8120639529) (lf 8120639529)) (node (lf 138553499295956) (lf 8707691946493453205524) (lf 138553499295956) (lf 138553499295956)) (lf 14093884496544902529118)) (node (node (lf 10478164998020038606868) (lf 86865713807388) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940559313576148996) (lf 950367286131720252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 1134996726496591896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736873683535806474) (lf 7600959365160463040542) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132505178595529) (lf 8707529812508821061644) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 130854232637496) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9887652997285959254020) (lf 1135039060579942512) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444817) (lf 1135020364117164096) (lf 4362444817) (lf 4362444817)) (node (lf 8120901705) (lf 8560054940210190172174) (lf 8120901705) (lf 8120901705)) (lf 13872496542763149099064)) (node (node (lf 116558232961156) (lf 774702701744455704) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341467) (lf 950340894765252622) (lf 12819341467) (lf 12819341467)) (node (lf 15101272273) (lf 134150351650836) (lf 15101272273) (lf 15101272273)) (lf 3211529)) (node (node (lf 10671562897) (lf 1144006672784883740) (lf 10671562897) (lf 10671562897)) (node (lf 13490512007) (lf 5239505895649074839560) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 8560118005998136262698) (lf 136905372803301) (lf 136905372803301)) (lf 3539285))) (node (node (node (lf 22541666164743) (lf 927831144039825438) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094009381) (lf 9371954882630858309662) (lf 4094009381) (lf 4094009381)) (node (lf 1728707) (lf 6936741460621285212172) (lf 1728707) (lf 1728707)) (node (lf 132507124957392) (lf 134153036005436) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 113809185431691) (lf 1134986279256293392) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094058517) (lf 113263120072776) (lf 4094058517) (lf 4094058517)) (node (lf 761883) (lf 6125057704176870785044) (lf 761883) (lf 761883)) (lf 8389615723)) (node (node (lf 10330573028832560988180) (lf 756688304577249304) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 14966489108) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 8707664933691781955620) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 3020234789) (lf 13422362652) (lf 3020234789) (lf 3020234789)) (node (lf 114912455598217) (lf 6789068426640514777096) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 8560226092389193351210) (lf 7315742763) (lf 7315742763)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1144030862041055260) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 8560090965708674318344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 9002893911361545863218) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92919001391241) (lf 123156241842240) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877763674252) (lf 11543248940) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 778263) (lf 7231970430594467725324) (lf 778263) (lf 778263)) (node (lf 139104664576213) (lf 130857453863016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 1008885487811166224) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544570687510) (lf 139654889193596) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056347) (lf 9002776801278559600660) (lf 2056347) (lf 2056347)) (lf 139105067180221)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 950367285460631602) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 129753378816036) (lf 16443547813) (lf 16443547813)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 9371702681051725103134) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 130851011411976) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 9002866893062316474424) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 532525) (lf 1080973869248479296) (lf 532525) (lf 532525)) (node (lf 2023623) (lf 9003074034455920082956) (lf 2023623) (lf 2023623)) (lf 16712130803)) (node (node (lf 7748434236364146507923) (lf 9371873810140984098832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 950340894631034892) (lf 8120705081) (lf 8120705081)) (node (lf 778271) (lf 8560136008302017871892) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 10551960965571011592206) (lf 1008893184392282140) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 12617244732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 94568939094044) (lf 4764803079) (lf 4764803079)) (node (lf 1053936882281627786) (lf 116558836432926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595473) (lf 6567779557548658819084) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211049) (lf 9002866895261339729980) (lf 7584211049) (lf 7584211049))) (node (node (lf 774698310208405636) (lf 8855121781696298680336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583834153) (lf 1117009263874179136) (lf 7583834153) (lf 7583834153)) (node (lf 14564368585) (lf 6936804512115580141582) (lf 14564368585) (lf 14564368585)) (lf 136905641238713)) (node (node (lf 204823) (lf 927825091356753944) (lf 204823) (lf 204823)) (node (lf 12684976283) (lf 1004403881503293454) (lf 12684976283) (lf 12684976283)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 10604445840) (lf 1080958476085461020) (lf 10604445840) (lf 10604445840)) (node (lf 1646665) (lf 6789032397843495747592) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 7231970447087142141994) (lf 128108474212521) (lf 128108474212521)) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 1134996726899245086) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 9372080983420424912926) (lf 7315365933) (lf 7315365933)) (node (lf 64327135043605) (lf 8707628891700623392780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 130854635290686) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 7379409277394614468624) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852154901) (lf 138551887888456) (lf 7852154901) (lf 7852154901)) (node (lf 1007691) (lf 6936714443421567451156) (lf 1007691) (lf 1007691)) (lf 2072827)) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 950362886474530852) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 7674674287159932289060) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 774711505958748292) (lf 1080973869248479260) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035209) (lf 6272631650169745866760) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 9003056036550084984874) (lf 15906726091) (lf 15906726091)) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1144037459110920220) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 8560117987306438590472) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 8781695112063214223410) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6198790635083801870468) (lf 138549404860480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 352271) (lf 138550008840236) (lf 352271) (lf 352271)) (node (lf 103367511432038938879508502) (lf 9002857861673805905932) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 134156391448686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059465) (lf 1143993478645547024) (lf 114908697059465) (lf 114908697059465)) (node (lf 532537) (lf 9150666041026793046100) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 7231925398996240449556) (lf 8389402717) (lf 8389402717)) (lf 139104127525053)) (node (node (lf 10671579283) (lf 139648178307096) (lf 10671579283) (lf 10671579283)) (node (lf 4362575929) (lf 1062972119552196658) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 8707628905994274553894) (lf 7047274535) (lf 7047274535)) (lf 3506487))) (node (node (node (lf 11074084997) (lf 1144021517400522768) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 10603724830) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 7231763265011608305676) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 8560226100085774745656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7453250302387237781643) (lf 17046683715) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 335889) (lf 14227767360) (lf 335889) (lf 335889)) (node (lf 1777753) (lf 6051198666989325418510) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 5704458261) (lf 9371954874934276915216) (lf 5704458261) (lf 5704458261)) (node (lf 136901614182553) (lf 950357387305697292) (lf 136901614182553) (lf 136901614182553)) (node (lf 1826975) (lf 9002866873271107174420) (lf 1826975) (lf 1826975)) (lf 1148555359906676926)) (node (node (lf 86441664369572064459407374) (lf 1144001175226662940) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 14966980688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 129753513033766) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 1597468) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 138549069316126) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353681) (lf 9002749775282748817420) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584161873) (lf 8707746011679214305340) (lf 7584161873) (lf 7584161873))) (node (node (lf 94567463469188) (lf 756683904920027152) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 1117015860944044096) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 7674692289463813898254) (lf 16711950553) (lf 16711950553)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 1116976278524887064) (lf 10268893319) (lf 10268893319)) (node (lf 16845889707) (lf 1004392886789505044) (lf 16845889707) (lf 16845889707)) (node (lf 1876131) (lf 7674611236765148987428) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 303139) (lf 524316) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 8707493781512778776584) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 9002857878166480322602) (lf 136904835670185) (lf 136904835670185)) (lf 3440993))) (node (node (node (lf 79791760605869320014209030) (lf 954857689941966892) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 954855485616947240) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 8560090967907697573900) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 129755526299716) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394321764486) (lf 756683906530738192) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825508373) (lf 138552290541646) (lf 3825508373) (lf 3825508373)) (node (lf 1810643) (lf 8560027921910960783380) (lf 1810643) (lf 1810643)) (lf 2056435)) (node (node (lf 101715094462601) (lf 9371720692151699734552) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570745373) (lf 1044951123033391140) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 101166076067876) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 1026915284114751620) (lf 15033171996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 6272640657369000624136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 134151828045866) (lf 16040943787) (lf 16040943787)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p28836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc7a98f769fbb1bac7ee8eac9fdf132422185429f6714b42454f938a423e4a3f1c7a50f5620843f287730fc63ecc0dc4f3588da3cd27f6cf9302aa1f9c0dc877d8f5e1df27f5c3950e613fa6405879c9fcf14842668f9302de3f963ef8fe390161d9a7f0c6911ef93f7e35d86b70ae13f767618f949ebf3d7c0dc4fdb8dd60ddc7c74fd9893e1d8c41087d09faf0dc47eac38f1f793f4e3d287ab10421f943b987e3037213bc2a24f8f87163e3c7cb4fbd8a6a14847de4fd18c8210a27d4cfa90ee53f3e21086488df71bec37c85709f9b010c0a3801b01bd3f2e23886f90d013f2629e86fd07361d0a7e3c46d09153f1623684869f871f943f14fc1878a132421a85330a3e15146dc87db054a20843df84169e7b17cc3308f3c9f7f14947ac4fbd899a3e8c2a24fbb82ae05ba7dcc1af1eaf1dbc3b24ec7833205547ab81b881533b1c0b740a7814e00240544fb78a561c927b5c5cf1ed53b662d285871db13ed629b80e503793ece24a85449f5f1ae429e86930d321bc47d74fb1827a3dc62358f709f5f1cec7d6c6390c7a15c27d5c5311d621f6c41087731d593e9e29a8fa69f5320843ed4f778a6a3dda7d3c5450fb620847bbc773103e3dda7bcc5271ef11f2619a87c89efb131c2358f7c8f431ebc3d04fa59d623e8e1d08fa18fc61f943d547c988d6131c0aa813f02de1d8c3b2882110321dcc3e481b909de11ea7cfc4e30bb21b927cec7db1f37208440f4f998dd63e5e29a86b507161cc27cac5350d6a0e5c3984f7987223de27c9c4cd0a893e463988f8f903e20847c6c7a507413e2e1c885370a3e3d6c7bf8817092620643ee85449f131ad41c58f7e9f0f1ad47bf4f858796100a7c1c819102d1f2e40d87cb08f51f363e687e5103a1c3a3e5c80b0f953e0623584c108f617047584f7f8a6a1bac7ad8731102e20644114f7d88f605bc7bdc7c910321d927bcc5350dd63d6c40b88190eea208c7bbc1b9093a1cc27bac77310421f6c2a24f738f9220643ba4f7188f61f2c4058771035d3dbe2d2873a9edb1c3c2a28ecf9d9e205a7b5c6b90a7a170c2b886fb0c721cea7b4c6830e1d3d9e34986990ae11dee3f2877a8edf20643b74f6589761b827b1c7e30fca20327b0c3891d763d7e1d0877310421e927aec53d0d721cf27adc6eb0e1d3d660cc8ebb1eaf06bc7aac7731ea720843b64f5189b21b820f8c03903e13d3e19e84d302e13d360598eea8b6716d42d984bc8c8f17fc3234f4b9e5619ec0118570841b07a42da820c9e93010c06f4f47901a1da63f287689e8b02cc06b4f438b2a12143554f418b0e178a79fc5890bc53cf62c386208ed70a3c3b54f0f9e1e1dfa78cc5ab1e31038638d858f0c49037606e800b01c13bd62d885ff1dea083a79dc4bb03293ce62ca86a28bd7129425385ea9e6f16943234f358a52122a799c4e30bbe1b8a798c0b704ad0ece1d183b28ed7010c06f876b07053cbe75580de9e5b002407b4f2b83da19ec17147b78fb21eda794c71b07053c9e0c183489e4b04cc02181469e4702ac08380c69e43135c25e4f1f8b12179278ec04b090a053a76cc6610bc90836034820c8dcf012c76c46df8dbe129c37347f390061fca78dc1a7034a009278cc063041d1d6640987588e8b1d1400341cb839603da753c59d0cae16ea3fdc8030ff51dae38f87171d551d360f38ea68e571d343b547238e46140c39543c1874e0f0278bc06909793c562d285e49e27079c022828903ed3c46031820a9e1f204c3c747ff802a053a3a5c74b0ffd189e0568627049d3c360f3804d0b3207f2785c57b074600d41d986910c191fe63fc860a8fdf15543a587ee9e130ea403284270b5e0f52783c61d1e0b17d42fb85189e07079c2cb867b03fe00341714f018cf61a8a77fc5f904ad3bf63c387569df70e9c026859907793be61d3804d0b320efa3c3c8110f0d3bde2fc86209deb004c12b475d8fb21d72779c75b1de3200c3da4eef83ce01342cc81fa8f03200c3c04eed8eae1ec4067814107653bae2ff82568c4f182c3c388110ff1188e31185590c4d3ba641087729dcf162c2f040ff8b221c8207ec0fd002603fa69bc67b0d4d33fe69b8cff0612361269bc307061634da772c24b048a16342f04c0b817a14625f4c67b0b121a825f2cbe518160a7c5f44be585520a745f24ee38be60eac2b8864508193b862d885f30c9d3b7e404880b0f5117ae29c854f0e76144c21445e98bd6155c2f44bfb843a084c5fd4ecd8a763b3276ec3f107ce12f276dc5ff0c91180630082568dff1c0437f85708343067c0e681a1004910161e683cf041d0ffe20284a507fd3b661d384850b2a0f0276bc5fd0bf6146276ac4e5032917063ee85bf90321f222a9c5c10aa616fa769c1a1017d3b463b78ecf90321f72765c4dd0a72113476585010aa1125e24e84970e613b361e5842e9d970f2c29c844d08553b2637e873e8c9b1bdc394464b8c9a15843254ec78ee620843b14ec58e623b0e3bd87e510513b06301851886c71ecc40987c686c30d8c28b8360833f05840cf81cc9d7f190c07d4ebd8b12178275dc53703323aca75cc6130c3615c275bc4b7094e02742004eb589a60cc43654eb387123ab2758c531098214742a24eaf86460c7c4c64ead82b206e2755c0b1016a1462754c56b0ab23a9e02481fe9d4b04cc1714ea383be07c2750c04301b1) (ReplayFast.packedGroup 6 0x42b62c583bca03f134c09e901f1ef605b2855c0b301bd428e85186c6a15314a426a8550a14f01342cc81fea14b3d8c2a450a389320f92850c6f10e754206840873aa12f148484b509f896e1b8a84ec4b70dc9426e02583bc800f001c065508f8c5e0e5439a504f8bbe0ffa800c58b0771001e003875a9fef0f2c1fd4f8189b23e027f7c0411fcf16441de4fd3807a01042444fd180be12f27d8c683027212327c0c5290aa13de635a872e9ddb0e8c7764f718a66423a243c46d090d189e2be86269e9714947b84eff8a623f9a77ac5311fa53b1e29b8ec69dc714947d847e38a621f8a5fdc0b51dc5068629f81a090331ad482748138a3a3e023e4c5370f9120461bb8f78901707b47a547fb86121fea404c44f1fa1200e1648efe8fef14ec7fb47ed8a623fba0f8c58503e11fae29890008fd315f41d947e583d63bd23ecc21b17f506ee29b81ba8a9314c42a4424f83c6093a1d7c3a3075d0ec61d183b0882714cc209447b88d611ea2a3c5310a8d1cc629a8730837f14dc0df41b78a6e06da0dec53703791cce29a87328e5f14d439747378a6a1cda20cc5330831105e2998416882314cc20844158a6610523a3c7e50e8d001e40180068ea3200c3a847d390261f4a3d9c8130f651dfe409877e8f77202c3dd47d7901620223ccc80b0f311e5e40c87968f471e8c3fb47b98f461ee21e4c7d907911d4e3ec87528aab20442aa474590221d123b0c8110ec115563f485548fab1fb42aa47d38fd6155224fc7d7093d1eee3e9849e8e8f1f5424f43c98f760f22003c747000d42660ac81b98a6e06e284bc4cd0a8714c42a150958cf604d417147358a6a1cd275ac6b31d693ace29b8eb29edf14f47b74f1983d23c62798c1eb1e613c460f48f109e9b07ac7a64d378b2e34da202c1e90809424e2d88eda8c0307ac3004ec98a7a3b220ffc1e703fd07f60f381fc87730e9c1dc43bf874e0efa340c4710d0104de239813683f3079c0fc41fb83ce07ea0fbc1e703ed083e0f4820e8aa314e42a8420b83d2082a104c1e90411081e0f48206891f11b4247448988da1222246c46d091910361d5840c87770e9c1dd43bd874e0ef2215c53b08550f561d483d484af07ac12b442d8a7610b2214c53b085110be29d842e886314ec21847438a7a1d0a39dc53d0e751cfe29e873e85c707b41714ea583da3a9239ec53d0e791d0629e8740a1231bc47ae4fcb8d7a3f2a0cfc53f033d3fd637086df20861adc7fa41cd8a7e0732847c1b709f2104a846c3cb08a2100a845c0150299422627190878bb21b7280ad0150d9542161018c02a107055c18d4f6f8d7e3dba840c69f0d2e3eb283fc60f20251fee181830b1ae90fae1f584bc8f971a443e547b58ff61ed283dc69120f51f2e235852706fa1f2a83ec58d0bc91f2e38781410f953e4e2988f92a03f134c293901ea0f7149c1be8f708a8b14c42a250798332400a83bc6b30d9541d67dc816a9fbb06647ee48178d5e1bac293837d0d16205c3875073872a3e72838c53702aa06e27bbc1e71eed41be09c8fc6a0db1bd437985708f7b202c3de506b8c2a41aa3b3c76710161ea41d0506b8c1e15c2410c52b0f5d207e3668805104214d440f87309f4f3e9c24a84931d8941a635986cc88f311ac23c4487890e0ed43105067827614943468f7ca0cb14e42a8906388be075a830c52520811e763bb880b0f3a40ea82fc1391f6713647d9505d8dca16a425e4f7182823dc27bac52103323dd282cd0590db9416e35c86e09eeb14dc7ba8eb2a0b319841a58722a0af05040d74749800e1f643a447738fb620843b98eba9fdb14840cc85371fd93bae0f58eea891711b4296848a9d5b14dc1cb8eaca0a314840cc853720a241563ed905390421dcc801c5372005414626585449fa30f2c7e847bf90421efa77fc2d705aa24320b9c1eb1dfd05ae0b9849502d5413e1ca903aa09b1b747e58f6aa09713ec27681aea0933f8c3d44fb388da3eca823c49509260c6a822c46b098a0504346852508f53e8629890011f4240b27b2c4a91ec9410e35d85c30db9410609d8f7ca06f40dc54b4fb38d363eca81fc79b0fb5401e2639006a07b1254249903b84060c6a81cc3711f7940de15e8a789d9b113c7664f5f8a6e3d7a812c6af0dd60e3c7c848178d96409440b4ff38a4e04ec7f98f5702dd3b1629a8ec4a06b0cec09d868b2053134c814503389a6149c235813d0d1211ec818d01d0d953e4629a8f90a03f11ac09e901ea05f1a5c2b8502d866e40ae1b883a09f3b14c428f86eb1f3940a60b78f470d95409e0a085250d1a3dc2812c819100d408e292813d02aa3df2762cec50371403629e900ca043140c2828364a03f1a2423d501d8b7e201a80dc08f010600927b6c5310996147c7b650198076036a3cdc8210f35405e40386caa02b3e6c40247d190421f4424f50138d7a1afc2b8501189f63e52245c4db09151ebe29c845909ba15423d6c7af0f59200641387c390021f0a807c13d0d123df2806c6f10e79402e0398170a0130e1c1d05005833214dc8025007827a05ba7eec537072e3f72802c5210a8a1f6c410877320070e4c7565001899614842a24f9d8e623e742a24fff899e3ff62dc86cc9ff711c428c4ff98b5617927fbc457085d3fd62e78ff10ae13fce09d837d035d3fae29a86b51fd53fc630786f50e413dde2c681f89ea7)) (q (ReplayFast.packedGroup 6 0x1f0c3bb853701ce0f143dd923589e2104a0b7c4d302dd3d1e2698f46a45b134c75a906f02dd48ae26a8529245619ec752922ca46719ec918c58f0d4548a67e292291f8d48be75c8726a45b1a8c2ca8488a4573f1c7e281332453012c0a352278a0614141b35189872e4624756522588ba17742015223801203627ecc5b3041d2cc629981570d66134c1e2807322562cc47ec5221833e487c0e681a10a2a0f4c215521f8972058c215921d8816009290dc42f085a12e490cc5150399485e2fb840ca42b135c201521384ae17fc2fc866ca103010c0238488a0ff1bc483f9080a423161c12440858122021401251c9808a4722907c0af01f5425e84b9006a41b043c658520b8b7a48263d18784a40f12a425c8400a40b3ad47b18f92a4070f4c079842aa403159c35351d9813647628ffc691102547f68b583aea3f716f403e91f98ea61fd28fbc42108cd46a609d91a8a3eb00ec06c51f3801a3caa8f8c6b3206147be3419028a3db186439351eb8332134c09d839301513df609f8f7ca2b713748ad50c782c6431a8f4c13d098e479e0cc80a8a063131481851e588b6026c26e8402a08314940ab9040a3c7066483851e18c321c8a895c4d322553f8609f8fe0a3bf103428c519ba33606fa7bec5231ef91f363e6847aa3bb3a4470e82f51b21476e3c0875aa3b3177422e83fea3af186414c51d3a3a6096c138826f18dd474e8e98c5504ea35728eac25b04e609bc6ee51d384be097462d51d184b609c463c412f825e0592845c0092115473e02491cd8b2e07fa73bc62f1ced46c68d8816e815305540549070a397012c1e043f589da15121f4c3f507d212f22d3c5a90b4e12f28cec589233947262c9828d03fd405637590150e61471e3658f630a85471633e8ea4a38719ec75251c18016095a7f0c5231fc146fe1438172a37b13bc2768ec4a377094c2b847a18f4220aa819c6b3206546e61e5844f080546de2238546a36b0e240ac8ef5074146ce8c883fa9fe70c8c7f94eff82763bfa8cbc13b232d46060ac918082a31dbc0d8414b82a200340a551b19fc61f7c75851af8fc2105a8d6c6890d9546ae27185d907f53f860ab8fe0a353055c77f51a79d621f742df9044a34b16ac1074fe186463f828d1c4d302aa06641988ff2a16b3ab43bd8829072e1ad485a4f7383723dcc23d51a19f061c3a3a4c15702760c8c77f462b8e9218aa8cfc04501ad46762c38722a06b055c35990348fab1bac3e5462b8c561f528cdd111082d46662808550a32f0c8c0b751958166095a8c9d0fb0fb5464602083c0a31f0eac28c4fb587323ed28c6c51d0a85462e3208428a3133b0c39a50738d6a41ca8c3c5a50df53fae3758feaa30b12ec0e64f4780e63d1a8c1c5a50b1215c28c0c3931f6945fe37d873aa1333ba484c517d8c0602f412b50118f3e3fa43bd8825202145ee02281fea2f31abc36551778b1e45d62f98570a2e71bf41b251719de60eba898c0e7226210528b7c5df0dc945b607381b6a2d71ee43c251698c8a190c2b851679f8e3f1439081451fcd3ab60cc8eaca2cb06640dc516387aa12f280ed01d0d8d44ce89981b6a2c3162475e915f8ac61a8a8aec5950771456e2ee8459080545668a78ed10a89455e40691559f86151233cc6790d453fd6296869b1fe9454e1e58428a0ef0c9483b51518fba43063b78f832181428e3eb87bd2145453e0cc81aea29b3f0c2a340898112057c89a507f8c2a41fa8a5c6b70d013fd6273833f1fe9452627385db067e1b928a3c0f3004945162ed833f0dbd450e031820e8ff315543fc51418d721b9289fc119085544f6378913b8d721cea89cc6b5218544de2ea8570a26b139c19f81948b3316641e047e18f861f82899c49b082544c627c81b6a25f17cc310512d875a1a0c7e250979fca425a895c07321c942ce0ab90b2a253176c36f51278b4a1922892c0470779448e20888010e5d448605780daa23f113c874511d8a4604fc348847a9ee33dc4803511b8bbe17541de511980b202827a3c5b91e8d445e1cd9112a22b00540a351138dfa1cf2888c7c30ef1443e09f8f7ca21b1bdc28c510b8dd61cba884c33b02de441e24e86caa20b14ac2a851038086035a7bdcf7b02d544063df8f9b220140c6822868d2061440620890ff89ee1cba87ec4fb0e610ede1db83fca1f73ba47cd9011a0223ab287cc57121ef102431d8428902f134c19d8816a1eb1bac357872e9e8f43947a39068a1e700f405050f1827a0cc480b50db8036051a7b8c72b10553bae05b8eea8f831ddc3e08f709f2b0e5c86d8f94a1df1abc39850ed8c6e1cd2837c68320dd43ae76b8425081941a61989068a1d30f2c21550e782ae0c8c0b850e582ae0cc40b84f9d8d5e3e72871c3c5082543862dd87d38fa61fc21ddc0410775437e25c842aa1bb02bc06f50db905243663bd81bca1af137c2a850d5894a1542869c1a30399434638b8518a19f14842a281990fb63ba40db50cd8136138c2ef908ca197106c28c50c9866205ba863c1610049431635790c38dd61cc2860d04b0e1d427e27185df213e100285fc59507791aae1e284168d4b1aac2ad86a4a02f131c344852308f63df42df849d202d3c3e7518f0f05b942f627c84128b83150c2e0847aa17716c410750b99dae192285bc6f10e7d42d63178734a1670cc480350b189ba1542857c3db0fa1) (ReplayFast.packedGroup 6 0x121a993c4fb03754c961b983a11ebe1e9c27d8f8326470dcc345870ea64313742268f84a63f200c1678a78a63b0b5c1688a78a6370554357839126364c667748f9b26314c6e19e87a507420cf426988050ec61b2c184816ea6330e4487784fb20e14c5e269833d0d994c562e385d10df54c4e345868d15b14c461d4846f09794c3e29e846d0a5a1bc4755530d81a603540124f419e82161c59a530b847e0fb40275309997a0bd46424d959b2a09cc12d8dfaa60f056c09b529d82be01aa5abd25703f2165c3904b5588060ff42c583c08103016401d80a280ff2d5c5aa84bc800301fc00080808d931b2424986ce9eff1abc1c88f7ea1d3114487452918d7a0b8a7bec6911ef9465e0ab9196a1d714048754f9582b23e52690caef1a41453e21d9290a11f1ad484745c18a3a1702872c303253941a626990689a5b134c87243c98a42453a1d2c3a5079120460cc8810877f16541df412f80ce34b202dc05b025d49de0599276a60b137c82d511d898e4472404c53d101107c60ef81f08fd300d43f4513789aa44da981c52b21ad403e293900ea6030cac7b051598282456290ec42f085a0f4c90e52ff8d7e1af437d8fad0e7d3c862368f20882310d41e28410a5fb1464875c0b921d51f2e83d84fb0f95456628e84c122b14bee04b85e48f9b1a443e652f990463e0c38552f789aa14a47e24e87874e15b42ae84db0d463f12742ce850caa3a1a97ad25b1a620b9c68145178a2e1c9a3ecd26f0fb235541118c04a5e71cc4978c49d03714bbe1ae8518a5db096c1398dd0a5d71bdc3934f738a4a3dca974c8af086a229a972c45725c94b9e647826118d94b961d583a9231546ae1d383a923554b8e26c84889ee705040cc8f729f7f0dc47df52e182ca12f27dfc1411f7d05be19e816ea5bf1bfc1b252dd81de102c21552dba51e18742fa873a9fef113c7fb51378a5212221dfc485077d3b8e2e591368e27131c77145fb8b4a17ec2b8470d8e1a13b438952d98a4248b27d3c1991f4d4b5e28f91930a8d2e463be882b21d92de65bc8b9104de2dca5bcc25d16f14b565ba8b2ca5a72a241cb8a28a5a3011c967c59107814b365c5826f17714b2e004800b02014b260f681eb06d146fe05991bea58f1a042b852c580ba027a961d2090b752de612d8b78a583163402281faa57f2d3412f8b94a57b163412092b5807e07ea11dc23b25694aee04b81d8974f1e0c3a9807897031d4c3c14b358ac21882596cb2d166a088c5c04b2d844a08bc5964b8f8b6208225bac5ab04112dc603182068c1717b43054b2f974e2cbc5d3821116ea08641158b71256a2cb2597c211042608841118b8f256a2cba95cc05d04154ade02e8206a56b01742d5820aa567142427e91eca56304140298078a55f0e541c98a36a55b3b0c39b4a2f81d203945174ab389922aca8edd1db018d4aae29084c924594aa63ae80c69f4f1bac7d352a7873a0d925a3c05d0b62082a59ecb3d05462d1a880c6af22014a9632b92a38b3a16f2770c48523952e1e77082a1170d4a862ff92a0a31b13048c652a18b62193a723c5b11e212e9e7238ba7044a2dd294fc4e70dc94a7617d82ff1b11391e110822d17010c566be82251c8d0c4e18a849d062505de27184e7014904be0bb812e819300d41d78ef301914a6e0168ea2a53301a4031842aa41716742bc920b252d3f3e2f985b10cc63f3a94bc0331d450fbe1f78efaa52b1ee43aa4d1ba52a346c1828d68a52b0bbc1768cf4a52718dc3994d2d897642ec39d4cfd99fa34b46bb82f31c09492e2b186951d7935b601d81172495348657a843515f933f667e8d2105fe35b267ec2e705d233f2948c43715e52bbe21d844115dd4a3e2f9861ca51b10a4218928b823e11a26a2cd451b220bfc721528989b214b434d8fc4a50f18fc1e88428a50b161c2c786dca507132421a8542a50313242a4510189920f1421a86370a9244043ed527f80c61d0a93ecfa30a8949ee020858b07e60ef293cc5f90b260a04310527784fe011406f52758502495a939c00f003a037a938c5910b2a1c8a937c22517eb08741178bf4a4db49b46c58271194149b6137827518c13cb679680d89b0b003406c4d619ac2376c12d8d849ac309741378d60980319042318670842b08541148217180108566d28215182d49ae005801b029149a600f801101bd170626085c0a4cf165c0fc5265808a07da0a8c1510ee9450e2f98593228607fa931c2f71a1103fe296869f01fe3f126cacd6504c23652930c2f51a9d497e63082791b2d414e6f2825b04c2097c6c68e75239232926b7c5210332453c829876c9ab33564130825b1add497600d814e9ab3371c1398d58a4b7496c92e8d71060633ca92ec30105fe349292dce0b1a360c2c6b44c5784be096c62b5027898a409a92ccc6b04e2356292bc59303f14956021814ea287003c0089012836716c48a141ab835613bc0d952538a5a185434f8720a4a310542758542a49f1cfc3a086bf0df546e62ee91b8a49b011c925c0af01b1492605980d8a48f1fd42de52458ce2108433547d38fa616f2921c049009a1222920c5650ad2192291fc5590c911d0e10786bf0b621d0a91ec3850c523b228dec1590d66132c1cb91bd245b464c2a2507f8e4e41fc39250a58fae3f8c9164ffd899611048528ffca477135c8dc523983da07ac1b052378ef2))) (q (q (ReplayFast.packedGroup 6 0x44c43ed940109d512760de81bb0936127427c84fb0832200439b540b8dfa1cea776c57d1dd950261f083aea80f0a048a3514da29a423aa02cd291a620c1c67a54038d724522993c5f91e6149462908544a46f174c2e486faa2631efc7749130a43f1de492887c30922105a275c5470a9213aca014413a17a1f6c20950eb8a2a43aa040c1170101429619890a4a213134c88451678a5a459a776c0351dd9428e21c923682c3058490f4ff382ae3fca313c4cf2145078e0f18626a5e3172436e51118cf61aa27dac3991f694276252909c9d8b05647624fb59dd24c9c7da441381ce10f4978854909de13ac24881bb2222104aa01c4950f894c9e0729326a80313bc2a347c581ce1f1420a53ff88864a02978c43d0a8e42f43ed47e181d61f828dac31f236946867af83a109f646843d34ef58bb61b92399cee91f361ccc39a84fb25e1125e2cb86a887eb0e443d287ab1dea3e6c7e183f5092d4ff6375837327f70c7c7c74fb59f363ba41cc84971f69316e13c8c5aa7f31aec37253f78fb6151a7d4d1811f52151a9fac58f0d514fce37587109883043c6204ab787322ada9e3c47308e20b8a949c6b920b61b742ed8340956f1bac9498ab7105212547e19390956f2adc94950d9899a0ca48da4ab7905203ac86c432d865a2062558cab1278e2ada558c44115614fc6771824ca7db01c49f64ec58d6a3b129f7c5d907fd45368a68828a7db0cb40b853eb87324a4a9f4c5cf0dbd42f63df8ee901ce06f40dd849b21794f9e2669390a40f0274903480d8996203296ec45125b94f960229382a40f13949038194a31f11bc8c753e38302092a9aad3550fb54f8623886a69d9f3b3c38853df8bba0fea9eec0eb126947be09c91eea263039c898849b082d4f6e29d92871ff51f8639d873d0c520e1492881bb09de13e42a187e108293fee2b886ff1ff544ce0739132a4a31de477487c30fb64942777c5dd1ddd462e22b918aa7b3049c33853d787a21fda67ec43519f9415622081990a4241542a153c788824f1a80ed01d08f52ac621d8ab0a7ab1a0c83b53d39f963eb29e8c13d08f5419e0aa833b20cd4f3e0078021028d4f36378925325fd4f2e3419178891f3f1c24784d71df54bfe97f873ca793110455753c7886a2b329e1c33b067225ba24fc3c509e6127a9d5cf9127860e8298cc133217f01240a74ebd9ede178475e8720877f012c1df497b858a0adc4bd480d900a4eac4064489891242fc7e35157a2aa1eaa40fc6af103e1b342769156903f1abc40f51b3809207da7a7c33d02aa133c29b86af26320e4476288050ec641c427986cd1e9e46cc3bb53c589961e943d593ab9f363f0c9d553c38f4e1dbc82553c19f521faa9dfc6831e694e560d98248a7270cdc2658389236a4e4c9ca53bd827e285a9ddc399037540ee0ac839320754ee62c8858f1f89400e26593910fbe1f5c9db479d82b20e4c3ce9002a76f1a2c83b47c58f8a1df40db4abb87322aea9dac6b31ff94ece2b0861ea76318c48cd53af8c0e09e497347cd8a461f329d6c059004946b626291aca7570fd487753a98a060daa98fc2c312830b144a047738ee61faa98ec31d1f21200e401931f263a240a9d3c68926d94e9606281b0a747182438653a1a10203629cfc2bd13914e762f5864108a614042818429096e1cea9cdc2c3058a235a9ccc4cb27214e5e19e80a8a7270bc43598159062e1e7c7e1877b27254e569b68805101a3ba47e193939d6613bc2a253918a3e15128e3c4cb238d4e3e1c69324a02f04fc80b538d82aa3df2992c3730d160cdc1d087a90fae441c99284ef1ebd441e24a9106a717107425e4f3989123ce47e3538988ba19c21f2c5b9099e1f5c1f284991ffd4e1e1bb9300a70b132c19591b4879f057c1e751b9813a46e29c1c27f1e894e062c883b896ab0f2c2288b54a6ff384c6a082f31b192c76345868d16394df622990a8a6f71f6453c537989ba11342a853778c06103279ac4d51e694dd626e83cb089a0ff28d9c3db0f75456e1e1915aa25b13548408f208f7b11341e584dd23664c82367c7590e9d0f963eb87bd0d9e44b41f245eb8c82114c2f58550a6e73eb439d537188aa480a3e6c13f0f994dbe12d8d8aa6db1acc19586ca8bc3161c2f0536b857a0b1454650c5873243129b4c3d300d54d9e0229334a2bf155c8af53659c660c146be4d1b9a3635d470082f31a512c86345868d16414d8e10783d10b6210c29b0c5b104954d7e2d9820aa67f155c99f535d8aca15b43609310a6b7169c2f05359848a3c64126535780b203da5b7cb8b16de0bcc5d153559f361cd22ccc04d0b314d4e331873aa6a301240fe534f8092451a9a6c0af01ed4d2e33e86c0a693081c10480670b653c8626a8f35217e44da1e7c3cf1e414d1e1378d96a68b079c0f58290a6874d0c2c885190e021872856c3ed21594d0e2c885f70c394d062c981fca67f158430e408d879e0234200533d8ab2159c351441381ce104a99dd33724614ca6123932904990f062ca804707814ce62518518a65719ec99553378ab6159c30e51478b2607fa814c6b30662056481440ef81de451a99ac59703f94cce6f0826f1acd4cc63788726a48f14ec1e58f20874b0e94923532f8d4a34c2996c6110ae13006600866aa39716448e552dd87964b72995c5970d454ca602e820ea4031564900448789ae) (ReplayFast.packedGroup 6 0x1ae4a2691870e79536e1c98ec6a9b314f45c793490a1e44eaa6bc03d02994fb60ab93ec9d8f149c1be8ec6a9ab1ad46c4507b833241eaa69c5630bcd534692b92670e45533e3419040a0c7418c85454cd899e428a83fc52d0de241faa65c4592151532634a8fac8bd717ac32094c78a0644ea4e9c13f0276274a7f2cfe51f75531626884e9878a13a2a61c05307c201f48fc85528217162c892407b80a600bc2be83df0bd2042c03d54c189b63f12a5fc259214d52f612c94bb807e07daa5cc4b70db952de36e86b705c5514e2b386a8a603159c312447d8e9a4734354941d08fa490a852c25901b91dce50386b1a14a2984358877316211ac68528a610d622c5c29594b716264c041ba9453154152dea5b899f03aa0b6c49954b78276134c8528a6103324e5e1c6939696032c0408390e2a14b0e1c1618933214a074c58850a59f42281a76fc3811cb11ac65038edf0d62267a76fcedf16220cf41bb8157201e2c2c26a8529214a3db63d490089dbf2b245038377067a3b7c7d146b1866e1a2c3584edf870e2b2245fc3cb1fee491c87b83b51fbd22f676f936c8d631ac40e8938714c11ac61bb88bd117e2c449c384cb0fd63db453087dd0fbe1bbc37681cf1f061f5c499870d0d921b2c16782db0ae61ac43fc54b582ae4292399c3910e6552ce26e844d2332454aa58c585076245ae8b581f0a95f018c07d54ad83ba076c0ae90d2a9570e2419491e8a953431c25e54a7878a10e420b504d8d72413280ac4c50d121abc80a4731a0961cc2a52c13d08f1528e2968fb30d364a24390804b1fcd4d569aa8f92a9431ae4889549f83461462a4ec52527a1526e01d80a12933004c06c41ad8a4a04f40d654978bbe5212a4ac3810e49524e2968518a923138429585510d364a247d98145276642b436f548f9dd24592a46c0e90829522e07293ba815304fc05451ad8fae46b22fec5fd081952262c586dca90f155c2d286a90db952162718402a6a3165c9a854098aee5022a41c1a30dfa0e6c1b34de78d5e1cd2607cde707c2303a799cf330cd14ece0c18f349f473e8c7c953139fc6465a401c32b1f1d1ee60f681eb06d50b2e4018a9705962a0c16988fe85970b2c1668918817302e407d407b8f721d5403d40cf9de6033a7e8c15f1fa12c9e2ab93b296434c4c574869115ad2c7e5908b270d222c7aa02c6eb06ee3e42274c157232e04ec1b887630eca1f443b784f509d206ba9b2c4c702aa06640a08ec701520bf47b94e019cde1b1473347fba80a1fec9b24d69860e35a2178c2f11c1535d66ba82eb060235aa6bacd7505ea3802a40c63b22a5466e1e2843901ce466aa3fc3711ec30c7c7b0417f810602640bf9162a0af149482b5131887e44c28b7c4e7067e45ba7acc3710a423d62a3ec6651e6551ee0c8817d097951e62bf827b252d516e295945aa8ef1a2c7285475865e1e72a39c6a90dc551c6190903aa8df052c69e502b863e40aaa36c39b21213e762658f9ca2ab124c8aa545ba8b64c0aa35c37720130cac804546986ee519e3759458a8cb0cd409d837128c71ad4a30c38b2755517e034820aa8bb1ae488b545b8de21ae49a98faf0e4143f635c940a9e673dac37c913a8fc70cfc79943f58f4a0fd43f18f9b092643f2864c157219151661948f8ea8af39ac6c582671bc1515629594538c32514637b83810e4d3f4e7e98488a89f161c36f544d8d721d02a25c5ab1e2117a61ef83ae8bc717a42c490950cf6178c2d384d70d4d512612c8620a23b02b4127c5ef049d383e106820b00ce12f26c4c1990f3935c61f9911c9a4b004c00580a2860b0a0495e42ef85de0c14707830705da3492177d44905de362417b8d6a85df0bbc1848d70a89333cc67b82f11a05383e1828d1d05ea34ea182c30b060a0bcc70754478caa182a1fcc19307f2029aa22c02f170201f27ddc3291f75510e075815903795106320901322fd44762c585e6a163116c858500b89a2402a7bdc13f1ef64472a1fd43f05fe0bcc706543f9a660b9c693543da87a50fc68282ef1ae550fe18282ed1a4d50f66c58d3d05e63842a1dcc2b07c23982a1cc3cd080150de2c486d10d4550d62048430a867005400d80fa9247197c1f18922a863195c32d8e9a8a3b147429089fc9f5706647d54b81970207c296ad2d5269150be78681fd0b1a1002867c4cb219d3da67b48f34a85b0e6c0d191131d9212ec77581cca85715dc1f08001252a0ebaa14c03f24ff16340fe525388e611b40a750d18e3e43428c2c2a11bf140be32c86571d1138ce2969253205e1c826c3c0530052041403e4c5b9b0e316a3a1d2fd2309058e3a1927f02c60732705ce331ae2383c17c8e0a9c6750a46c482e71c6550a617282ed1af92e869e38ba0a84f132c2a444158f7e3e6c20a4f7d866a3df2a12c4d3067a1b2a9dfc139277d4fa635d86b70ae23d9c9f454238c8244f2a10c5f90bea0d9aa0fc4e70dc1507635492e30d45506e1129296a83302ac06554179af208746a84cf599ea0bdc6be4d8784e609bc1388c9c98b7361c13b8c5a9b0f317413a8d86a82b1bc47db541386563abaa08c6b506353b1e09d8ec6a2671efc7749132a81f14b43788720a81b353c72882ff1b3550060988146a1ff11b423886a8900302749904415882e105424c90fe8e6f1f6c7cd879b067a1abc0ab838b06360a9c39a44eb887a)) (q (ReplayFast.packedGroup 6 0xe6c0d19117097607348c7851b0826132c2a287df1fc614b400f801910be22c4859884d039e03ea20bc8af25d2105c1e288a68827104c3a0886c907f0ddc7c447418e82224a419c4c70a4a1dd43bb85bf1fc64f44a839006905b14e41d5846f0a5644320ddc199037513ae29184ea8e83217c45780eb071205640cc8ebb0efa20ac4168f99057a230445c874109be14e445785690aca1ae4a0592f50c5219248a481d5235620cc8cd887a905b22e43a084df0a72104c2b48565105a20fc35c940b25ea19248a481d510fa0afc41e483f803e006408088af0ad21594327839d19ca2342416c0190aca083c00f8413020222e445783a7002215a40119289029e20b4327839d19ca33140a09508905b1bdc1d587410a7211bc295851911724c0c26f86b9294244f4a8a92f526220d741a7866503aa47b40bd914926f51f861cb86b5255a3ab2275c3732a21104e20988b5112622e445784eb0fc20744426885f2a020ca40ab882d1186401c3b18f9b1f32538c467482daa0246ac458815706521ad4299846b098e401c3b18f9b0fa23e641e294e3115513ae45c81d12a02224c27588af28ba20fc31682db125220b4418838b0d6a0ca40ab8f710e6920fe16d883e8e83104c45a44eb8826074c45a44139172104c3a084ea882b10549fb47418e8222bc21d92e92a1a22da3a0c7410fc351744604741915e1d0445b950d114e224c94087db0f7e3e6c31b95208e83453428d851f294622ea275c8b909d621b445788b7087618c4a919241118203ac35c8741070a487ca21451d81321002275c413117222bca8692e90a3a21b43f084c92a4613aa3f0d50d21fa548c456451d90da543445384c925d222bc2b4856509d61cb432744eb91821ae437e87e0882722e445788370a3a104c31488af09d621b2209d513082643f443c5513887a548c436548d8cc6041c658451d9172517446088b92a4a0e9c944851d106e22bc21e85470fb6544ca465525917222ec44988af106e147c21e945d0a8e1f6c7cd9524aa4f138c20055259f322302a91c0eb0c6e0e6490f849c882710f41c98412a1db0e2c8764f798c5a3de2383c70720954eee07593baaa43104427b8f969f470ddc1948fa299cb18dc1ca8ce4aa3f0b8c1b5537b8022007c2ae80db03f6474c9bd55178d1222aa6afcdd904de357a92dc3a700220ea400c84dd24b61164a8b551d8652402aa8dc0e719d954666f082611cd5545e04f83fca35b46b43bb53dfa26e473c97b525b874e0ea426e845927bd427e07d81cc9afb01b418e909e9a0f343c14d8d0699eb35f492d82eb05ea33d2a8ad2412279544e31b88ae9ad3382ca898d691ae9544e70582fd1ae954463488f88a35711648d5550f8a56137c832550d88ba46aaa85c157065205c2a84c3a7118e4a2446855078d060c749825501874e00440118147226d538e29594a38dee463aa30c4c706e61f32a14c13d1f753e8e1c38fa2a5eb445ca71518f8a7e068c8c74e878a523a1a6bed25b25ea0ba41798d7ca6af14941cc9364a62314e426f9310a3630904a144fa7898204fc0ab83232361323e266907298db0e647d34c5998b231b41338c8e8a2f141428b532d8c622b42911c52d1f89483e09380dca34b031449951518c2e4cb2722c4df0db92a9e7308d43035232b2552c37d1f2604ec8a84aa38b2e444254cc1c926ad274e32e811305b925de11e933492eb4cd436e494f815e488c907490f98b2096c636490ba722124c86145a38bb619aa0f0c1e10b461fba470c2a11c89220612291a504991cfe2ed86708d6328e40e9849f94722a7c470849f152e074448586b112fa274c37b852b0a7211b426a80ff0e7e2204556837102765182358c1d112ea127c54b81d11216274c37b8a970a5614e423684d501fe1cfc48686b08e7f068c8c7839b222e1cfc3dc8ed7202524361c5950091c3238454b490b86520cac4be48818d6a1acc556449f893e2084440890d058a2a5a440ca9705b62a7224fca9703a2127c4a7887f12ee220418e8371028251b4a31897e910325dc4a78a9702960c7c0a08d32893f127c43fc6f72945127e9818a970652055c4e8890f1216220443f8a9905b613448058aa50ec61caca2d84531f362a9c55185350d6a127c7cb490f82ae2a5c19490071fc61ea4161946d121e0e2c8154a3994722a5ca3f89d0aa0b1a6c39249d382ce0d144e94ebd8de23af24e9c9d32a07052c6995501827653fe357833706e24eaa857c1570d6641a48578d2c9da33b440d554fd870e40aa808c1592022504277ac4df1de953ee0cc83711ebd200e3758802a0670cf481954f9a1461eec27a916ca9ef117c981519189ea1eea6f1c4df0f5e11642ec8f9f0a521b7c25b919099c70e348f44ccf999e0a7c1548de2999f338c14e8cce9d67490c8e648e1858623820a8c1511d6553d60e480fca3230feca428595232143e625b86b721f1410619490408e27066438943c9a1523cd497b804b215906e60cc83c91eaa06e2a79c3f708d13b06760836aa9e335441798da2a9df1aec2e186e4a9db12ec75b809d0dce3b52a75c67122ee19ba196c15706592fe6601821317f153a60578ea0a9cf3d5c8035409805e5022a72c4bb0de250b40d1839b039e434c39f836b0c8250cc94854e38032008c0b29310a9c3136437254df844a36b223dc4c308f553761c99442a30f) (ReplayFast.packedGroup 6 0x4840ed4b2b965608941118b3296572cac1178b7ea1eb0844104446f88e211bc8c150eb848e20d453c50e588da1662020c46d0956128496793810082100a864c247049a42fe02e90baa16711c42379176a13f08cc95c5033839207625c2c2a117092d3e14f8b4e9dfb3bf406550298b2e22d437286a6a04711b423990bea03b08dc962500f80824b3a7d8c579042e167c2de4f898cca47da767c5a51d9d3dce0c394d69ee311c423685890dae1a9a767c47108de161c8ba4ead8be61922743c053021201f2722c04324a52bd638d8af4829311b4239803d0291382e01d846f08e602bc9d6414983020522224c4a126710d8e1d783630891327612e8c9c9b9b0964130874d188d35d69d792e704be374262ecc5d04e209e412f8d6298bb315462e825b18ed3156130827318a935a677d93511f89355658a8ac895e34ffc5784af58b1e43fa07bc443088e2bd200fcdc11d32087c61c40198032007c07b4d519bfe0ac46e04d038ff60d2c67a4af39242111c5794739896e1ce42144ce5867e314437244238a7612ac2118518962b1dcc58a4cc5a73a0e723fdc7fb198a439467b83011a750bc61788d751c15338e2618f7285e30bc46b44cc58ff6439417c82fd1a05321e295928e98a31ae41ce4c2186be4bba088c029022201f249cc2c3058a24e2602c5490a3e3b3a487c90f04e2097c6ad4c03834645ca5fcc0e527b92fc61dc915d29112cc68b4913c87630f841d84aa5815e046c21094ae87eb0e441fa4a998a4a4d92491c11512452126017942a903f132c40f40398072212251cc029256125de05b8a9891a300e4a5848cf898e52922f4c57d0bd1232e138941a83c709b40f143b38b0a0eca463c6b91c89231608d924c9187131ca4e48c1881252021fcc24307f122ee11c8b74917319dca1b48b78a1a43aa45ac03f12ed02f605e9376915f4b9400848ad85860ae454b48ab898a4072454c2432615229e26d916683c717bc0f148a18136489244ac337278521f629591ec90f714a489648798092051a1d9c039076521b6123818d0491219e35d85ab253d216e2ab85630d76172c42ad4e10d5121461ba93a4837305640dc484d80764482424c58523fa07c2423c04725a248547f34841843608645fc483785e60bdc6cd422d906e2104116822b1809210641b8c03045e36b241bc2190436087460f4835906a084c10c9416906b20d411094de906b35441168d5490631564a294741a4c23412350cc2117e20ba460c456d989631441758c488a9f15fc94d4417891a14ba209c27d239d03e604b91348023105c0ac88af0826105c42f854f0826105c008885f033203e42ae856d1142214419e86a119c62312350c85109a60e9c89b8139272d15b6209841710be03e42ae83a70ada211c350913725ee04e434190288d43211c44a86890e8115b62098417270e217a2aec1b503b103e620984170022217c07c8899270e232a07cc8af0826105c008885f036a1b0c2b6801f0aba006474386a103aa03e441888a1112a20d4344951a90634e1c45d45698a422a92008c8930ad2105c0da88310022515451c82cf106d20f6882810189c2075a008c413082e15a4418885f105a065c410845f03aa42a40088773072220f4424833d020120f67a7884c820322a48f48848802320c42b4845f220a129c29581d50826105c42f88210dee20b40da8011003e0064806832b02020d3c1ae91ed147249a41ba812b23a6029411e8c8704be3732418c8b5082e4e4c20947418662408a2b4c893058a22da2a7c0eb219d105e20b854f116915960748ce08a9f104c43688af10f2153c25d8153034620b40e981c70aca444c2b4885110aa1acc420832b071650122b4c3a7067a15a43a08867226e4bdc35991ee8e8351a416188308ad3004400c883d11a20b6c1c588cf24b6028459888aa8acb068c41683a7108e228442d86b30662403c44a913723de4bda2a7c86d003e00642a7839b21a6074c07d454f88261b0c436853f26ba135426e81d30a9e21e40088019014221b40d1882d0826219c2b686c30aba1a8445783a70ad215943278637186e3a7c7478e8107be1d0243cc86d0a7e104c361815d10f221ec270935c90f7105c45a487990f621b2431c6b302ae1f4239bc47718a5105e43684130a7e1b0c457841710fa1cdc4528863108e22c442d8f930fb63e6c31b88788e6f105c39b88c090c7057426d935c8e6f21f44588417082614fc36188a709ae1cdc0ae935c8e6f1cdc3ed93990fd6218a39bcf9b1f32218c42887370fd5229e43e88b1082622b445388aa916314b4a5148ad915e440420948a7871e3e7243ec41310be469c4584867914a231c46888672066215243cc6af21ea1cd41c788a08e83545c45444178e821bf48c7851b0826132c2a287df0fae105c9db8862882f105c43e87410736068c00f801910f2214243ec413082e0e6c0d1801f0032229c37e918f0a36132c2a287e70f5a51aa20bc87d0dfa463c28d8413099615143f387ad0fbe3f8c3eb87db0f7e1d041d388ad082e3ad47d890c8882f0e6c0d184a70952135c7e481cd0c52038c20b48ad918a51ac44a487d8dfa463c28d8413099615143ef8fe321660e6c0d1801f003221f4453c879108d21f637e918f0a36104c26585450fbe1f5c3a0887b274e214243dc39b0346007c00c887982ba073c84f47418dfa)))) (q (q (q (ReplayFast.packedGroup 6 0x4ff44b948c9909e038407a81cf109609ec6ee831d112e0214459c31f1165225e1c180f508ae04ac144889691670c8c4b74897870603d46ee845702560354910814710f30d2c8f74865a9e234220b0c0f502560354986816126d1214e10c8834909f03d41088859039e0d0442780e10706212c13d8ddd08ae214c43c8289025600fc910933506960c849ff8d0e90a703d41088859039e214a42ccb8f041a1fda429c211068220d410883410431213e070838301ea073c425827b1bba115c141827d06a204ac9d28085068247ba070c0f508ae0e04070825722fa18ec21640e18702073c425827b01ea37744278123290200940228457070252040708881068a176ca35824881c30e0407a8ddd08ae0d04429863f0c76506c42c80e11e924d7242cc3410dee356c3388895272e173c7b293e90ae2434c1a592c490a703d46ee845710a5213e1c080f5039e212c13d8ddd08ae04ac04292b72976213c429d21b0fee0d2c25b83d10d0219b2427c3410c7e18ec4278895121e29e410c90ea909f3d9c36f866118ba5272425c0f508ae19041cd921a84f7073c13d81a301ea07ac0f6845703a604ac42783830dee0dac429884b070a01b41b688b3066a13343b390e6909f0db41c0884f10a7225c42c884518b246a2427c84f066a214c43291a91199214e19a838b27fa21847de88c8909f214c9fe884e84f7073c0f381e9024609ec12482451af7176c1a24c598646211213dc341279e079c0f691ee84cb09ec6e88c5904ca35ea44ac8951d5d496698892549b07136c6afc46d21023cba131cd5f1b06098c9994d83a6de360a0c9c6770d8105fe0c9817e9c1b49647068d73060238aa9bdd37b1889528e2ad94d2a927524c6ac549d843229e2974c1270e7d49669748d7f05ea394262bcc5724b1524e6ad82e91a014226a49890e8c2b18549448fdf009642247f3549385ce0bac62f548f996e0bdc6405489a28e473439154818012004c06f51fb80aa167c8fd546ba17619baa2bc6f706d1514e01794c29bbb0eac6ee54438a02141405f4ddb84be09d46ed543f8a0a0da264ecc9d1bc209d463d543796ea50aea158db3053a3682a15c29b054637929ffccdd055e36ba10cc21927fe08ec11082131b5d08666bf822b04322ff411d8d56a83729e4a0bd3ff1afe08ac5fe53ff84460884611536f84ba357a999c25b1bb14756999825d26dd0ea61d483ab085200426b1d45723aa097413b8d62a75f1294a5c53659dd645f421551798d2e15c28b9c66b0fca091a6efc66d0b4a19c234bc52d0de61a5c3924ddd87524ffc0084c7983da45ca406c80d22f106b60cc815529ce06b25eecbdd193e097c6ef4bdd84ea097463c4bd197a2087410d8bdc97a32f441178c66993b097c12e8ca098df31bc6ee825f193937766378ddd04ea31da637c27704f20984637531180364eba680d31104b634026cad3651b2950362369492a80b09cc6fe47179b2e359a340c71b0e2e1a029ffc457085500860078021029d1a06340906aa7ef139ca778f6727d2507a911c0150012053a6e9c4db1b85372601f92bd239a1b7a6e1c52d214e3acc9114d0f9a1e34446e982f71b85343e6878d1705d23722687c30305d6343a9eecc7904f237ea9e8c30319254f0e12f8261189d3f167598fc49b2f096c1308d96a5db096c1388c7a9e6f17cc3308f369ab74bb46ad4d65853a363262fcc5f04be35929d7c00d01bd356e6ad82611af5340698882611a0147bea1f91ef1a094eb62d385e681af006c00680d6a4bb002c92e53a798c2097c6b353a5830200f40a353978b863d9a9bdc25f19e14dde185825b1a214d76a06935d26cb0c041818d04a6bb34cc1858d7ea673165c8bd520da41a30c2988cd1504e633c2620c1150212310292fd25f04e609c465c51dfa1b650048ef530b9ec6509a6c2c01b1b094bfe3be882b211d35e611582231af11fe62bd87f89f3b0e547ce52f58dfa4bfa846c4e52119242e4859134a5df0654485c15d03b501be293816f06ee3ee2003c1ab035e05ac014819d033601c403780068f6b3e6c7e1890a8c1b15f496387b50c194ba617382eb1b35147625b84a70a39069e12b917d034e146275bc199204d175e2eb8eb684f73164136827b1ab54b9e7558f488e8712b43a1508789c61ae484350c18a4e4302972d2f721363cd2601c39b18054b3e02c8421023e03ea305c6530c154b1e2be8035075d03ee05b80fa94ab0e3c1c68a549d4715e41148ea2966b155c59a52c58d261a02958d0ff0db94ab60f5835b258d072e26c84bc80c312f403081caa4d3138c1fe5261846a391a92dc59305161d32920cd6d185548a6914814a9c2736341738e12a44b1db424a948ea42b3384908c2a51b6144560049114a3fb063c12651ef9afe0ba46b9510da6a244328f6c1410276261a86dc00b21b510c626c91ec80330ea400888af0032190421851eda3561a7436e47cd898e1f324f1c13f13c547a619d813f0d1a34c28d5c58b0b123f1282ac4c920a9466e77487db24a1437e86f81cca31f003405151838d72137c98285890dc945de3459323103a206c3b487d7221145d62d783d49e73136c79c5173a79e50f28b3c0631fb145560d98db0a0df149c37485030ede3e0c0d7906f0e1d44b685881d6a21b3c342cb941ca203012493f4f918b2648425bfc3a11f2245543d54b338392) (ReplayFast.packedGroup 6 0x1f2c1d584df0e560dc4a50838525261a0c6b4472b8e5651744b3472b8e560c7426f94cf25251cae09e84c7260a1a0c46187cf0e563eea6aec6670cc2531c86b4873854a330a1d5c6b9222e076200cc3ab00311f2e6ae87cb10e63efc6ecc1d114b521ce6ae88730f9535a60cc8d6894d34a14534487385b621ca6b4d057244a3d2a439cfbf10e529a629586990e4121d62b18dd890e707440ea88f88f97357443a82c528ba21cc3e54a338df644ea43ac939058a3bfc534487390e60cfc7df8a3290e744f4273905b0d061a4c34c8fbf0d7221cc43a9169028229942e0843514a645bc519c2bd14651f2e2608d690f953bfe6ae81cf098214942a287db1dd23aec52d4a69858a35740e78fbf14d13b365188a351bbb05048ff4dd98ace19226aed45d1ab91c1e1bb813d098e14940ab83291f7641843b2876f1f061c1c3884dab8a5e4bf26aecd5d21220e14a3f89671b47131c8cb9049205535766ae82c5133135a62608f749abb131c09e94ab14be0ddc6ae47cb8f9629ca6aed4a1070a1d9e19487671f7534ee30b85d10ce1342638194550d61340e202824899ff190422b80f5243533ee0748cbf8a66134c8958439078a1d8c3df923510c531e6293813b22ed31b607494a681e303c40354c59873652b2302c6f70a561d0a204c4090c092d56272809916a93026924829297db310c0868cb096330024a4c4b0b8d724a1496d4b099f363faa583c6df0d6e1aa2582c4d11fe52c0e0cc8af1a9163b0c8624abf8b4a1b92556c4471f512a6e16189289217027448547f981324bea319c6330bda1fe252bcf6326d927f6a72911693c71e1c77649db870e0c7c815820313b31e943d5879b1f86411c2a249d5a4da26568df91d492ff1484636497d870e0c5a0b0c38b02c123261c584cd07422324a2c4973888e4532486c0c50355214606283790361212e4288b0313fa212c55f48c989da455a444c6fd0e85214642881d312520b0c55f485193fa295ca3f8abe8e87068c29f839b222e1d0c764484b8a8221444258b0690a32c0c3f587e70f5a0dc4804484b960614844258a5706e2222449482db160a5174585838b0d6a4ff49fd8b09205613ec3d287a70f563e6c3b78fc30e6a214457885470c522a6c2ec84330c3219a2444c889161227f4581884b14ae232458583871f4251b458348c993fa0dc418f8b031096295c1c58fbd039e2652444c84b14ae073c4fe89951f462c0a42bc0992119212ea3f89fc8fef02f4610467f8a5213548b091ab25c9108e317863116310ece1ac830786ae02f428c42efa48635a499a848e84f7135499d93b925c902e603284ab0a32108c05c41c3a2d60eca0b0cf930fb61e6c19481570d6a5044153935481c314fc17193c70cfe527a042c6510206115c07a8ddd01c2073c13d81610422215c0e18c79010a04ac1778661237e09343fb82590c324c34028920307a60d1428085130a2a211c36192e306d23cac44488cd1096353c67f830717da33eca298cbe9097212c69d488990b2212c737485986e20dcc502484b90960a7c664830b1985212e6eb8d5d1812212c6ec47f781ea3774042824908ae04ac4219481041d0bbe07a84570256210c6ee842d243a1404289840901aa0bbc2b886250e4a19eca1e42ef8ab6163c106c2e305dd070e0f391c9010a04aa0b0c0f504f6073c0708ddd08ae070c1a08857041a19845c7888902c22322106c45701ea215c1a08ddd24361fdc0e3820d02c2216444488c986821fec4598f2b1a35216622b80f51bba1fdc1068161096e1294216850d1d9a0d0429f8587275a1b847958d1b066622ca42bc147274a010c095416183ce05849a048438c7e4f5a0b0d257007e05820e1c0e1039e09ec07a8ddd08ae14fc4218857152e185c42c921b085a3b343fb866f0386071c2868513094a12dc1e983d1275a1b841058f2b25920da40b08281274a2a4c68d485981ea198454b861910b222244e08a8711660df44f14889906a08b401f934090af038413d845704b2495c90991d49087073c1a0427b839e0384464827b108603d422b812b10ae2216022927e90af03d422b8973121a40da421c1232362316c14c8341293909ee46481cf01c203d46ee827b02464e9404291b10486316c14c81ed10862a5c19a8d1a84f723242ed81cf01c2074c13d81e903ce07ac122897d1ac60a4c18e88431112221442b8fd7152d09ee07a8457025623242e88ddd04f608d40b0917a92fb03d44be427b84f603d422b88c90bb6073c6ee80f5068a22040049221028e340a13dc0f508ae04ac46485db039e0384486827b12fb19043fb83d3068a2202486c2591ac645f47a6842c84f723242ed80f51bba1a0c22b812b0b6e073c07081d3121a0a4c06a9221028e09ec1ad91ee921b2a5c4be8aab12f227544868aa892fb27644be897f066e0e3c40f49d993b22ab490289da93b30cd41c7881f2072276213dc1cf08ae09ea54ac1ed03ce0bba549c3211165278e6d582a519ad25ce07a8ddd08ae0a64149812303d621640b048cda3da278c4a848c988ae19c244bcf670e45213e9318da290970f7ca22427b8e7e0d12070c8c9109e03841c180f5039e212c13d836d1bba115c0e988cd010a04ac0b08897051e08e49ec48cd919a2a1c4b78a89191e2a02466c8cd12e62a545488fd5139925ce0ab93fd139e3bfc54948cd92e2)) (q (ReplayFast.packedGroup 6 0x24cea2e893292e30b6c589440788da13e4203906f0a3122ce2d784bc864f074c588800f1096335c67e81cf134a22cc19382bd12e122ce1c586b50a424ff481587a50f563e6c7e190ed0a8a268426490cd13250c9e7ed8327116526960e789a5063e3f6a67ec8b11649335ea328b1183a62c42625c46d27723c1a5f8c00f10952c967d9887f039e4f3a43fcfb30d3614b4236853f03461bdc43f87250e420e047828615090d2c46a2e81cf162233044cf4aa982864c1a553c20315152a861578db0876b0ed42464813897a01a412241e183c21e12272c1390355003e409800e893f13948dc400f801e127c58a4a75871e3e9246ac09908ba5212275c6bb0d6e454224fc49f001e204c27547cba8d229b2275cfbf14c1127e00784eb093d1c162ed94ec89d7204c0e88aa689d3154c8fc8000893f312c38284eb093e1c0c0e9945514ea235224fcc4b0e0a13ac007930308a620840e9849f098e1f2c29a8921124e1ad4274449f88ea052c38181d328aa127c06e813d234a314a435c5d91fed13ae4358aa109d62672193c3770dd60c9a550c86b001e267a435c00f15522c5c0ab886a8e0b312c382800f15422c944cb81411d621f743b787db1f360dc45f84b258e0a003c6258aa91543267c1b88b11028211d40a581570652425c2198329056e2a8430c83810ce21c8c36b8d288e0b003c409870513562c94660c33523511c166ee89a70e0a51823e5c6f70a561c0c82087cb0d065252625c00f058a204c5894aa7954e2c4260ec6b523110246048888094eb0b3c24f47cb820604f43e58f5714e9232619488c897e3412c7cb4b23897a16cca2f4aa98716368a53ac375121a127a535d469273524ee0a08a7491e701b4a4b4327864e3e3a438c6e11e3e1b920f4c1e903ce0912435cf7d133d204e0a0870786e21c1a3e5c4c728511c1e18f94628e0b1bac4d387070e0a4102007cfbf10261f2c0e8800f14b9204e00788f3127621ac0a08a6b102621c43418a7187024782535c37110d6003c49d9159058a29c249dc2c314d6003c49d8aa79d622a563f38a2d8f5a53f2479ca2d058623ca53ac691218128b65168a6b839e1f2a51dc691164528b60078fbf14d6377453a48f3801e24ec6ee894486eb0dd41bb86b090e3149447984c10a8a1f6c77482b710e123ce15b8aa890e33aec51d486b801e2c3a3e7c5570ba24ca23e5c00f02820d14a0984752a051cae23a87030d224cba2f5c3870ecd157e0cf82e2804300847e4415187363b2203dd11700430e6c25d90d280330e6c00bc1a306d5003e23a87cb0e56500c00c81d500f6157c2b78021001e0544463400f801e007406c81eb03ce005c37e913b0bb2357433287cf052a4c0c36b8a9480f71f2c395801903a21bf489d863d0c7252841c285eb00220754a0186b928b601ec463929f171e1a0c435858f26a6189440590d7031a060c28288f306da0a2c3ec887091e70da493a91bf0fb205041b88d691a6a313408988f290d71cac00c81d10f961bf435c807b118e1a0ca01913b171e4a7c2f5801128b618f4a50838503aa14f4338845910d60db41a6838310e233f414a87d910e700ec69280d890e335a4516486b80321f2c395807b0e561ae43e580192806074437e913b171e4a7c2f581d501fa060c0a0837110e6342a03dc5eb002251f429e86b909ce11d40e886fd227618f42ec8f6b08e23e8c5f88d5d0b9e516c0ea80fd29420e14a018871171e3bfc98286830cf601ec1b6834d10d64d9c9a8831f01fa05046b48c4b19820af408388f290d711d414a925523dd01ee0b3886f04a221ac9b3935123620dc47358e6518562a9c03d8ce090d7059c14c80d900760dc44358e11061e36c2435cc1d1c6238b4717807b19ad00663e5872b10d611d4010856f0abe500c27385250032054635481eb03ce003c00e81510c321c6c06f91d3206d05460f5815107023d8a0a8c1eb03ce054200cc1eb03ce1bf489d86b90dba198400c8723070205469398c5d206d006637e913b0d721b7433090870ade07ac0f3855f0c7a00640cc8a9510de0a541b680c102a12a561c18a9490d73b343e5872b09ce1ae4a01886b10e21b7434194a1070a0dc46b44ecd8f961caca0186b9222e1bf489d864109ce21ac43886dd1d9a4d9c99a88b525963dd49a9812b03b53dd63e5872b0dfa44ec320801109ce1ae4a01886b10e21b747d78ecd0b2e43fc29e94a10c7a2e3c88b8fbb0c7211d47ba4ecd8f961caca0186b9222e1bf489d86410022139c43588710dba3ebc7668b8f1f513eee76692671f5306343ec4cfda66a165c00490ff10ef0f54a3d48718dfa44eca508b8f0c8200442e786d70cc241341a5835b0e4621bc0fc8d63153e29e41bb8d8b042636c2437c293110a0a5a435c6fd227618f431c864129420e14a0186b90a7a11d4a0f929f0d061984435886f03ce07ac43b836d1ad121be0da84751f5121ae37e913b0d724a7c3328f9f0c8218f431c94a1280614f488b8fa903da079c438802110d633f44374fa9a53e19842e7941f00224fdc2378eff1eeb3dd40ed4fa3802a056c8b14f75802214bc3fb8f63069e3fec206800b01a607f414a4f6385264d9c14b4eff870607e443b949d1e9a316a43bc2931ac652723e7c0d90146317414a941a80331ae487e91170c52190431c866529b200642b8887110ee21bc7e0886a8e57) (ReplayFast.packedGroup 6 0x3d9a2f1c4d3215d07a60f493f089e71aec87c43a987523cca054c4c7015111f636b85e2874b39143b5437789a6218a0d5c59708f901be1bb81ab00de07440ea83a511fa23ea1d2c1ab074a0e448158fb50f490e961bb88d700dd09ee75593a0835706ac13d406f8d3a200c3a1806f0ca214a426a94b5104a015e7cb84f30d5e0e2c39a833d02ae14d426982bd21da18d415394110f3e1e6c3b48747100a34b402b9317284a0f6c2ba83a490070ddc0d58743100629dc29484d50d3a52d43bb8eba90070ddc0d581d3058625223a1c99d06ef06ac34e8377100609ea0d5c74300de42a422f94cb273a06ac0e8893114be1a743598ebb02b22bfca668af6901f041c5f541ab8d3a01bc9ce86c30356418a3a1c743270e1a723a1c06f2152117c3a181d1273a03f403794cb2152117c34e874303a2203c195939d0d8621dc0c081831846042466e48778a52135429c846d226e3cd479c84891df6457c35e867b001221dc8f7480f8d3a23dc34584cf26da28b44074937854a33823a1c6fd0a521d0c83148fd87221a7419b94ff205a53ec09c87a9092a3cd43eb93ca80df01bc47e81d5263d23f634e82c5270e376403748d98f5a402246bc1d114bd19fea3f88f880df0b0c037442391b2075a0d5c46d0a7214a40d186fd0a3202f4915801880df06ac037894106ee06ac037869d058a235c4a1833d204901be854852903a642c422a806e84f71dcc34e406f8d3a1b0c294867f04f601bc325842314e62ca498d89a88847108ca188e969023429c9ef406f80de1a743618967102235520d5c5290356236e44481d68357074c46d81d30355236e46d869d0a521354a5a87771d760b1453941ab8d3a4e1c4b3869d06ee14a426a94b51ed901be34e833d0d1631e409d84fb035601bc40391068d3b1a745f848d98a52222234ec2c30d3a003c47e8937128a074446c4945801e24dc4a29465128d25164a288fd0d3a14a43788742926f24dc47e494591fa1a740e888fd0d3a14a40078937128a2364a348889128d24de0e9869c90230ddc29381990722204437586831e6a04e47a949358ede3e0c0d793bf0e191396293876f1f0613947b4492f8c6e31b2492c63b04a6102220ac43d0c6e1052434d08124860a5234ec69d10d11ee60d186fd07361ee445893cc8d3b1a740e788fc921713249c84909853e378234ec69d001e266a34ec7490d39241e1a28e3891fb003ca3f8a5c90d30b0c007892e8d3b003c58746158d3e1932218c2a31b5d0bbe34d861482c31ae449a86951325003e00781610862242c4b8884b133e1a6c34181d505de1a740cc8391102221a447e89070d6a0c7c3ce48fd85aa2a2a434c99f0d3642a422981d509be176c67280fd17f2339a34ec2ef0e5a267c34d892514bd0bbe161899f05de21a485484530a521ebc23681d509be14e434e86d3030651ec790800907aa16bc87e82bd12111a7607e89a5073a0e1c34e486985de42a422981d528060cfc1c380fd073a0b0c34ec937063e03ac66c42efa152114c00885290f5e11b40ea84df0a7223f4177899f26921a5434e8a610d721bf489d89a526e619940c687d910d1269637e913b0cca450247ec0fd28060cfc47e8a67073a0e1c18f80e919b1267e1e493b30dbd264e7d690fc92e3418c42547eda2de11923e5c6b909be4a146434707a5121a6c1d3861589b2410c2968ff11f66185437b8e32886305843e5800f109610c43838fb302723d62383c7ed02f22982218c1791f6604e4a3f870714dd05e694483a71f661a6c29684d908da14f435c9091227a1bc4a07905b08621b7439285f31ede0d2c9628571279e0cfc0bc8edd1db125b635c90fd12da421a3e5c1610f96076a4b6c93529911f2e1b88f610f9524d626c869d0b9e1b723e5c16117e2242c3e5893512da05841b889711326267c4d282bd1469269629086eb063e2dfa4cfc38f132725c429089db146d25c62ed833f012e092c1008521063e0e1c4ec902a92db29b49fe8a6e8f9724d4a3f87cb06e225b49fe897092db33044b64971919225aa3e5c9690f9629ba49ad47f126923562ec88d4926b0764a0194a1070a43f431e8639115e0dc449a8521063e0e843d287ab0f363f0c2a284c912e2421c34a869d0ae240f44344971a07a28aa49ac2bd146124ce32090fc92170584a3f890a924b4ff4530490b858a296a40cc097049513e61e5926883570ddc8604161801e05840d5884b064f3ecc0e89501134906ae007832702c207444258529035613e448590d70f5e114c16188189217519446dc2c51351206629a88db126a249435a94c489f3212c0d584f906ee1bac29487af071e242c3418818921714a426f92e5235610c436f86ad263920fea19819e89f329ac0d5c1d128ba267c425893328ba20fc58b813b0a52435c22984330f5e2be40ab83290a4e0ddc039900b20ea1d8c3b284f90f7e1dbc58081aa907f51744b848198a4e20fa0b0c993001e058442587ed9f6604e4383416193260c9c589816127fa20641c585210e0e0c7c81581390f4a1eac3cd8fc30fda15148238af712162a9a40cd3fd07161484383831f205604e43d287ab0f363f0c2a2849509922064492890b120d058619389931626335c0b0899c99af4ff44c94b1385864ff449e4b118c8244ea4d2d3cf10fd2686032842701f5264e1938992917f113c45f49938586))) (q (q (ReplayFast.packedGroup 6 0x95ca8c462b89aa14a4854845f024e18aa2d0c4831e090c9e10d8d568337001c03988bd0276003c0cd81d31072168451f419b84b20e0c09d81670336075c193814b01ba18cc629419b82ce0d140cd825901ba18cc64943c78dd60f1c388462b84b218b227ac55b26010f1e58488148363136c8538eb3298101ce03988bc81ff0e645c893ba80e720e400383c7033201cc07f8685107a18ac0ea863309ea06c2342d4910c5503fe03980ff03aa1f4a07fc0ff001e244c169819c81ff06d407f884b0332003c8138ac481ff0964408906321520754907863301fd01ce12c83830d0a0754039468f82664952342c25901ba18cc65043c7878e1f4a319c00f018a244a316cc5b23a64ee477b43c783a20c1e0078a3e81ff135437b80ff08da14ac29c882126fa0c1c9724007800e0c6e0078a96800f001c1e3831b0276168218dc3c702ce001c0078ae3027618b457594db15da14ac37b8381063518b619191ea8b43066431690fb0eda412a1e3c8bd000e16841e3462d872e3b122d0c7030b421ac213dc46d04f518ae98181b5001e543c0eb898b183a115431689848b4318ac2d0462f833213d482b462ba8aa42d40ce45a1801e2644270800f114a228c29585391aaa524449c8ada878f0f1c00344f5a1f61db2272c6b310750f1e41c800f1fba2b1a039c00f1fba263a037c29f19c1001e0078a97000e1f3c0b3813b00e629141e3806f001e22641a28381164a51ba037c32300dd0f1e3e7800700e6059c0ee4073801e0f1c54b407180e223fc03b891080e301cc0388a7a880f18bc31b8acc878f14ac09d81670dee0e041918e35068a0c6e3928d3d0d36052a0cdc1670e6105ae37f8930812300240f98090800f1f3c18d88bd001e28fc00380c310721bac3e6884a800f001c061c00f158d001e003800f03a6244a003c8390dd6149c294813b09be14e40078633033a223444886b50646068c0618aaf03362af422683cb0c5e1cbc41188250ede3f8c003816b11e629f20cdc6b50dd6066a061c6b502ae1bac29a813b09a2030a0cec00f1585066e7bc862d087e208c41284071fc6448c24891968187465c7f987630eca13d40cd819d1f361f4486084e50e5e16841e386850d1e030c31546338a52194486b87af08a61bac09d800f155e22344488abd09a21ad4319919686371f3c18d800f1496293440b8a4891fb1a2c09d90c1100e1d94884473186623aba319c5270ec61d947cd8f8321821cbc38886850c650c6e47e8167068a04ec0ab86b506460e5471a8e390e620d340e48fe91baa3374157831a8ee352d441247318ee2209439848fd801e2bb481a8aea8f9f1f3c47e88bc9273050437b838128a21c945da8d3d0c36184c0c181751fbe41747b348fd8fa61c0c35881d128aa003c0ea8a47058e23d23e7c7cf117b003c5604887a36230aa441c69115a920ee19290308f9f1f3c007883b12ca292c5268a490d6a149c1ca90c310463e0c49d8f5b14861a0c4cf483b83a21f4a41cc00f15911f4e00789828f9f1f4c0e8800f14961f3c52647d3801e263c4c887cf8a4e1a2c1ca8f868f531acc0ab897c8bd7195c6cc437183ea1f3a007c3710bd6003a3a1ce6d0d9b4554670469d8d660cac366464da46647ba007c3710e86003a037c3811c69003e1b88f6100de003c52c431387021864326400f801e0e3c1b8869d06561abc9d583a10f4a1ea43cd8f9b0fae379c153831306360bdc883400f856e23f400747a7907e4a42377c18327c50f9622283e4801f22f40e7800e8ddb190441f8f2a801f003c0378938801f0dc44a0869d065622f449f865100de1a7400782110dde2aac441888713fa0e1c3768a9e8ddf0e1c76f83870d3a0844328806f058624f441c883b0ddb149c3d487d70f4e3e0c3d2879b0d164c8c9db870d0d921bbc37684cf208e15cc2cf87d2801f24fc0078387068638e249fc06f07360b0c49f47438e861f9c3d68940917b0adc45e4941a0121a7245ec8bd00de23f44bc48bd928222f41c78862928301bc4cb48bd858a22f4037855c917b22f447eca950e8522f645e806f134e268c4b4806f001e1bc41c0807b14e2068c3dc839b06ca077408c8d3723ad22f61b888bc91b323643f348bd80de1a74007832b068a22f40d188fd070a250437e8163086125064d59003134d23f603783a11c721eac1cd8fc30e86269a45ec969200625aa41ec525109519fe229883c86eb116c1fd406f8d3a0cdc03791f1109501be03788fd1282075433f406f85b651fc03783751042250452d4375a8fe23f403786f7114e1a0c1ba8941070e22f21bac94100de1bdc47e870309aa14a4236853903aa4df4a2a88a70d620dd46e18d83060e031433f43078dee3284630871b1972099c1838c7a917b1a74529902b099e22f24a0c1d111f924c68dd836691fb23f41b885eb82761a7426985ea91fb1a7419b837111fa01bc00783451c6a0e044bd48fd8d3a0cac037800f09aa14a42a8937d20c61c0c236853903461bdca2a8519068a483c3588dc3017a243a47dc27913a523de1cb90108c1715cc30548d784f231521d8c5770761006637e8018919f00b475148cb8d6e4b12426c1171099230608e8976916f149446745e9805e17a243bc5791195218e7d0869c9007011c856476b889e23023a3c507116d1d0e3f5869c801f1b0c0074635a27a18e431e94230022) (ReplayFast.packedGroup 6 0x1146f087c712f60362085cc2b1cd6362c016822304e6153c3c187b70ea62504093810b07ae112e743844a928330ac7358d8b04e6088c2a787850f461e0c3a987b7005a01dc2a080dd052602cc06c80471cc217a473289411cda25e4733865b28763ec47438db1154a33824bcc6651f1211a467083d71d0d250661582730446153c3c287a30afe0a9c1568db119c23c64733943b1281036e01d812512f23d1406d8de112f702bc03749798a8204941438de1054239b433191f700dd25de33394f292df17cc337496b8cc644ba4b4c5871cca1d948978e6d0cb22a724a7c223288a014c22549459b1615e46158053044600b4730943b1d0e51143aa91d50f464a94310cf4d1cd90ace2c386670c4244bc2fc82b31cd91d9611186610bba39b453c82870ec9248e2bc8223005a1e0c3c287530f463a1c9528ce1129e39b23facd8b0af230ac111802d08d2198c736893d1cc250ec95287f10fea1dfc3a981f11d0e09648ea932719c123a66c585870cce248c12c88e89247200c73085850a82199c23483d7044600b494d87830ea63a1c670894f1cda0a848df8de08c5b00ec09293831bc218b4037492181ee2482316c045015e046c06d827f1bc20a6c6d88aa50c59042e7358e65127617a47438e6119c2042c73386710232248a4a0c65325451d16014875d0ea6250406346cf805204143678e86800b1d4c063800500f903266f080c919c2047c1d7c94f0c59032615282a11b621d1473640ab9942399408983af04b2327495e92791cce19bc0648eeb015633821d7c3af0aee399c18287fd928a3782305c3d70afa4b1c13c89430f6e0ebc06781070ffa39940568ce10c1637824b3c877044a1e0c3c2875d0f463c8c9528ce11cda047c4a7c66323ed0ebe01a811322e20342067c035019e0eba305c3f7259e399c3058e6c929308bc3f98751254a01f47438e6d00aa33847e78db0928f0f5c615810f128639ac1d683ff128a378493c85dd24e9251614d8db1053e16ac11a8f1119c1250e01a8279258e3bcc06848bb9942043c01a8d8b24da088c0f894450f0600149544761823e028a2b2c0350ec21d6c77885651cce15dc1ee83ae8acb198418285648fd3362c0f888770426399c11d8db0825b02b408980c91cce04b4316475f994200d403b85411b1649b43af87830eba3c8c6708761251639923b0c11301a11d7e0f888770422084c7338db10b0e3fe23abce6b0afa09e401a80770a82118c3ab8ce11e461d7c3a594471cda18fc84f92108eaf00fc02c92450482028a3a2c233168d04b62d2824120f903b61d18e650052043c03b854104f215f4068875b0eae1d7c77887510ec21d2ca0487e9288e399c8c68e6d0fb619947748461081e1084670805301560a7c0768de1054a0aa46d88e5911760d6c71a8e110456079451c8745025a41c24a0c005022124fe11782a11bc217e41f08577254a1fc43fa877f0ea621dc6c38d8b19c20a0479840c987ba15dc0644921925a1104490407780ee27fa49ec591224924ee1f183df1cce042c73047c7853e112e08c8ce087770a0449842c9855a39b2050cefb287501de03b80a1059204647658ce103a61822164c0a100ee0f5c460845f1cca19440818ca10776026c08e8ce10896277c4e180ab0f8e0b243ac80cc87770284460845f077604ac49880b724250eee6508c2b0052028403b83d71182117c73286510206096422580d10eb21f1a03bc0a100ee30ac09180a11182117c854807718560eec7308e6513de0f74733893b13a24af4936493b8142230422f90a900ee30ac1dd8e611cca32844f783dd1cce00d4081825901a21d6c3c0893b1bc20a5c15086611cd924ee12c89390cc20a047368d8b055a0a9c0f88ce11b620844a254939a3620a621dcce6107be27ba03bc0a11182117c73290a900ee27bc1f183df1cce39842e883b89223197450048e98c4217e48ea48c194020b144ef460993f603ac4d84077814207544f7895500ee270a050c0a113fd15963168de081f723041558e588143239c07d80dd194223a431981071cca338402c860908b2114c05081d10ac9028606e80a1007e49b44e846098c121c0c35882d3140103ee47388e90c663994488845908a603ec6508d6d293633840e889b101ce27ea07dc6331cca244422988e90182041c670805901f6378414b86630c5924564718ca091d323a448a8ca092631a146f0491591e61f3c229891519c22ed45dc829f0552378472c854d0fed24563e788f308a6253a3e7c7cf12230b0c16389e691e7399431988e691d330ac471c10f11cd1f3e3e788ec820b02ac08280c6914b3bec73048a39542338244ccabb14791cce1d087330f4922462108eda911b4dac54082c115b9221e1c4839715c520f606c80b3121120ee1538db0902f50ec73347d18a564cc23e7c2c7058a238a3e6d14f15f51d961508de080eb234c4c0807512dd1d0e3a180e501d624523a1c8f501d22902319c113021a0454319472f940a405450145658e5e1592159c2b31bc11cc610e82130436399c4438d8a8e5f03f4670871181ca03ac47445659366237407e85648d0b0a6c14f82a10e85182631186091cd518ce6709241194118265008a050c122742316c2a11cd918ae0078527158d01ce12c88110c55001e003807302ce066c09d8d3d04b218b47e6926c8c5b436c12c934f1d52)) (q (ReplayFast.packedGroup 6 0x96413c827319424b046c548bb807e4cd21f5c02f23f50c1636886d507d60c12451d30720350eee02a83ba90c707e40fb85592381216e5008ac310c62c3242ac4630cd120f6541800f139120ee56e800f1431200e2c68f148ffb111457947f5a13a525a3f4c7e91cba0f8c61247e987ba0f7c61447c78eca35ac1748cf68ecb0b9c17f8d1c8ec3139c1a0475f8b3e15e42dd9209252d1d6e2bc82292586233a0e5c46d039517ee379919d0bf51d5e09385030aa11d562ff91268e8b063c0bd84bc8df307ac2ff88968d9f4e7c4f346cd8cca22148d8812a8c671a547a846218c420af415f89188c43240c1618a828c170b1c47f45a78ac6521a097c53d048a22040978f168b07216c36f447d89c611f402684e3287200fc23e45658a7e52a223ed3352085112e86381cc825b16942c685e681a3332466982f3198503360968c27021a2f9a001c0cd000603421f8cad513163f8457343ef895a143c39d43bb805201f21dcc8e713be0b544e143af875e2f640838be6875f04240878c3c861f1b7c89d86b90df22152182c0a3014e139c7e842b397622ebc23b8b62825b04540848cde82370424787411187ae3bc43a892c7022239841f68e6482172dc4670410584fe3d3207dc0590ec1036e1518e5906b60c3c70840c9a59e24da055c2a71cda3bac49b4077846a2dd201dc29b1bc10016002803b01b6164c01f80771cca18cc05580c903f6026c47340c98772036a055c0771cca02ac73380db1df639841ee89ee80ef001406d803f0076164c03b896b03f603ec7364077800a036c01d80770a820a0406440fb846620ea055c0db000a00ec18292bd24f6378412c828d1cc2328407d8e6501560f5c2b2812c81f7046c06dc0050076362c06d8e65020a3284936803301f6398493d8fef1cce0f5c32f8877044a482c3c187851cda1d743d18f231f621b3207dcd8b006618cc00280d10eb61e043f440db9b16001401d80770a82036c650926d006603ec1eb83f71cce15e44b340fb9b1601dc002803b01b63284019926d1fde39843f4875f0f06198c3ae8e6d1e46338415080fb1bc101be0c681dc80a700b48ed88ce800b30ac01d800500a6042c73282b3075e0ffc1d3859909ae100c1e683b900de27442fc8c9c87730eec01d43af9856014c650810b0076238c09583af07724c9c64e43b98216399401d83af1e7a39b432c8c2b000a014c65082b3128e275c7778e60875f30ac00280531942042c73282b30076164c0f38281128e378473083a70b320a8473686610b4a4a3c34b8eb885673bec1dc410b9856014c65080050076042c1eb811b1cce08bc159845d24f2327430542b3985600140298ca10216046c733822f07ae00ec2c982b312d639b449f90a71cc10ace01d80770a82096414086cf1bc20ebc670411b8076199c93c87fc821730ac0298ca1021e00a401d80050b263bec730810b1cce50ec2bb89490eb6046c4b5893f1cd9046e12c8281018e02b46f0410b807601dc2a0866724f211846f082a11cda3b642108235114501be2c981e722f21892029c00524ee378401d828d008a43740374005985600ec5da8bb91b16088c085810300a60f5c0028e650236328493688bb0e8a39843c183a70b2221dc94b8e670b060fc473786e71a7a50f417f81ed0cf638d436b90950d4e169c240857105c60694782411b9856042c029800507ae362c08d8e6707fe011c159825921564752159c223005a0acc467411b800a00ec4ca83d71b16088c0168bb517721d944b4811b1cc20e9c159929b0b0639bc3738d3d287a0bfc0f6867b1c6a11f436b85cd1d724cea159c7830ea6112a08dc103129d00161eb81031b16088c016803b0236328493688bb1cc20fb4733857910ee25243c1875b0009046e6c58223005a046c6708e870e9e1d543bf87a30566399c2bc88cf254a096431091d48567362c11188030566398412c81f080a7042c0818c2b1b16088c0298e65020a3284936812b07de399c1f188770e8a1e0a1f7d26d1942362c4f7803b0b0e040c111802d00ee10d422083df10ba217c4e180d113a227ec5008e610eba184430c80f50b8e176c84d8793288228144d88a031a7a0c2c16e8a070a3e3dfa082c03b237e24c2029c10b1856362c016803b00a6328493683ef1cce041443b43ef8076042c029926d194230ac6c58223005a161c3338105252e07c42c18e611cde4e047f3909b24960034171943c80a7040c6158d8b044624f408d8e6119c2014c1f78e672876251412c944487df0acc1438908821730ac48a8c2b007601dc06e825902160f5c4798d8b0a8223a47338923119d042e615803b00ee042c732863312762392085cc2b0a8223a43fa8e6681db27bc2208a00807700ec6508e6b04f203b4732891113a219c414c91b100763284735827901da39944e88299122219c42c6866d0216040c615812b005249840688db10eb6086c77889c30bd207cc2ee83bd1cc103b608580ed025230aa076c4330216040c01d8ca11cd609e41f780ed07ae250c73083ed1cce08bc305c1210d9e3382076c03b194239ac07688a487df32840148e6b04f2362c1119479020b1e0c3ae810502423382085c8f3021630ac01d8ca11cd601dc2a087c705320fbc730860b0eae11a23e3c03b194239ac13c89d08217245401dc10b0246042c6b68ce1007620f2085c10b24ee) (q (ReplayFast.packedGroup 6 0x512c6d8407d800a003c0008c2b043629f201dc0011856001400792150076399c1178a830cae02aa01dc00116ea4852000c00100763994733865f033a0012000c07d1e3200042c3803b00fa00140078bb9176a36c41538e6d0b4a18cc54b829b1bc20a0476d8245084e109479b82a31cb21ce4a3d9032807701f4000803b1f9e39b415583f2807701f40008db1059209242f4803a859336c400083db00fb001400786651cce01f4732865f158501f667082c9242a19947338c2b19c208440008909212646fc3f28ca10502362c43b87830ea642ec03e8d87001211447f3943a8ccb338449b8db1046a08e471a8d8b12120aa472c835b05ce3842323d1c9193918ce000842184b244ba1edc3db0be61084893462d801a010c106427f8fd209fa2f4c281264d15a62ab85688aff164c14686248ad3158431243b1805e0ec22a7c4a5096e4a121fbcd2116190fae29e8c20855b221c522427f9cc6309c1f08e5a82372bbc3e64117822e046a12bc03f03f9017e02f83fa828f136434a86dc8237046c61e40818b0e0202082c5f90209046e0868c98822f044c0838cde822302cc80c410b96ee09c45a141058dee069a07dcc4d192e11dc64f40db88521ce41e8917e8103404c07d402d8b1e513a000c001000a39ac00780db005a042c10882350466399c615865b010204146508279021e0b743c7875903663384014810f1cd609e4a0c4081805a000408582351cce39b473580db0cd6196c1188e35000a003c56e82c919c20aac72c835b1c220ba40dc81c9148d00b608582111b1639ac13980db000204442d8802d0c8e42ec0d9807b00a201746708c2b021202040b381d8805b084473582730afe001400786510366338485f802c822300140078d8b1cd609cc54b8299000239b415582ad1cb20284670410b80022e3c73682ad021500b6615802d0235028608c80a081b7378400082a11cda24240d98ce081572e3c73640a180c607249a64089a446022201cc6d90e45008e12c8256800300140078db11cd6000410880231cce167c2b9865b0156328413c82a5152e338414c82970142036c11e8e3502220b7401c8791012e1fcc4c5833b0b7504460898e65259e0f6a050cc2b021e00a405040ab9b6202ac088803b04fe213449b41118156008c6d88001048e0a94670811700dd036e33892cf0cd502ae0118db10002092401d827f015502868fd83d70141008e002800f1b6239ac00080230bb6172c06d86550cba39b473283f7194209e454b83eb052d036e00080230baa172c2ed8005001e36c47358211113a20ec44d80db194209e454b8299052e090411f8c2b00aa043c01482a705ba39b43c886f90bfe1d445738ee31fbe01e431988830ad1008e002800f1b6239ac000821107ee328413c8a9705320a5c1208c2b021e0a9c73685a500461e4447d82dd1cca19441f54023800a003c6d88e6b07ee328413c800104222a5c14c824118560a9c73685a50052043c02a823f1c6a4d140f981f50ea2044403c8ee502ce05a43328d3d03ba0764a00814702560724011813325bd0fde6d88e6b0002036c32886550cba39b473285a5054a3384448803a81b736c41528ce101b600ec08c93e481b739ac6d882a519c2001400782111b1609cc54b829307ee30ac12180db1c690fde2bf8273000a003c01682a71e1e39b408a8e650193199406443f3966639621f6c0b30777048c8fa40fba62a1cea03ec07d1b0d03262d28890810300b45d3854e80fb0f5c234403991da003c48c4001800a003c7358db101920004733865b043a2a0a000cdb1000230ac8d88001185639ac471873114f2362c14c88e301020f5c1f980391cc1000606480050e6239ac07d80011cca0a9c736880307ae0fb4730807d1942043c1dd9295258d01f6471873111ca29e2000c0550e62238c007865d022a2a3415382dd1cda1e44401875102220f5c03e800100563b447c940fb9cd6238c3988a791b160a4c07d854f07ae1e0c3db82a71cda169478a858b1cc217a473283eb912224da1edc2a71cd903ee02a8e6b1b160a4c016854f0f061d4c153807d1d0e39b408a8ce10b4a224473240c99cd6194406486c301f6399c338866b0b3e15cc10e82a50b7633843d1879507b64b3c01d43db843a167c002800f18560fdc3428de1020a3bac6508259021e0b7207dce6b000a003c2ec88e30e6229e407d8c2b12720206040893681f7176439888e30ca20a9c73686651cca045416e87910f023bc42a785e9114a362a064ce6b01f6399c338866b043a0f6c1f5862d194209e453c80c9052d0fae10e8e6b1b1609cc53c80c905250f6e07d8e67043a39ac2b9859f0ce2194461583f707b6040c9c48efb1cc250ec1f543db8ca203ec73386710b3e08741fb8c2b00aa10cc735857317662edc002800f119e3284087802904f2241448091fb05ba148426583db0f22150c3a887db06ee01e2467c045054a3384472912087ef30ac7358573000a003c6c58273005a233c53c8f0f0f0a0a6408487a319c216f4462943a81f739ac002800f0e6223a461580fb054a338473588e30b4a35c473091b107ed23ce0078a7c87ef29e46c5829900720f5c04040fb9cd6238c53c866d07ee0a9467080fb010200fc14c48e991c629e43288055054e39b43328e65022a0b743c887810a9e362c09681111942239613f803a91c7) (ReplayFast.packedGroup 6 0xe9c7ce889c882b45bc3829144874f003c5648869001e230420a884b158e003c44984e702ba0e9c43585d9117d21ae435888b801e2aba435c4c920e50e9e1d39073099221ac44548c1915e148407487d5801e2af220ac00f158e13043ea40e981d21052434c00f1592216e2a08869072a216a434c869115f003c48981cf112522960078912913f10ec55e489b98120a62449c7490fa521fe02280d88c2b22c42968eb90c2a15c243ec379121921a6290897290bb18fc31d889689f317649c4445188a213e23fec3951ced1d7e839889e8d8b32d464986c519791ce67008e34880f1944203433b8676405a10bc2170ebd160e2e5858287ef09e439c42c986620b2208dc11b07ed1d9608187fc85f30be43b24073802201ca420c7011249051e35b8146905b004443e48158de6232a3fac01128291fb692991de8f8b17fc9564057858a015a3dac4731f45087e10f91fa8f2b1c04760476d86024dda39ccdcd11ad1c4e35d905c8e1f004472c4705867e1c1237cc8b110fd1ac626f8a68817312c405c4681a3a2317a100c201108118ae2ef87f487eb0e441fa45e39192258229bc9bf001e2932276c00f140d130e647895088b74bb49d3444d902a1ed440e4425948a003c4db43f58f4a0fd47748f9b09de13b4979442395da003c51343f3801e26e21f2c00f13610ed60078a048767130455941ed83da07ac00c42d789b21b72168c2c311d509962218aae837f10d42f180e309e2438a0ddc25f1bf906be26b83b481cf324c13c8e4c81bb0a746f8401d898641ea008c01d0f2a0db407381af0022074c0ea8179001e260c51f82d7109500463ca801101ce06bc0dd84df0dfa1ae453493032276528429586b107020d3c1a6834b01ba25ac41688cb18ba079c5ab8b310fd906eea2e81d6835f007400880e7035e07540078ac312260b4c35841af81ce00741b681af0376194c1a282d08377212c0e981bf001e06ec51f41af81ce14ac46d879481cf00743ca801106da0e0c07381d304ca52841a7834d03aa52841c286fd2276137c585862b10d20f941d981af001e536c4c341af8332226c0d790990ed90ece007898f15322b62132c1d503a6003c32983450766212c854845b04ca06641f9884d131a2c1455c43f3801e260c8d18ac684cb003c524896511fa1f32073c795003a1bf4008853906da099426f86b9294244eca2e834f03ae0c1c073846d215214a428c8ed70836119432485c9079a51ec37240e7a9420e1400789131096039407343e5801e25943e68fe10df1099600e80110f2a0db41f981d107e61384315800f15862b145638913064a28fc345826502b242a42948423157a113455783e50eee4602211d0a9086606648b6885d0eea205439c84250e1d0fce32983450766108c42543b3801e11d444d83f285af0b5ca8387128377003c3e2898281cf066482b8f550375004607380110f2a075400e800f12262b14a0182bf857e29f2073c01103a21e540ea801d06da4e740078abd122628fc13280e72152532c2198537155d09960078892837f003c524898d1d5e0b5a008c795273a004400e800f0e56260c0df8ac50d725284a2d8385158e3b1c88b8a3e837f007400789830f2a4e7455e81bf1096532c83181d307662aba0dfc6c3037e1ac413243b399f6244a132c16708ea1a940a5834523d106fe00e879504b20e0c295888910424e74008800f0e562af45578a3f28b60564075839303322b140df86b3099e1dd485185bf1226411422f88d2833b331c66a82f3199500764ef819d003a099435842d187021ac429587950dfa14e423690a909aa370c6af84550766243a132c2d1140100763ca939d033a229429581d503a64194253900d0dfa128429c90a10fee18f422f9303115e1ac41c0834f06960d1422485fd0016007405a86810e4247344ef831f04c906764528795033a2302434c53908da42a4294845b08aa3b5c43491df09110f6e0ea8954833b074c22f81d52152067426f94a125260e1434183db13be212c3e4895487b726f437c8fe1129506760a58345033a3abc1ed8a128d631c0c358419d8d86277c5028337033a0e1c0e8839b120d2376a2e8a0291a742a442547958f2a281c4ef88a503a60db418f838f1f1a43ec4d848cf88a6137c6f185d9031a3e12407c80f17c522964ef82c311cd22760078ac4913711d400788cc8e670cd41c887328277134c09d833b23cd224e4258eb7147d00ee1b6803a9123003c5014883801e27ba212c4f70849217e07385368f83060c7244537878a133c29b81590d6653e43e0485da17a48f4898484d944a003c57447f39416003c56747e995ce003c51047cd9496003c4de47c586620b5a3cac54103370db40cd47918a46212a3c7c39d06d51e0699286f882db131c09e816c8d630e0435847398a4e24d2398c893001e217a395c88f001e217237cca43001e26d2342c8f5001e2372222c445155d1996191898e8ca70c947574407880e4cb2319c8f51252234c9c6891c8bd30e5c5254425887e44cc40291070d92194c3e243f396421a940a58d3087b728944af813f0e550b5e0aa81990a4a04f47dc900685931acc841419d801e4e3c4d840ab801e0b5c16d88de80fb003c500403b800e277a002c10d02262f3a000c00118560014007803b00fa36c47238e6d0156399c1178657150502ae01d800100fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71476942658dca12ec0e68953023a4d64132876f1399046e8f78011096a1b9449a909d0a3a04a4946811b1a8912d63fc88e3032910f699f8011005a0e0c14591ef06a620742c786d508da12049a1853f096a12cc21e8967032a1fe4372481d805a0e0c145935c8dab00b41c1828b26ba47bc0a3c58f222100b60a3814b030a051c36a8383051620744b5802d113925ae35291c51c19257e008836d001e257c540481d87060a2c36a81470dca1a94706881d0ac63a9240ec3830516051c36a86e50d4a3834099814f007a09341a5881d050a25ac2388e0f285525ae14586e50d4a25e240ec4b30dca1a9445845a1842220720a3c73112f6136436a838305160a1439586df028e00b437284b31fbe3a942f9896b0b4125ee1c1828b266e4cec4bc48b191622eb24bccea51c1925ae1a7896b12e738e414e8dd492d725a41738e290542372a36ad3370da925a66b382a11b31257e007884b22b228a24aec01106da26b44e089cf139a3e2c4e346d58e623a942c3838305160a14395933f0dfe25741b5850b0346383491893f50da21b544b3814512be3c6c1e785e492cf00440ec495f8e62142c28881451e36057c7e8881292bb3a941c1828b069e25722d0caf50b424fd24aece0d24624fd436a84831896243e5d68b8b05ce2e8a458cb8b06022f3244cc01111611a0650f8399136d187e4878681088e0c0c1808ea50c3e22624a9c211041220d2138cb8b04e22d324a7cd9b1b1e11dc682494d929a097c39bccbd0e6e32b24a6cdff1a3211dc6f649499726097c5a548999d4a0b8c6888d17001a0c048a38cf08ae715cc10f446794aa226221ec53b08ce10f45df49478e6253bc8a8476d98ba243c38d86810eda0c0c9bd461f84be31122b5c731164e187c2b585f314650fde130894705d20fda4a3c27918d524b66ba894705d224b2495c92b1292382417b8e4a929324ac18182e91c49251e640825f1b8d24b69e18d149257352469182eb1a5d249e241852e888f422462b443d888e2bf4493843d1619249e4968447888e10ec21f892a888f249c2238afa928b00447db494184f2318a30cc61906350cd6266833524f920de1c283608f8f14fc28c4741906e1d0217cc2f90f8d24fe0f581e7268a474c18d42938526358c18d493b8aae48fa49ccdd504c2393249bd25703ee011414b437986f2001a49ac4e71e764a7a14bcc6f052e0c6a143c287215524c671b8d3f05f6395a492c3892341248e2658a5727312486378950487eb11749f7439187ea0e441d0491986e638d2460c6eb0652230218dc31b13a122fe10188be893b4fac761849c922b0a9416447718ee23e6232fc65f11fd2446a8c825d04ee37f2486c3730fd1227e44f89099582003c4ff489f8876227c483c00f13f524160f591ba920728a400789ac92030a0c8ca48ff9d0a196432e8e928cbf195c32f8e8a820f23fc083810d191523fe66d8113187523f605c800686670ccc19b89ca91f727b41cc89ae91ef0974623847718e5180605b917d0c02146247ad0a71f8923b614e8dfe8e1713342648952889b147c375844d0e1523a614d8dae903b0bbc41a476f8a3e23a4375870b103a3f0c9c884cd0edd222e44591e291d3288c16089ce81ef03dc490892a85f3346c17c82fb05ca33ca472c6bb157d238e0ad8f2a91bf239c05c892a91b741b491748d789b63c3492193352981234e92190810531232e272884a90cf219c1044765a5fe460207bc0f70eca2c32460cf95054a23da407c80f0212043c62148bf9b5e089e60382271aad22c658e8a3b163522be2b185cb0d7651ca456c5cb27f1227658386e491272f2c5de847716d9223e17d8d4e8a4f1bfc78d802506ca0b840b5447b8a4e0504348847a86ff0c841bf488b82aa1ddc7f1816c90fb0664435c6b328e921a66f8829b1b71216e3098eb91fbe4bc23cec75d00050c9e3ce8223064d214646f89cf139225cc4e347fd879a0f4423247b984122dd49a485570d764ac23d0cc39185e11dc5f9479d97fa084c603476f929a0b044ae4615a026444a2e0c55b05c50ece10482070ac6005417143a792b6287c50e89c7065a0e543d0913886ff06643ce90790926466a189c37d000d0bbe95b92d485a72a3c05c89ca857f400c4e64265943e1ff450c41ed86fe4e8a074c015231d02e607480b9001e09943dc8ac720060bba074c0b9112607b407486f1034627f41cd81cf02a229c41c086ed06c903a615f80e9001e2bac8d38ada83db07b400791a720062b620f6c2bf001e2b5c6ee8ae88173224c18984db115e09942a081cf18b2057400781ed057e0e9c05c8a9705a62b9426587eb0fba1f7c3b787d710fa04e49ea848a81731bf40d1853f281a14b423683810172520c25e86030d7e1af430a43a7801e0bbc1d3900315cd0e9e16388ae8627003c56188af088e212c26085210a861f742df904505df227415fc0e9001e51745644265907203a6449826510b622bc290800f01d22af424f82be84cb0ecc1d3852d116222bc00782651116132429085470fbe1f5c3ee876f0fb63e6c447897315860bbc562839520ee43bc34184fb062621421d3c72d001e222c26483a68767003c457826510b60ecc4568a710d061704425475f867e4fda2e0c1410b810ece00783b30e5a0e9e3af83a690a3214454b47058b6e207a1d3c705074e3552382c00f158e) (ReplayFast.packedGroup 6 0xe2418f817902b20e041b683a10f563f0c3d2879b1ebe13bc00790d90a8e27cc4aa872b06da46d425f838902b20c7c249831705be28b4264800f00221f8c8db89ef063e003c008889f11ce433481d89c293e70e2418f836d138b3e944254179863e0e24007836d157e2b3456783910d720e0c0bc91b507423e9424984c90f4a27cc3cd916f207627121c8c36d063e2afc1c884ec959f0db455f90d9157e0c7c1c4836d15ba3e945674add86da0c7c55f8391001e258a567cacf159a003c1c1817912b12b3e55f836d21b12b361b68abf270a2242561cb7b16fa4d246a94abf80222422404c8090a262c42516c161130d03c64c580f100491e56516948286470c7c1918950834f1e540d349f583461c6c795945693e309d45a548ff91fe282421b89f491ff110421d89f08cbf197c32d88fe957726940e549dd848219c2261c9e5098627b23eec9dd0fba256c50e9467143d1f7638585e32722147c3ee87df1f063f8c9f9950b12c527764f289ed13d627844ee870b0dd610d460245e38bc6289a55cc045007e04aa55ac00f01722b82559c5c726c12ac662182a518d12aae2bb83e1043d2a9e6428c5305ee32f2552d3b90c492a8695d812a953f1cfc1a04a9d89b2312a4a3c4732866107c2b248db8a5a3ecc34d81390e4a0db40dc425984b2236a3f2c2590fc9187e12c861e89eb096427a456b84b215aa18dc947063524de12c893695330964932460184b21802469c8d306350246048831a920b241418d48f584b223d2293c52706350dc61b8831a9137226c18d456984b215a254bc2592031218e12c8862820b0964082411184b2044254ac25925691d3612c874c836309640d84a8f84b2374a546c25922052106420831a90230964408416b82d60c6a275c4eb063529c6538831a82e709640b9486f90de0c6a541cf63063529ee69d831a94f309647974a7784b25222539c25924b129be12c931094db09649394a6b84b25202534c25922e5299e12c936494c3096459a4a5f84b24b9a52ec2592671296e12c919e834f09640d34a5984b2372206bc25901ad0b2e12c82ca933b267418d4a5784b246ca52ac2591eed293612c920e9497096499341ab84b206aa51ec25929a127f612c89fc947709647944a3784b2499a51ac25922f528cea28831a945b0964a164a2b84b245f2512c259239920b6416831a944709648a34a2184b24d3a49ac9350635286612c8f409423096495e4a0b84b24b02500d2b3063527de12c914293b7096477549d984b244824ebc25924ad274e12c921293a309648e749cba3ae0c6a492c2591f99243612c8f4890b709647a6483d84b23c0a30ec61d0635184e309831a8deb0964754428b85160c6a146c28d063507ce0f9831a83ff09640ff428f851e0c6a144c28906350e061c0831a85070a0c18d4285850a0c6a140c281063509f613e831a84a7094c18d41f984b207e20fdc25903f507de12c81f68c23184418d462384b2188a312c2590c49037e12c80de85330a6418d4295852a0c6a30dc61b063507d60fa831a8c2f185c18d429185220c6a1c1c2590705034e069831a81ab035418d425184a20c6a243c52909aa00447d9869b25121a5c34f89450e46012c37a8fe710b6121a398c73106351a7e00892710d3e4bda41dca11001e2b5203ec07d15851f8e41d87e913ce24344f3851f0d720e240ac831f236a24941d0849309921a0c3d289f70f361f8c81d883c939302e441d425b9726097412d8b76937f09dc65949b984ea09745e949b584ba09dc6f948f7909611de4da827504ee32a465b8477189d03ee5ee88f701f6097c68984771bad23de13a88f6936b03ec13c8d391cbe11dc73448db90c624da188ccf919e60c4467747e58fca08e433547318e62236a482c7311209216e398885a8a4f1cc429346158e6218523afc7310ebd2176398885c81031cc404045fb8e6217ea06dc73101b526c6398924e8acb1cc42b2444b8e62112a4d5c731146505ae398816a92db1cc44b641618e620582275c73109d5225e398889693531cc49cb49a78e624f4a4d2c7311fbd1f1639887c493471cc497a499f8e622cc24cec73122a1266e398906a89e71cc427949978e62461a4c9c73129d52636398907e81df1cc4077498b8e62431a4c3c731209925f6398947c92f71cc471949778e6248da0f4c73103d125ae3988ffa92a71cc49ed49358e624c32471c7311dc5228e3988f1a90f31cc48b448518e623fd240ec73120d91dbe398901a8dff1cc47b346fb8e62404a36ac7310df5193639886fe83431cc40d0461d8e623ae22b8c7310ae1009639880248bef0d341a59492896b46fc608448184ba2fda21ec731030e228a1f2c3e5147d046e5588ab5159610dc56e402d8daa00b426c811a805b207401683830516193208dc731103a163c36a872b0d2a046c2f988e50ae1046e0168383051621e408d430588da12049a1411ba89a004436a881d0d2a163c236802d07060a2c142828f0c0e4cfc30e85f7087a507427e851b023609940ed846d06da23f40ae819500220a2c25a91ef1e5600341828953240e214225ac46901ee3512182c977060a35142ef80f684cb00440ee411b802247bc1a9868306da046c0ec88fd04ca22e428e811d096914760cf8f2a896b1cac0279417096a12e40e680f500ca04841ea904f138512d639884bd0aca)) (q (ReplayFast.packedGroup 6 0x373c1538e3f0cc623822c2ce1b18fe0a9c70a41cb8c321cac2758adc829b1864395806700ba09340a685b3164619dc4ce414d802a002423f86a509ce053200bcaf5035e089c02580370c320a1439581cb09b2005c0348067040a267433b84bd0a171b6423f86a4802f0a140d784d915ea005c25384bb1fb1005e0d780370c32005c107915f0b6243f200bc285035e089c26c8af5006e18642858017073a083c8af85b50db2071c25e450b806e185c142872b0c9a16c48c28e96802f0a1400b8285035e089c26c804b039600dc57a861906d604c4107915f0b6a1b648a492e089b314fc29e844d8a12142c3c741cb95ea11340e58206889b129c25993488397019c03480370c2e186422693f50d462f140e5444d8ac60822113c5ab21ea00dc39585ab133a11c4025828b044e383452982392692062c36d8348844f00dc333804b0ca20a3c37382130dae08e4793421389b2294470e41af809600dc3288285051e06bc113866104262a74373844d09b313641738c85054e386226cce3d054e324a226c04b0dae0bbe0c183448427012c145821304420c5c10883271b5e061c36b8348844f06bc02580370ca20a2c14782271b4a319c17a82e71b7636b43738db5054e0844158c7d9030e0d02113c1af009600dc30b8651050a084c11382a70536371417a8a1a854f044c019858503e23c3c3c1800f0f39089e1478cb4835f06bc01b86671b7200dc3308667050a3a3c1588df0835f36f401b828505360a9c6f786631be902064f6895113d6323c4f2404b806e06bc02586190d060204a2e860700220db447e89df140a27fc5038387089906be040804b006e185c30c828505160a3c33c81a300220dac0e491ef068a06340e7880f11bd0206145804b15ea00dc0408667035e18643528b6f246219dc8f783450686136ca3d817d10da08060348fd8835f00dc040866700962bd4145872b002213ac0ec81db09ce452409482ef124d020600881d90022076c040804b006e0a2c14781af06861b5c3378b8f031a1f6449341af835e4adc4298926835f04ac5b889270402089c432408185160a3c008808102362a8404b93588103012c57a80370c221864142828b051e0cfc35284db0102046e00881da81031cac0088aa102fa02041ce8b6f22ce50aa040c53d22ce21b4330808080970a2c3a04037806e046c0d78011039e1f3c00789c901720b1c48b4037835e0a141b6801900fa23f43e7828b00961d042c7810306da23f43d58ae1050a0a3c26c86d7251e17ac01b8d470cae35322f5c5eb1b2500de01b82f31b96321471180ad23b621da3d5c71b0e81046e1a5811a860b364c6a3830b1d31046e00881dd035e14fc57087ab0e36163c84a814706a63c040e6945d0dae048408e80f5060a01f41ff902f0c96046a3d5c04b050a0a2c360c9f3053a122e6b38d19061637fa0d7c01103b22b840c6804b15c20a2c0d78211064e0ecc3a08b6f0e362bd49a486d909b61a920d7c04b050a06bc360848b1a320a8414d829f1a9a34340d98cc68d830a2c1428d6705420a6c14f8d991aae06cc665448b850a0bcc6e582a105360a7c7148da9036633520d7cae1050a06bc38d858f09163c020d7cae1050a06bc245c33f07660b5e1a5942a835f0a2c02589ad15c20644142872b09160d0c16b8381069627cc4768acd1f8e12340d79337267e4a3c4d886c109fa51ec76e8d0289172b840c8804b050a1eac7e3848d091613f42828591077a0d2c00688188f5700444d681db00960a2c3ee838114721eac5668d4e94732b346cd47ab85162b8416b819102ce0c2c5e68c3914721eac8b3886d1f224d6a51cc28f197a04849c08ced1d062e0451c49ad82fa2b824afc6130282003c53f492791e6184a3eec95f0c25105e20b85188c370db43f18613001e35bc5144613935a05e44e0404b95c2060c02544d98e364cea16bcae51741012e570872b02960d141a084d905ae1c6c30d861325122694025911b0db90b5e570814b068a13643ee91150e560b5c2828131114648a401e89268fbb4cdc75242d795c20d040a5846d222a004416b88ff0a7e1f74142828b267e083c7c8928f14ca2a7654e8d5105ea372c1588da8953b38a417a8e9e924f2b841a08345222a0a2c36b8249267e083a16bc01105ae07723eec58f09063c1a16bcae10682090c03683450296181c008836d013623fc094811d0a7e517447e87dd153a1404493842b096e0b5a08dc11b1d1d2b965c482f517952b861c0802c95bb19dc91842ef85de1f62567c6b90a7a004429786fd29420d3c865940a959b2c7c1628b2094cb359c6cc82b11aad298e29d938a94a72e8c5c582f5179929461738e42949f004447f430f8e561bec39d830f0cf128c6326836a945b060c3a04a1b9bd23b846fb48ff830607623a0c7411ae623fc71549f39cf236341858d4093df38146bb82f51c8123fe1858d2690334cdc62582e327511f8e0088a3102f22a023d2c36d22b2212a08dc11b001e23fa21bc011023605e421b8b0d14a610d4532443780221f8c3d2843714a11f8e220843b149d1eae147812a8f4b00445318179159513be4d784e514910e466e582f51bfd0cce007833282f305e41c844938112083a1c4c5db067e206218bcdc11aae0bd46d4417982f2003c00883170712286c9c7838114390e261b6938511220c5e007801113fe) (ReplayFast.packedGroup 6 0x14f4a5086fd0d7244ec1a786e50c92238c2378695025e0a245678dab154101de1c0801103b20cfc2c181db0006025c273872b0ab21c0412990ff009626ac35c86430dca45bc097843700ee1184434404b8022076c0ec8097067e004c03e839d00960e1c47d819b00a20484315846708820372028c2a9053a3342025ce751bca19747388121053e339a001c01103b6076404b84e7067e176ca018389049a09f42cb8037000612e40ad817502be2354795872b0bb609340f988a3073a083c1b588af0a06122201bc4e7067e1cac42894ef0925000e00881d9067e076c04b85db049a07cc89a925323860a2413e83892806194408184e702ce084400980371e3a053c23a844d0cd606cc1ce8fd900a2012c1ce8be5005201e43a787530eb21e4c16e800f0005012e5f2804b005e01e43a787b30762333a025cc3f053e31ca01bc33f012e176c12691350b2e0e2427380150286005e457820e8027004401b8619002e004c919804b030e3cac09a817703b203e40ed404b802e470c009c04b030e05dc0098017050a0a2c3608ea50ac6293c99441df853a27ca0c3c04b006e185c395836d030e268c47e418782ee012c0098017006e185c30c828b0c0e1cac4d18187002214fc9e381df10da073c0ae94ad22ce06448fe41df83960db40d7c5e30a3e06bc1c383348397004450e93fd143d06be9fe896282ef012c0098017006e185c30c828b0c0e1cac4d18177030e0ecc1b688fd002206bc0e789c30fb201bc41a41af80220db41a083a7106a178c0c4d3fd139d061e1b688fd002227b44f589e50a3e0f1a0bbc0370c321cac30b804b134605dc15e80370e56185c02589a31592277c01b86190e56185c02589a306da001c1f2897f158d05de30987e3001e2a1c514897f151105366c681891ce5019e36f87610db9012e1a58016806735ec1a04013806e005c019828f050a199c395801106960d4ca15823b041e3c6409581db0012004c2254033802e0a142d582d6802f00dc30b86110e5600cc03386fb002e19842d586d50e75005e033828b006e18640bb86170c22005c1878e0c802f019c1458285006e005c0198177030e012c30b872b134e2bd40a690ba80cf00dc01980670b621984147828b0ca2005c33186110c9e103c02581771c1a1b9c6c98c611b22363c08983dd006a15dc1b1418b830207720c3c53d0a762e1c5b94177850a061c26c8176830f00cc00b8037050a0a2c3958471172626742d88b8482ef00cc025828f051600dc3088617002e05dc0c3828512d1061e39586610cc616c44d3864f18c247746cd8d93022615d40c382372571061e2078d930ca22ff401483e306c6363c8e5923b213505de18e8033002e012c09c80370c320a2c303836d0d061b9c285830d018e4d243cc82391036019c33183ff1b262ff43868d9107c62bda033c017050a0a2c4b4405d8df6502a029c39d286d00f610882b1106900ce00b82850516355c14d8d66802f0a2c00b85b7006600f4124805d00ce0d243618053006e19441478317042e4c22033c05d0306012a01ec05d0096060c019805d00a6005c02580370ca20a3c01e8067068a08442bc86c3041e166c3ad85bb0fe21dfc94b817680cf185c308872b00d2019c8458205133a0d148a58509157500f61a0805c806700cc02e804b007a061c80e818b00a60a1414d83908317014c1458316806700cc029828f261105de5f082f517a9031e11b93488067005c112810300a615e401b8651050a00cc94b8f0f0f06003c3ae80c7015a0e4202ec28b1c1a014e0bb805d009600dc37380170af218643288285051e062c029859b22be16c436185bb0fe21dfc94b8c73054232aa029c037031605dc02e804b0dce005c3288285051e06bc1048e810cc615e41098ded195a39ec11b80ad0066044c6178f0f001e014a0d7c2a11bd9062e0bb805d006e005c2bc81df0c320a141d181f10f0a1e8c0c5859d1d4e4a9436183e122be48c433987ef0be230546e592b905ce08dc6ea418b80ba07c43c187b702ee00dc02586e7002e1864328828f03961b0c8af86a508ea082446883b103160f740d741cb80ba07c43c287a302ee00dc02586e7002e15e4328828f0b76154c2cd83e107ba08240c581af8cc6084c11b8c30831738a461b82e7046e393a0bbc05d006e072c02586e7002e15e42db8285051e06bc0bb81e1253e062a0f0c0370c3248c4339828b002e16dc0bb824700ba185c33c81cb00961b9c2bc8651050a0a3c109866326a608845498daf1c7a375472783a303e217c40f04221a8560e741b688fd039e0ee20bbc04b0516005c2db81770492061c1a2804b0516005c2db81770492061c14782850dce01740d78579031506be2bc87f10efe07c494b8c65053631ca0c5c6c3006e194439585bb0b36267434a814a831336cc10b8ca482ef012c0c1834080bb089400bc04b006e1864142828b035e089c00b821100ba2bd40c48b2f029a05dc6bc8221183d05de30c872b007a4ae42b1915f02ee0c6a0c4c4d90a164d2202ec2110602062417a8e0717362e649a482230316017460b418984222f0418a8bc304464d24619818900bb00f402e81770691005e0d78227002e161417a8e988b0b06bc1138e2286030b9c1808e20802f06bc113804b006e1944142828f0dce005c2d982e71b8a161433182a11c3d16ce3288e3b191a))) (q (q (ReplayFast.packedGroup 6 0x16342ef846d08e21a9c2368893109501fe8e481e70a1e12ac27f84a12362382c1fd812527ca2e4c85282890af207d404e823d046601fc157c72721fd01fe287846d095612b425784ff09421ca437185771642504c03f82af171915e625584a123620fec09290a527ca2e4c0f38e0b05124d9c2bb857906122d3a2bcc29f16b115de14f8b5a8ac32c840558b1e8aa7097c12e8b428a9f0b444f2453b821e0aec017426f84de042a285cc7504ba326a284cb8917161462137c26f16710bc63fd813305e103ee07d884a890309bc24044d994de0b8a269c01103361a02035c4af095611cc03541fb8b2601240fd44c1802214ac975449d8bf2164c312449383ee07e400685c0891312248ea417382e6002ca0344898c8e244219bc561066d0e2639283890e4511f62668fe527cd0cde2b38336875318642d140db9622144c320845723160ea42a780da88cf44f482d88e50c861bfa18bc31711f510e621c885e889b011431644378b9211f2017c02f155510b61138a58881f0464a7443f78c2221021edc52d12410f1e62e8294876b1bc47ae8635130e44ec35c905881b7036c4d8416ba47205aa1d9c5ad0b4d0e9e64e829087230b0c1c7c00f11ce07541c784df03a641941c8804d0e5a00441ce922687231cb40e9831708be4c0c0ea8391076a1bac007839f1182255a1cfc0eb0c6e12721c7c38f05ba0e460e983e4871f0b74448931b001e0f6a1c6c4df00222514391904307131bcc4cd433793360c6e40e87268533316c14c430f8a0650fa180c529002244dc43d8f211df6316c46942f59566193a03ac29714b60a4a035c06b004901c60388074856330ac61c8709186908de00e814d829a01349ce82368547277c1be8ac6846f2b1c4ef819786fa23f20a6c453061d00769ce804d0cfe007451f89df158e2b245818912803b00740268453158a3e04425401d83ae01340a6801d119e2b1200ec197009a28fc4ef801d155d065e33f804d158d053633f804d158e01349ce8ac9122628fc578819913bd013602682f4820304042a8404d8546065c026937d20020e249ce814d08a607ac0ea811d056208dc86b85c30a02141418082811e6e267421484b90296013c07782e185c204da180c45303d60ac4180939d0cda18a40078a07140a255418d83e48563004430c882d0bf619b211bc301273a0c5c007823714060cdc15842a388a6053405b89d2844b228c4a94197829a02dc229819713b605cc334419788a6065c1408670832f065c1c483010022114c9ce89cb062e194415e839d10b20a8a0cbc04d071205340cb8efb016e00440b98c5a832f013477d8389273a0c0418b8453002207ac4e582530532185c9c0852903aa4b9486b81970a2a144c0089233254d065e30b800f12a6065c501800f044a4c9451389f91e9e2582026c14d01e60e2405b830103d61dac011811d273a004499093750b1617141c6804d05323cdca59438d873a149a1c4c14d060202dc08c8f2c846f003c50a87811425053615b8301273a0c5c0a68b15273a0c0418b82370786114c29a838d0d5e0a843148de7104a20a43bd83e5001e0e24161823903aa239a1c6d39d06020c5c0a6889087130554269919120e1053622990d70a0208dc36183d306024e7432883890bb61cfc1ce9363050246fc0a64389801e0af44e1436388a60a8219ac1f3053108de229842b0a0208dc2a8431b86e61cca11bc4e108a610ac28090d706024e7400881d7062e0e7411b4317871a0c561c785368473003c4aa42379cb2339c1cf82a51c7236cc1a38237047204ac8df8670861f441425084a5061e10ac2898a2b10590c3e295853903821804684430183a60bd616182dd801e239a16bc2c311dd0896007822512950ac63978d54854f00448528c5a854732547298d81054e3952150c42f085a12948cc41bb817227020d3c0e7070500160028c411861039e0d380e7063a29744e8871b037620f4515892c83771c7438a871b034e039c52e89d1107a0c7449681bb06ae14645cf82e916d106ee5ce82e916cd069e0d380e714ba165c41e83f6835727a405c8ade834f0d440738a5d13a209e464282e918a5039e1c18a3b14ba28dc0d580e704621c5438e81bb06a206ec1a681a71cea0a8c6df41a78542069c13c8b3b05462d12150c279167906ee147827903750a3e63d82611971039e52e8a3b01cd0a2e5a08279175108ee0e792ca800b310400241ab8a0a08ec38d84f503550a161308941054631c211dc2850a0a165c0f38683047606c490083570346065c008834f0c2a414c1458887109605e41b684c11e963ac48c989ec851714dc425838f09dd08ee1428a5d068a08ea142ca37050a0cfc0d18966850b297411dc3571ae9089e11e94bc844b0cf40b3800f137a14dc0ec8225109613542948770844b0e3c80a422382461db2102c20514bd088620d85fc831700440c5421786ae069a109ca4b0255082639082058a5a29ca0f8c31d1c1907a68018ac483c325740078a8714523f7454441879c2638e20bbd3511176065209ac12305290376009872b126a0a52044c64d120a0daa03bc2510049012e02586590cba3a6a025ce8d0caa3a3a00bc4e7067e022400b40038022076c0ec833f0122000c04b807701ba012c13e835103d247bc44086950ffd037603b83810022076419f858303b6000c04b84e70e56) (ReplayFast.packedGroup 6 0x50f211cceab23e9051e26f86b9250a066c39580a916161a4c4cf40c789be06e405480c7002204bc0a38239052109be1f594a0847314f458587f72121051e37e81b9028e137c35c86e5015244ec7b78eac837302a428187cb2275051e26f80a90022051c1ed8b0a828f137c2a8819b025e01ac39580a9161622d436b913d0d2618742cc84650b5e1002063c4df0d724a14035872b015213fc23883ef0aa221e4063807708c9031e1f784df03361cac85988e50a1e3d7423886b9250a21e42d88ecf08da11cc097801105220d6c06382491ee650f2063c50f1eba0d6c03594f500220d040e8818d0fb2051c0638a2f0d0904be26f86b9250a02a42b584212279042e1378275021501ae09784df015201ac58580110a7a14a485490b103aa06e422a86fd00e60c0414b913b11a617fc3f6412fa8ba04ba0dcc4df024e1542097c1b909be11542a88503227619140cd850126e2146c27f81d5015201ac58586830d72004429e820f025e0c7436b8341219a0abc55188b5061e49dc0958427097a054c1458238855f0a6414983ed049104be0dc84df08aa1544281913b0c8a066c27f80a900d62c2c35c80112306444418782af053202cc1dd8119025e3b2c43842af833606e426f84550aa2140c89d86b90dca075428d84ff0d0614f42cc927723624dd40958427097a054c1458323047308e4887884a847308e44a8428b83aa52841c2800f147e003c03591650eea16fc14588331d8e2b62145c00f1096260423d898e837302a4035819b0d72502c43a893b0d5101ae26f819b0d061cac05486b9002214f4378852b0d62121c848913d26061a4c0e981d5225a4cc41c284210252049c09087311ede16c447285af063a0d0412481f3050201ac25e81530516277c4aa81b910950a2e007828b1096260467189648517418442541b98f920f920d6c7c30831066e35c940b00221cac463930509be02a43fa8b0b051606e446385a500221cac98284df01521fd4585828b0d72066c401858d12ee1f144cb419b89be02a43fa819b1616004414c81ad0eae3d720d6c8c70e56004426f80a90fea066c585829901660304982828b171e0f2418e839b03aa0eec0d6800f064e270a0d6c3e51096260c0d689de85171ae411f85cb0baa1bf4a5082930f8a26aa0cdd305118e1cac008828b047e172c2ea89ab033617fc2f9829283371cac463828b0baa265c982823f0fea02a426f801111c63f2c1ad819a85170a2c46380a900221bf489d8f151db2200c2ad82990526216c226889a85171ae405488c70ba617243958977132e26ac3e285df09be1fd4585801103730a4c0dc829683372c2c149414796b22d4c1768b508153066c05480d185ba244a063c743001e1c42054d45d21fa18e426f872b076a02a49ce86b9002214f40ea845f20ca418c27f814b028e0c3c145873f0bb63bd49428625237e0a0415780d10256031c159800f0c110ace46682a51a150abe08e9394851751741a08a932282346c36692cb24fd051e26f81d52526117c87e86390c7a1cac1da880b028e2a7c8c140a9a9420e14a2e828b001e066c26f872b076a0df43e6891d033207543329063131e02a456c428b8336137c14582b3076a0abc4f542b3905e53dc43042af8336137ca2e872b076a23bc3e681d502b20c7c832896120c64a4c28d8a150d06443a145c37313bd066e161945d02064e743a180fd03361c0c00882a319c106e69b38885118d066e26f872b076a2b1a08fc11f06da0b7447380b903360a2c342891d22b20e5c494905f03710a2e08f82dd11ce02e434291bd1235066e08f88e701723f7447c411f80221cb40cd88ea817f17fc335406b8a22143405f806a81e3143c27f8597055d033e4948a9b058e2b52045d31f123a0b1c5734077a1ca01da043c1d723ca076203fc66724f101de03f9023019e00fc03b8a251446089c145858504f22cdc1818b4880ef079c03f80cf007e12ac25091b107f601dc13e808700221444287850d08e211cc0ee808b004a02fc599951e810f14442868473010e047c05f802480ef033c8d8847108da12b4250902900ed023645a86e480ef408c067803f08da01dc9a0823d109615e4159407780fe033c01f81e708e60a5c046808b00ed023628784ff0e5201fc14b84ab0942033c8d883fb007e079c23984ad0252077422c86dd01e2023403b40f188da15841a488951755033e06780f1094212ac200858d204601fc238846d14aa154c2ee85df17261a9c93c88f681e3033c25084ab080216340f3847108da13fc07890ff0d4e172439840f1a04603c406785770af315e45b582fb175515e617e830916c115de23682b3109503c606780f1050215da160c2c10d9d15de288850f08e211cc171836881e312842558401019e01fc14b84710b1a08fc48285c90685033e25084ab08020ff4811807f07ae11b4008858b002609f45c980f10b363dc49e385770af2160c2be85ef121202b4425860d1bba033a2cdc01107ae12bc76a81dd02062a4c2368b6116822ea45d288cd001e250a078c1e70a22143423984ab095e07cc11f82351daa07640ee80f1024202fa2c5c58d095e07fc52a88a90bba177c76a858b0ca60a2a2c5d279129116161458b6706062f1a2c1cb3716920bdc59f457996ce2f1c17b8b9c8aef2eec5b282f7172d01fe72280450956128403f8401285e)) (q (ReplayFast.packedGroup 6 0x273405c8a90805700ac10f41af914628c2040c1cb06da23f400881af01010c860088c58863f0dfc49342d5801e0e849e28a068577003c4e389b705aa073c475428584c22e0a115c00f06f21e9415d42118046436c547925c82d3139c0ae8176828b254405c8988823f11b49f040d38702016a02ec011066606e202dc11f00260174706835100b61a3c14a405b8022016c02e8e0d06960d44458811f00260db475280d303b623f4065897282870a7471c40d38cfa11b4099872b052a3c94069893509b61dbc0b4405d80b6047c2c48f4321fe19e435288b91e021a8c241847f0456243c23a811f00261cac008836d00ba528c10880bb0432032c32988fd028a050c0ed80250ede057c40942199afe070c71e405d87ae17740e3821900b908ae2c48f01023e1a9423a88b922be3d0c8b08f3f07ae084402e890f0ca602741e7888080bb35fc4688e3c80b7047c395853d0dfa3dbc127822b1c1a16247a186a5267a22e48b086a3090611fc30a805d222e21d41a79247079625ac02d841b07f908ae08f86fd049e004c3958011050a162487f88b913461a8c88b834d069e0a5411581d8850b047c37e8e0d049f04cc1a592910e79047e9ae8589002647bc780871d1465019603283e9083e0f52063c11f001e031a05dceab01760a52115c6a50a7a0e0c39584db1552046c0698935077605a60af83cf02d20914a5142019b2a356a0b4c2010979032e18f832513d101e6008800f02f226ec21289230f99015600889e503d227aa018c01115be07a442640298512004c13e91b1050a24ac68780ad049e1e243c5878d0f0e3bc43a8875d0e9600c402a802917dd0156009892b04fa343c2f78289050a02b48d8805505d63c2c68f8f0d046a341a02ac6a1005300a4065403184fa343c1448285015a004c49591b11dda00c4190830305d2306470b822b021e05a47868079046a01546d3432185120a14018827d1a1e02b48d883210d42032e08780ca86430bdc7018f0d046a0a6c4274285850a15b2187ca13001e2b5a15fc01108d203dc4f7428f802202e415f82d2833f067c0ed42278406186a0ffc0d50669079692f81f7051e32e40f28277197632844ed834d18860aa465241f784f209d412f8e6b1bfa069c74e81f700920d4407041f784f209d473594bf1cfe069c74e825f1bfa07fc0fb858d06a23a5471382eb1c9a089c1188c350a7636fa0f2d25f051e32e432a85ed04ee32840d394bf197a32b42bd83a30642084418781ff0b1a0d4465a8c850b3a07941758675192643842aa823d0d1a1ec41d88be2861f0124187432194ae0c3e1a88aa6860322445624285850a320c1748c90850b0c0c17b8c7c817b069c05e828527860984a47834b053a328a142c1a7017a31dc9ee8c4705ee0c0c6358d750696124c1188284817b097c13c80bc857700445228a49135e469c42540bd9bf60aec68a874d0ab652fc6f5858114ae02f46ba82eb1d4a371a05ed4bf1bd6089c05e8c12857752fc6f5858106060bdc6e88dc7044e304c24980bd842208fc1188df31b3e0f842cf80bd057616f217cc65f00f902ee05d8c0a823f047c47842ed9502003c4e342178dee0d341a882168567139c15942dd8bfe24144d288b285670cfc45642af83ce07ac14942918976129c54b8a8d03290a2e764873d0be61bea137c399073d09b6338812d0cd9027e02289d880bf00fc053809f08b2137402f42398bd22bb20e3c31f06420c9454241bb83b606e60dd8a8083372fd46c94149951228a496b8a86825f2a9c1368e9d01c3389c17b8d4a819f372c68c82f71bfd031e08f891e817b1fc43d994088153117c338408b8166037a035c2f91a350186045850322763d7429484ff018e0384035819b01521ae426f80110a7a0ecc05e808d019e28dc9b38a831db601840a488a50f9d033e26f86b9033602f4046808b0a52031c070850322760ecc7ae84ff00d602a4008853d019e0a5c76d8061025e0524452408da36202320a4c54d000904be06380e10116140c89d852909be0ecc00880cf052e02a47ae8edb0a7a1ae403584ff00c202f4a2e854d03ae0cfc37291b1000a239a030c427016e0182067c08b0a52031c070819b017a2a8c281850500d600449f28368817b031c04585031eba01ac0088299052602cc750835b2879022e06384df0022154404580bd05320a4c05990fd044209ba05ed0fd09be1ae406786e50116154403580bd14c605f409741478a7a051a05ec4df0336031c00880a900d6038404580bd052e165c29e88750d52051e37e827a817b02f4137412fa942071c0eb40cf8336165c04584df0aa2031c035872b0152004429e8997019e172c4d586d5025e0a5c0228eab01b104be3aa841b07d5033e0cd85970e561b5c26f8551018e038405486b90022443451b886f0ac626ac438875501923b2a045c0c701c2066c045858921fd022e063819b002203c426f83ef018e01ac35c86e5063a11b407080a90116033c0978b8f067e051c7f0939a828f02a403580c701c2143c7ae839b08da18cc16383f0825f137c03586b90dca02a4097824916561884162860a825f01ac2878f5d073606340eb40e180221f42063c147018e137c05481b90aa201ac2328b0b0de20044097872b03361a4c35c92850e623dbc3fe84870782100429e913d17f608e40a4847311ca063414681d701c2) (ReplayFast.packedGroup 6 0x45941f24053806e1ae494f80170b1200a437e8f6f000617941c180130e56265c1a6940b078e0354029883116aa1922029c0370d724a7c39580170b12265c1a6834f0a7a00a455483cf01b900de01480170d06000c4338053006e0254033808902d2140c282878e812b0e0413e81cf10a60782044c03700a60e04001801709ce019c0b4859711ae0e74a1b889c80cf004c14a403780a60e040018029006e005c34184e70e564d9c14180d5126a243c239815b0e26019c2c485a1039e0782033c1af039e0e72029c029002e000c2738a3707061a6c38e871b00a6019c0448a73292502263958901042e095425784731c8a1dbc0ca4067802e000c51b890e80a7005c1c1871b000628dc92f4037802e1a0c00184e7002a073c0af8083032a3c74911928903c2002499a8867117d00a6001805300221ae488b81da803f02ac0dd4017803e005c01481831c19007e00b80290e81005e01480170006139c1a8834b294200dc03394b70d76471400a820b012a02b40e78383002627cc04492d3026a007a056d1c500220db407481db11fa007c0dd81890395007e00f8304812b000c01b806709ce1b7c25d93af002e0d2c1a88029012a0e0c00980110236434c03784010806231414a401f8336007c185822917e50256001803700ce1aec27394b7002a082c8e293af002e0d2ca5080290022073c04c8403060a27cc219926f01120524156403786a20d2c0019436805300dc08180290696528400180538022076c1b6804b91fa0ee201bc01700524f1c1aa83530706000c786801309ce004401b804b00ce52dc33586710966471400d8221082d012e1a5838304fa50da01bc01700520d2c1c1800304fa01f4a1b801700520d2ca5080c7039e0e0c00980031e263c3413e84e70dbe019ca5b8035006e1aec8e28015091a082c0c68013005a2f443ee4029800600a488081830dbd00de6fe865b1bf100d673f865b1cf900b601a829b1b7d00a60148017070609f40018f0d1e26139c008848d006e040c0678aa7005a0b6416d81ba806f005c1c1827d00063c347898013019e2a9c01b80e1006a350c17b8e18806b00d40568efd223900de05680131d3a3a0c6a789e3223900b61c180130fd220ec3488e9d03c63a0a014c017070609f40018f1309ce1cac4c3802d220200a401b80c7039e014a01bc10300222a9c087806f183630e417b8bf2805b1b7c0c680170706139c001872b130e1b7c9d781831e1a1234009831d0ce23c4c0089527005a031c2319245101d00b60e7802d006e277a016c01106da05e404489c50575005e001804b0702005c01682cd00f902260bc8314802f1bdc0168017000600441b682ed0112528404a86131206003c8ac92d311b629fa04ac0030702073c1654089869628b2016c0890e56139c1da904300060e04016899b102a0d441a5905308b642940e782b5255d00b639587070702022427383b5012a429453981cf0e820d2c4f9802d062d02561c0925f0113000c025cf130702275c2498a57025e218c06740378022242405c802d801e0db442583e50c5e2b2200bc00309ce507c36f8f650d6e005c8808978802f06548d88cf506a20b8c1c0822300360a4430f82008007139c19f801700061b7c7b2819504824d72001c017067e00b401b8097013a012c009800300fa02248f7867b06a20d2c2af8d6d078d022600891b108d203dc746865b1d11012e1c1842d0e36429492f4037802e0cfc89a815d02b6000c79581a723dd00b600b9149097603e435b84150bb60acc19f872b132600b401b8371134900de00883f708c500b62ed833f0706039c01b8246802f0acc19f8017005a025402586d1049a01240738003039e53b4044404b805a005c35b8ea505660cfc39586df0bbe1754471881d114e012c28281310e424954009925b0bf2111a025c33f0dbe177c39580170d6e0acc01685d5103a229c92e88e30d72451404a8ea5096e12cc2568011029e073c0ba804b02421184a1a85ff0f1d012e025807c82eb1c7c782404b809617fc1c0874d0412111a0a7c0111d42031c23480f72419025601680170d6e3a94159833f012e027404a8089228a1b7c12081f1057d022625984ad0e560044368869b0e3a1bfc38d814f02623b5c335846905f100b60c080170d6e3a9435c82b3067e1cac0088175228a1b7c1c1807d005a17544828e0d009208d4144808903b6068c090804b0c960e7407981ae83470cfc36f85d50d6e0acc482872b096e4a7462881ae81131cac0d181cf0112031c0e4880e82eb0cfc00b86b90d6e12dc25984ad09760acc273872b00221b44377824d24b6104c24b89d10b2e121424182890006269432695270346073c76b840922ce031c2318004802f0acc19f84e7229245bc370929f0baa0de487f802d002e06040ba8383000614fc88b81cf097a01f4063880f1e120194025401783020cfc94f85d50e560acc1bc84e70dc20dfc2b8869507060a2400b824486ff0cfc94f85d50e560acc1bc864d09ce1b8487f883109060e0c001853f039e3aac7504379a2de139c19f86e1077e4a2492e83791d42073c486800286f3139c19f86e10e2a1c6c159872b0dfe1c748b783bf25120de404b8095011a494c0a783c70262180c3e3811a86f345bc273833f0dc20efc94492230702039c4404369847a2a5219ac27517bd087e6ed850a8397)))) (q (q (q (ReplayFast.packedGroup 6 0x16c0c3890f2652071c707843081070204039834d00a61a9426d846d06a209f400891131d9222e404191ef2192168409c82ed051e186a041c08100e60d3488988b900a61a0c1ac835704fa0d0c436808302c601e2041c08104a60d34764807300a6457c04186490d4a444c35e827d08da12ec45c84db05de3ce428d850106a24dfc1a1831d0d5a12dc29e868306b20d5c008886d0062459c0b1842b0866471c1c9842481070204039834d00a61a9488986bd11720bbc79c851b04a61cac30a85950686175c18e86ad22be1a0c00980111326300421981cf00f200c48e38908810301cc51d8073034e497c0398081069a014c9008900810311b41c1871d01164204251821680eb1cac30a4073869a014c039827d00ea1bd4108838280eb01cc13e817303ee01cc1a89277154d01ce1a8874105de3832035c5ff0c29014ea50803a805b000c016403b8076012c029806b001e000c040406b8e561be201dc04b007602e439580530df227ac00880030985014e025800300220db447e806b00e601d418e80830112014c50b408986da23f400884c70112287c1c5876681130db447e91ff0bc60adc1c0408392b6256453a896280eb000c0a5806b06da012c47e83231a6501ce1b6804b11fa000c008814510963e9c4f2406b800623341b6804b11fa0044035895b12b2258c191836d14e901ae1b688fd002204fc9de80539192283a025c01100060762011c4c1009617e401180530d325122029c6f71289012e00884888047004401193030096014c1d384df0e560e3434c852b147a0cdc3af8a77001a002c22f807513ea4192029c04b0022008c29585390982014c085810480a7008c0b984c08097008c5269302807b003c1c88a06806f1f34211839115b227ac9ab898e8047008c008926d00a6008c008808b008600dc27a803d0106012c3fd834103aa4292025c67b0dae01aa01bc053006e11d4039804b0d52173c041c0a9214901ce029803708ea4fd40254053806e11d40118011074e0a4c96884f527ea020a01bc0230e56004401b84f50ad2014c2c885710bf20e9c96894cb1279014e01b84f50046004402983a701064fd403990a4810729bc97b8a7300220832029c0370bf218942c792f71095012e008844d011500de0118036807b004414c82930bb629a43f280a90222092201bc01105320a4c05982a708be274a011c011102252fc216802314aa295c4eb8a99146e1b7c1a081d50cd624dc23b89db0079008e26f80610bb6008c82180370ab2164c338866b08a6193a01ec929075e0dbc1bd8ad8806f137c2ed881100461b74a5f872b00221d3451a89a5006a17e407d4035817e0a5a011c811002220c4512859714ba18940058023052d00b61a086de80530044295831a804f09d465a401f84ea32b200bce51061234ca001c027002e000c7958351001a4cd400f871b070229bc1e3401f802e000c0138f2b001a4cd41a594a102b600541a893c7003e1a0c273802907060784009802d0dae0e0c0098135165a4d7c3ec402d9e56056c8e184e7026a0652014c3830026005c00180271e56003499a801b06a200da00fc017004e000c273872b0a7e057401481cf005a3cac9e3834b0a3a005400d800d26be0e0c00980350da61b5c0c68565003e50cc4a384270cd100de06c8294803f004403e8327003d00d60e78003002e009c795801109ce470c977802d0706004c00d8351005247d41e3402d839e000c00b802700521c6c795838106a2035c1e34029a3e64cd2013c011004e076c001836d28ba012a013c1cf006e040c00b80290dae1a0c0018083007a3c4c786859703f24cd413e8009040e009c0f08bd1006a0a6c009802d1b6d00d6044821d04363042013c003002e4cd40048207004e165c0fc801321fe09f47868f1302061b5c36981670a7a502ca3d8053157210748ba83d7156200d40168c151bf208bc42440359cfa36dc01a8e7f0ae630ba044cbff045e3672029d40b084e08ea01ec02909ce014c0e7803d002e1a0c001803703c2020c36b8b6f0f721f6201ec1cf0006004401e82ed12060c7c309403d802e00a404184e7039e000c36b94d9007a066c179821481071cac0298037002e00a400188bb011e020c4519307087a0e0c009893504a20f1a029c183005100f6113819b180e08a46de40378e56005c01b863500521a6c00184e7070228dc01e81cf0112257c0294089863a07bc0448095001e050456d94d5148502561ce831704062b0a044c39d16ba2d7c9a48310807b005c0018381146e1b5c34d81392446081c01e80538006073c30d4037802e1c6c34d8003006e01f41c08a3700a64974486925e80a7073c1ce937f059a4aba01bc0170d261a64001872b0a7a44f4848899f0e2a1c6c38e834f069a0e0451b83c71ab200dc28c8eab0bf900de1e38b931c8a340417982848053005c00184e70e5600dc29e86b9253e16244cb86fd28160d3c1a68f6f00521a6c38e871b08ce0e0431a90b9146e11cc1e392550bed00a601480370d724a7c39580170b12265c1a7940b0dfa14f40018011070643fc009805301b6058431c852f1b56146436680bb0819014e0148037002e1ae494f858921fe502c001872b132e1bf47b7834f222e0e1429e84e7002217943fc80531e1a05dc2288153097242e41fe851b086622342a387db1dd2022416086128113) (ReplayFast.packedGroup 6 0xc64d40f98006325a07bc0031cc103a60018e5c81cf000c39340e180060a4a06ec0031769036e001836681af000c1b240d58006398a069c00317b1033e00183608197000c65040c78006399205fc0031ccd02f60018ce080a309d413c8050817709cc02840ad80061222054c00f01722b2a04ac15b004900060018000811f000ca41408b800620da044c0030dae1c8a042c00313a9020e65682691bd901e603c808307be097460a408384ba37b203cc25d1be101d60018c2a80e7000c6d840678006362a032c00304a6014c601405d80060a6202dcb1921750156001829680a716244054051800639aa011c0030f2a076c37e90a50006251429593310b1e008c001852b266214f40828c9c8097000c1a289188087000c936403180062744018926c8077418c0a54039800611c412d81eb0bf215c2018c00313a22652016c0030a5a503422488f516f1008e011811e8037000c131401580060d141784013800600e2008c0031221002e39180038006002c0e7805b00260044029865312e50046009800b00b600443298dd5053e072466e40118022002a009c00b01060d14008c39b0075002e025800b070200440098015135e1f343458078802b002c008817907020152008cabf001e002c0f4801107021f32008d0510016003c1c080308017004400580151442019a009c9bb02f227a2005c0130696014c1a9801107061bdc001805b0e56005438f871b12924afc22d905302ea43440478593091e002c006828b2892485c042822b062d005600881e4802700441c181e50e36004a008c011002a006c52e802d008602a413080e08087006c51a855b09b100b600a801b14ba28d42ad8a6f00b60b8c067401b8022025200ac01114d60e0c37b805b0e563914021820514e6249445184fd0a0e2e545e481b104ce1422008c3830022472438d8015074a14fc47f88b0802b0e0c38d91c90006016c3d5834b13e60464028401380b601ca001c015018e00b4009880f0022076c0e4836d002a23f406381dd000600b406580670026016c00d8065046250aa00dcc93021e308a00cc5ad2695005600881dd03b60574016801300b61cac37e805d00ea0c8400c911702a2093c2539291032a005400d80651d7e07d437d40758dfa016c00c911702a2093c4fb80bc80bb019c016c02d214a0a22016c02d214a0994001805d07021a9202ecd85005a00440ed805b00ba3cac00c405d84ca00440ed805d09b63614016805b018e01d405781c103924e842818f2b06d501d61b688fd09b6000c501836d11fa00444ff801302ba065418e84cb0d063cac359819d0d960434985405d9b0a2c6401690a504ca00440ed815d0006004c395836d008606140c1840f24aa034ca0b81a10906093417681b905a60e140a3805c805b4294132801103b6057400180130e560db458c8d8500ea49540218183081e3a840699417005a0684987824d05da06e4169838500bb017416a40758112022c132935d03221d046c290a50022076c0ae800306da0d4c17183810696156c2b381cd00ea493447e848d129e2264187900314290226045805b091600440ed830b053e0224663408b80b6122c00881db053e33b4044c1c903bd00b6009801101a6505c126802d039651dc169408380a60d12009c0130116022404191ef015a020c02d8dd50696050a056c089010647bc02d80ad1ace0d2c6b240ad85fe016c68c8089010647bc1a5829d1a810226009808300b60a248e4893900260a248d8805b015a02241308df8815b004c14491c914ba02a418182eb1a96389c1c1835504110226009828923922974054830305d628d42ac855700b61cac130865b1a32372c1c18355263225ec03e40138106004c02d8c7b192602b401f91b1053631a41199335197a1b7c0448181112902b600980831926318417f82e718a6321409993a48157048c85240a980b637fc1308e9c812b016c38b8d972809020e0418123002201ba041c083031a0d02033c05b00cd022e091818a8107016c11e806788b6019a016c05d06660ce401840138026030402d845b005901961a08003068500b600980c100b6019a009c065007e4cd48d8802d00ca030404181c700250196060805b047a08cc009808b1b420a94668811d0316346418182e91bfe372c0c5801103ba000c0c7809d1a6e0194995408f94460792045c29b0466016c14f942b199a00440e4811d03b5004e02d8dd504be004c14a803f011607f42ab829b257236ba045c23311d102269e88c528107063411e8348810308f412b4073819e097c55340698f42043c39b40658a5a3f4a031cb0d0172279a02dc0810702018c040834d00a609f41a8805b068a47ba02dc063069a014c1a28081069a014c13e805b00e61a9423f848500c611b423a86530b420862031c34d0102014c1a8827d010601949bf806302ba01a2032c34d00a601cc35284db22be020c0c981830111018e1a6808100a601cc35284db22be020c0c98063011611b41a8827d00260db49bf8b6f097a01a486988fd039e2684032866d0f9d01a61c384d303d208e2031c34d0102014c03986a509b6457c0418193011211b4128835706a209f43958011041e00240af806300d2112c25e88ff16dd022e1a6808100a601cc35284db22be020c0c98089068609f44364089810201cc1a680530d4a11b48af835104fa)) (q (ReplayFast.packedGroup 6 0x9d40bc40098012004c68481dc80271864005805d002622ec094873e8027186402a805d00161cac0b08699005e04bc01485db075207cc0f18035029e0bd42d7801301e212f484a8a3304a204344c5839c8053186402a872b00161a64349811f005201bc2e1890480df00d4335822d0b62053a014c3410013002430c872b01c6002c0378029019202240cd8437006a1bfa037c61901c6002c45d83c71a1201ba064c0e30c32002c34c814700521b4c04480e703fa003479580c902bd039e30c80290112002c36983c70193342430c8a3309fe002c34c8693120a139c017872b028e04bc076810d073a057425e82dd07a22152014c0e309ce1864005869b0d321caca77811f00524bbc9a89223041622fa004c0e309ce186400586990d261cac09780c902c2017402a81fd0012039c00580f10da60224a3d91750cd503b61ad815b05c64f1c0b584bd07a250cc0cf406f89ce186400586990d2601bc073d4ef1209038e39586190bb600d43af40c98c3213e205dc9ed01722b8a04cc09902e9024e116811e8037006c1ff817480f709bc27d807a811f0664290921f036e125424d91af0a8501ee075826f277603fc27b8779093206b2038c4d701260eda035c6f701cd018e4ef8021060e0084035906303aa018a035d39d004205d40358a3f157a03440308439158901ae4ef8021109628fc0ea8061158a419c4c14063a73a2af40308ac502ea10e4068404b86560cc40a240238e56050a010c04b0042008c0ca8d091211008e01086050096008c0078063039e153a031c02302fa003c025832b02ea2c343598fff100a1e6c0a482df00ca256a010c04b004605f4007802102ea28740e988ef001e07444b0814905be043c3b1879b00c9012e011817d004205d402580630fd2445c356832b1ff9018e0258023001e008416b802302fa1b0c0314065867a1ea2025c02302fa1b0c02580630096073c0a482df004605f40ba806b06564ed4032903f250101ae011800f01d9019619587a91331012e2a0806500960772032c023001e1f3a011c0231226074c0f04063817601ea011c02102ea008c0e881e0809705241cd89fd216e1bb453840238206012c0ee810300464e74444807b0a56038c4c78cbf0fe5008ea2e884d0356008c684404b8736018c02580650356424407b406580c218144264063931e18140a2404b9e8e018c3028ae6804303d4010812100ca07440be832b00c2012a032d11700c22b1425684bb0736434c29e84a722ce07440308065023e01c41a38895014e4212032c39b026a01ac0ca81f50d7e07440bf8913073604d4035819503ea054425d90d30d7e0744030808f00ca17442f08ee70192017497b949b1096069c34481151d2105fe0308345265104861cd8121222e3b241cd81490f4e244c32082c71619048600782d081eb517403d80f501770e6c09a819500d60464090861714f609b402e4021804202ec07ac39b026a3b2403d806b01ea24ea05dc02101721f3a010c021073605240a88641107e4a4488b40218a3e02e40ba945d039e02ec94189550fb61f7c3f387d71fc61eb4010817d06e60cf41d082ab0f7e10d415486aa80431efc1e280b90a6227a40108629082213c41bb40218f7e14c40df802081770e6c67f80b913c2073c05c839b19fe255c0be837311b202ea0bec00f11b905d64418aae82d31a7c972416188ae18640c2866c823f23cc4e1410f82ae5472046c667011903de55a89ea8037006c08f83e30902000a06ec16302ea1b72040d1b101022272065c00f0545031e08780ca811b03dc03a83df018d005e00b82fd111d01ce0c582fd061234aa017c72b03d20ed435c80610a7a24cc87e94a10c7a18e40178f9f22821b842ed897d0cc2014c237816100e6052c8f7819102ea14bc3fb40738dc2014c3da807323de495402e40738dc205a48809367266a0234965812b25dd00bea5090fd03d21ae4395802f0dba261c2ed866106b603840c78174805f01840179403075500be0e381030dae05f405f80dd0e5607a41da816121fa18f449986b90a7a194436187b9068201cc0b3817f043a01d401784e901ee0f5c8ae41c780c21b5c0be80bf0e5607a41da853d03ba0cfc3dc83b900e6003c10e8a7c82fb528403081c7067e1cac0f483b500c251740ed853d0f721b5c0be818d03e21f640f741f1a1fa24cc39581e9076a1ae429e89751e1a165c00483f521fe45d425e41ef94fa0dcc54541e9a8ba139c03081d883c713ac01a89a482b7056c17141e193be077e05c8908839b4f242208882839727c406e406b82a20e6c035808e838f0e6c0ec40bba7223e4c3854067810a071c05d8066838f09dc9a341bb94160792001c00304fd00d600180348373000c0ff40f1800603c20d8c003043d06be00182ae8217000c08541a780060ac2066c0030199068e00183888343000c53b419d8006205a0cdc0031395065600187948323000c12c418f800624da0c5c00312610626001893e830f000c2934185800621720bcc0030e71045e001811682d7000c0b54177800632720bac00310dd058e0018a8282bf000ca2b415380061a5a0a7c003112d05260018c02828f000c28b4143800626320a0c003287904fe0019420826b000c91c413380064b22098c003259904be0018a00823f000c6b0411b8006489a088c003074d0436001902081f7) (ReplayFast.packedGroup 6 0x16a045c14512c9020600191d9141501d602d807380ce49dc008405b80b60792037c52b000101b64b7862480bb140c2fa881d1549016e0bb805b24f2010a02dc05d00b6017c22e817500ce3bec029405f8256276c337405d8b0e17e402d8a4b0256199ca24405b81a2031c06982cf018a277a02cc0d100ea019c084809f0179014e046819c80070ffc0018174809f11740ba404d87c205d2024c11104e2042c082403f879605d201ec5b70b7220040ba403b9482003c4d94037868a092a019c1570d664e64491847d0fb61f7c343879b0fae3f8c18c869d005605c200dc999003604ec4f340258726055475a88051dd21e6c48a81bc803b21ac08f401b87e6291a00cc7d312a9005e5f68113291a33a200aca0d001e2b42002c01b26fa005c026939d08a6001425284df09c2299c180884b1a1200742db8d55158e1e4434486af0031001600b802508a615442828237002a114c33880170036001402e885b0c760f4c25c863f03d6074c49a81d5007604dc019805326b90096002801508a6017401285510a0244fa012c237002d00664558983027a277a00bc005002a0382006c0c3140900160028017002a08dc02a4005802e0014294852b002a114c0e981d5001a1cfc02a804d003100360ea80050a02114c90181d3006e009400b84ff03ce005429c86710cda09b4095858d084e137c27984bd24fe00340b24037800a1404229803d08560f4c01b403d80b200de01f8025002a114c4ee80a503aa028a012c0050a52166422983cb09ba4dd48d883fa802f001429485990a02005c88f8d6d26e9005e00b812308a6005c00a89dd10e5005e00b9277000a074c2828503273a017a00bd277008a429406c80af002e00142828503273a074402f401788a60014280842b096e12e425280d1019a14a429584ff002a49ac33880170bb6037200bc58d0a724eb411f86a5002d0016002801d802a114c338400588a6435c3d7801d004a102c01b80d1007a090443f8004807b16342f3812d0b5210ba01bc01d004a145428987af0b1a114c86b939d03a6210c2f38241025649dc02f402588a64354215401d8f5e163422990d703ce005400d863b025a1d1c00e80f3023201544ed81b904490076229801b0aa2138431f863b0b1a14e43a381e703ae07044b5401b88a60054336401986024e7401b884b0676260a00ac01508a6006433082a10392331200ac72b003a005400d80190cc2114c280842907a64a1c295850509fe52cc85493810542161c09f811b0c4a46fc07380b7009e061a00ec01d03a6075401d401d802a1414281802503a2007406d402588a642a40a5401b80321984229850108520f4c29594b3054242a408e802500360604879401b8482090c00d935c804b114c00c8661054235b408e850108520f4ca5980a3014e00fc0e8801d0221006e2ed824304822fa48f7401588a6006433094b30542161c2a884a509c243dc00a8059023a029c1fc90f30b8e09049ae880b23dd005600c866108a6154425284290a2a144c87b84e10942435ca5990a927020a842c3813501b6035c8df806f01ce2fa400a814d020203bc01d804e80330094229866f0036140400c8035253242ea00cc01b0a56141428184ff004a0064229866f0be6164c073857f08a64e7402f81d301a20724002401b80324e741ce801b08a6006401281d30392034400290a50519006e22980250cde154425284a1003214e401a801b237e0d741af92fd025600f200dd39d08a60444050842b0a26145402f81d300b50066229866f0c7e17cc012932121524e0400c80490aa2129409a899d0ae2299c2c9801a809314ac28285030032114c337863f0266046c4ce849d01090066012932108a619bc2f9855b08e2012400c811b237e0074073807302550066282850308e2114c9ce853900da3c240e2854b097a1adc00c80d680db141428090de8093114c33785f30aa21294254804900da4864215406d8ade156c22987470382254a024c4530aa2138425290d708e215bc2ad8025264242a49c0866f0c7e14e4080884b0c9a01b428a81a5085603bc08c80810222033c69b8049068a25340d9809101250206238855b0be6039c039c1b3006901b697e80db237e04aa02fc39d01b500d63ec8249023d00a64dc83e1010500960128035005202ac14640358156185a012c035004a00f611b8110804b00f430b845321521ef48078619006a4e7429c81e7050219bc31f899d08e2017c27081d10aa206340bd8181004a3c243a286b70032064c180839d011601cc0bc40258a0a140401f81e7288610ac1e982e10049017e01f80d100be446411e8117020e032c191403d88a600f4040803f0cde17cc0368624810300f404085f30222042c071408188a619ba01ec593010900d601a8593010a185a01ac607273a032401f806d007a114c337862903a6075401a406d8342186201ac453215201b49ce803509be0202073c28101c701bc31240c988a642a40e981d500da181c9ce811d06c6210c0c481110c5217cc2b8804d08e201bc312803509d6137c372831d006e260c7bd884a80df14e430c852b020900d64258301006a14dc03787cc806b00d403789eb131e0e64445406f8d5e1a2429186eb25f2442a01ac42313da26440aa901e8053048c22990a90f7a19bc014818d219221ca014c45321521ef4a4d40138d8a))) (q (q (ReplayFast.packedGroup 6 0x9e00981750d661b0c003801707ca41e43bb87d70ca63ffa003c01302ea000c2948475002e194400383010d6616e4267802725ee44dc34181390d8e0c943eb802900723af43e04029860205d426786b30b721a0c36388071f061e5c402879b064a1944006916106fa07b4074830d07ca51c40e140078a820184a4880cb000d009e001803500263bec1d68175002e000c0078445004e003434f816921360ef48f98140804f16e434586270eee010a009c0030a5242c40228029002e01041c2800300c20c043598027001a135429480d107ca056483c87770fae52d400c868b064a03940cc800f0d921b2c01e849100264ec455e40458052005c001806106021acc08f832f1b120f92020c01700820e4c1f24041804e00340208002808741e41f2404186fa1c3a014c0030a52005c0078028804f000c2948017001e009c01440398eee209483c908f0a6d00c61ca83930a6d00a632890b126f203f43a184070c9633aa013c529001e018437890b1225a4de4180805301fa1d0c05e8c43064a06a466e8183198d005e00b82c701a1007e09e84c702ae208c41285bf1fc6230c23c93ed02da401c34183ad1afa047a00bc1d3000500468478ac880171a0c005400383be003c008853d07ca0e4c45e8521155a41540018fed1f5603440ba90791dd21f6c3f5854724a2006455e884b0e560c04219805b097e0f2c23680710d7212f41e7809480230f9400790b51591000e21d863101d6023a000c01700da004402490a50022005c0018587003e0624014860f0cce00e42ee85c702ea15c40d181530cf600c48ae80430002009c11f827500820b9417d8c488087284412191ee8083322c64483df17ad00e600b801f0102019a014c01f02ee009c93c8016803f005c00f893d02ea048c09391bf00f20002013c085002d007e00b8003003e17242e685c51431007e00b80030b0e00a4013801f239204c2014c0770071007e022801e804f005c0018587103a079c033401f802229e2001c0170006049c091801f127a4b440238591108e010425883cd14da135c008805d14f1007e00181230002049c12e83ff02ea005c00f802700520f7c8df8dee805346fc6f440278246000412e84b4803f048c000825d024e0ffc0ba801f07ba0f8c8df8c0c803f048c09391bf181d000e00180110092005a001c0170b26007c02c801f002e05dc001845d24f1000e0018016803f05d400f8027000200a422f805f1df6010c0d84029804e005c93c80290361009e00f8539002e004409485510942014200fc01f002e076429f8054803f05d400b8593151e013477c8001004e007c1f0806a805300040ba8efb24f200a2021c04307ba020a013c027017d01ae13a8be280b7016c96e889e808b0114033406980120c0202cc09b1529015600881cb00a304140bb404d812e2a52021c001008601341348c0e8087035465782691bdd00b64838abc802f00440354013887e1f5402c4011802614b4033859900860154008801702ea00b41ee8068805b01444df80fa802f010c033852d0b32004c02a802d002e1404295811d086643a444f867100f900b6219800107fe05d403f9277005a26d202ac0130a5a019c2cc8043142201540ba807300ff000403483df04ee0cd2034c05100fd01560338017002614b42cc8043086614ac280806923b201f444f915321d2276c02a406980ce004c0dd4017802642940f240138a5a019c021852b0e32004c06890a5011205d40688599086605dc93c80170cde28442ee81fb00d2212a00bc17713b6005a044c4431211004e0338719008614ac046817724f2002418080890122284411e8012812305dc21982128113275c0334081a4ea05da02dc1cd1211010e02d805100b6030438c80810086164c5088177152a0da493c912900260c02040c05b04ea000202dc05b015a49dc033405b80b6079203fcca904ee03e202dc05b0a5614b438c8cb102ee010c03f859924f2164c65a8cad0012117418081750d8a0f841b48be280b70ae4068404d994e2f6c65783ff00990046033805b24ee1c64008405b80ce472400540558232015202bc92f02e900d60ea80d080570b14266838702ae0ca4406881f00ae15d441288291fc63fa47e18d2d02de0b242a483e3005500260048075006a020436980910e5607748a4805b02c5002603a8035011202449ec8008806b024400480750102024c9748009006a058a049c091001201d4040809302c64d9c08f80b323ea505a049c09100ea1cac2ed83a90ce20614231841503b9024603a808100ce29740f2408da3920212040c00b00eb1864033806da39205cc0bb4035835e0584017800b0d261a641299277120a26a46ef866b024a4a8401a405b8c32002c34986990012094c1289277120a26a48fa80350b6219aa029c4d500a5016621f89fa80a714e4294827a805b0f8c1ee8c2d04d63032001c12b149605da000c05b00ea0004023893d0b224b4426b8a6d01be0a1c05880b5005a000c02984b1079a0f9c02e940d00d900b63118a61103a00b2029c05b00ea0004852893d25a2135c00188a1108e282c042400380b601d4000893d08ba0162000c05300060002037cacb001e2822001c05300ea188c029807514c20204981807500a601bc001808d21621782040c08d024e016a029c08d00ea016c029817508ba0204033408da14a) (ReplayFast.packedGroup 5 0xc00881d501a20004031806129960c040e883e5109605648c086b3033221ac23584c50eee047c3dd809d22b50006003801103a20f9400480030022003c564863700021f82008c011117a02e41f24011801e2b0400480eb02b2000c00790cf003a0c040178ac88007000c03e4009800601f400881750012005c00d806f0152005401d92d912fe132c034800c8037001c00f8199036a127c08f886b00360c0200fc007093e047c00781df148a14dc018801b06020cbc0ed870510ad006e1e588d503b5005e004801102ea003c00b88090036078400780211489006e003849f023e202443e8300802f002403780a9007600bc83c93c1060100460018011002e006c03e80050029006e00b83d70006003c031807c802f0044001801b002e133c2648301005e2c3200bc01100360f5c00b8003001e008c5228b0d005e0c0483c87770fae003c27293b7003e2b4a011c5210022006c1eb80170006003c2a287db1dd241e4523802f00430c0400784ef2006212c00fc0230019006e1eb8017001e2b8c29b84c92009005e00780210175004600881df07ca4aac45e4011800601f4004c00f0035000637486eb001a00044164007800601f4003801700120084030882129960034008884a801320e400381df001e0024001807d0037001455e400980120062005c0011a11002631b800300fa001c35a83950e6a209441387d70f86006c00680010c32007c004830100163ad200fc1d31042015c068401b8e5a065c003401783be001e0018007002e018426f807d20ca14ac006801b07c9007631b807a8037003c7ee8ac8802f001c001800f0026003400b89990116262442283931fba41e47d589911dd2212c3ed896d121605d200bc00d001e1d24a6d8a448027002403e400780261574009800700020c04001800f148e10944b2861900164812009c0070002000c00780131a12291a009c0070002000c1c98d090602003c00d400783ae0034180800f000e157481a808a800f000c03e800d0602003c003896521e225c2003c30103320074001807d0a820034007800700c60c4a003c5dd0136021c20280368007001c00188cb0601004618090f10031000e00b8003001e01841f2801100260342008c01103aa000a009c765159100460018061000e005c00780111096259429b846b098e055c29a86b5211e208c41285bf1fc63fa43dd88b7065a0f0c08f801302ea0f640b64013904616fc45b83ad0a4a137c00f85df06ea0342008c01700060184018800f0026478c3be882b0021004e030800f0071001e00b8003001e004c0ba8007004e0c0403083e5005200e685a89908053018426893130071)) (q (ReplayFast.packedGroup 3 0x2adc1f240098992008c0044007800a1504009800d02ce13340ec945d20e6000a002c0011212009c00783011212002c006803500420f940028325002a0094003884b29ba1acc8d6402590961a240124009801201f2014c02f00f9009e1c7807c8017002c03e401d803a01f200ad06300f9003e03080028013003c00a8008800b001403e40018002277a008c01100f9005e013807c8013002401f8016804f013c068402381320342010c1d301a1007e0e780d0803b01d4338401b8ee62b2200bc40302e900562278174802317740ba400f8bb205d2004c4e302e9001e4c2800f12ad000e2768ac88003003c00380090a66) (q (ReplayFast.packedGroup 2 0x6400d814905be01943cf879b1f861da440294271a5a0f8c8344009800e005c002854103b2000c18084cb0096006400d814905be0af4019811f001a004400e4007800a000c180802b0031000e00380190052000c00285410052007c009800d0016007c00285410026003428f83e5005a0024916400b8006) (ReplayFast.packedGroup 1 0x3058a0002001c00105860004003801f00060c04002939307c9001e0018301000a15040ec8009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28836 : (runProg 6 (evenMask 217) (s28836,get4 s28836 0) p28836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h38 h64 h78 h80 h87 h88 h90 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R (R Z5168 u38 38) u78 78) u102 102),Z936,Z936⟩,⟨Z1887,Z6795,Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7688,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z167,Z4348,Z167,Z167⟩,⟨Z1128,(R Z5377 u96 96),Z1128,Z1128⟩,⟨Z2198,Z6988,Z2198,Z2198⟩,⟨Z2942,(R (R Z7831 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u87 87),Z4794,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1322 26),(R (R Z5822 u38 38) u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2315 109),Z7198,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z602 80),(R Z5012 u96 96),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u93 Z1554 93),Z6332,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2530 49),Z7453,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1000 24),(R Z5188 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2032,Z6846,Z2032,Z2032⟩,⟨(R Z2783 u102 102),Z7725,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z189,(R Z4584 u96 96),Z189,Z189⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R Z5487 u38 38) u102 102),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2226 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2993⟩,⟨⟨(R u80 Z388 80),(R (R Z4868 u38 38) u102 102),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5858,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u45 Z2333 45),Z7242,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 Z659 109),Z5040,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6530 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z5270 u96 96),Z1031,Z1031⟩,⟨Z2066,Z6895,Z2066,Z2066⟩,⟨Z2821,Z7757,Z2821,Z2821⟩⟩,⟨⟨Z247,(R (R Z4648 u38 38) u102 102),Z247,Z247⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R (R Z5763 u38 38) u96 96) u102 102),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2243 43),Z7043,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u26 Z478 26),Z4899,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1460 u90 90) u91 91) u96 96),Z6062,(R (R (R Z1460 u90 90) u91 91) u96 96),(R (R (R Z1460 u90 90) u91 91) u96 96)⟩,⟨Z2435,(R (R Z7271 u64 64) u128 128),Z2435,Z2435⟩,(R Z3262 u128 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z5078 u78 78) u96 96),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1782 u102 102),Z6682,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2654,(R (R Z7566 u64 64) u128 128),Z2654,Z2654⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4182 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1099 24),(R (R Z5291 u38 38) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2096 u102 102),(R (R Z6945 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2867,(R (R Z7781 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4753 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1299 93),(R Z5781 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2275 107),(R (R Z7144 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z4919 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1513 93),Z6194,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2511 113),Z7418,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5150 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z6729,Z1853,Z1853⟩,⟨Z2675,(R (R Z7604 u64 64) u128 128),Z2675,Z2675⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5173 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),Z6809,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2749,Z7693,Z2749,Z2749⟩⟩,⟨⟨Z175,Z4366,Z175,Z175⟩,⟨Z1138,(R Z5381 u96 96),Z1138,Z1138⟩,⟨Z2203,Z6994,Z2203,Z2203⟩,⟨Z2958,(R (R Z7836 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u24 Z359 24),Z4798,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1326 26),(R (R Z5826 u38 38) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2320 109),Z7205,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3176⟩,⟨⟨Z606,(R Z5016 u96 96),Z606,Z606⟩,⟨(R u27 Z1578 27),(R (R Z6346 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2550 113),Z7459,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z5198 u96 96),Z1005,Z1005⟩,⟨Z2043,Z6851,Z2043,Z2043⟩,⟨Z2787,(R (R Z7731 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z193,Z4600,Z193,Z193⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5500,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2230 107),Z7018,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u80 Z397 80),(R (R Z4877 u38 38) u102 102),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u27 Z1419 27),Z5871,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2356 109),Z7248,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨Z688,Z5052,Z688,Z688⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6554,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R Z5274 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2072 u38 38),Z6906,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R Z2836 u87 87),(R (R Z7762 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z269 u38 38),Z4702,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1212 24),(R (R (R Z5767 u38 38) u96 96) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u43 Z2247 43),Z7073,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z507 u78 78),Z4903,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1465 u90 90) u96 96),Z6094,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7288,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R u80 Z758 80),(R Z5084 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1807,(R (R Z6700 u64 64) u128 128),Z1807,Z1807⟩,⟨Z2662,Z7586,Z2662,Z2662⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨(R Z2101 u102 102),(R (R Z6958 u64 64) u128 128),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2887 u128 128),Z7792,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4761 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1310 26),(R Z5786 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2298 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3105⟩,⟨⟨Z579,Z4932,Z579,Z579⟩,⟨(R u93 Z1517 93),Z6220,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2516 113),Z7434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5154 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,Z6740,Z1869,Z1869⟩,⟨Z2679,Z7613,Z2679,Z2679⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z5179 u78 78),Z989,Z989⟩,⟨Z2017,Z6813,Z2017,Z2017⟩,⟨Z2764,(R (R Z7704 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z179,(R (R (R Z4559 u38 38) u96 96) u102 102),Z179,Z179⟩,⟨(R Z1142 u88 88),Z5410,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),Z6999,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2965 26),(R (R Z7842 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z366,(R Z4859 u96 96),Z366,Z366⟩,⟨(R u27 Z1371 27),(R (R Z5831 u38 38) u102 102),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2324 109),Z7217,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z610 80),(R Z5020 u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1582,Z6416,Z1582,Z1582⟩,⟨(R u113 Z2554 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3980 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,Z5203,Z1017,Z1017⟩,⟨Z2048,(R (R Z6873 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u23 Z2797 23),Z7737,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4628 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1161 23),(R Z5754 u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2235 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z437 65),(R (R Z4881 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1423 27),Z5997,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7255,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5065 u38 38) u78 78) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,Z6594,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨(R u93 Z1076 93),Z5280,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2082,Z6915,Z2082,Z2082⟩,⟨Z2840,(R (R Z7768 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z273 u38 38),Z4732,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1216 24),(R Z5773 u96 96),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u43 Z2251 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3080⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4911 u78 78) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1497 93),Z6110,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u128 128),Z7401,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3353⟩,⟨⟨(R u80 Z810 80),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u107 Z1827 107),Z6717,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,Z7593,Z2667,Z2667⟩,Z3716⟩⟩,⟨⟨⟨Z158,Z4234,Z158,Z158⟩,⟨(R u24 Z1107 24),Z5307,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6963,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z331,(R Z4767 u78 78),Z331,Z331⟩,⟨(R u26 Z1314 26),(R (R Z5790 u38 38) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2306 45),Z7189,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z590 u16 16),Z4950,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1531 26),Z6296,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2521 113),Z7442,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨Z906,(R Z5158 u78 78),Z906,Z906⟩,⟨Z1877,Z6762,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z994 24),(R Z5183 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2022,Z6837,Z2022,Z2022⟩,⟨Z2775,(R (R Z7717 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z185,(R Z4572 u96 96),Z185,Z185⟩,⟨(R Z1147 u88 88),Z5475,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2222 43),Z7003,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2983,(R (R Z7848 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z381 80),(R Z4864 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u27 Z1384 27),Z5852,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2328 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3201⟩,⟨⟨(R u45 Z622 45),(R (R Z5032 u38 38) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1592 23),Z6514,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2558 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R (R Z5214 u38 38) u102 102),Z1024,Z1024⟩,⟨Z2056,(R (R Z6883 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2815,(R (R Z7747 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4640 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R Z5758 u96 96),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u107 Z2239 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z459,Z4894,Z459,Z459⟩,⟨(R u26 Z1428 26),Z6042,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7261,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3255⟩,⟨⟨(R Z747 u16 16),(R Z5069 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z6600 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2645,(R (R Z7556 u64 64) u128 128),Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4150 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5287 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2092,Z6936,Z2092,Z2092⟩,⟨(R u24 Z2850 24),(R (R Z7775 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4748,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u24 Z1220 24),(R Z5777 u96 96),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u107 Z2271 107),Z7129,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3094⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4915 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1501 93),Z6134,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2507 113),Z7412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R Z5099 u78 78),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1841,Z6722,Z1841,Z1841⟩,⟨Z2671,Z7599,Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨Z162,Z4252,Z162,Z162⟩,⟨(R u24 Z1111 24),(R (R Z5319 u38 38) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2177,Z6969,Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z348,(R (R Z4776 u38 38) u102 102),Z348,Z348⟩,⟨(R u26 Z1318 26),(R (R Z5795 u38 38) u102 102),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2310 45),Z7194,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z594,Z4961,Z594,Z594⟩,⟨(R u26 Z1536 26),Z6316,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2526 49),Z7448,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3464⟩,⟨⟨(R Z931 u90 90),(R Z5163 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1883,Z6783,Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1888,Z6796,Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7690,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z172,Z4349,Z172,Z172⟩,⟨Z1129,(R Z5378 u96 96),Z1129,Z1129⟩,⟨Z2200,Z6990,Z2200,Z2200⟩,⟨Z2946,(R (R Z7832 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4795,Z353,Z353⟩,⟨(R u26 Z1323 26),(R (R Z5823 u38 38) u102 102),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2316 109),Z7200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3158⟩,⟨⟨(R u80 Z603 80),(R (R (R Z5013 u38 38) u96 96) u102 102),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6334,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2531 49),Z7455,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1001 24),(R Z5189 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2035,(R (R Z6847 u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2784 u102 102),(R (R Z7726 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z190,(R Z4586 u96 96),Z190,Z190⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5488,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2227 107),Z7012,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u80 Z390 80),Z4872,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5866,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u45 Z2335 45),Z7244,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5047,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6532 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7512,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z5271 u96 96),Z1035,Z1035⟩,⟨Z2067,(R (R Z6900 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2827,(R (R Z7758 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z258,Z4680,Z258,Z258⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R (R Z5764 u38 38) u96 96) u102 102),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u43 Z2244 43),Z7044,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3052⟩,⟨⟨Z489,Z4900,Z489,Z489⟩,⟨(R (R (R Z1461 u90 90) u91 91) u96 96),Z6066,(R (R (R Z1461 u90 90) u91 91) u96 96),(R (R (R Z1461 u90 90) u91 91) u96 96)⟩,⟨(R Z2457 u16 16),(R (R Z7277 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3263⟩,⟨⟨(R u80 Z753 80),(R (R (R Z5080 u38 38) u78 78) u102 102),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1784,Z6684,Z1784,Z1784⟩,⟨Z2659,Z7578,Z2659,Z2659⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4184 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1100,Z5293,Z1100,Z1100⟩,⟨(R Z2097 u102 102),Z6946,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2869,Z7782,Z2869,Z2869⟩⟩,⟨⟨Z300,(R (R Z4758 u78 78) u96 96),Z300,Z300⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5782 u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2276 107),Z7147,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3102⟩,⟨⟨(R u107 Z556 107),(R Z4920 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1514 93),Z6198,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2512 113),Z7419,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5151 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,(R (R Z6730 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2676,Z7607,Z2676,Z2676⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z5176 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1931 109),Z6810,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2757 u38 38),Z7695,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z176,(R Z4556 u96 96),Z176,Z176⟩,⟨Z1139,(R (R Z5395 u38 38) u102 102),Z1139,Z1139⟩,⟨Z2204,Z6995,Z2204,Z2204⟩,⟨(R u26 Z2959 26),Z7837,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z360,Z4807,Z360,Z360⟩,⟨(R u26 Z1327 26),(R (R Z5827 u38 38) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2321 109),Z7206,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z607,(R Z5017 u96 96),Z607,Z607⟩,⟨(R u27 Z1579 27),(R (R Z6348 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2551 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),Z5199,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2044,(R (R Z6855 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2789,(R (R Z7732 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5502,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u107 Z2232 107),Z7019,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z402 u88 88),(R (R Z4878 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1420 27),Z5970,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2358 109),Z7249,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z692 u16 16),Z5056,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6562,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),Z7522,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4090 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R Z5275 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2075 u38 38),Z6907,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R Z2837 u87 87),Z7764,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),Z4704,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1213 24),(R Z5769 u96 96),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u43 Z2248 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4904 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1493 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2474 80),(R (R Z7289 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3328⟩,⟨⟨Z767,(R Z5085 u78 78),Z767,Z767⟩,⟨(R u107 Z1815 107),(R (R Z6710 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,(R (R Z7587 u64 64) u128 128),Z2663,Z2663⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4218,Z139,Z139⟩,⟨Z1104,Z5304,Z1104,Z1104⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6960,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7793 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4763 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1311 26),(R Z5787 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2299 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z586 u16 16),Z4935,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1518 93),Z6226,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2517 113),Z7435,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5155 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R (R Z6747 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2680,Z7614,Z2680,Z2680⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z990 24),(R Z5180 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2018,Z6814,Z2018,Z2018⟩,⟨Z2769,(R (R Z7711 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z180,(R (R (R Z4560 u38 38) u96 96) u102 102),Z180,Z180⟩,⟨(R Z1143 u88 88),Z5411,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2973,Z7843,Z2973,Z2973⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4860 u38 38) u96 96) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u27 Z1381 27),(R (R Z5834 u38 38) u102 102),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2325 109),Z7218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z611,Z5027,Z611,Z611⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z6446 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2555 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3988,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5204,Z1018,Z1018⟩,⟨Z2049,Z6876,Z2049,Z2049⟩,⟨Z2804,Z7739,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4630 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1164 23),(R Z5755 u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2236 107),Z7027,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u65 Z440 65),(R (R Z4882 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1424 26),Z6010,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7256 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z697 u16 16),(R Z5066 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1756 u38 38),(R (R Z6597 u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2616 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5281,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6916 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2841,Z7769,Z2841,Z2841⟩⟩,⟨⟨Z276,(R Z4741 u96 96),Z276,Z276⟩,⟨(R u24 Z1217 24),(R Z5774 u96 96),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u43 Z2252 43),Z7119,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3082⟩,⟨⟨Z512,(R Z4912 u78 78),Z512,Z512⟩,⟨(R u93 Z1498 93),Z6126,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z7403,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨(R u80 Z812 80),(R Z5096 u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1828 107),Z6718,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,Z7595,Z2668,Z2668⟩,Z3719⟩⟩,⟨⟨⟨Z159,Z4238,Z159,Z159⟩,⟨(R u24 Z1108 24),Z5308,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6964,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R Z7811 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z333,Z4768,Z333,Z333⟩,⟨(R u26 Z1315 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2307 45),Z7191,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z591 u16 16),Z4951,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1532 26),Z6300,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u49 Z2523 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨Z921,(R Z5159 u78 78),Z921,Z921⟩,⟨Z1879,(R (R Z6763 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z7623,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),(R Z5184 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2025,(R (R Z6838 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2778,Z7718,Z2778,Z2778⟩⟩,⟨⟨Z186,(R Z4574 u96 96),Z186,Z186⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z5482 u38 38) u102 102),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u43 Z2223 43),Z7004,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2984,(R (R Z7850 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z383,(R Z4865 u96 96),Z383,Z383⟩,⟨(R u27 Z1385 27),Z5854,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2329,Z7238,Z2329,Z2329⟩,Z3202⟩,⟨⟨(R u45 Z625 45),(R (R Z5033 u38 38) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1614 93),Z6516,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2575,(R (R Z7488 u64 64) u128 128),Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5219,Z1025,Z1025⟩,⟨Z2057,Z6891,Z2057,Z2057⟩,⟨Z2816,Z7749,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4644 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R Z5760 u96 96),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2240 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u26 Z471 26),Z4895,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1429 26),Z6046,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7263,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5070 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1779 u102 102),Z6646,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2650,Z7559,Z2650,Z2650⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4152 u78 78) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1096 24),(R (R Z5288 u38 38) u102 102),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2093,Z6937,Z2093,Z2093⟩,⟨(R u24 Z2853 24),Z7776,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z296 u102 102),Z4749,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1221 24),(R Z5778 u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2272 107),Z7131,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3098⟩,⟨⟨(R u107 Z542 107),(R Z4916 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1503 93),Z6162,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2508 113),Z7413,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z5101 u78 78),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1847,Z6725,Z1847,Z1847⟩,⟨Z2672,Z7600,Z2672,Z2672⟩,Z3758⟩⟩,⟨⟨⟨Z163,Z4280,Z163,Z163⟩,⟨Z1114,(R Z5373 u96 96),Z1114,Z1114⟩,⟨Z2178,(R (R Z6970 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4782,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1319 26),(R (R Z5818 u38 38) u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2311 45),Z7195,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z596 80),Z4962,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u26 Z1537 26),Z6318,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u49 Z2527 49),Z7449,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩,⟨⟨Z932,(R (R (R Z5165 u38 38) u78 78) u102 102),Z932,Z932⟩,⟨Z1884,Z6788,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7628,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R (R Z5170 u38 38) u78 78) u102 102),Z972,Z972⟩,⟨Z1889,Z6801,Z1889,Z1889⟩,⟨Z2731,Z7691,Z2731,Z2731⟩⟩,⟨⟨Z173,Z4350,Z173,Z173⟩,⟨Z1130,(R Z5379 u96 96),Z1130,Z1130⟩,⟨Z2201,(R (R Z6991 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u26 Z2953 26),Z7833,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z354,Z4796,Z354,Z354⟩,⟨(R u26 Z1324 26),(R (R Z5824 u38 38) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2317 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3163⟩,⟨⟨(R u80 Z604 80),(R Z5014 u96 96),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1572,Z6338,Z1572,Z1572⟩,⟨(R u49 Z2532 49),Z7456,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1002 24),(R Z5190 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2038,Z6849,Z2038,Z2038⟩,⟨(R Z2785 u102 102),Z7728,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z191,(R Z4588 u96 96),Z191,Z191⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5495,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2228 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z392,Z4874,Z392,Z392⟩,⟨(R u27 (R u26 Z1417 26) 27),Z5868,(R u27 (R u26 Z1417 26) 27),(R u27 (R u26 Z1417 26) 27)⟩,⟨(R u45 Z2336 45),Z7246,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5049,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6542,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z7517,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4082 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R Z5272 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2068,Z6902,Z2068,Z2068⟩,⟨Z2830,Z7760,Z2830,Z2830⟩⟩,⟨⟨Z261,Z4688,Z261,Z261⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R (R Z5765 u38 38) u96 96) u102 102),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2245 43),Z7045,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067⟩,⟨⟨Z500,Z4901,Z500,Z500⟩,⟨(R (R (R Z1462 u90 90) u91 91) u96 96),Z6070,(R (R (R Z1462 u90 90) u91 91) u96 96),(R (R (R Z1462 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R u80 Z755 80),(R Z5082 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u43 Z1789 43),(R (R Z6688 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,Z7583,Z2660,Z2660⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4186 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z5294,Z1101,Z1101⟩,⟨(R Z2098 u102 102),Z6952,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2872,(R (R Z7786 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u23 Z308 23),(R Z4759 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1308 26),(R Z5783 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2277 107),Z7149,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z559 u91 91),(R Z4927 u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1515 93),Z6206,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2513 113),Z7421,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5152 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,Z6735,Z1858,Z1858⟩,⟨Z2677,(R (R Z7611 u64 64) u128 128),Z2677,Z2677⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),(R Z5177 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1939 u102 102),Z6811,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2759 u38 38),(R (R Z7696 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z177,(R (R (R Z4557 u38 38) u96 96) u102 102),Z177,Z177⟩,⟨Z1140,Z5408,Z1140,Z1140⟩,⟨Z2205,Z6996,Z2205,Z2205⟩,⟨(R u26 Z2962 26),(R (R Z7839 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u24 Z363 24),Z4809,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1333 26),(R (R Z5828 u38 38) u102 102),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 Z2322 109),(R (R Z7214 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z608 80),(R Z5018 u96 96),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u23 Z1580 23),Z6362,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2552 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),(R (R Z5200 u38 38) u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2046,Z6865,Z2046,Z2046⟩,⟨Z2795,Z7734,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5507,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u107 Z2233 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u1 Z423 1),(R (R Z4879 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u27 Z1421 27),Z5972,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2361 109),Z7251,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),(R Z5057 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R (R Z6568 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z7526,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4092 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R Z5276 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2080,Z6908,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R (R Z7765 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z271 u38 38),Z4706,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1214 24),(R Z5770 u96 96),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u43 Z2249 43),(R (R Z7094 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z509 u90 90),(R Z4905 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1494 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),(R (R Z7291 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3339⟩,⟨⟨Z776,(R Z5086 u78 78),Z776,Z776⟩,⟨(R u107 Z1818 107),(R (R Z6712 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,Z7588,Z2664,Z2664⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z4224 u38 38) u102 102),Z141,Z141⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6961,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z322,(R Z4764 u78 78),Z322,Z322⟩,⟨(R u26 Z1312 26),(R Z5788 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2300 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z587 u16 16),Z4936,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,(R (R Z6230 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u113 Z2518 113),Z7438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5156 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,Z6749,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z5181 u78 78),Z992,Z992⟩,⟨Z2020,(R (R Z6817 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2771,Z7713,Z2771,Z2771⟩⟩,⟨⟨Z181,(R Z4568 u96 96),Z181,Z181⟩,⟨(R Z1144 u88 88),Z5417,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2214 43),Z7001,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2975,(R (R Z7845 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z372 24),(R Z4861 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u27 Z1382 27),(R (R Z5836 u38 38) u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2326 109),Z7223,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3191⟩,⟨⟨Z615,(R (R Z5030 u38 38) u102 102),Z615,Z615⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z6448 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2556 113),Z7484,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z5206,Z1019,Z1019⟩,⟨Z2054,(R (R Z6880 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u23 Z2805 23),(R (R Z7740 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4632 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R Z5756 u96 96),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u107 Z2237 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u65 Z446 65),Z4887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1425 26),Z6012,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7259,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z724,(R Z5067 u78 78),Z724,Z724⟩,⟨Z1771,(R (R Z6598 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2617 113),Z7547,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),Z5284,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2084,Z6933,Z2084,Z2084⟩,⟨(R u24 Z2844 24),Z7770,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z285,(R (R Z4743 u38 38) u102 102),Z285,Z285⟩,⟨(R u24 Z1218 24),(R Z5775 u96 96),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u107 Z2269 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3092⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1499 93),Z6130,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u80 Z821 80),(R Z5097 u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1833,Z6720,Z1833,Z1833⟩,⟨Z2669,(R (R Z7596 u64 64) u128 128),Z2669,Z2669⟩,Z3722⟩⟩,⟨⟨⟨Z160,Z4240,Z160,Z160⟩,⟨(R u24 Z1109 24),Z5310,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2155,Z6966,Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z335,(R Z4774 u96 96),Z335,Z335⟩,⟨(R u26 Z1316 26),(R (R Z5792 u38 38) u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2308 45),Z7192,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u80 Z592 80),(R (R Z4958 u38 38) u102 102),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1533,Z6312,Z1533,Z1533⟩,⟨(R u49 Z2524 49),Z7444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨Z922,(R Z5160 u78 78),Z922,Z922⟩,⟨Z1880,Z6779,Z1880,Z1880⟩,⟨(R u113 Z2712 113),Z7624,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z996 24),(R Z5185 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2028,Z6839,Z2028,Z2028⟩,⟨(R Z2781 u102 102),(R (R Z7722 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z187,(R Z4576 u96 96),Z187,Z187⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5484 u38 38) u102 102),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u43 Z2224 43),Z7005,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2986,(R (R Z7851 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z384 80),(R Z4866 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1413,Z5855,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3203⟩,⟨⟨(R u45 Z627 45),(R (R Z5034 u38 38) u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z6518,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u49 Z2576 49),Z7496,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z5268 u96 96),Z1029,Z1029⟩,⟨Z2058,Z6892,Z2058,Z2058⟩,⟨Z2818,(R (R Z7753 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4645 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R (R Z5761 u38 38) u96 96) u102 102),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u107 Z2241 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z472,Z4896,Z472,Z472⟩,⟨Z1432,Z6048,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7264 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5071 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2651,(R (R Z7560 u64 64) u128 128),Z2651,Z2651⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1097 24),(R (R Z5289 u38 38) u102 102),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2094,Z6942,Z2094,Z2094⟩,⟨(R u24 Z2856 24),Z7777,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4751 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u24 Z1227 24),(R Z5779 u96 96),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u107 Z2273 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z545 107),(R Z4917 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1506 93),Z6174,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2509 113),Z7414,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩,⟨⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R Z5148 u78 78) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨Z1849,Z6726,Z1849,Z1849⟩,⟨Z2673,Z7601,Z2673,Z2673⟩,Z3759⟩⟩,⟨⟨⟨Z164,Z4308,Z164,Z164⟩,⟨Z1126,(R (R (R Z5374 u38 38) u96 96) u102 102),Z1126,Z1126⟩,⟨Z2195,Z6982,Z2195,Z2195⟩,⟨(R u113 Z2934 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4783,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1320 26),(R (R Z5819 u38 38) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 Z2313 109),Z7196,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z597 80),Z4963,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u26 Z1538 26),Z6320,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u49 Z2528 49),Z7451,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5166 u38 38) u78 78) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1885,(R (R Z6792 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R (R Z5171 u38 38) u78 78) u102 102),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1890,(R (R Z6805 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2734,Z7692,Z2734,Z2734⟩⟩,⟨⟨Z174,Z4351,Z174,Z174⟩,⟨Z1131,(R Z5380 u96 96),Z1131,Z1131⟩,⟨Z2202,Z6992,Z2202,Z2202⟩,⟨Z2957,Z7834,Z2957,Z2957⟩⟩,⟨⟨(R u24 Z356 24),Z4797,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1325 26),(R (R Z5825 u38 38) u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2319 109),Z7204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3165⟩,⟨⟨Z605,(R Z5015 u96 96),Z605,Z605⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6340,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2549 113),Z7457,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1003,(R Z5192 u78 78),Z1003,Z1003⟩,⟨Z2041,Z6850,Z2041,Z2041⟩,⟨(R Z2786 u102 102),(R (R Z7729 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z192,(R (R Z4592 u38 38) u102 102),Z192,Z192⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5498,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2229 107),Z7016,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u80 Z394 80),(R (R Z4876 u38 38) u102 102),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u27 Z1418 27),Z5869,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2339 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5050,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6552,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),Z7520,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4084 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R Z5273 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2069,Z6904,Z2069,Z2069⟩,⟨(R Z2835 u87 87),Z7761,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z268,Z4692,Z268,Z268⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R (R Z5766 u38 38) u96 96) u102 102),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2246 43),(R (R Z7052 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4902,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1464 u91 91) u96 96),Z6072,(R (R Z1464 u91 91) u96 96),(R (R Z1464 u91 91) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u80 Z756 80),(R Z5083 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u43 Z1793 43),Z6694,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2661,Z7584,Z2661,Z2661⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4188 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1102,Z5297,Z1102,Z1102⟩,⟨(R Z2099 u102 102),Z6954,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2878,(R (R Z7790 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z309,(R (R (R Z4760 u38 38) u78 78) u102 102),Z309,Z309⟩,⟨(R u26 Z1309 26),(R Z5784 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2278 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z565,(R (R Z4929 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1516 93),Z6218,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2515 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5153 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z6739,Z1866,Z1866⟩,⟨Z2678,Z7612,Z2678,Z2678⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5178 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1996,Z6812,Z1996,Z1996⟩,⟨Z2762,Z7703,Z2762,Z2762⟩⟩,⟨⟨Z178,(R (R (R Z4558 u38 38) u96 96) u102 102),Z178,Z178⟩,⟨Z1141,Z5409,Z1141,Z1141⟩,⟨Z2206,Z6997,Z2206,Z2206⟩,⟨(R u26 Z2964 26),(R (R Z7841 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u24 Z365 24),Z4812,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u27 Z1362 27),(R (R Z5829 u38 38) u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2323 109),Z7216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z609 80),(R Z5019 u96 96),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u23 Z1581 23),Z6364,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2553 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),Z5201,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2047,(R (R Z6868 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u23 Z2796 23),Z7735,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4624 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1160 23),(R (R (R Z5753 u38 38) u96 96) u102 102),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2234 107),Z7022,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z434 65),(R (R Z4880 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1422 27),Z5992,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7253,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z5063 u78 78) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1754 u38 38),Z6574,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2613 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,⟨(R Z1067 u29 29),Z5278,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2081,Z6913,Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R (R Z7767 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z272 u38 38),Z4716,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1215 24),(R Z5772 u96 96),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2250 43),Z7102,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4906 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1495 93),Z6102,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2479 80),(R (R Z7292 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3352⟩,⟨⟨(R u80 Z808 80),(R Z5087 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u107 Z1819 107),Z6713,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2665,Z7592,Z2665,Z2665⟩,Z3715⟩⟩,⟨⟨⟨Z149,Z4226,Z149,Z149⟩,⟨(R u24 Z1106 24),Z5306,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6962,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7796 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z330,(R Z4766 u78 78),Z330,Z330⟩,⟨(R u26 Z1313 26),(R (R Z5789 u38 38) u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2301 45),Z7188,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z588 u16 16),(R Z4942 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1530 26),(R (R Z6232 u64 64) u128 128),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2519 113),Z7440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1876,Z6754,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7618,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z5182 u78 78),Z993,Z993⟩,⟨Z2021,Z6834,Z2021,Z2021⟩,⟨Z2773,Z7716,Z2773,Z2773⟩⟩,⟨⟨Z184,(R Z4570 u96 96),Z184,Z184⟩,⟨(R Z1145 u88 88),(R (R (R Z5465 u38 38) u96 96) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2221 43),Z7002,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2978,(R (R Z7847 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z380,(R Z4863 u96 96),Z380,Z380⟩,⟨(R u27 Z1383 27),(R (R Z5837 u38 38) u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2327 109),Z7225,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3193⟩,⟨⟨Z618,(R (R Z5031 u38 38) u102 102),Z618,Z618⟩,⟨(R u27 Z1591 27),Z6506,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2557 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4020 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5207,Z1023,Z1023⟩,⟨Z2055,(R (R Z6882 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u23 Z2807 23),Z7746,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4636 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R Z5757 u96 96),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u107 Z2238 107),Z7032,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z455,Z4888,Z455,Z455⟩,⟨(R u26 Z1426 26),Z6034,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7260,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨(R Z746 u16 16),(R Z5068 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R Z6599 u64 64) u128 128),Z1772,Z1772⟩,⟨Z2628,(R (R Z7551 u64 64) u128 128),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1091 u87 87),(R (R Z5286 u38 38) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2085,Z6935,Z2085,Z2085⟩,⟨(R u24 Z2847 24),Z7774,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z294 u78 78),Z4747,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1219 24),(R Z5776 u96 96),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2270 107),Z7128,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3093⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4914 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1500 93),Z6132,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2506 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R Z5098 u78 78),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨Z1837,Z6721,Z1837,Z1837⟩,⟨Z2670,Z7598,Z2670,Z2670⟩,Z3724⟩⟩,⟨⟨⟨Z161,Z4246,Z161,Z161⟩,⟨(R u24 Z1110 24),Z5312,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2175,Z6967,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4775,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1317 26),(R (R Z5794 u38 38) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2309 45),Z7193,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z593,Z4960,Z593,Z593⟩,⟨Z1535,Z6314,Z1535,Z1535⟩,⟨(R u49 Z2525 49),Z7447,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩,⟨⟨(R Z930 u90 90),(R Z5161 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1882,Z6780,Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7625,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R Z5186 u78 78),Z999,Z999⟩,⟨Z2029,Z6843,Z2029,Z2029⟩,⟨Z2782,Z7724,Z2782,Z2782⟩⟩,⟨⟨Z188,(R Z4582 u96 96),Z188,Z188⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R Z5486 u38 38) u102 102),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u43 Z2225 43),Z7007,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R (R Z7852 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z386,(R Z4867 u96 96),Z386,Z386⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5857,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u45 Z2332 45),Z7241,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3204⟩,⟨⟨(R u109 Z657 109),(R (R Z5035 u38 38) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u24 Z1636 24),Z6520,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2579 49),Z7497,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R (R Z5269 u38 38) u96 96) u102 102),Z1030,Z1030⟩,⟨Z2059,Z6894,Z2059,Z2059⟩,⟨Z2819,Z7754,Z2819,Z2819⟩⟩,⟨⟨Z244,(R (R Z4647 u38 38) u102 102),Z244,Z244⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R (R Z5762 u38 38) u96 96) u102 102),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2242,Z7038,Z2242,Z2242⟩,(R u107 Z3042 107)⟩,⟨⟨(R u26 Z475 26),Z4897,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1459,Z6058,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7270,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z750,(R Z5072 u78 78),Z750,Z750⟩,⟨Z1781,(R (R Z6672 u64 64) u128 128),Z1781,Z1781⟩,⟨Z2653,(R (R Z7563 u64 64) u128 128),Z2653,Z2653⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1098 24),(R (R Z5290 u38 38) u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2095,Z6944,Z2095,Z2095⟩,⟨(R u24 Z2859 24),Z7778,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4752 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1254,(R Z5780 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2274 107),Z7139,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u107 Z547 107),(R Z4918 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1507 93),Z6176,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2510 113),Z7417,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5149 u38 38) u78 78) u96 96) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z6727,Z1850,Z1850⟩,⟨Z2674,Z7603,Z2674,Z2674⟩,Z3760⟩⟩,⟨⟨⟨Z166,Z4346,Z166,Z166⟩,⟨Z1127,(R Z5376 u96 96),Z1127,Z1127⟩,⟨Z2197,Z6987,Z2197,Z2197⟩,⟨(R u113 Z2937 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4789 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1321 26),(R (R Z5821 u38 38) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2314 109),Z7197,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z599,Z4965,Z599,Z599⟩,⟨Z1539,Z6330,Z1539,Z1539⟩,⟨(R u49 Z2529 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5167 u38 38) u78 78) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1886,Z6793,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28836 ok28836)
