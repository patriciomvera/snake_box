import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33585 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 219447) (lf 6627328632320038) (lf 3589)) (node (lf 8175442375036040) (lf 26875039768) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 25954187961) (lf 8950875086690368) (lf 25954187961) (lf 25954187961)) (node (lf 9022690991124688) (lf 16237689055244) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 11278859) (lf 213369) (lf 6626917657633840) (lf 11278859)) (node (lf 14910510607) (lf 7050089782607902) (lf 14910510607) (lf 14910510607)) (node (lf 28104297097) (lf 34418272276) (lf 28104297097) (lf 28104297097)) (node (lf 31333140680) (lf 15968178829324) (lf 31333140680) (lf 31333140680))) (node (node (lf 55913093) (lf 14041878648867) (lf 34423792690) (lf 55913093)) (node (lf 16020005) (lf 7895340694935592) (lf 16020005) (lf 16020005)) (node (lf 21274189) (lf 12937530972168) (lf 21274189) (lf 21274189)) (node (lf 25303559741488) (lf 17618529978382) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 15691170269858) (lf 12528165338136) (lf 17620154753092) (lf 15691170269858)) (node (lf 16546355) (lf 8949360842271790) (lf 16546355) (lf 16546355)) (node (lf 8670640303869078) (lf 8174887233413128) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9024756340350174) (lf 8174478674646052) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 83603) (lf 211273) (lf 17623368126502) (lf 83603)) (node (lf 8200149547) (lf 28486707224) (lf 8200149547) (lf 8200149547)) (node (lf 35395) (lf 7473132521691208) (lf 35395) (lf 35395)) (node (lf 118467) (lf 34402748428) (lf 118467) (lf 118467))) (node (node (lf 20725263) (lf 211867) (lf 8175717235849264) (lf 20725263)) (node (lf 32123999911) (lf 7895339352758302) (lf 32123999911) (lf 32123999911)) (node (lf 54368971) (lf 15349185540144) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 32803692556) (lf 65920747) (lf 65920747))) (node (node (lf 79387) (lf 14044996081728) (lf 16795517886520) (lf 79387)) (node (lf 25684176563) (lf 7189592200469548) (lf 25684176563) (lf 25684176563)) (node (lf 30253883081) (lf 8172550771186696) (lf 30253883081) (lf 30253883081)) (node (lf 64342228) (lf 16789602846740) (lf 64342228) (lf 64342228))) (node (node (lf 8104935923207842) (lf 14178781253656) (lf 8390129521055848) (lf 8104935923207842)) (node (lf 32799277) (lf 14179597589550) (lf 32799277) (lf 32799277)) (node (lf 48733) (lf 8386543223336968) (lf 48733) (lf 48733)) (node (lf 201987) (lf 6626916047021092) (lf 201987) (lf 201987)))) (node (node (node (lf 51718789) (lf 214357) (lf 6627329169190954) (lf 51718789)) (node (lf 14645746213) (lf 7892865451577374) (lf 14645746213) (lf 14645746213)) (node (lf 30791801541) (lf 27412983884) (lf 30791801541) (lf 30791801541)) (node (lf 62247653) (lf 16378081334284) (lf 62247653) (lf 62247653))) (node (node (lf 7693) (lf 25787400216) (lf 17620149510192) (lf 7693)) (node (lf 12869161) (lf 17475986585630) (lf 12869161) (lf 12869161)) (node (lf 31864494795) (lf 12943979477048) (lf 31864494795) (lf 31864494795)) (node (lf 31871047852) (lf 7329775907523598) (lf 31871047852) (lf 31871047852))) (node (node (lf 16530959) (lf 26894727240) (lf 7331843665856572) (lf 16530959)) (node (lf 8668436978558118) (lf 7050091661656108) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 11969020535546900) (lf 6625950216243208) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 25854794584120) (lf 6627326216400916) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 14105727525) (lf 17477865592856) (lf 14105727525) (lf 14105727525)) (node (lf 16543263) (lf 13218598649910) (lf 16543263) (lf 16543263)) (node (lf 108235) (lf 8176261622958088) (lf 108235) (lf 108235)) (node (lf 217369) (lf 8316453114640420) (lf 217369) (lf 217369)))) (node (node (node (lf 70153) (lf 218465) (lf 8316591358901290) (lf 70153)) (node (lf 16241464267940) (lf 6767377853209630) (lf 16241464267940) (lf 16241464267940)) (node (lf 9816541705) (lf 14522662278152) (lf 9816541705) (lf 9816541705)) (node (lf 61197991) (lf 14317562913804) (lf 61197991) (lf 61197991))) (node (node (lf 41481) (lf 13770109259806) (lf 6697973865543730) (lf 41481)) (node (lf 25816291496) (lf 7893828866436136) (lf 25816291496) (lf 25816291496)) (node (lf 28105873095) (lf 16248990390376) (lf 28105873095) (lf 28105873095)) (node (lf 16455422287022) (lf 16791211892750) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 25461273) (lf 28505337940) (lf 17623910766652) (lf 25461273)) (node (lf 17068585) (lf 7895890987624492) (lf 17068585) (lf 17068585)) (node (lf 60999) (lf 8314937528044552) (lf 60999) (lf 60999)) (node (lf 13378667731269692) (lf 5992772710976548) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 31321313959) (lf 15417615608856) (lf 31321313959) (lf 31321313959)) (node (lf 34275683999) (lf 15417622970422) (lf 34275683999) (lf 34275683999)) (node (lf 115421) (lf 11426502024204) (lf 115421) (lf 115421)) (node (lf 199979) (lf 8389845516341284) (lf 199979) (lf 199979))))) (node (node (node (node (lf 69253) (lf 219451) (lf 17616925650982) (lf 69253)) (node (lf 6320051723) (lf 14595931543576) (lf 6320051723) (lf 6320051723)) (node (lf 34544647865) (lf 8951012525644864) (lf 34544647865) (lf 34544647865)) (node (lf 17622443339984) (lf 11704333781004) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 40705675) (lf 219513) (lf 17616122962992) (lf 40705675)) (node (lf 23802500775) (lf 7894514719031326) (lf 23802500775) (lf 23802500775)) (node (lf 31329723081) (lf 14525085546532) (lf 31329723081) (lf 31329723081)) (node (lf 31333126312) (lf 34409052172) (lf 31333126312) (lf 31333126312))) (node (node (lf 14430743) (lf 17477875334188) (lf 8175718309591096) (lf 14430743)) (node (lf 21173666604068) (lf 7895478133890088) (lf 21173666604068) (lf 21173666604068)) (node (lf 25469519) (lf 15961199482888) (lf 25469519) (lf 25469519)) (node (lf 13026617316910130) (lf 16795506876430) (lf 13026617316910130) (lf 13026617316910130))) (node (node (lf 5298136284355380230) (lf 14177439071256) (lf 17623912863812) (lf 5298136284355380230)) (node (lf 16016923) (lf 8950048037044270) (lf 16016923) (lf 16016923)) (node (lf 31765077) (lf 17615844040712) (lf 31765077) (lf 31765077)) (node (lf 8989227831901374) (lf 17615046071332) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 3412485) (lf 218441) (lf 6908254392180778) (lf 3412485)) (node (lf 6051088909) (lf 17484844941336) (lf 6051088909) (lf 6051088909)) (node (lf 100933) (lf 7895482428857416) (lf 100933) (lf 100933)) (node (lf 120483) (lf 12941557517324) (lf 120483) (lf 120483))) (node (node (lf 27824823947) (lf 219519) (lf 17617465145392) (lf 27824823947)) (node (lf 25681546895) (lf 7895476791712798) (lf 25681546895) (lf 25681546895)) (node (lf 8247326714725514) (lf 15352406777904) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 16386939738124) (lf 61707947) (lf 61707947))) (node (node (lf 79499) (lf 15419385626688) (lf 17623372845112) (lf 79499)) (node (lf 25684176551) (lf 11980305882156) (lf 25684176551) (lf 25684176551)) (node (lf 30119664844) (lf 17611280620552) (lf 30119664844) (lf 30119664844)) (node (lf 31780455) (lf 6485626654315540) (lf 31780455) (lf 31780455))) (node (node (lf 86569) (lf 22581104664) (lf 17624190737512) (lf 86569)) (node (lf 50690733) (lf 14591915501614) (lf 50690733) (lf 50690733)) (node (lf 47643) (lf 6909074462504968) (lf 47643) (lf 47643)) (node (lf 218023) (lf 17616119817252) (lf 218023) (lf 218023)))) (node (node (node (lf 18616839) (lf 210263) (lf 8316179042037802) (lf 18616839)) (node (lf 23801976485) (lf 6133921711937566) (lf 23801976485) (lf 23801976485)) (node (lf 8036082504795268) (lf 15420844195918) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64346853) (lf 12668020744204) (lf 64346853) (lf 64346853))) (node (node (lf 12852745) (lf 27700010008) (lf 8390122004863024) (lf 12852745)) (node (lf 12868137) (lf 11842330056744) (lf 12868137) (lf 12868137)) (node (lf 31867642573) (lf 32804532280) (lf 31867642573) (lf 31867642573)) (node (lf 33349199) (lf 6626363338413070) (lf 33349199) (lf 33349199))) (node (node (lf 15281266963606) (lf 14595960645708) (lf 17618542037052) (lf 15281266963606)) (node (lf 8668436843023510) (lf 7894516598079532) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32940337813) (lf 8174062599686152) (lf 32940337813) (lf 32940337813)) (node (lf 25854790905912) (lf 6697969839011860) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 7663276553) (lf 14042147085336) (lf 7663276553) (lf 7663276553)) (node (lf 33324575) (lf 13768354467894) (lf 33324575) (lf 33324575)) (node (lf 104091) (lf 8388192490790920) (lf 104091) (lf 104091)) (node (lf 218399) (lf 7331428127767588) (lf 218399) (lf 218399)))) (node (node (node (lf 19157513) (lf 207203) (lf 8317003675764778) (lf 19157513)) (node (lf 89647) (lf 11978426833950) (lf 89647) (lf 89647)) (node (lf 14112033289) (lf 28362950668) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 12943973445644) (lf 64868007) (lf 64868007))) (node (node (lf 13380115) (lf 15415081746462) (lf 17617465669682) (lf 13380115)) (node (lf 26131) (lf 7050091124785192) (lf 26131) (lf 26131)) (node (lf 32132931215) (lf 32811046995) (lf 32132931215) (lf 32132931215)) (node (lf 29153897) (lf 8316175283941390) (lf 29153897) (lf 29153897))) (node (node (lf 22051) (lf 30115950688) (lf 8176268870715454) (lf 22051)) (node (lf 31748649) (lf 15416279744556) (lf 31748649) (lf 31748649)) (node (lf 111315) (lf 6485625043702792) (lf 111315) (lf 111315)) (node (lf 13449173917023294) (lf 6696460157996068) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 31319216805) (lf 13769684058136) (lf 31319216805) (lf 31319216805)) (node (lf 17480567057566) (lf 17479207811126) (lf 17480567057566) (lf 17480567057566)) (node (lf 49759) (lf 12938336279564) (lf 49759) (lf 49759)) (node (lf 216365) (lf 17623904475172) (lf 216365) (lf 216365))))) (node (node (node (node (lf 99973) (lf 213313) (lf 17617462523942) (lf 99973)) (node (lf 31587130027) (lf 17482160576536) (lf 31587130027) (lf 31587130027)) (node (lf 34544646833) (lf 8951424842508352) (lf 34544646833) (lf 34544646833)) (node (lf 6381115388755739682) (lf 12941289080844) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 53302923) (lf 211325) (lf 8175442357940272) (lf 53302923)) (node (lf 25682075303) (lf 7191377027829790) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663940) (lf 34415134756) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628523) (lf 16380765699084) (lf 28628523) (lf 28628523))) (node (node (lf 41758343) (lf 13218609922102) (lf 8175855748545592) (lf 41758343)) (node (lf 93751) (lf 7895890450753576) (lf 93751) (lf 93751)) (node (lf 25469517) (lf 5780013451320328) (lf 25469517) (lf 25469517)) (node (lf 64874163) (lf 16798728114190) (lf 64874163) (lf 64874163))) (node (node (lf 5299825684776764422) (lf 21238922264) (lf 8389851421921360) (lf 5299825684776764422)) (node (lf 11056284949308442) (lf 13767280726062) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 25473561) (lf 8175024672367624) (lf 25473561) (lf 25473561)) (node (lf 34560655552) (lf 6697147352768548) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 9705989) (lf 218445) (lf 17615852953642) (lf 9705989)) (node (lf 14641550861) (lf 6063278089326622) (lf 14641550861) (lf 14641550861)) (node (lf 5840189336398889988) (lf 17481623730248) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8530729332999330) (lf 12117457523724) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27829018247) (lf 23097001496) (lf 7331842055243824) (lf 27829018247)) (node (lf 6697148857535630) (lf 14589766969374) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 10891856397) (lf 32804528176) (lf 10891856397) (lf 10891856397)) (node (lf 32823853) (lf 67233804) (lf 32823853) (lf 32823853))) (node (node (lf 58030741) (lf 26222852160) (lf 16799544433720) (lf 58030741)) (node (lf 33200369319) (lf 7049404466883628) (lf 33200369319) (lf 33200369319)) (node (lf 58963) (lf 7328538151626760) (lf 58963) (lf 58963)) (node (lf 31247927) (lf 6274932737073172) (lf 31247927) (lf 31247927))) (node (node (lf 14103629349) (lf 13217241782296) (lf 34423823470) (lf 14103629349)) (node (lf 17071663) (lf 8952247060316206) (lf 17071663) (lf 17071663)) (node (lf 6237280849675981850) (lf 16792820938760) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 208137) (lf 8175440747327524) (lf 208137) (lf 208137)))) (node (node (node (lf 43848327) (lf 210267) (lf 6909079025907754) (lf 43848327)) (node (lf 31855040165) (lf 7189452882466846) (lf 31855040165) (lf 31855040165)) (node (lf 54366919) (lf 8952252160589908) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 14317294477324) (lf 64342693) (lf 64342693))) (node (node (lf 21258767) (lf 31475224) (lf 17624176057392) (lf 21258767)) (node (lf 33329) (lf 6767379195386920) (lf 33329) (lf 33329)) (node (lf 16245767640260) (lf 34415147068) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288293583) (lf 17615040304142) (lf 34288293583) (lf 34288293583))) (node (node (lf 15897) (lf 27431598156) (lf 16795518935100) (lf 15897)) (node (lf 14970393) (lf 13767012290604) (lf 14970393) (lf 14970393)) (node (lf 7755433910044820) (lf 5992768952880136) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65147) (lf 16793092520980) (lf 65147) (lf 65147))) (node (node (lf 23800925861) (lf 23385365528) (lf 23800925861) (lf 23800925861)) (node (lf 25954184879) (lf 14043232376886) (lf 25954184879) (lf 25954184879)) (node (lf 25475669) (lf 8389841758244872) (lf 25475669) (lf 25475669)) (node (lf 207141) (lf 17617730436132) (lf 207141) (lf 207141)))) (node (node (node (lf 27022135941) (lf 213361) (lf 17620147937322) (lf 27022135941)) (node (lf 8468586023) (lf 7049402587835422) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877871624) (lf 28366102540) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27576905) (lf 15967641956364) (lf 27576905) (lf 27576905))) (node (node (lf 47001235) (lf 26213937182) (lf 17617734106162) (lf 47001235)) (node (lf 16654588003474) (lf 8950047231737896) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164252632262) (lf 67234015) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29151793) (lf 7331287736023054) (lf 29151793) (lf 29151793))) (node (node (lf 87715) (lf 30115952736) (lf 8388199738548286) (lf 87715)) (node (lf 16257413657) (lf 17477865633836) (lf 16257413657) (lf 16257413657)) (node (lf 111255) (lf 8174474916549640) (lf 111255) (lf 111255)) (node (lf 34560931575) (lf 8385310030842916) (lf 34560931575) (lf 34560931575))) (node (node (lf 24876765833) (lf 15418957791256) (lf 24876765833) (lf 24876765833)) (node (lf 8740698681) (lf 13769696645184) (lf 8740698681) (lf 8740698681)) (node (lf 115423) (lf 16236883745804) (lf 115423) (lf 115423)) (node (lf 211253) (lf 6485629070234662) (lf 211253) (lf 211253))))) (node (node (node (node (lf 99975) (lf 200005) (lf 8317827772620838) (lf 99975)) (node (lf 16103487915146) (lf 27681397784) (lf 16103487915146) (lf 16103487915146)) (node (lf 17618139969720) (lf 25802371136) (lf 17618139969720) (lf 17618139969720)) (node (lf 117443) (lf 15964957591564) (lf 117443) (lf 117443))) (node (node (lf 20208141) (lf 217469) (lf 17616928272432) (lf 20208141)) (node (lf 32128197295) (lf 13765133242398) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663880) (lf 15348110221354) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 34411153420) (lf 62773995) (lf 62773995))) (node (node (lf 14955029) (lf 15417633194038) (lf 8317005554812984) (lf 14955029)) (node (lf 8470160935) (lf 17477328760872) (lf 8470160935) (lf 8470160935)) (node (lf 41545) (lf 6483700898339848) (lf 41545) (lf 41545)) (node (lf 64349412) (lf 34423774222) (lf 64349412) (lf 64349412))) (node (node (lf 24606232199) (lf 12529507520536) (lf 16799282288720) (lf 24606232199)) (node (lf 33341) (lf 14042159683630) (lf 33341) (lf 33341)) (node (lf 59093717) (lf 6697693350490120) (lf 59093717) (lf 59093717)) (node (lf 197891) (lf 8315628480913444) (lf 197891) (lf 197891)))) (node (node (node (lf 39129733) (lf 218447) (lf 8175029235770410) (lf 39129733)) (node (lf 8200149517) (lf 7048440515153950) (lf 8200149517) (lf 8200149517)) (node (lf 27567426181) (lf 14595942033484) (lf 27567426181) (lf 27567426181)) (node (lf 27576869) (lf 13079533868044) (lf 27576869) (lf 27576869))) (node (node (lf 14179603649670) (lf 24470383640) (lf 8177091625394224) (lf 14179603649670)) (node (lf 8386960926002318) (lf 15414401744926) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 5984585725245949964) (lf 32804529202) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31869737645) (lf 8174063404992526) (lf 31869737645) (lf 31869737645))) (node (node (lf 57768090) (lf 14183106911304) (lf 7331431348993084) (lf 57768090)) (node (lf 33199842983) (lf 7893829403307052) (lf 33199842983) (lf 33199842983)) (node (lf 108179) (lf 5992631513925640) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 17615847186452) (lf 66973367) (lf 66973367))) (node (node (lf 14107824679) (lf 14591636559896) (lf 14107824679) (lf 14107824679)) (node (lf 8740691487) (lf 7050093003833398) (lf 8740691487) (lf 8740691487)) (node (lf 128733) (lf 8175849306094600) (lf 128733) (lf 128733)) (node (lf 208141) (lf 6697971986495524) (lf 208141) (lf 208141)))) (node (node (node (lf 52240007) (lf 211297) (lf 8386822664648746) (lf 52240007)) (node (lf 31859237549) (lf 11840987879454) (lf 31859237549) (lf 31859237549)) (node (lf 54365831) (lf 30097338464) (lf 54365831) (lf 54365831)) (node (lf 27037223) (lf 32795287564) (lf 27037223) (lf 27037223))) (node (node (lf 25101) (lf 51181592) (lf 7331017689952306) (lf 25101)) (node (lf 25950509737) (lf 11979770059816) (lf 25950509737) (lf 25950509737)) (node (lf 6020685853485732934) (lf 32804538436) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32138698415) (lf 7330463102296078) (lf 32138698415) (lf 32138698415))) (node (node (lf 49695) (lf 15420862808142) (lf 16798740172860) (lf 49695)) (node (lf 16257413687) (lf 8950872402335788) (lf 16257413687) (lf 16257413687)) (node (lf 45639) (lf 6626087655197704) (lf 45639) (lf 45639)) (node (lf 26130210412636) (lf 16799266560020) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 24876765863) (lf 13768341875736) (lf 24876765863) (lf 24876765863)) (node (lf 34276212399) (lf 14592988194870) (lf 34276212399) (lf 34276212399)) (node (lf 32815701) (lf 17623897135112) (lf 32815701) (lf 32815701)) (node (lf 202023) (lf 8388196248887332) (lf 202023) (lf 202023)))) (node (node (node (lf 26887656070) (lf 219505) (lf 17623906048042) (lf 26887656070)) (node (lf 8468059687) (lf 7893827524258846) (lf 8468059687) (lf 8468059687)) (node (lf 31327621831) (lf 67216908) (lf 31327621831) (lf 31327621831)) (node (lf 16267907625) (lf 34408001548) (lf 16267907625) (lf 16267907625))) (node (node (lf 22293011) (lf 17480961031198) (lf 17620150034482) (lf 22293011)) (node (lf 14968341) (lf 13766475419688) (lf 14968341) (lf 14968341)) (node (lf 8389164117101710) (lf 11425696716808) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28615217) (lf 7331425174977550) (lf 28615217) (lf 28615217))) (node (node (lf 5263725831013024772) (lf 34142485624) (lf 17623911290942) (lf 5263725831013024772)) (node (lf 50426550) (lf 7471617203530798) (lf 50426550) (lf 50426550)) (node (lf 114375) (lf 6626774849970184) (lf 114375) (lf 114375)) (node (lf 34560929471) (lf 6485628801799204) (lf 34560929471) (lf 34560929471))) (node (node (lf 6486041818646664) (lf 14045636759576) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 17070649) (lf 7473131447949376) (lf 17070649) (lf 17070649)) (node (lf 115297) (lf 11702186289164) (lf 115297) (lf 115297)) (node (lf 220469) (lf 7330466323521574) (lf 220469) (lf 220469)))))) (node (node (node (node (node (lf 5637) (lf 210235) (lf 7331016079339558) (lf 5637)) (node (lf 8175442375035016) (lf 26876088344) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 25954187953) (lf 7473268886903872) (lf 25954187953) (lf 25954187953)) (node (lf 15491736383696) (lf 32787933196) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 11279883) (lf 214393) (lf 7330605104653360) (lf 11279883)) (node (lf 14914706983) (lf 7190827272011806) (lf 14914706983) (lf 14914706983)) (node (lf 31329718981) (lf 15347303339044) (lf 31329718981) (lf 31329718981)) (node (lf 31333140648) (lf 16243057784844) (lf 31333140648) (lf 31333140648))) (node (node (lf 28493292676) (lf 14041901471788) (lf 6697974670850104) (lf 28493292676)) (node (lf 16019989) (lf 14041353328680) (lf 16019989) (lf 16019989)) (node (lf 21274185) (lf 13074970449928) (lf 21274185) (lf 21274185)) (node (lf 25303558692912) (lf 8177087061991438) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 8033879178167428) (lf 13215362726936) (lf 16798742270020) (lf 8033879178167428)) (node (lf 16546347) (lf 7050091930091566) (lf 16546347) (lf 16546347)) (node (lf 111193) (lf 8315624722817032) (lf 111193) (lf 111193)) (node (lf 9024756340341950) (lf 8315216164049956) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 99987) (lf 213321) (lf 6274935689863210) (lf 99987)) (node (lf 6588487181) (lf 17483234322456) (lf 6588487181) (lf 6588487181)) (node (lf 101059) (lf 7895344989902920) (lf 101059) (lf 101059)) (node (lf 118435) (lf 11704602217484) (lf 118435) (lf 118435))) (node (node (lf 20733455) (lf 213375) (lf 8316454725253168) (lf 20733455)) (node (lf 25681548943) (lf 14040011151390) (lf 25681548943) (lf 25681548943)) (node (lf 61709003) (lf 12942905735216) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 34414305292) (lf 62772939) (lf 62772939))) (node (node (lf 15899) (lf 14182435036224) (lf 17620151607352) (lf 15899)) (node (lf 24878343847) (lf 7259960945171500) (lf 24878343847) (lf 24878343847)) (node (lf 30253882057) (lf 8313288260590600) (lf 30253882057) (lf 30253882057)) (node (lf 126583) (lf 17614236567572) (lf 126583) (lf 126583))) (node (node (lf 8104385361822854) (lf 14591099686936) (lf 16799288580200) (lf 8104385361822854)) (node (lf 32801341) (lf 14179598638126) (lf 32801341) (lf 32801341)) (node (lf 47699) (lf 16792284065800) (lf 47699) (lf 47699)) (node (lf 203659) (lf 7330603494040612) (lf 203659) (lf 203659)))) (node (node (node (lf 51726981) (lf 217429) (lf 6908804147998762) (lf 51726981)) (node (lf 14641547789) (lf 11566109970462) (lf 14641547789) (lf 14641547789)) (node (lf 28642216581) (lf 17482160599116) (lf 28642216581) (lf 28642216581)) (node (lf 64344805) (lf 32793711628) (lf 64344805) (lf 64344805))) (node (node (lf 12852749) (lf 26222821400) (lf 8319478382252080) (lf 12852749)) (node (lf 12869161) (lf 6415398032922664) (lf 12869161) (lf 12869161)) (node (lf 31863445189) (lf 16242520925752) (lf 31863445189) (lf 31863445189)) (node (lf 16317982808236) (lf 8174200843947022) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 5155429569463331854) (lf 17481641819208) (lf 8176268602279996) (lf 5155429569463331854)) (node (lf 8668436978558102) (lf 7190829151060012) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 11968745254193172) (lf 6696318960945160) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 25854794575928) (lf 8316176089247764) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 7661177353) (lf 12530312829976) (lf 7661177353) (lf 7661177353)) (node (lf 33324599) (lf 13218599698486) (lf 33324599) (lf 33324599)) (node (lf 128723) (lf 17618528405512) (lf 128723) (lf 128723)) (node (lf 218393) (lf 8386821859342372) (lf 218393) (lf 218393)))) (node (node (node (lf 19141127) (lf 220075) (lf 16793098288170) (lf 19141127)) (node (lf 16243075668650) (lf 7048852832017438) (lf 16243075668650) (lf 16243075668650)) (node (lf 14112034313) (lf 14527762571272) (lf 14112034313) (lf 14112034313)) (node (lf 64872167) (lf 16241715602444) (lf 64872167) (lf 64872167))) (node (node (lf 21258761) (lf 14044987168798) (lf 7331292567861298) (lf 21258761)) (node (lf 28211) (lf 12529524829224) (lf 28211) (lf 28211)) (node (lf 28105873039) (lf 16386429344872) (lf 28105873039) (lf 28105873039)) (node (lf 17486886575278) (lf 17615845613582) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 49729) (lf 28505339988) (lf 17624179203132) (lf 49729)) (node (lf 17068569) (lf 14591646017580) (lf 17068569) (lf 17068569)) (node (lf 36375) (lf 8385306272746504) (lf 36375) (lf 36375)) (node (lf 26130206734396) (lf 6203878945082404) (lf 26130206734396) (lf 26130206734396))) (node (node (lf 31317118601) (lf 24459111448) (lf 31317118601) (lf 31317118601)) (node (lf 34275679903) (lf 8952248134058038) (lf 34275679903) (lf 34275679903)) (node (lf 58043085) (lf 11701380979724) (lf 58043085) (lf 58043085)) (node (lf 203051) (lf 17623367602212) (lf 203051) (lf 203051))))) (node (node (node (node (lf 71301) (lf 220475) (lf 8175715893671974) (lf 71301)) (node (lf 14373640747) (lf 15420568410136) (lf 14373640747) (lf 14373640747)) (node (lf 34544647857) (lf 7895893671979072) (lf 34544647857) (lf 34544647857)) (node (lf 54885) (lf 12116652214284) (lf 54885) (lf 54885))) (node (node (lf 44899979) (lf 221561) (lf 6627329974497328) (lf 44899979)) (node (lf 25682075307) (lf 13215377424414) (lf 25682075307) (lf 25682075307)) (node (lf 29180138121) (lf 16246159497252) (lf 29180138121) (lf 29180138121)) (node (lf 31332602024) (lf 14319173532684) (lf 31332602024) (lf 31332602024))) (node (node (lf 14433815) (lf 13217536180270) (lf 8316455798995000) (lf 14433815)) (node (lf 21173666604052) (lf 14178792283176) (lf 21173666604052) (lf 21173666604052)) (node (lf 41551) (lf 16236078438408) (lf 41551) (lf 41551)) (node (lf 64875251) (lf 17620140597262) (lf 64875251) (lf 64875251))) (node (node (lf 5299825684777029154) (lf 14589757504536) (lf 17624181300292) (lf 5299825684777029154)) (node (lf 16541227) (lf 7191379175313454) (lf 16541227) (lf 16541227)) (node (lf 23374361) (lf 6486174799520776) (lf 23374361) (lf 23374361)) (node (lf 34560918209) (lf 6274934884556836) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 5509637) (lf 211277) (lf 7330466860392490) (lf 5509637)) (node (lf 14641550885) (lf 32567320) (lf 14641550885) (lf 14641550885)) (node (lf 11428729413) (lf 8951425916250184) (lf 11428729413) (lf 11428729413)) (node (lf 124611) (lf 14315952294924) (lf 124611) (lf 124611))) (node (node (lf 27829018251) (lf 221567) (lf 8316592164207664) (lf 27829018251)) (node (lf 32128196263) (lf 14177450105886) (lf 32128196263) (lf 32128196263)) (node (lf 105037) (lf 15971284734000) (lf 105037) (lf 105037)) (node (lf 8812479994762410) (lf 32811046924) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41760403) (lf 25812594752) (lf 8390123078604856) (lf 41760403)) (node (lf 25684176535) (lf 11980306930732) (lf 25684176535) (lf 25684176535)) (node (lf 30119664840) (lf 5991532002289672) (lf 30119664840) (lf 30119664840)) (node (lf 31780407) (lf 6907839122527252) (lf 31780407) (lf 31780407))) (node (node (lf 6587436581) (lf 17477328719896) (lf 34423820392) (lf 6587436581)) (node (lf 50428588) (lf 8951422426589230) (lf 50428588) (lf 50428588)) (node (lf 42571) (lf 7331286930716680) (lf 42571) (lf 42571)) (node (lf 220075) (lf 6627328363884580) (lf 220075) (lf 220075)))) (node (node (node (lf 10231303) (lf 214359) (lf 16792292978730) (lf 10231303)) (node (lf 25413638827) (lf 6415396690745374) (lf 25413638827) (lf 25413638827)) (node (lf 8036632260609156) (lf 8952251355283534) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245573) (lf 12942899699724) (lf 62245573) (lf 62245573))) (node (node (lf 21241353) (lf 28505319448) (lf 16799273900080) (lf 21241353)) (node (lf 25133) (lf 11842331105320) (lf 25133) (lf 25133)) (node (lf 31867640517) (lf 34415145016) (lf 31867640517) (lf 31867640517)) (node (lf 33349167) (lf 7330050785432590) (lf 33349167) (lf 33349167))) (node (node (lf 15281266963598) (lf 15420585984076) (lf 8177093236006972) (lf 15281266963598)) (node (lf 94777) (lf 13217256472620) (lf 94777) (lf 94777)) (node (lf 32941386389) (lf 8314800089090056) (lf 32941386389) (lf 32941386389)) (node (lf 128635) (lf 8316450967156756) (lf 128635) (lf 128635))) (node (node (lf 14107828777) (lf 14179586563096) (lf 14107828777) (lf 14107828777)) (node (lf 17062194735) (lf 13768355516470) (lf 17062194735) (lf 17062194735)) (node (lf 128667) (lf 16795505303560) (lf 128667) (lf 128667)) (node (lf 198949) (lf 8175853064191012) (lf 198949) (lf 198949)))) (node (node (node (lf 9808654857) (lf 209251) (lf 16793903597610) (lf 9808654857)) (node (lf 6589011495) (lf 11978427882526) (lf 6589011495) (lf 6589011495)) (node (lf 14114132489) (lf 29973563404) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 13081412923404) (lf 60657319) (lf 60657319))) (node (node (lf 4938833749578622995) (lf 15414394390046) (lf 7331430006815794) (lf 4938833749578622995)) (node (lf 32662972051) (lf 7894516061208616) (lf 32662972051) (lf 32662972051)) (node (lf 27836386959) (lf 32811099756) (lf 27836386959) (lf 27836386959)) (node (lf 29153873) (lf 8386544028643342) (lf 29153873) (lf 29153873))) (node (node (lf 26147) (lf 30097326115) (lf 8317006360119358) (lf 26147)) (node (lf 31748633) (lf 15416280793132) (lf 31748633) (lf 31748633)) (node (lf 114393) (lf 6626362533106696) (lf 114393) (lf 114393)) (node (lf 13449173914926142) (lf 7329778860313636) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 24874666633) (lf 14044563013656) (lf 24874666633) (lf 24874666633)) (node (lf 17480567053470) (lf 7261750335934528) (lf 17480567053470) (lf 17480567053470)) (node (lf 48719) (lf 13075775757324) (lf 48719) (lf 48719)) (node (lf 219437) (lf 17624172911652) (lf 219437) (lf 219437))))) (node (node (node (node (lf 71303) (lf 215361) (lf 8175853332626470) (lf 71303)) (node (lf 11980319310986) (lf 14596199980056) (lf 11980319310986) (lf 11980319310986)) (node (lf 34544644785) (lf 15418964099136) (lf 34544644785) (lf 34544644785)) (node (lf 118501) (lf 13078728558604) (lf 118501) (lf 118501))) (node (node (lf 13904191757451) (lf 212349) (lf 8316179847344176) (lf 13904191757451)) (node (lf 23802498703) (lf 7261745772531742) (lf 23802498703) (lf 23802498703)) (node (lf 7614145052117128) (lf 34418280484) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29152811) (lf 34409577484) (lf 29152811) (lf 29152811))) (node (node (lf 48053911) (lf 13426115510326) (lf 8316593237949496) (lf 48053911)) (node (lf 8470687283) (lf 15415742873640) (lf 8470687283) (lf 8470687283)) (node (lf 25469517) (lf 5850382196022280) (lf 25469517) (lf 25469517)) (node (lf 65922739) (lf 8390117441460238) (lf 65922739) (lf 65922739))) (node (node (lf 24607806119) (lf 17475986537496) (lf 16798745415760) (lf 24607806119)) (node (lf 11056284949304346) (lf 13767281774638) (lf 11056284949304346) (lf 11056284949304346)) (node (lf 31765065) (lf 16791478756360) (lf 31765065) (lf 31765065)) (node (lf 34560655552) (lf 6908253586874404) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 18094597) (lf 210255) (lf 6626916852327466) (lf 18094597)) (node (lf 8200149541) (lf 6133646834028574) (lf 8200149541) (lf 8200149541)) (node (lf 5840189336935760900) (lf 7895482965728332) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117349) (lf 12254897001484) (lf 117349) (lf 117349))) (node (node (lf 27829026447) (lf 23128201240) (lf 8176266991667248) (lf 27829026447)) (node (lf 8386960926004390) (lf 14589768017950) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14651005453) (lf 34415140912) (lf 14651005453) (lf 14651005453)) (node (lf 28613165) (lf 6203738553337870) (lf 28613165) (lf 28613165))) (node (node (lf 49362068) (lf 17480559688768) (lf 17624178154552) (lf 49362068)) (node (lf 25683650215) (lf 7190141956287532) (lf 25683650215) (lf 25683650215)) (node (lf 109267) (lf 8313700577454088) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 6486038971179028) (lf 66973427) (lf 66973427))) (node (node (lf 6587436553) (lf 13766999693336) (lf 6587436553) (lf 6587436553)) (node (lf 17071647) (lf 23386452014) (lf 17071647) (lf 17071647)) (node (lf 114397) (lf 17617454659592) (lf 114397) (lf 114397)) (node (lf 198925) (lf 8316178236731428) (lf 198925) (lf 198925)))) (node (node (node (lf 52236935) (lf 212315) (lf 7331291494119466) (lf 52236935)) (node (lf 31859235499) (lf 7259821627168798) (lf 31859235499) (lf 31859235499)) (node (lf 60658375) (lf 28486725716) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 15966568210444) (lf 60132005) (lf 60132005))) (node (node (lf 6665) (lf 31491608) (lf 34423791664) (lf 6665)) (node (lf 23802501801) (lf 7471066642406440) (lf 23802501801) (lf 23802501801)) (node (lf 16247379040970) (lf 34418292796) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288293551) (lf 6626775655276558) (lf 34288293551) (lf 34288293551))) (node (node (lf 17055257) (lf 17482178690124) (lf 17620152655932) (lf 17055257)) (node (lf 31748663) (lf 8950597524426796) (lf 31748663) (lf 31748663)) (node (lf 8600134121530516) (lf 6203875186985992) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975475) (lf 17617726241812) (lf 66975475) (lf 66975475))) (node (node (lf 24874667685) (lf 23386414104) (lf 24874667685) (lf 24874667685)) (node (lf 25954184863) (lf 14043233425462) (lf 25954184863) (lf 25954184863)) (node (lf 25475661) (lf 16798726541320) (lf 25475661) (lf 25475661)) (node (lf 208165) (lf 7331840444631076) (lf 208165) (lf 208165)))) (node (node (node (lf 22584560772) (lf 215409) (lf 8319477576945706) (lf 22584560772)) (node (lf 6589009423) (lf 7190140077239326) (lf 6589009423) (lf 6589009423)) (node (lf 28104298181) (lf 28368203788) (lf 28104298181) (lf 28104298181)) (node (lf 31773257) (lf 16242520911884) (lf 31773257) (lf 31773257))) (node (node (lf 47003283) (lf 21918971934) (lf 16793905694770) (lf 47003283)) (node (lf 32527697042) (lf 7191378370007080) (lf 32527697042) (lf 32527697042)) (node (lf 7825252091006094) (lf 9776422983688) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29139505) (lf 8175712672446478) (lf 29139505) (lf 29139505))) (node (node (lf 91811) (lf 17484854656096) (lf 17620153180222) (lf 91811)) (node (lf 16255308313) (lf 6767929756511278) (lf 16255308313) (lf 16255308313)) (node (lf 108231) (lf 8315212405953544) (lf 108231) (lf 108231)) (node (lf 34560931567) (lf 17614509198372) (lf 34560931567) (lf 34560931567))) (node (node (lf 31321318057) (lf 25801293848) (lf 31321318057) (lf 31321318057)) (node (lf 17071677) (lf 13769697693760) (lf 17071677) (lf 17071677)) (node (lf 114383) (lf 16374323223564) (lf 114383) (lf 114383)) (node (lf 212277) (lf 6626366559638566) (lf 212277) (lf 212277))))) (node (node (node (node (lf 75403) (lf 202053) (lf 8388196517322790) (lf 75403)) (node (lf 16103756350602) (lf 17482429013016) (lf 16103756350602) (lf 16103756350602)) (node (lf 17618139969712) (lf 17480549986368) (lf 17618139969712) (lf 17618139969712)) (node (lf 117411) (lf 16239836547084) (lf 117411) (lf 117411))) (node (node (lf 9434640309031940) (lf 219517) (lf 6697973597108272) (lf 9434640309031940)) (node (lf 32124526223) (lf 13765134290974) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701662856) (lf 34418283562) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 15970863194124) (lf 65919723) (lf 65919723))) (node (node (lf 7656974857) (lf 15419383005238) (lf 17618540988472) (lf 7656974857)) (node (lf 5586648824694721558) (lf 17477328762920) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 49745) (lf 6624438387743752) (lf 49745) (lf 49745)) (node (lf 64349396) (lf 5992633124538388) (lf 64349396) (lf 64349396))) (node (node (lf 31052354215) (lf 13216704909336) (lf 17623916009552) (lf 31052354215)) (node (lf 32801341) (lf 8950872670771246) (lf 32801341) (lf 32801341)) (node (lf 56994505) (lf 7331012052807688) (lf 56994505) (lf 56994505)) (node (lf 199555) (lf 8385997225615396) (lf 199555) (lf 199555)))) (node (node (node (lf 43324037) (lf 221519) (lf 8315766725174314) (lf 43324037)) (node (lf 14645748269) (lf 7189178004557854) (lf 14645748269) (lf 14645748269)) (node (lf 30791799493) (lf 8951426453121100) (lf 30791799493) (lf 30791799493)) (node (lf 28625477) (lf 14316489167884) (lf 28625477) (lf 28625477))) (node (node (lf 14179607584394) (lf 26220194840) (lf 8317829114798128) (lf 14179607584394)) (node (lf 8386960790473870) (lf 8952244912832542) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 5984586550283113484) (lf 32795835954) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 31871060172) (lf 8385169639098382) (lf 31871060172) (lf 31871060172))) (node (node (lf 29577262228) (lf 14595423774792) (lf 8316593774820412) (lf 29577262228)) (node (lf 25683644055) (lf 12530061700140) (lf 25683644055) (lf 25683644055)) (node (lf 109141) (lf 6203737748031496) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 8315763772384276) (lf 64868023) (lf 64868023))) (node (node (lf 14103629321) (lf 15416273426456) (lf 14103629321) (lf 14103629321)) (node (lf 17062723119) (lf 7190830493237302) (lf 17062723119) (lf 17062723119)) (node (lf 113307) (lf 8316586795498504) (lf 113307) (lf 113307)) (node (lf 212243) (lf 6909078220601380) (lf 212243) (lf 212243)))) (node (node (node (lf 43855495) (lf 213345) (lf 16792829851690) (lf 43855495)) (node (lf 31859235493) (lf 11840988928030) (lf 31859235493) (lf 31859235493)) (node (lf 8106588688450694) (lf 17484844953696) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771943) (lf 34405900300) (lf 62771943) (lf 62771943))) (node (node (lf 41485) (lf 34142485528) (lf 8316180115779634) (lf 41485)) (node (lf 23802239144) (lf 8948810281147432) (lf 23802239144) (lf 23802239144)) (node (lf 6020121941324106766) (lf 34415151172) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288279215) (lf 8174888038719502) (lf 34288279215) (lf 34288279215))) (node (node (lf 25461279) (lf 27700031566) (lf 17623373893692) (lf 25461279)) (node (lf 7664849433) (lf 14179329154092) (lf 7664849433) (lf 7664849433)) (node (lf 61017) (lf 6696456399899656) (lf 61017) (lf 61017)) (node (lf 26130210412604) (lf 17623900280852) (lf 26130210412604) (lf 26130210412604))) (node (node (lf 23800925833) (lf 14043220831256) (lf 23800925833) (lf 23800925833)) (node (lf 34276212383) (lf 14592989243446) (lf 34276212383) (lf 34276212383)) (node (lf 32815693) (lf 17624165571592) (lf 32815693) (lf 32815693)) (node (lf 207143) (lf 16795512643620) (lf 207143) (lf 207143)))) (node (node (node (lf 26887656068) (lf 210291) (lf 16799540763690) (lf 26887656068)) (node (lf 6319525391) (lf 12528182651934) (lf 6319525391) (lf 6319525391)) (node (lf 28104298121) (lf 67223052) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 13081949796364) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 22295061) (lf 13770111881256) (lf 17623371272242) (lf 22295061)) (node (lf 16016933) (lf 13766476468264) (lf 16016933) (lf 16016933)) (node (lf 107089) (lf 11700575672328) (lf 107089) (lf 107089)) (node (lf 27566641) (lf 8175850111400974) (lf 27566641) (lf 27566641))) (node (node (lf 23264053893) (lf 11566088993816) (lf 16799546006590) (lf 23264053893)) (node (lf 48589992) (lf 7893829671742510) (lf 48589992) (lf 48589992)) (node (lf 126663) (lf 6697143594672136) (lf 126663) (lf 126663)) (node (lf 34560925375) (lf 6626366291203108) (lf 34560925375) (lf 34560925375))) (node (node (lf 8175442375036068) (lf 14183076237336) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17070641) (lf 7895343916161088) (lf 17070641) (lf 17070641)) (node (lf 12391577405141072) (lf 12114504722444) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 210231) (lf 8174891259944998) (lf 210231) (lf 210231)))))) (node (node (node (node (node (lf 5639) (lf 212283) (lf 8175441015762982) (lf 5639)) (node (lf 87595) (lf 17481623703576) (lf 87595) (lf 87595)) (node (lf 34544647869) (lf 7895481355115584) (lf 34544647869) (lf 34544647869)) (node (lf 17622443342040) (lf 34398545932) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 19668491) (lf 215971) (lf 8315767530480688) (lf 19668491)) (node (lf 14910508559) (lf 7261196016713758) (lf 14910508559) (lf 14910508559)) (node (lf 29178038921) (lf 14523474927652) (lf 29178038921) (lf 29178038921)) (node (lf 16042568028328) (lf 16380497262604) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 77335) (lf 14044990838828) (lf 6909080904955960) (lf 77335)) (node (lf 14961173) (lf 14041354377256) (lf 14961173) (lf 14961173)) (node (lf 21274185) (lf 13487288883208) (lf 21274185) (lf 21274185)) (node (lf 25303290257456) (lf 8317824551395342) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 15690632610948) (lf 13765120637976) (lf 17623375990852) (lf 15690632610948)) (node (lf 16546331) (lf 7261198164197422) (lf 16546331) (lf 16546331)) (node (lf 25473621) (lf 8385993467518984) (lf 25473621) (lf 25473621)) (node (lf 9024756338244798) (lf 8385584908751908) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 6836920372497540) (lf 214345) (lf 6486041923969066) (lf 6836920372497540)) (node (lf 14642600491) (lf 30096277528) (lf 14642600491) (lf 14642600491)) (node (lf 102083) (lf 14045648296008) (lf 102083) (lf 102083)) (node (lf 124651) (lf 12116920650764) (lf 124651) (lf 124651))) (node (node (lf 6316367371) (lf 215423) (lf 8386823469955120) (lf 6316367371)) (node (lf 32128196267) (lf 14040012199966) (lf 32128196267) (lf 32128196267)) (node (lf 53843595) (lf 14525088692272) (lf 53843595) (lf 53843595)) (node (lf 62772907) (lf 16248963387404) (lf 62772907) (lf 62772907))) (node (node (lf 81563) (lf 14594751899712) (lf 8319479455993912) (lf 81563)) (node (lf 24878343831) (lf 7471067179277356) (lf 24878343831) (lf 24878343831)) (node (lf 15421268400328) (lf 8383657005292552) (lf 15421268400328) (lf 15421268400328)) (node (lf 31780467) (lf 16789871283220) (lf 31780467) (lf 31780467))) (node (node (lf 8104935117636742) (lf 15415736553496) (lf 17623922301032) (lf 8104935117636742)) (node (lf 16794286637) (lf 8951010109725742) (lf 16794286637) (lf 16794286637)) (node (lf 47691) (lf 17616917786632) (lf 47691) (lf 47691)) (node (lf 206083) (lf 8315765919867940) (lf 206083) (lf 206083)))) (node (node (node (lf 13491068014725) (lf 218453) (lf 7331016616210474) (lf 13491068014725)) (node (lf 14645746189) (lf 11566111019038) (lf 14645746189) (lf 14645746189)) (node (lf 8036632798268098) (lf 17482160601164) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61196997) (lf 34404324364) (lf 61196997) (lf 61196997))) (node (node (lf 21241357) (lf 26894700568) (lf 8389847126954032) (lf 21241357)) (node (lf 17064495) (lf 6767241756432424) (lf 17064495) (lf 17064495)) (node (lf 29717011141) (lf 16246164740152) (lf 29717011141) (lf 29717011141)) (node (lf 31869474988) (lf 8385307078052878) (lf 31869474988) (lf 31869474988))) (node (node (lf 25677346447) (lf 14183643782220) (lf 8317006091683900) (lf 25677346447)) (node (lf 8668024526163094) (lf 7261197895761964) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32940337861) (lf 6907425195051016) (lf 32940337861) (lf 32940337861)) (node (lf 13237654827085880) (lf 16792287211540) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14107824677) (lf 13217510218776) (lf 14107824677) (lf 14107824677)) (node (lf 16539167) (lf 8950049110786102) (lf 16539167) (lf 16539167)) (node (lf 108187) (lf 8177086256685064) (lf 108187) (lf 108187)) (node (lf 220441) (lf 16792828278820) (lf 220441) (lf 220441)))) (node (node (node (lf 10760713) (lf 197987) (lf 17617732009002) (lf 10760713)) (node (lf 16243074880676) (lf 7189590321421342) (lf 16243074880676) (lf 16243074880676)) (node (lf 14114132549) (lf 34415120392) (lf 14114132549) (lf 14114132549)) (node (lf 62770887) (lf 32795812876) (lf 62770887) (lf 62770887))) (node (node (lf 41521) (lf 14182426123294) (lf 8316454993688626) (lf 41521)) (node (lf 14444051) (lf 12529525877800) (lf 14444051) (lf 14444051)) (node (lf 32132931271) (lf 34420663912) (lf 32132931271) (lf 32132931271)) (node (lf 17486885526702) (lf 8386131711779854) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 18979) (lf 17483252431956) (lf 34423797820) (lf 18979)) (node (lf 31752761) (lf 14591647066156) (lf 31752761) (lf 31752761)) (node (lf 60951) (lf 17614501858312) (lf 60951) (lf 60951)) (node (lf 130687) (lf 6485353923890212) (lf 130687) (lf 130687))) (node (node (lf 24876765861) (lf 24460160024) (lf 24876765861) (lf 24876765861)) (node (lf 13219822918814) (lf 24460193846) (lf 13219822918814) (lf 13219822918814)) (node (lf 113365) (lf 12113699413004) (lf 113365) (lf 113365)) (node (lf 207147) (lf 8390120394250276) (lf 207147) (lf 207147))))) (node (node (node (node (lf 75397) (lf 209815) (lf 8316453383075878) (lf 75397)) (node (lf 5372023466279846922) (lf 27411912728) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25953661617) (lf 14594330372160) (lf 25953661617) (lf 25953661617)) (node (lf 51779) (lf 12254091692044) (lf 51779) (lf 51779))) (node (node (lf 53288587) (lf 199555) (lf 6697698719199280) (lf 53288587)) (node (lf 23802500751) (lf 13215378472990) (lf 23802500751) (lf 23802500751)) (node (lf 31327621769) (lf 16247770109988) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 15968447265804) (lf 120427) (lf 120427))) (node (node (lf 41758355) (lf 13426113413166) (lf 16792833521720) (lf 41758355)) (node (lf 21173128153108) (lf 14178793331752) (lf 21173128153108) (lf 21173128153108)) (node (lf 13040392777) (lf 16373517916168) (lf 13040392777) (lf 13040392777)) (node (lf 65923827) (lf 8319473818849294) (lf 65923827) (lf 65923827))) (node (node (lf 5299825134215644166) (lf 15414394371096) (lf 34423801924) (lf 5299825134215644166)) (node (lf 11052161509643290) (lf 7261747920015406) (lf 11052161509643290) (lf 11052161509643290)) (node (lf 25473609) (lf 6626912288924680) (lf 25473609) (lf 25473609)) (node (lf 67501280) (lf 6486041118662692) (lf 67501280) (lf 67501280)))) (node (node (node (lf 9703941) (lf 212301) (lf 8315629286219818) (lf 9703941)) (node (lf 8199099917) (lf 34124394520) (lf 8199099917) (lf 8199099917)) (node (lf 13578310213) (lf 8952250549977160) (lf 13578310213) (lf 13578310213)) (node (lf 124579) (lf 16240104983564) (lf 124579) (lf 124579))) (node (node (lf 23529856647) (lf 21918923800) (lf 16793099861040) (lf 23529856647)) (node (lf 32123997839) (lf 14177451154462) (lf 32123997839) (lf 32123997839)) (node (lf 10354461197) (lf 16246162642992) (lf 10354461197) (lf 10354461197)) (node (lf 121453) (lf 34421659660) (lf 121453) (lf 121453))) (node (node (lf 41760395) (lf 26222850112) (lf 16799275997240) (lf 41760395)) (node (lf 33201943223) (lf 8948810818018348) (lf 33201943223) (lf 33201943223)) (node (lf 30119663816) (lf 6484113215203336) (lf 30119663816) (lf 30119663816)) (node (lf 31254071) (lf 8315214016566292) (lf 31254071) (lf 31254071))) (node (node (lf 7661178405) (lf 11980286482456) (lf 17624191786092) (lf 7661178405)) (node (lf 97855) (lf 15416548180014) (lf 97855) (lf 97855)) (node (lf 63051) (lf 8175711867140104) (lf 63051) (lf 63051)) (node (lf 222127) (lf 6697697108586532) (lf 222127) (lf 222127)))) (node (node (node (lf 37556871) (lf 217431) (lf 17616926699562) (lf 37556871)) (node (lf 31856089771) (lf 6767240414255134) (lf 31856089771) (lf 31856089771)) (node (lf 8036632797480068) (lf 15421648453716) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245541) (lf 13080339177484) (lf 62245541) (lf 62245541))) (node (node (lf 25103) (lf 30107549720) (lf 17623907620912) (lf 25103)) (node (lf 17064489) (lf 8948672842192936) (lf 17064489) (lf 17064489)) (node (lf 8318658068976836) (lf 34418290744) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29138479) (lf 8174475721856014) (lf 29138479) (lf 29138479))) (node (node (lf 15281266961550) (lf 15420594372684) (lf 8317830725410876) (lf 15281266961550)) (node (lf 17068599) (lf 13217257521196) (lf 17068599) (lf 17068599)) (node (lf 32939281045) (lf 8385168833792008) (lf 32939281045) (lf 32939281045)) (node (lf 33356411) (lf 16792824084500) (lf 33356411) (lf 33356411))) (node (node (lf 14105727497) (lf 14591904996376) (lf 14105727497) (lf 14105727497)) (node (lf 17062194719) (lf 7473130105772086) (lf 17062194719) (lf 17062194719)) (node (lf 8811378329097370) (lf 17620139024392) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199973) (lf 8316590553594916) (lf 199973) (lf 199973)))) (node (node (node (lf 4758337233296296964) (lf 209257) (lf 8177090820087850) (lf 4758337233296296964)) (node (lf 8468586027) (lf 8948808938970142) (lf 8468586027) (lf 8468586027)) (node (lf 5912387943877872708) (lf 28364526604) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 13493731356684) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 39660179) (lf 15419376713758) (lf 8316592432643122) (lf 39660179)) (node (lf 24474633362) (lf 13216719601704) (lf 24474633362) (lf 24474633362)) (node (lf 32132404879) (lf 34421712492) (lf 32132404879) (lf 32132404879)) (node (lf 29153841) (lf 17616919359502) (lf 29153841) (lf 29153841))) (node (node (lf 84643) (lf 30107564128) (lf 8177093504442430) (lf 84643)) (node (lf 8739115545) (lf 23118016556) (lf 8739115545) (lf 8739115545)) (node (lf 111303) (lf 6907837511914504) (lf 111303) (lf 111303)) (node (lf 13449173378055230) (lf 8174203796737060) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 31321313957) (lf 14182002491416) (lf 31321313957) (lf 31321313957)) (node (lf 17480430476446) (lf 7472856570040384) (lf 17480430476446) (lf 17480430476446)) (node (lf 65119) (lf 14312731057164) (lf 65119) (lf 65119)) (node (lf 216367) (lf 34423785508) (lf 216367) (lf 216367))))) (node (node (node (node (lf 75399) (lf 220481) (lf 17618536269862) (lf 75399)) (node (lf 16103756617378) (lf 15420836846616) (lf 16103756617378) (lf 16103756617378)) (node (lf 13288409755824) (lf 15418965147712) (lf 13288409755824) (lf 13288409755824)) (node (lf 120549) (lf 13491046991884) (lf 120549) (lf 120549))) (node (node (lf 11803147) (lf 213919) (lf 8386548592046128) (lf 11803147)) (node (lf 32124526247) (lf 7472852006637598) (lf 32124526247) (lf 32124526247)) (node (lf 8177095005538440) (lf 14527770435622) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32298539) (lf 14319978842124) (lf 32298539) (lf 32298539))) (node (node (lf 48049799) (lf 13770115551286) (lf 16793101958200) (lf 48049799)) (node (lf 7664854567) (lf 8952246255009832) (lf 7664854567) (lf 7664854567)) (node (lf 41549) (lf 5991119685426184) (lf 41549) (lf 41549)) (node (lf 8813030826419378) (lf 16799264987150) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 23532490375) (lf 11842310131736) (lf 17623379136592) (lf 23532490375)) (node (lf 11056284678247450) (lf 8950597792862254) (lf 11056284678247450) (lf 11056284678247450)) (node (lf 23368217) (lf 17616112477192) (lf 23368217) (lf 23368217)) (node (lf 34560655552) (lf 7330466055086116) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 9710085) (lf 215375) (lf 6697285597029418) (lf 9710085)) (node (lf 6588484109) (lf 6415121812836382) (lf 6588484109) (lf 6588484109)) (node (lf 28642218693) (lf 7895895282591820) (lf 28642218693) (lf 28642218693)) (node (lf 28627557) (lf 12667215434764) (lf 28627557) (lf 28627557))) (node (node (lf 11978432910470) (lf 23103035416) (lf 8317004481071152) (lf 11978432910470)) (node (lf 8385998717799566) (lf 8951420279105566) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14649952781) (lf 34418286640) (lf 14649952781) (lf 14649952781)) (node (lf 16805829165) (lf 6625951021549582) (lf 16805829165) (lf 16805829165))) (node (node (lf 57750676) (lf 17480969944128) (lf 34423795768) (lf 57750676)) (node (lf 25683650199) (lf 7260510700989484) (lf 25683650199) (lf 25683650199)) (node (lf 108227) (lf 16787452209160) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 8315626333429780) (lf 64874167) (lf 64874167))) (node (node (lf 14105727527) (lf 14041878648856) (lf 14105727527) (lf 14105727527)) (node (lf 33325631) (lf 17478134067246) (lf 33325631) (lf 33325631)) (node (lf 113363) (lf 6909211901459464) (lf 113363) (lf 113363)) (node (lf 203021) (lf 16792291405860) (lf 203021) (lf 203021)))) (node (node (node (lf 39657095) (lf 218459) (lf 8175716430542890) (lf 39657095)) (node (lf 25413638821) (lf 7470927861274654) (lf 25413638821) (lf 25413638821)) (node (lf 52792967) (lf 17483234340948) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 16241447165964) (lf 27577895) (lf 27577895))) (node (node (lf 12851721) (lf 51179544) (lf 6627330242932786) (lf 12851721)) (node (lf 25950510765) (lf 7893279110618152) (lf 25950510765) (lf 25950510765)) (node (lf 16247378252996) (lf 14527776727102) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288291535) (lf 6697144399978510) (lf 34288291535) (lf 34288291535))) (node (node (lf 25443865) (lf 14596229081166) (lf 8319479992864828) (lf 25443865)) (node (lf 8739122729) (lf 7895341231806508) (lf 8739122729) (lf 8739122729)) (node (lf 8600133718083732) (lf 6274243931687944) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975467) (lf 17620142170132) (lf 66975467) (lf 66975467))) (node (node (lf 22726658697) (lf 17478134029336) (lf 22726658697) (lf 22726658697)) (node (lf 34276212407) (lf 8950873744513078) (lf 34276212407) (lf 34276212407)) (node (lf 32817757) (lf 17623360262152) (lf 32817757) (lf 32817757)) (node (lf 197927) (lf 8177090014781476) (lf 197927) (lf 197927)))) (node (node (node (lf 26879528068) (lf 216433) (lf 17623369175082) (lf 26879528068)) (node (lf 14911036967) (lf 7260508821941278) (lf 14911036967) (lf 14911036967)) (node (lf 31325523653) (lf 28369254412) (lf 31325523653) (lf 31325523653)) (node (lf 31773225) (lf 16379960389644) (lf 31773225) (lf 31773225))) (node (node (lf 7400970914441363) (lf 26213939230) (lf 8177091893829682) (lf 7400970914441363)) (node (lf 16020019) (lf 7261747114709032) (lf 16020019) (lf 16020019)) (node (lf 8389164252632206) (lf 10188741416968) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 28627537) (lf 8316450161850382) (lf 28627537) (lf 28627537))) (node (node (lf 84517) (lf 17484863044704) (lf 17623374417982) (lf 84517)) (node (lf 25952612009) (lf 7190142224722990) (lf 25952612009) (lf 25952612009)) (node (lf 126675) (lf 17615038731272) (lf 126675) (lf 126675)) (node (lf 34560931519) (lf 6204153822991396) (lf 34560931519) (lf 34560931519))) (node (node (lf 31319216777) (lf 25802342424) (lf 31319216777) (lf 31319216777)) (node (lf 17071673) (lf 8950600208781376) (lf 17071673) (lf 17071673)) (node (lf 130783) (lf 34396969996) (lf 130783) (lf 130783)) (node (lf 214325) (lf 8174478943081510) (lf 214325) (lf 214325))))) (node (node (node (node (lf 83595) (lf 206149) (lf 8319477040074790) (lf 83595)) (node (lf 88621) (lf 15421642156056) (lf 88621) (lf 88621)) (node (lf 17618139967664) (lf 17480549988416) (lf 17618139967664) (lf 17618139967664)) (node (lf 120551) (lf 16377276024844) (lf 120551) (lf 120551))) (node (node (lf 73231) (lf 221565) (lf 6909079831214128) (lf 73231)) (node (lf 25681548967) (lf 8950595645378590) (lf 25681548967) (lf 25681548967)) (node (lf 104011) (lf 15348380230704) (lf 104011) (lf 104011)) (node (lf 62248651) (lf 16245742149644) (lf 62248651) (lf 62248651))) (node (node (lf 14955017) (lf 17479217511478) (lf 8177092699136056) (lf 14955017)) (node (lf 5588619561984091158) (lf 6415536008748076) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105874121) (lf 6694807132445704) (lf 28105874121) (lf 28105874121)) (node (lf 32946899156) (lf 6203739358644244) (lf 32946899156) (lf 32946899156))) (node (node (lf 31052357287) (lf 13766462820376) (lf 17624184446032) (lf 31052357287)) (node (lf 31277) (lf 7473266470984750) (lf 31277) (lf 31277)) (node (lf 59093705) (lf 8175436989231112) (lf 59093705) (lf 59093705)) (node (lf 199939) (lf 16791217659940) (lf 199939) (lf 199939)))) (node (node (node (lf 51712645) (lf 211285) (lf 16791487669290) (lf 51712645)) (node (lf 14642600461) (lf 7259546749259806) (lf 14642600461) (lf 14642600461)) (node (lf 28641168005) (lf 15420575760460) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 15965762901004) (lf 28625445) (lf 28625445))) (node (node (lf 14179607584390) (lf 25786598936) (lf 8388197859500080) (lf 14179607584390)) (node (lf 90673) (lf 21238968350) (lf 90673) (lf 90673)) (node (lf 5984586550283110412) (lf 34415141938) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 31871060140) (lf 17614234994702) (lf 31871060140) (lf 31871060140))) (node (node (lf 57768084) (lf 15420057501768) (lf 16793103006780) (lf 57768084)) (node (lf 33201942183) (lf 12530062748716) (lf 33201942183) (lf 33201942183)) (node (lf 11969020535546948) (lf 6274106492733448) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 17487962426550) (lf 16791481902100) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 7663276581) (lf 23116929048) (lf 7663276581) (lf 7663276581)) (node (lf 17062723103) (lf 7472305472045110) (lf 17062723103) (lf 17062723103)) (node (lf 128735) (lf 17617723096072) (lf 128735) (lf 128735)) (node (lf 211225) (lf 7331290688813092) (lf 211225) (lf 211225)))) (node (node (node (lf 52252295) (lf 215393) (lf 17617463572522) (lf 52252295)) (node (lf 12942929384612) (lf 8948671500015646) (lf 12942929384612) (lf 12942929384612)) (node (lf 102985) (lf 17484844955744) (lf 102985) (lf 102985)) (node (lf 64869095) (lf 12668289180684) (lf 64869095) (lf 64869095))) (node (node (lf 21258765) (lf 13216058474526) (lf 16792295075890) (lf 21258765)) (node (lf 25816292524) (lf 6767928951204904) (lf 25816292524) (lf 25816292524)) (node (lf 6020685853485732878) (lf 34418296900) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 8315625528123406) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 33305) (lf 27700033614) (lf 8390123615475772) (lf 33305)) (node (lf 16255315497) (lf 14179330202668) (lf 16255315497) (lf 16255315497)) (node (lf 45591) (lf 7329775102217224) (lf 45591) (lf 45591)) (node (lf 26130210404412) (lf 17624168717332) (lf 26130210404412) (lf 26130210404412))) (node (node (lf 31319216807) (lf 14180660309016) (lf 31319216807) (lf 31319216807)) (node (lf 25683648159) (lf 8951423500331062) (lf 25683648159) (lf 25683648159)) (node (lf 59095765) (lf 34423771144) (lf 59095765) (lf 59095765)) (node (lf 208167) (lf 17620146364452) (lf 208167) (lf 208167)))) (node (node (node (lf 71179) (lf 203659) (lf 34423788586) (lf 71179)) (node (lf 14910510631) (lf 12528183700510) (lf 14910510631) (lf 14910510631)) (node (lf 29180138181) (lf 34415123470) (lf 29180138181) (lf 29180138181)) (node (lf 31333388969) (lf 13494268229644) (lf 31333388969) (lf 31333388969))) (node (node (lf 22292997) (lf 14182428744744) (lf 16799274424370) (lf 22292997)) (node (lf 16016917) (lf 8950596987555880) (lf 16016917) (lf 16016917)) (node (lf 13040393805) (lf 12112894105608) (lf 13040393805) (lf 13040393805)) (node (lf 25303559753808) (lf 17617724668942) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 30781297317) (lf 11840967949336) (lf 17624179727422) (lf 30781297317)) (node (lf 25818393768) (lf 12530330135598) (lf 25818393768) (lf 25818393768)) (node (lf 102039) (lf 6908249828777992) (lf 102039) (lf 102039)) (node (lf 34291441343) (lf 6696735035905060) (lf 34291441343) (lf 34291441343))) (node (node (lf 8174891678910600) (lf 14595394670616) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17068593) (lf 14044574554176) (lf 17068593) (lf 17068593)) (node (lf 34553051857) (lf 12664262633484) (lf 34553051857) (lf 34553051857)) (node (lf 213303) (lf 17615851905062) (lf 213303) (lf 213303)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 215355) (lf 8316178505166886) (lf 4650039322884967428)) (node (lf 12343851) (lf 14183613110296) (lf 12343851) (lf 12343851)) (node (lf 25954185905) (lf 14182013508672) (lf 25954185905) (lf 25954185905)) (node (lf 17622443342032) (lf 11429454825484) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 19682827) (lf 217465) (lf 16791489242160) (lf 19682827)) (node (lf 5444222897855681550) (lf 7472302250819614) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 31325522569) (lf 15348108648484) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 32798439436) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 8139287) (lf 26217609260) (lf 7331293373167672) (lf 8139287)) (node (lf 16009749) (lf 8950871865464872) (lf 16009749) (lf 16009749)) (node (lf 25469519) (lf 14311925749768) (lf 25469519) (lf 25469519)) (node (lf 124531) (lf 8388193296097294) (lf 124531) (lf 124531))) (node (node (lf 15691169481860) (lf 14039999593496) (lf 16799279142980) (lf 15691169481860)) (node (lf 16016939) (lf 7894516866514990) (lf 16016939) (lf 16016939)) (node (lf 23374409) (lf 16791210319880) (lf 23374409) (lf 23374409)) (node (lf 9024755801373886) (lf 16790412350500) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 68101) (lf 216393) (lf 6626779413372970) (lf 68101)) (node (lf 8199099941) (lf 30097326104) (lf 8199099941) (lf 8199099941)) (node (lf 104131) (lf 14045649344584) (lf 104131) (lf 104131)) (node (lf 120515) (lf 12666678561804) (lf 120515) (lf 120515))) (node (node (lf 23529856651) (lf 217471) (lf 16792831424560) (lf 23529856651)) (node (lf 32123999887) (lf 8950870523287582) (lf 32123999887) (lf 32123999887)) (node (lf 54367883) (lf 12942908880944) (lf 54367883) (lf 54367883)) (node (lf 65918635) (lf 34420609036) (lf 65918635) (lf 65918635))) (node (node (lf 79507) (lf 15418975371328) (lf 16798739124280) (lf 79507)) (node (lf 33200369331) (lf 7893279647489068) (lf 33200369331) (lf 33200369331)) (node (lf 28105611464) (lf 16786646899720) (lf 28105611464) (lf 28105611464)) (node (lf 33354359) (lf 6204151675507732) (lf 33354359) (lf 33354359))) (node (node (lf 8104935922943110) (lf 22580056088) (lf 16799557016680) (lf 8104935922943110)) (node (lf 32799277) (lf 14591914453038) (lf 32799277) (lf 32799277)) (node (lf 63069) (lf 6697968228399112) (lf 63069) (lf 63069)) (node (lf 209815) (lf 16791486096420) (lf 209815) (lf 209815)))) (node (node (node (lf 10228231) (lf 221525) (lf 8175441552633898) (lf 10228231)) (node (lf 5408123594653059084) (lf 8948396622106654) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 7473132551373956) (lf 7895895551027278) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196965) (lf 12255702310924) (lf 61196965) (lf 61196965))) (node (node (lf 7689) (lf 27431573528) (lf 17623370747952) (lf 7689)) (node (lf 25135) (lf 7893141671663656) (lf 25135) (lf 25135)) (node (lf 31864494789) (lf 16247775352888) (lf 31864494789) (lf 31864494789)) (node (lf 122479) (lf 6485625849009166) (lf 122479) (lf 122479))) (node (node (lf 15277104901262) (lf 14595952257100) (lf 16793908316220) (lf 15277104901262)) (node (lf 8668436978551958) (lf 7472304129867820) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 29181184661) (lf 7329637663262728) (lf 29181184661) (lf 29181184661)) (node (lf 13237654827085880) (lf 17616920932372) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 14103628297) (lf 13767268129816) (lf 14103628297) (lf 14103628297)) (node (lf 33324591) (lf 7895067696074806) (lf 33324591) (lf 33324591)) (node (lf 128715) (lf 8317823746088968) (lf 128715) (lf 128715)) (node (lf 210207) (lf 17617461999652) (lf 210207) (lf 210207)))) (node (node (node (lf 19149321) (lf 200035) (lf 7331841249937450) (lf 19149321)) (node (lf 16243075668644) (lf 7893277768440862) (lf 16243075668644) (lf 16243075668644)) (node (lf 10890807817) (lf 34418266120) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 34406425612) (lf 62770855) (lf 62770855))) (node (node (lf 75283) (lf 15414394373662) (lf 16792831948850) (lf 75283)) (node (lf 30174771) (lf 8949360036965416) (lf 30174771) (lf 30174771)) (node (lf 28105870991) (lf 16386966215788) (lf 28105870991) (lf 28105870991)) (node (lf 8953285932850350) (lf 6697694155796494) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 20003) (lf 30107562080) (lf 7331843934292030) (lf 20003)) (node (lf 14963225) (lf 8951422158153772) (lf 14963225) (lf 14963225)) (node (lf 6165082517612825622) (lf 6204150064894984) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13449173917031518) (lf 6626091413294116) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 23800924809) (lf 17479207775256) (lf 23800924809) (lf 23800924809)) (node (lf 17480567057582) (lf 17479207809078) (lf 17480567057582) (lf 17480567057582)) (node (lf 113357) (lf 12663457324044) (lf 113357) (lf 113357)) (node (lf 208171) (lf 16799270754340) (lf 208171) (lf 208171))))) (node (node (node (node (lf 83589) (lf 211265) (lf 16792828803110) (lf 83589)) (node (lf 23533541003) (lf 27412961304) (lf 23533541003) (lf 23533541003)) (node (lf 34544646841) (lf 14594331420736) (lf 34544646841) (lf 34544646841)) (node (lf 54887) (lf 12666410125324) (lf 54887) (lf 54887))) (node (node (lf 44906123) (lf 201607) (lf 7331017421516848) (lf 44906123)) (node (lf 32124526251) (lf 8950045889560606) (lf 32124526251) (lf 32124526251)) (node (lf 31329718921) (lf 32804522020) (lf 31329718921) (lf 31329718921)) (node (lf 28628555) (lf 16243326221324) (lf 28628555) (lf 28628555))) (node (node (lf 48049811) (lf 15416559452206) (lf 17617467242552) (lf 48049811)) (node (lf 21173666596884) (lf 8951009304419368) (lf 21173666596884) (lf 21173666596884)) (node (lf 21273161) (lf 34395396104) (lf 21273161) (lf 21273161)) (node (lf 64349875) (lf 8389842563551246) (lf 64349875) (lf 64349875))) (node (node (lf 5299825683971458054) (lf 21237873688) (lf 8319482677219408) (lf 5299825683971458054)) (node (lf 11056284949308458) (lf 7472854154121262) (lf 11056284949308458) (lf 11056284949308458)) (node (lf 31769177) (lf 7330599735944200) (lf 31769177) (lf 31769177)) (node (lf 67501248) (lf 6626778608066596) (lf 67501248) (lf 67501248)))) (node (node (node (lf 18092549) (lf 216397) (lf 16791219232810) (lf 18092549)) (node (lf 14645746219) (lf 34124396568) (lf 14645746219) (lf 14645746219)) (node (lf 5840188786643076100) (lf 26876112968) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 100003) (lf 34403273740) (lf 100003) (lf 100003))) (node (node (lf 27824823943) (lf 26213891096) (lf 17617733581872) (lf 27824823943)) (node (lf 32128196239) (lf 7895889108576286) (lf 32128196239) (lf 32128196239)) (node (lf 14651005509) (lf 16383601597488) (lf 14651005509) (lf 14651005509)) (node (lf 32823885) (lf 34422184972) (lf 32823885) (lf 32823885))) (node (node (lf 49624725) (lf 25812596800) (lf 17623909718072) (lf 49624725)) (node (lf 24878337687) (lf 6767929488075820) (lf 24878337687) (lf 24878337687)) (node (lf 43603) (lf 6624850704607240) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 16790408156180) (lf 33353271) (lf 33353271))) (node (node (lf 5513169417) (lf 12530044393496) (lf 34423822444) (lf 5513169417)) (node (lf 17071671) (lf 15416549228590) (lf 17071671) (lf 17071671)) (node (lf 63003) (lf 8316449356544008) (lf 63003) (lf 63003)) (node (lf 206089) (lf 7331015810904100) (lf 206089) (lf 206089)))) (node (node (node (lf 39654023) (lf 218455) (lf 6697972791801898) (lf 39654023)) (node (lf 25412589221) (lf 7048715393062942) (lf 25412589221) (lf 25412589221)) (node (lf 20746823) (lf 15421649502292) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 13492657610764) (lf 64342725) (lf 64342725))) (node (node (lf 41487) (lf 30115938328) (lf 16799542336560) (lf 41487)) (node (lf 25129) (lf 6415535471877160) (lf 25129) (lf 25129)) (node (lf 15146256012484) (lf 14527776202812) (lf 15146256012484) (lf 15146256012484)) (node (lf 17074789935) (lf 8385581955961870) (lf 17074789935) (lf 17074789935))) (node (node (lf 7824008685366414) (lf 27431596108) (lf 8388199470112828) (lf 7824008685366414)) (node (lf 14970409) (lf 8950047768608812) (lf 14970409) (lf 14970409)) (node (lf 8600134121530564) (lf 17614233421832) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64123) (lf 17617457805332) (lf 64123) (lf 64123))) (node (node (lf 14107824649) (lf 15416541862936) (lf 14107824649) (lf 14107824649)) (node (lf 17062190623) (lf 7895342573983798) (lf 17062190623) (lf 17062190623)) (node (lf 113245) (lf 8319473013542920) (lf 113245) (lf 113245)) (node (lf 202021) (lf 16793096715300) (lf 202021) (lf 202021)))) (node (node (node (lf 27022135943) (lf 211313) (lf 8317828309491754) (lf 27022135943)) (node (lf 14911036971) (lf 6767927609027614) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872648) (lf 29975139340) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 14318368223244) (lf 119401) (lf 119401))) (node (node (lf 47000211) (lf 21918969886) (lf 16793100385330) (lf 47000211)) (node (lf 32528492194) (lf 13216720650280) (lf 32528492194) (lf 32528492194)) (node (lf 32132402831) (lf 67234003) (lf 32132402831) (lf 32132402831)) (node (lf 29151825) (lf 6909075267811342) (lf 29151825) (lf 29151825))) (node (node (lf 85667) (lf 30097326147) (lf 8317830993846334) (lf 85667)) (node (lf 16257413673) (lf 17477865631788) (lf 16257413673) (lf 16257413673)) (node (lf 126681) (lf 7330049980126216) (lf 126681) (lf 126681)) (node (lf 6885977045520137278) (lf 8314941286140964) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 31317117577) (lf 14594320924696) (lf 31317117577) (lf 31317117577)) (node (lf 98881) (lf 7895069038252096) (lf 98881) (lf 98881)) (node (lf 48671) (lf 15962004790284) (lf 48671) (lf 48671)) (node (lf 220463) (lf 6204154091426854) (lf 220463) (lf 220463))))) (node (node (node (node (lf 83591) (lf 222127) (lf 8177090283216934) (lf 83591)) (node (lf 8245123388097674) (lf 27680349208) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 9020487664496816) (lf 8952249476235328) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 124645) (lf 14315683858444) (lf 124645) (lf 124645))) (node (node (lf 20191755) (lf 215421) (lf 16792294551600) (lf 20191755)) (node (lf 25682075279) (lf 7895064474849310) (lf 25682075279) (lf 25682075279)) (node (lf 8177644761352328) (lf 34418281510) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28087851) (lf 16244131530764) (lf 28087851) (lf 28087851))) (node (node (lf 6564361) (lf 14182432414774) (lf 17617735679032) (lf 6564361)) (node (lf 8470687271) (lf 22581145640) (lf 8470687271) (lf 8470687271)) (node (lf 25469513) (lf 6202225919532040) (lf 25469513) (lf 25469513)) (node (lf 32946899156) (lf 16799533423630) (lf 32946899156) (lf 32946899156))) (node (node (lf 31050257063) (lf 11979749609496) (lf 8390126299830352) (lf 31050257063)) (node (lf 96829) (lf 7473129032030254) (lf 96829) (lf 96829)) (node (lf 31765017) (lf 6627324605788168) (lf 31765017) (lf 31765017)) (node (lf 67485888) (lf 8174890991509540) (lf 67485888) (lf 67485888)))) (node (node (node (lf 18106885) (lf 216399) (lf 7330604299346986) (lf 18106885)) (node (lf 14642600485) (lf 6766965536346142) (lf 14642600485) (lf 14642600485)) (node (lf 30789702341) (lf 14595940984908) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 12942094390284) (lf 27576901) (lf 27576901))) (node (node (lf 14177456166022) (lf 26217568280) (lf 17618538891312) (lf 14177456166022)) (node (lf 8386960926004366) (lf 15414400696350) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283113540) (lf 16247773780018) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31871310509) (lf 7329638468569102) (lf 31871310509) (lf 31871310509))) (node (node (lf 29577262228) (lf 14045667956808) (lf 6909218880781372) (lf 29577262228)) (node (lf 24608853655) (lf 7471616935095340) (lf 24608853655) (lf 24608853655)) (node (lf 124627) (lf 5851894024521736) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 16791213465620) (lf 66973415) (lf 66973415))) (node (node (lf 7661178377) (lf 14179318126616) (lf 7661178377) (lf 7661178377)) (node (lf 17062723127) (lf 17478134069294) (lf 17062723127) (lf 17062723127)) (node (lf 113355) (lf 7331424369671176) (lf 113355) (lf 113355)) (node (lf 206093) (lf 17616925126692) (lf 206093) (lf 206093)))) (node (node (node (lf 43851399) (lf 207763) (lf 8316453919946794) (lf 43851399)) (node (lf 31856089765) (lf 7893140329486366) (lf 31856089765) (lf 31856089765)) (node (lf 60661447) (lf 17483234342996) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 16378886643724) (lf 29150759) (lf 29150759))) (node (node (lf 21240329) (lf 42792984) (lf 6697698987634738) (lf 21240329)) (node (lf 25950510761) (lf 11979769011240) (lf 25950510761) (lf 25950510761)) (node (lf 16247379040964) (lf 34418293822) (lf 16247379040964) (lf 16247379040964)) (node (lf 34288291503) (lf 6908250634084366) (lf 34288291503) (lf 34288291503))) (node (node (lf 33311) (lf 15420854419534) (lf 8389848737566780) (lf 33311)) (node (lf 8739122713) (lf 14041890199596) (lf 8739122713) (lf 8739122713)) (node (lf 48729) (lf 6485350165793800) (lf 48729) (lf 48729)) (node (lf 34157225194) (lf 17623363407892) (lf 34157225194) (lf 34157225194))) (node (node (lf 31317118629) (lf 13218583964696) (lf 31317118629) (lf 31317118629)) (node (lf 25954180767) (lf 7895892329801782) (lf 25954180767) (lf 25954180767)) (node (lf 24422989) (lf 16799263414280) (lf 24422989) (lf 24422989)) (node (lf 200999) (lf 8317827504185380) (lf 200999) (lf 200999)))) (node (node (node (lf 13766479907972) (lf 218023) (lf 16799272327210) (lf 13766479907972)) (node (lf 14914708015) (lf 7471615056047134) (lf 14914708015) (lf 14914708015)) (node (lf 27030030985) (lf 64071180) (lf 27030030985) (lf 27030030985)) (node (lf 27562537) (lf 32797388812) (lf 27562537) (lf 27562537))) (node (node (lf 76309) (lf 17476666063902) (lf 8317829383233586) (lf 76309)) (node (lf 14968357) (lf 7472853348814888) (lf 14968357) (lf 14968357)) (node (lf 8389164252630158) (lf 11288257239048) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 28627505) (lf 17617456232462) (lf 28627505) (lf 28627505))) (node (node (lf 11817509) (lf 51181688) (lf 16799277570110) (lf 11817509)) (node (lf 25818393768) (lf 7260510969424942) (lf 25818393768) (lf 25818393768)) (node (lf 108183) (lf 6486037360566280) (lf 108183) (lf 108183)) (node (lf 34560929519) (lf 6274522567693348) (lf 34560929519) (lf 34560929519))) (node (node (lf 31321313929) (lf 17480549957656) (lf 31321313929) (lf 31321313929)) (node (lf 17071665) (lf 7262025213843520) (lf 17071665) (lf 17071665)) (node (lf 114335) (lf 11289867855884) (lf 114335) (lf 114335)) (node (lf 219445) (lf 8315216432485414) (lf 219445) (lf 219445))))) (node (node (node (node (lf 99979) (lf 209221) (lf 8389845784776742) (lf 99979)) (node (lf 6588487205) (lf 28485658648) (lf 6588487205) (lf 6588487205)) (node (lf 17618139443376) (lf 7262026287585352) (lf 17618139443376) (lf 17618139443376)) (node (lf 124647) (lf 32792135692) (lf 124647) (lf 124647))) (node (node (lf 12336655) (lf 210303) (lf 7331292299425840) (lf 12336655)) (node (lf 23533014671) (lf 7473126884546590) (lf 23533014671) (lf 23533014671)) (node (lf 20748875) (lf 14524551819312) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 16383181627404) (lf 62248619) (lf 62248619))) (node (node (lf 5047131659050690568) (lf 13770118172736) (lf 8317830188539960) (lf 5047131659050690568)) (node (lf 5588619149531696150) (lf 7048854711065644) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 30253883085) (lf 7328125834763272) (lf 30253883085) (lf 30253883085)) (node (lf 32946899156) (lf 8314801699702804) (lf 32946899156) (lf 32946899156))) (node (node (lf 6415535501558918) (lf 14041341775896) (lf 34423808080) (lf 6415535501558918)) (node (lf 64061) (lf 7895478939196462) (lf 64061) (lf 64061)) (node (lf 30121765064) (lf 8316174478635016) (lf 30121765064) (lf 30121765064)) (node (lf 201607) (lf 17615851380772) (lf 201607) (lf 201607)))) (node (node (node (lf 43330181) (lf 212309) (lf 17616121390122) (lf 43330181)) (node (lf 8199096845) (lf 7470652983365662) (lf 8199096845) (lf 8199096845)) (node (lf 30788651653) (lf 8952251086848076) (lf 30788651653) (lf 30788651653)) (node (lf 26511909) (lf 16240641856524) (lf 26511909) (lf 26511909))) (node (node (lf 3938825) (lf 25812566040) (lf 16795515789360) (lf 3938825)) (node (lf 12869165) (lf 17475986583582) (lf 12869165) (lf 12869165)) (node (lf 28105348805) (lf 34418287666) (lf 28105348805) (lf 28105348805)) (node (lf 16317982808236) (lf 6626088460504078) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 81439) (lf 26894725192) (lf 17617736727612) (lf 81439)) (node (lf 6697699689188502) (lf 8949360573836332) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128138514200037396) (lf 6485212726839304) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 25854794584152) (lf 17616115622932) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 6587435529) (lf 23117977624) (lf 6587435529) (lf 6587435529)) (node (lf 16543279) (lf 7894517940256822) (lf 16543279) (lf 16543279)) (node (lf 114331) (lf 7331836686534664) (lf 114331) (lf 114331)) (node (lf 213273) (lf 8175715625236516) (lf 213273) (lf 213273)))) (node (node (node (lf 6977933276680327) (lf 217441) (lf 7331428933073962) (lf 6977933276680327)) (node (lf 8316454742348964) (lf 6415534129699870) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14112034373) (lf 34124396664) (lf 14112034373) (lf 14112034373)) (node (lf 61198023) (lf 12943168136204) (lf 61198023) (lf 61198023))) (node (node (lf 25097) (lf 13426109218846) (lf 17616928796722) (lf 25097)) (node (lf 25816292520) (lf 7260510164118568) (lf 25816292520) (lf 25816292520)) (node (lf 6020685853485730830) (lf 34418303056) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587566) (lf 8385994272825358) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 49689) (lf 17482447125582) (lf 16799277045820) (lf 49689)) (node (lf 16255315481) (lf 8951009841290284) (lf 16255315481) (lf 16255315481)) (node (lf 42567) (lf 8174200038640648) (lf 42567) (lf 42567)) (node (lf 13378667731269692) (lf 34423777300) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 24874667657) (lf 14592978742296) (lf 24874667657) (lf 24874667657)) (node (lf 34275684015) (lf 15417621921846) (lf 34275684015) (lf 34275684015)) (node (lf 59095757) (lf 11289062546444) (lf 59095757) (lf 59095757)) (node (lf 197931) (lf 8319476771639332) (lf 197931) (lf 197931)))) (node (node (node (lf 3938827) (lf 211321) (lf 6486180168229936) (lf 3938827)) (node (lf 14914706987) (lf 8949358694788126) (lf 14914706987) (lf 14914706987)) (node (lf 31327621829) (lf 32787971604) (lf 31327621829) (lf 31327621829)) (node (lf 31332864681) (lf 14318905096204) (lf 31332864681) (lf 31332864681))) (node (node (lf 55913107) (lf 26216558632) (lf 17623908145202) (lf 55913107)) (node (lf 13388309) (lf 7473128226723880) (lf 13388309) (lf 13388309)) (node (lf 21274189) (lf 12662652016648) (lf 21274189) (lf 21274189)) (node (lf 25303559753776) (lf 7331837491841038) (lf 25303559753776) (lf 25303559753776))) (node (node (lf 11842341913732) (lf 11978407427096) (lf 34423798846) (lf 11842341913732)) (node (lf 50426536) (lf 12530331184174) (lf 50426536) (lf 50426536)) (node (lf 126615) (lf 7330462296989704) (lf 126615) (lf 126615)) (node (lf 34290392767) (lf 7330053738222628) (lf 34290392767) (lf 34290392767))) (node (node (lf 8175441434724488) (lf 15420031537176) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 11263474171670576) (lf 14044575602752) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 34553049809) (lf 12939141589004) (lf 34553049809) (lf 34553049809)) (node (lf 214327) (lf 8175028698899494) (lf 214327) (lf 214327)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6834fbf6ae9afe1578fbe3ea82e60be9a8e0b2862293a83123078cae00280966e49a3e93b841a6b78d4a153811610d64ef0be9a8e11a9a0d157c2e615764eb0be9a8e0b286221919aba0d58315939cc8691364e32cd8b01917cc669175b7f6dfa4df2a68e418f3c0828f364db0b782fa6a39b5690785f66c79b961918e1e70a64d734c8d79931d14243f64c33f18f4690964af3499b913cccf3200364ab14f80ae10b8c3a0d34f3f32d8f3d928cf3a00364673268d79916cd4e2e663670b6a3653e2c9962618b993d6cf5a3e2430b0b68c8e0c26447326a43f0b68309435c0b22c0489b21188993f0c0ba2c04f3f3bd8dbd3cdc0ae0d145fb0458dc90c3cca20c0c2da0c042fb0b682fa0c3a43e0c2801a6e5a4c691884a212d9b1e6b7870e6d5430f91682fb0be830e6cda4466c7a44a6e5430f0be82da6e58ca20c3801a01fa4626989b1e17e9b563cd9ade1c59b6e20087553cdc2da328830e006a4626c7807e6989a0e02180163cd9afe10c8d3e6e3847a435455f1778e1e6e542fb6e5855e6c782fa913455f6e5a4a210ea4661719ade1c39b56683810212d9b8e1c59b6e0be8f366bfa4aa6b78d220d49aba8fc841a3f08f3e3eb8e320c5831230f8c4a32b80966e4855e68f64673cd9afe128849e6e39b569199b1e930a4ad919cf366bfa4660779a62181a4ad919c2da91964cf4468fa9928c2da0b382d20b59aba6b79b1e93383a66cda4a21279b561819a626e5a4d3077a461928c2d66c782d29289add933c2d26b782da9338c9a1288301933e4c66e564cb0b680863298309931cf363289b8e6bf8dee8db9b8a480ccb634150d76df9a0e6e389a225a92013d1cf463ec4f4f3088f4e43564470b685f29119a61930c2da17a85f26d59a626e5849e01f8ca20c364bf21280b22778cca22d455f1578dbe3bd9b9992ecd7692dcd3634e8b9992ac3ae92a64b30988b9992bdb360f6a4ab37b9b89929c22a1a364a30b6a4a230a8c2e179803610c64a30b6830e005801a1798c4a10c646b0b68ca2387830e00685e1917db96913ce1e38c644b0b6a4493cdc2da3cda45e6cda46a9139a61927cfae4478fc1926c51210a64970b680160c364930b6830d923e47a3d964330b6a431922c8460218ca62244f2b3bd8f29921c8460218ca622564830b68c8e0c0647b4468fbd91acf360b6a44526bcae21a349a326b8b6e2684f370b684ae12a84926d59ade91a8f366df8ca60c283ca6cda47a698a486922a47e920648b2a69b95920c8469208899921c1de17a9b1d920c04a2f3894a269647f00a820591edb361819b5591de3be09d4f6f42b8f6d91ccb3690ecbca2a950cb3da903743e90353cdc4aa6d584926b7a46a0b68f3690f83093cdda0e01984ae6e3896a12a84926b7810210e82da0e883d26ae9b8a32a90ca3cda439432db8e31d884234882d26d590ca308870e3839b1e17981de91bc1e6099646b0b6801a1c39b1e919db96918ce1e179645f0f2a45b0b6a43e0c06453040846204d42ff0b682fd481d0fa3e7520348185f217f9b366a3a4520c383026bf83da0e992026e26457354812210c64539119a629139b360f283020bf8c2a0058431913c5f26c79b96912cca238785e6006830d911c07e0c3a43f3289b9590dc81a1d5520390d9aba0da8caa1349202481801a0139a0e90ba43e6b7854e3789b91910cd3e361643f040a43a3cd8faa0c5862217185da6c7643b3d9813590ddaba481857a590a3f213984ea68f9b920458d4a10b643317685de0068c2e0c3642f683818668f4d8b2ee8b323014d833608c2a362642b12c8d79909c2d202584f60c64f8f4508f8d05ecc8a340417705d802605e64233878e39907da8e6d5860e698583f28c8a2a285983d1b7c6de1ac86e24cc641b0b9a41709385e5902e40a8d564132878ce68c7640f0238caa0c6640b8d78dd28d8640734083d232084c9900c2520488b998ffc11634f8435413d10644290253d5c1f65924d17345947233a95313d4d10e4448f523d5904e3e188de2b1823d8fed10e8fdd0ee41363f36ae9afe1359add8fbd30a339931d345ccee3399485344cd163098d118facbe22998b322c063e70da83566a463e32f88a3e25089e58f7c24a0a363db2f9a3a18f5c2ce0b282d27b063d33528dc124dc25a012492b24d8ada24a63cf2118a9a32788998f2c2da329830d8f0c4d204fa3c1351cd463508b998f1ce1638c63c34bf81464c463bf093825201263bb42da3b744a907d8ecc25a04963af44a90b58eac94e27c50733d590718e9cbe6228894228e89e58e8c8a227b639f2288be229089e58e6cbe22918bbe3004dcb3528435371cdca30e8dc58e5ce721f5639304784318e3cc86340638b1a6875e8e1c5c618e63831718732185637f2cb86be3a1637b3778dd68aa4aaf2978aae2d08a818ddc24a0a463738dc86c61a897818dcd3e61a693c58dbdb926e38dda6bf636b3148c2a8d9c07e0c35c2b07785e16a2c2ca0bc5a0b6a280620169a096a2dc2a0149a89) (ReplayFast.packedGroup 6 0x44290e53d2c00e42b8f4997bc39e6a74f838fd8f816b1ce8e364a5ee443508b43190896a6dba26a683626b15067450906597ecbda3938d963818eda97de5324374a9f2998a9d335ca6633565f333c8b26034889e28288dd97bce0643ad0ee43a4fdf40b8fdd3f6d0ee3f665eb3a186831a09125979e50240865e35628e85977cce623765db2be8af61a165d72508b9991ccbb291c468344a910119fc67e2bf868191cce9a3938a5e2c4a471973ce9e1cf8eb9965e59639f4a832978a81518c9d205d532b518932991cca8241f908a44a90c6440914644d8e7e3b38dd23ac558b8ed9101518d46296a9589566c6ca3a15597393a4ad564ca6691c558f18e95871c88ffa402d12a4025463561932b51882a24ca4fff4428ffe8e14ff74508ff5561d58a2fb9586566a57a2b8a5ce5638bc23c58c09561d32a5658e9a5649586395a37e43f914244fa591974c80a09c65cf0af9329369cda697164c73a1a4c63fd65cb94c90fd424d1424248acd971ce6639b8c61970cbea95e87b62bf8f0590eca6690e65bf3788e8d40ad02e40a65bb07b826d562d58a0ae932996dd14e41bd0ee41b638739586a68e165b33398d5e8aa65af2c98ce63a365ab092a545969cb1a28b8bf5968ccc2342659f8ef8271966c14e01265972b088dd964cbda39787863b46507299a505963c63a962d10a3ff6587357a35d960d13e168914240787fd95fcbea1ed8f062e5829195ecbea1eda37595dceaa3a98c6195cca6e3a98e292a9ca662a94a9f21a8a9d95bcc8235e656b3578ec5959ca662a750c343190c103dc8aa2c040f303c801203d656332da55f3208d09956cda636b8c61955ce9e954c7363ae654f171a1c1952c6a218e65472fb87a6089829194fc24a09c6417905907d94cd14244f479b2f68e5e1e68ed1948c8a224c650344a9125420d0823ae910a44b64ef1718615937d07e44a9045936d10a42064af2f68e9a6cd8ed290bd126905d12a45163af41f912a3df5b9732d8f016e4e3ae4494f934318f916dfd0c243191116cdce9a3ae4d8b2f88d890bcc06e0bc5abb2cd8bca2a84cd72f1886a2a84cd33358cd22c05a633528dbd3eace723c14f870b786ee1988b02335a5013cecc4a314a415319d112306d0c63e145d3327a4dd0c5ccc20c4cc8234140036cd9afe0009b6e1419b1e1c59ade0c4853e90b43130009b6e1419b1e1c59ade6cd9afe13482fa6a382ca6ae86320d5831268f854e6e48cae0c58faa4468f9668382fa6a383561419b1e0b2846a01882f217f8c6631f9a626df9b950c4db366bf82fa6a39aba0d585066c780026db863213482ca02583123ea8fae446911e3e58f3a93b85d2683806203f82f2306800d8fcc43a35e636f3248d796e3cc863415b370009b6e1419b1e1c59ade6e687026d5882212587553ecc3e63e7cd06154cc3e38c40073128e31000c2fa6a3a36e6b780021159b8e10f9afe113a5326d5400300082fa6a382ca00190fa3f1a4ae6bf83566ae8556154a521001c0020d484d20be9a8e0b28fb2001852214b85326ae9a3e6e4835a0258cae6cd832220386221bb400700083520be9a8e6bf837a0d59b366ae865293688021bb40031419b1e0be9a8e0b280026ae852214e85561549afe6b79b9268f843e1408fc643e8f9e17f9a626e5a3f23198c7e6df400313485066c782fa6a382ca8db9ade94f9b8e31e8d2211585c600090fa3f1841a001800a0bca41e0c440030b28f9e3ec82f2000831194fe54294f9b55950c5066c782fa17d9a8d94fe5326bf81b2683653312ca5318dbc51615285066c782fa6a385f617b9b566cd88028db84a61d5653b3248d8594dc11e2e66533201875592bc53292b82fa6a382ca134852e106810668f649b34fa49994bcc4a35e652b2088755141c5066cd82fa6a3860a698a4d26e546670b9866633083ba1488341934c2e6934652734c84c9948db9268f850334985020418419947c52633083ba3cd651b05aa51702a8b01944c1de176c2e6176650f32d8dbd942c10613d8419941cbba2a9650302e834593fc20693ccbca09c6437045a43540ed0ae40e6437146842d907e4ce3e54fbf0d89ab917ecc9238c45071419b8a9399b95157cc8638c45073ef855e20682e60be850617681de90745070be9a8e31c8fbe157881a6d5880e6dba4360b982ca18886466ae8caa0d8a3f23e5911a3ea85060c787060259ade0459a3d141c2fa6a382ca3ea83161c184d21419ade3729b91157e4360b982fa6a382ca157862219086466db9aba93ca4fe6e28c7232a83620bc8f964468faa0c7831602584d213c850668f85fa6b764ff3efa4fb0f986fd33dccaa33d64373ef843a93ea4366d564fb0be9a8e11f9a0d93dccba31864eb203852e16f645f04081353efdafe0be9a8e3ef83566ae835219186f58fcc2fa6a382ca93a4fbf3ef86461574fbf6bf82e66ae8fbe13484e68fc84ea68f85fb17e9b913efdafe0be9a8e0b28fbe4468f9693ba45e93ae4ea0bc64f30be9a8e93ac062)) (q (ReplayFast.packedGroup 6 0x405c72240591399c6c94a26a67173868e319c4c6a63a1670f22889e19c2cb5a25d6707153a3d19c0cb9226966ff0a7a6fb053815a01264772f3a4759bbc9be0648e059bace5e99a66e741290a2965667b32988995a7cb6a09b569b41b90bd5a5ce9e3ac56932288a515a3c0a20fd56832bd89f1597c7c20a4549b1b58e854d8c07209a51279788a81238e6ea4d888e22c58b2a5a3949a5a048e34d882be5a48bc2449968e2cca60e526968203396963c78ce6597910e8fd88e22148aa207b86d63d4568708486a208f549b4d882be5a48bc22cca60e0a8949a092969a95c96862ed8d5e5a58f1e59791029408ec69b9872e08081fe93f51274d882be5a4969a2eca6ee5a09696339912699e969d9bdca7a9bce6363ac66ef4d882be5a48bc25a68b3a98396963c7a67b59791028eda6d5597d3620a8949a092a67a8df82921f0965d9aae6aa45366eb27d8a3628c96929b696819b9cb362f28cd609b96861cba5699b8cbc209c66df2bf82919b6cbc22ce8c05347cd1e30866d72ec81f62a066d30898e721f086859b3cb8e26a66cb39c87c23c466c73a6a6af393a6ad03dc0aa03d63bb2c881f68ee66c32748f119afcd963b566bb3a68ecd9adcaca3a166b33a6a6af3648ecd2b3cace8fd88dd43dcb3243d66ab41b89b99a9ce9a9a8ce4e3b3669f1e6a69b972a37d9a5c07203a51573d69155937c8e29378a793cccf323e549db35189da25466131afa6119a4c8a2279668f252899d99ec22699e668b22789b5965cce696550ef08a90ed9a1c85629f896e9a0d05e421667f3fda38599ee37e5976677092826941cd07243c65df227a5dd99cc21a012666f393a66b3a68ed1982cd5e380652b2b8a3dd390c9422784e373908c2e38d650b2f08c0592acc726a263bb2e88bd28ee8a81929c24a928cbca09a41eb08681e93d2cd463704c233d28c21926cea23b4642b39c8f05903cc8a22464070cca4a58f9e3e639f63cb021a3c98f9cac223663833398e91450c93e26c512b02088911e5cd961e58ed9447c32619f511b2608b99442cd9226c510701c807a2a850fb0298b0143dcbba30050ef0878049436e4063444f532ca8f51166c59a98250d31a6a3810bccc7e0bc50cf0b7a499431c2e292a50af0b3a50942ac4b294a502f34da4290d9c3668f94bf70dda40d0c6c2ce0c643230b38321106c2d2106485f210885d218c842218486721088652a1ca5e2a149b72f589b529eca5e29e4bd32f48bf53b4cbda3b442872f782853b5cbda3b54ecf2f68ecd3b7cbda3b749bf2f589bd26ccbd626c49bb2f589b9405d02e4054ff340b8ff12d8d0c62d84f434318f41414d0c6414400f43e800d427d11e42750a7447a4a140cd11e40c4f9b4478f99417d0ee4174fd343b8fd13ddd10a3dd50a344291053fad10a3fa509744a9095075d12a075505b44a90593f9d12a3f94e134508e11426d14242650074509005406d01a436503f406903d3d7d0ae3d74f334468f31384d0f63844c234348c21427d0ce3084b6342a8b61426d0a22d850974298b612b3d09a2b34f774258acd3d0d09e2b341d73dd81d5003cf42003666732a831f0b3831d969cbd2969663310a8c4a109a46300d85e52a7cb362f18a9d3b6cbda3b6637f395a37d6e5cbea6e55abb2999ab9140c2d214064370b8a4353cdc2de3cd63df2fba3dd8ffc2e28ff63ab0b9a4618e4cbe68ea4dcb0b88dc9222c8462224897211889538aca6e38a5b1f0b8a39107aca7207a43070b683050d2c2de0d2434f0b7834d109c2e21094c0f2f88c0d301cbe23014c032f88c010d1c2de0d143430b783410cfc2de0cf4aab2998aa92a8ca662a849532138951223c84622348932118891279cbe62794c132f88c1122dc84a22d44370b8843510ac2e210a44330b8843110bc2e210b49eb2f989e9278cbe627849ef2f989ed27ccbe627c4f132fa8f113c0cbea3c04f0b2fa8f096a3c2fa6a345071419b1d179c2e617945e30b985e1177c2e61775c2b0b99c290a6cbee0a6428f2fb828d0a4cbee0a44f072fa8f053c3cbea3c365732cea631399ce6695c651f0b7a51d915c2e2915639b2cea399998cbc2302cbe22ce8c09997c0f23449b01996c09a039a657005816d994c24a08987ba0a7cbee0a763772fba375993cbce09a664b25089a50a5cbee0a566479728e8598ecbea98e66433218e2e98fcc3e34166272ea8e9a393a62598ec2261f0a3756e5ce6e6e566332f8a631418d0c64186637422913541fcc8e3424f7f41f8aca44a8f7e08f66332ef8a4630166272c7a6255a2c6823ae513f2f88f1e30251273938e9a2f68a5e2c48e7e43f9102450912a44f907e4498ece29e8eb236488523568d5e5a29686250a62f2efa62b28f8999989e5ea3ae66234408e7d413d04e1ff504b4429049987ce8e43fa61b4508bda44f8ed1964cea2964661729c8b01984ce563a34fab2fb87c23ea63a32fb81668e84a7f2978a7d983cbe2302660b33aa18d8c2c8568c2660722788dd980ce0a97fd106) (ReplayFast.packedGroup 6 0x92829695e8afe086820601fa06a38da8a694f881e9708eaa10c9ab99f5c5c65eb5abb20787b61baa512880a2fe1c5a0f965dc6ea65d9aba4f1a7ca5ec679b0a894f56aec5c665d8e361baa51207b9abaa23873e1a58bb29efa1ce3fb8802422a1de2a087822c5931d6aed1261ed824a95e82962bf821a081807e6aea06b16c875212e84ce09ca3fe2dc854e3c45abb65d81ee1a59aba4dea79a5b15abb65d873e449a57a086820601f808201c802200787b6a2986ea94481ee1a5a06a1099aba5d393a29e6cb163ff61039f1a7bd81ac5ae81a9cbe840846a7d0606b09287b60a5816616ba57a2bf8ae22078262983a5c23c38b8e36b855a95d83fa3208cfe26a983e295a1f165dd45665d82be62c5abb1df840e81a59774498bc23c5a60e2b78ae295fa7fd449c6ea9e68e361baa51207b86966aea79e4498e5639397d1449e7aa2c491263a18b4e43f91023fda5328ed8a862149976092a7d65f4958217182121e086399f5ced2964879253e5abb6ae81ee1ba86969f58e4e9f8a7de2cba7da4ef67df1a581ee9f58e4e9f88e9a2f08e869f690fe94c8ed21d6879253b824a94f8292207a7772b8a60d6aec6ea07b86963de824a2319aba9e7a7de62e8ea29dd67df2e8a8316aec6ea07b88c61a5a7d66ae873e9895abb3939aba9f797ad3ffe7be9f1a6d53decf7a3958f7a2318ffea0ea79ea059571a0ee7d6a1698a31e1a8453dec8c6a0ea7d63dea84a2ea8bb2628683b9e797c2a05cba2a0e4fff0858782a128b4e3ff914a3b4a7d6a054f7b3938f79a32e8caa36a8d6813847e71868db10f846a1199c6da35c44e1149c95a32e8ca7c79c161169ee9a32e8ca70484727bd68d310f846e119a0ada33c44e115a145a32c4461109c21a31c43e11a9c8591fc01291f68c301fa8bf328a491a2ec7861e3879252f68b7339a5f9a2cd4520a89575a29c01600d8205445e36a10c4f7b1e48f79231cb1ea2948bf29788be41e908e8ed90923d6910208f88c63a24f7b53ca86653b4aaf0208899230e5ca3a348bf2978aae2a188c208f8f7a3d6909244588bd230c8c2234909243f8e89a2be58a452a591a2ac216084931da29cb122cb9439a28cbae2a048f324488f22c0689f32f8cba2c05157455823d93bc73a93b689b50f8b2262668970a893cda24cca238e688f9f9943da22c2a2551688753d82a24f168833a1a37e2c49439a1fca3a267687b113846681867f77f6a7f68b2687717197b9986e61a2f4687333783f9a1bd3c20a894f1a1acbee2fa87d9a19cba24496863077820578ce1a60669e31a17cbae449685b2eca85929fc85629f663798d9b35a00e802510685ba158e4e39594fda15cb1244968530a89445a13c2a24ef684ba0ea83e6288b1ea1258a350e98a262797ae5578e9a9a7684ba1294420aa9565a12e8460aaa646511684755aa6473a6a6463b468434ef82aa53b683f3938e565ee683b2c4a83a4498e4e395a8260aa94fda0ecb12a089125a0ce832a0dce5644968332c497d23939125a0bd0c22f4682b3a19b7e2f468273938e564f368233938e565f1681fa07931e0ac9449a07c2be0a8956da06ce2270a681762b8ba262e68131d38b122ec8a82423a4da3fc912e187846e3b0680f936a80b44b8ec1a01c2a255f68030a895659ffd4569fec2a255e67f717da2019f9c2a255867a32f382719e6c6969f9a5129e6a7a29f2cbb22c5a7c99e6ce369e667f39e8a7ef2eca7cb9f2a6d59fac81e98367e79639455879cba22f459772978b129dd97d25178e56084a37e171912643f911265da1e62e88bae4248c1a62e988a5a1a57223098619ddcb1239391263a18ba22eb90fe440911294ca3b63068ed22a1a532297a7aa964875a2f697c25e9879295c94fa5e58292082a77608f67e32c4a7df2ec91259f6e7be964a5323f867d79f594465eea37e9ef8ff244567d72c4a7d32eca7cf2a0a7cb936912e97367c74228fed9f0c7868e167bf1cfa4ed9e6e79a51567bb98388022b882919ede37e9ece5ca96467af2e582699ead3ca515945e3958b126ae658f5f2a58e62f679b1cfa7999e9e5ea97367a35ec98aa963e5921e182121718e5e963679f51097b662b98a60848e569648786171a58f96391499e6d45a4f18786171a797877880287367932e58b7209a5abb991a59121ec87a0809ab99dce772248661b98690b19e3ccc20d3678b00580e99a1cb0e9a1678725690999e0c58e3658e059dfc11601250c704590c59dec9d229567772309091919cd3e919677301e88999dbc84e2e648bf22f8e899dac85226767671ec8db63c367632bf829d9afc78e9af675f171a0fd9d6ce4e3a143f70c983f59d5c32a0fc675334c8c619d3c7b23c16477005a4759d2c52a37067471b98cea3a4674300483493e9d03e3e9673f36a8da2318673b39586a63a2673709681520a3673322d8b019cbcbc2983672b44b8eb19c9d1223ac668b050a6899a0ca7a9a089799c8d062454558b29e958a39f671f3a7909944ecc86154a38d))) (q (q (ReplayFast.packedGroup 6 0x79b846e59d410b1a593c6042873e63f8802204a2c963fc24a4f1829208685daa0d98fe3ffc5964de4f7b02482be515409318586ea1a580925ef944a62698b22c581f63ff4093185814a1ba88c60248f7a5eb8e561a5989e092a64e61a99772eda7a55a1cb6209a4f7b18586ea02497ae5578f326274b9f3e9885d024c3521ba814a1858b9e5a18e3607d88c61a58f7a65d9e9a1cf95725f0809291b85d965dc696206880279b9ea265d8782970957165dd7c21d48e9e65d56872e781f6185814a1ba86965a18e365f0873e3a79e9a206875279b9977a0496715a1cb9e07d861605286ea1718e3679e85de17681e230f8c4a00a80360958292200880e1eb9e9a79b834e10d873e7929e5e135975d07ac25607a4f33091873e3a78f312e7c6161ba93c239588c605286965a18b9e4c692de3fd90fea204b9f0928b9e0a5568738d86ea18593c204e90024c6814a2318e562e7a37608685da5a199761df939e16b98fe84385964dd4b9f0928696200826e2e7a7a651359778dda1de08685d9400c78240058ff1d498a30928265400c2164b782464008f920a157bb3a186823b156cb092826d5a1c5c64f0558717193c9468c9d2294512724f89b93fbcb8e3c24f43088a6713ccc5c61e095864b74e5b2c48b264fe4d1f3c58b629838ade2b8a57d2d8cb762dc87b69b787b63c14acf2f5889e2b348bf0598295185c6ea0528f322d88d1e2c48e564498bc21a585c639681f60848e3663f9e7a18588be1768fe23fb824e3fd908a09ba3869b5881e1e08c0a54d4e5b2c48e56449869638d91a23d08bae39694ef215a5e229e54974c892df085a8653d0cbc23038b122978e5644986964b794969e98e564c8941e2f78f41525cb122978e562d08bb24c8941e3d0c2161e08a3e8e19432400889e3d051a33c591a22eca7a94b7cb1230294062eca7a5396c5c63958bc22eb91a23029406396873e35a92de1d49365468cb123c590139e9a7a9396c5c6501930a1cf8e9e09187824058ec1347cb623cc814a4498bc21ba869639685c6404a60e2b791a255a8e36559873e4b7880234752df09ba1ce469c24e17651a3052912639693163cca7b62d8507ba2ba7c1404d3162cb8e563c5a79e6289569396cf320528bc21ba869639688122078f169e7826e09385da398c5c61e0873e8704e5b2f08c0a39682a24fe4e5b2f0a60e2c18f320858b623958696171878218e8ff643f8ce69ce4b630529126a2386ea0528f32449869638d810a2c58b621a5912604281f67af4d1f9eb8f052d8cf1641e461779e8616176872e18dc24e09b410b297a8aa46991a24c7945617182461e08bde2ec8e9e1cf872240390124018fea9628f922d891229ef861218d863a0a18ec207e81f23968e62042809631e8d1d3ccc6ea3cc814a449a88541ee7f29634f3305291261ba8f3253b907a204881e3c597ba38d97b61e4873e89e507b1ba814a4498f322f0827a2f0a60e2b7912653b880238d907a5ee92d62e58f054b5cbc209a51272f0824a09b881e9ee507b1e4a2fd3fecbae215a6813ccc14a1ba8e362a18f320a893c93cccbb22c48f321ba8bc209e8bc21a5881e30293b2973912e428a3813ccc73e07d9e9a2079ebd2a1c69653e93023a7873e07d9e9a20687525259e6d052e7d25b299761ba88c605281d62a194fa9fb93012a1c6ea65d96ca05281d623181eea1b8ba22a0a4da44b8a860aa93c92a1cba297341d7a1097ad052d97623196ca4498e361baa51207b8696395a84605281d6a12861b0aa9441075d89e9f5873e9e5414b1a583520248696970409329782162f78e5641e92d651392de17182461e0a3868778ffa40087b23f9a3b60758c1a3e48f425d7a4ee1868a865a1828605282f201780923cc507b2e882162a0907a3fda8671e0a385a11ce56231a846a13685b0af9321a13d566557a84b2eaa7a5a11ce56970a86655c68172d891359f4d976a0591263c58bc230296ca38da47e1baa51207b86969a5a7d2a11930253894ee3a7873e0339b6220687526c39497a049495a11c5c6a0d81be6c967d32f091263c5a81638d86ea944a7d2a11873e171a7971e0a795a11e84e9838b069fb67d3a0591263c58bc29838b0607b86eaa11a7d24ef684791f8bc24498f16302a696a058e361baa5126ee81bea0dc73e171a1ce206a10da05d1263c58bc230296ca38da47e1baa5129a5a8160a893ca17187828779b2620381be843681753e95364c885c60339b25970ce569f8606b9708b7294f5abb10984321538eaa3c456cb44987b6092829695e8afe086820601fa06a2b8997638d86ea07b86966aea8169708b7294fa60e1cb881a231a846a0d96ca2e896d5a11e83659e96ca171a7c72a0a7c6185683b72c84528176837758a1a611a9fd9a05e57a086820601f8afe09287b60a5a8a607b869620788263c5a53e2318b722e78f12a05a8caa0cc54e109681759ea8365b25abb449a57a086820601c8e366ae82621cf9b620699d0d9f7d2063da5abb44987b6) (ReplayFast.packedGroup 6 0x3b1c596a664eb73ad8b4e3b1699b3588e01a0cc116a0c67b32cba7b298469970a893e1a64cd9251e4bf705195590b3c2ce2fd698f02880e564dc2e210c8c4e01258f764d845263d698b650847a663698765a98f61119935a60cc8e0f780760c1697f2fa8be23c9697b1588cce36e69771e88829a5cd50e2159501a5bc782547696b3488419a59e9561e38bea2fb878a547696360a82b2546695f02b833da55c762a55695b0509709a55cbea2fb87661da94d934bc0a20d14d2b34a8d2ea058ec1a54cbea2fb87d1578c792578694f1da948da52cbea2fb94c21e49711a4dc08ea4d69473338345a50c08e0c7693f3498419a4ec096142a935519d5b61e49465a4dccae0c6693335b8c61a4bc11637262f786794820af92f5867c2b20a8934983dccce3cd60c7181860a7e244db136a15a81784fe86744ef7daa24e0e0a12d136c4da8bd84de83144db13684ee83d692b0e0838e6bb69276c09ba23769b9da48c05a6a2691f02e80ae279691b34f849a90d69170189a89a44c90292252933678ed50adc2aa0ad93dd4a3d2924a38049a43cafe3c08f06333855619d834d9d3cc3e8e3658f313a58e9d38db9a42c60a17c9f15a41e90618285f27d269077d985fe86d690334c8d758ecc1528ec68ff2438c8a01e88953fecb0e3fe68fb2c6a8f72ea8bd19afcea29af569b08987a60a649b32838d92a3c8ece2ad8ac22f4969a26c68f3453915241b90c226c8ab22f468ef7259f1e121a145a3ac4ce10a68e701e8c8a2438891a38cd3e32684a235f68df0ac9301a36c6d21a986d64cc68d7a35944a1a897bda35c6a61b593c1525ce4e525600b8029f627b6836e6a4600b802835a0e19abd802db3a0d7a0099f4c8ba3405aa76a983820da839a69b5aa79f4838e0d89aa59f4e7d269d5fff7cf847e72d5aab7ff838e0d89aa97ffdffe0d79b217bbdeeea35a06611f9c65a35c44e1149cbd7bbdeee7d0845a70668afa2b9f7a1149cfda2bc45a1139c2da2ae0a671d847e7bf6843a2aa84271b84567086843118a841a2add067e0845282b688fa23845a11f9f05a23dc7e1139c35a20e882a23a0c21169d1da23c45e1229c71a20e276827846273d527b4b48ce649e51ff3378032008884647f80e624b8ce647d687700b8032971686728f8c01a13dd12114a0b9a11df7a73f846a84f68431219ef5a0fc0921bd5e73844a13217c85ee8699e72a309f3da0ddc3e7f3847a7ce68277cf9c4211e9fd1a04c51e9f567f36c78b999fbe0ca857844674967d735284299f4c3767b167c30f382fd9eec5c653d67af9eba7ba115845273167bb7d2846270667af81d9eee1219c659eac6a61b5938579ee1ba7d3860a79e679f9e79c1a10f9c8d9e7c4521119f159e5dc66811846a7bb673b32683019c8cbba2cca60d32eccba39e670b3af872e94f66df3c28f0e39ba575926ce4e92666832e98bd199ccc363168e31993cc323158e31286cba62868bd1978c15e0548049970c07e2aa659b01f80862a8658f3108c4e370657f30a8dc193ccbca95964c72eda4c593bcb5a26c64c73a68d5e9b1a46f451a5023ac63bb24f8d9225da7223b3638738785f98e0c5de3898e223c15acf3dea4a68dd824a0a58202088a59962bce323278aa15e5ce9a525ce869728ecd335cb3633552df30e8d0109ecbca0808279423cbca94f50136b3822e7934f5b8efa4f124dcf7a0a682960888935369e5c63c342670998b7609e4a873a78eb9186cf063698f09185ceb204ca709075e18206a9d45052cbce09b410b2b88afa24b409304281d640481f602486162318ba22a0a3b6440861a05286ea38da37e2318ba207d8a824238f5a1a582aa8ed92de08f80c24408a868dd8ae22bea3ba3a49ebe27d8cde235881e24c9e9a1cf97954b7c20a084a3762a1501302481d60428616231814a1ba8696404881e2098ba238d92de2e88e563a191124308bd243f8ff69e99496092826e2888bce50752df4f2873e973a14e44d912e43090a22f48df63a450131ba8092042861623181d638d861a0529012391a8269e48f05404cba21ba86963a190fe3fd90124f29586525a2023de85d9404c6969e9461b20480920758ba20428616231814a1ba869618692dea0990114b7c6ea0528616024810a23181d6200881218687b64b798ad792cc4a38e58af38d93ca628c73e8b252df2e886964b78e569e993214b7c6963fcce5693192dd186c1f638d9ebd075c61604280921ba8ff2231869662887b623181d6395a84e7928619628c696a0f98a2a1298ad628e83e1d68696991a79d5a1c21641e4ff30248ff2042861605286ea1a596866289e4ba108e562ea88c6a1382aa63f93bd5a1c0923fc8baa042861623186ea1a5968607598ff395a7a55a1c14a38d810a3fc809220786961cba6261ba824a3de85da8809686a1d4ff302482be510410b042943e0af80913dec2560868291042c0922e88b0a05286ea3de8e3604281f69b5908e9368ff244b86961cf8e9e9ef9e9a1878ec22068752)) (q (ReplayFast.packedGroup 6 0x3f4c27e35789561cb87523608fd27adaad689788028bca56a1e0912ea1b90a21ba8e8233aa19d3f4c9561d48d821cb8d5e2ed882220782a2973937644c859604c8fd279aa126182848dab6c7424dd6ad717c860a8d7a1fe9129fd1673c6d66736ad3339aa659c7cbde9c769e72ed8bde0918e9ea79909a24f9435ab3cd3e10a6acba718bd127ec9fa9a06ac7326a491ab0c8c62a09439aafcbb6a796abb35a874e3ad6ab7328a43daacc7921e29761991ce4e9916a6f1af8b2e3959975564cbca564aa6daabcc9238b6aab82ea0621199f11aa9c8b227c6aa32f28b99a17c6d6a1758af62ba439aa7c16201267133958b1e9c4568f5a38405aa6c752099675b428a7592afcabe26d69e7a79a5cda28c1f6a2849af2b789ad5a3d68e03a6a971e4a499aa4c2b20af9301aa3cea2289a6195a4c92e5a48929aa2cc962ab6a87395a711aa0cca238c6a7f27a89f22288a59a79e9e64486a7b0bb9f8120bc5aa20b6a770cda38d185e5024168bb635a8615a9cc1ee0996a6f9228aa93fcc6a63fc6a6b1d1a56aa99c6823a06a631ffa5e63ad6a5f366912641c8e01a96ca2a366912641ca609449cd9a44965232ce8a4294866039808e8d2a9ce721ef8f121598572a96841e058aa522a98aa2327a715a96ce721ef8f1215985723a9841e05b802a08aaa571798691a94c1fe0808049a93ca2a04c8d6625e8e0a41890f1562cb262eb88565626a4b39faa471a08eb1a90c2a25406a3f7cca89a81659cf885a0921c3a1b5670c5a60c990ee1078561656d95a6708de26736a3b54682a24fa6a370948271a8cea32830a1da1c3a275a8cea3282b870281d6a331c58706872616b10c8c2a92460d32128a6a2c04a4b22c8a49022c3da23f8089814e05211e8446834605385a8462814494f094894e0496a2f7009bee11b9bf5a8ac2e60b786891fdcaea29b85e61a247eb1fd87f21fa87fa84d47f7a8aa11a1fda205a8ac7ee1f9a115a7cc766a7c6a270b182ae55c6a232c48e85a87d1464028721425ca5e2eb9095a86d12641c8e056b1ce4e6b14e833a08ab63a46a17393aa133648eda96d91259c7c2469c766f32c4a6f1a83d1e647a804953bcb262eb94eda82c76a1cdaa099ddc2960a68b769dd5e4b30a9e49a82ce4e2eba4ada81cb3a2908c05a17cb2e07da85da80c2ae4c869ff2b68c05a7ec2261eea37529fcbae29f69f733a8ce64ce69f31d7876a53f69670ab82c64c6694b214a9d95e5ce4e5e5656b2eda5696aec1166ae67472cba745a4ae966a5268cf0e2a9291e5ce5e1e5421b086828da26c43ea336613231a899384cb2e9844a632988e11a66cba2a66471f327871da59c4d2a5969ef32d8311a19cbbea19690f02da90d8ecc94e8ec67c301da7c1396cb2e396668f2f3a68d597c22659766d72c5a6d50bcc2ca0bc50cf12690cda7ace223128c3e3708e263c464732f6a4712d7cb322d769e33a8876a3b469df364a4ee3b54ed33938ed1a72e5a628b90bea6fd0ea38264e3299a4e1276cb9a04689d997ace4e97a9b3522dc0a623b88b5a0bc8463158c322f2a9c99f3cea226c520f482920e35992a198be25a7f386028af662b3108c3234163bb3138c3235e9e118d1e82e44d50834208a818c1cba22c2a7cd78bc72e099520b3578d624825e132f3a9bd4a9cd0249ea3454a2c9fe8ee52873158c3238c92867b68bc24a292a6a778d5e302803e09f803205b9e2a0a0819a8bb881686552a70a891b14a2cbc200f827e00c928605b8c4e3109e1295c8c0a4a28f1605092a636e8d9278b5e132f092867b6884621389aa00f827e00c816e293983e4a2814278452877b68c4230ca50a340928e8c192a24a1a9e18c1cc32310a50a3408846a76a9de4bb92824b18ce6215a3054a3c846213a62d4a1c846a768022011803e00c8bc298a928e49b8b12339a3568c18f164a18e4e39f90fea79e5321e4a66d98ac846213a629a78c846213a62e4a769df211a9da7b68d5ea77927e4b088568c3650b2ce8a4294269df30c8c423408d5e7b6a34633982a246269db2cc8bba95969d7211a9d33158c322cc8bbaa72630b339a3096a9e88ea105a9b6a99a9a0dd838e7b869cf2efa60da72ce329595fc33ab8b997b6cc323138d7a35d88462138c421d48bce09c899e2e59ff695c8a3e7f08f169838ade7b65fc30a89fc1a71d0b6940a5cda70c43612e69bf211884e26a69bb8c7a172376a321a2bde7a7a285ee790658f36f89f180fc3ce0c15ff70ac82a24675fc33108c4e36e803e09f803205b8c3234091b66af919236481427875edb9638f016afd1aa33991896a9dba280f835e7f043676a99ff60d99eda0df9abda2ae8aea2a69b70baa842120a88da6ce9ae824846e81269af10f845684969ab7249ce61129c697fddaa66c09f2e0d79ff5a69cbca2a869a3089868d4b2e49216ca43d4a1d2a64a188564b2699fa408d7634d8f01a66cb0a2f466f32eca6f22a0660b28aa6092d7cbba2a8471f2a688951c6c71e2d78719350ccb63508c61) (ReplayFast.packedGroup 6 0x33a95ed661cb9609c5623a6f9131445cfd2a4489025a34fd323fa40d136cd821d499850f1cfd20f184da38d91162f096223c58c0a344a3560a8a9f5588cbb607b8d5e88f9621445cd5e07b8e36445a35e3c58d5e2eda23e3579621445c9562ed8d5e0248e364458d8216c883e20a8f162ed8d5e1d6a30e07b8bb65a4a5ce44d908a5eb86d651156931cfa219445c1ee1cb87523ada8a636091368d7a25a755908a208a1965eb969211a84467f3911683b57af2c48a815a4c6d64dc56233a7a6f2a1444db0f18fd235781ee2ed84da3a7a6f23ac943a58889db44b90a29d1496f3a7a6f1256cc82acc8311136c3c63f48d5e07b8bb62558092256896e1368d8289689da8af82a2ab649db1cb8eb644d908a1b5aac1136cf1a024875216c882a1ea8ef6136a12e8988de25a4496f024a411256c3c638d44db1368e9e9bc97ad136c6be3a7a6f250e43c73f48d5e2f282020f18b329c8895a9fa882620484da276896e865a2ee0a09e2aa7981be6eb496f0808bca25b56970a8935525beab6133a4d20018d5e25b561f2718b99276c95a1ba84da9c888122f28b329fa8f163578bb688f89da1cfa275276c782a25496f09c825210caa31136e72220488262f28b329fa8f162f88a663578bb62558d82674a9da3259aa6a408d7634f8d361368b9a3ce84ba93286ea0e9856688f8e625c0495b36289f69c88f162f88bca2998d5e25689da25b961ea76a4ca98b561f25b8a662f282022f8a7223c58d8a27d895a2768d5e5a58816aad84ce587569725b8a662f282022f8a7223c58d8a27d895a276882aaad8006357961ea8d85aa10d84c9587cbb688f969525bca662f282022f8a7223c58d8a27d895a2768d5e2ed895636099d2911a9da2148c9635d889234faa0612e857a88f8d5e2eda5ce44d913241890ea25b8e0a24f8cea58749db35789561cb875209788222028eb6360913644b906242889da56f99cd276c9563608d5e2ed89d96a9cc9634e8d75256e19e9c88f162cca82e36281fe0808bca357827e255895aa76ab0a661cd8232585b2a8d8d76224882a31488fe240ab1a012495b3c58d5e2ed89568f399d2001a6c21d688168c39696a8d895a13184361e886d61a993cd256cd5e2ed9986256a2315a5e4d2001a8c209c825210c9aa65a566c3934800625599d2357882a16c85ae10aaa31867e7223c58d5e2558752208880a360a19e673e25a755a2ee1e499cd867cd5e1cb8eb644b90a244d90622558d820978d8a27d8be22f28a662ed95be276cb9a24e8976276a23e673c6d604c9381276eb1e3a089da337a2555a5d9ce4e043c73578bb60f1ab0e1ba8f320a893c15a4ce82440a5025a543c735789560f1a19eac49692904e35e36087528ccc5b220f56933f48a92255a3ce35783c6867ab12a358bb609fa41288fa8b21ea969220e623f1e4a30d867e25e674a2690f1cfd23c682022f28d5e255a19ea3587aaac483c688f8b3695988768c9882a16c92ca360a62d8c9c7522088d8275581b2865623f2558a5a88f8ce6287a332acda3250f1cfd2867ab123c6a8d61ea8d5e255a3ce2a4a4120f1882a5a4d692934867d5a4c3b60ee96910f1ca92a0b80068f3ab123c6a8d639c87aa080872e1d488223ada4d2a309122976867e1a18f8e0b7832608290ee10aa6c20f18922294894e04e82460a1878a9c9c6d64e766c310189263218a529c5a6c2253641325599d2296a23e44ea41188fc6d64ff619f3f48d5e2eda23e8678b363c68bca255a726896a566360aade21d875216c8d76886882a34f87aa8259c2a1c3a1b988fc956296a23e6748a2a890623f2558a5a0a8a23ead0ca1e4ff6b3f12eab3b34f8d753e7cc863e76b373208d02acccc3a35d672725599d266189568f3a2322ed895b739895a9c9697716aa975ac9ce9e4206b032b78ae21a16a770fcaa761015aa735a9aa5abbce1a3ab400730a8005674eade17e55bf3868eae30aa7153f4d5be3f4ab0267469e702680e5674d9d2099630f3a6aaed674cd5e2f089561d48d82674881e8d759d335799d23c5a35d674cd5e896872e3ad99d27ac9122ac9860a7f3a30ea81a9e58c3cd5e255a48a8c3aabe51188565026b2f3c5ab2b1eaa429ac9deb208ca259ac8e24a7d9838e6cf5a6708c823a6996b1f88982827746b1b10083320ca87d9ac5c4ae3606b131b586d24d26257849a24a378a255ac3c6968676b0b1cfa2bdac1c5968656b0356f8e35abfeadeaab55bf2f28fd22cc95be9a7e7ea09955bf0998d5e1d48b322f2a5062d78c9e09a8e323858e1e316a722208872e2558a66a0baafa2148d8a27d8f162ed8eb644d906225b8b5a24faafe2f8a3be224a492a8188aa24088fe2c0840608a80b60d9961e56fa69e4d06aff2f2a59a79de9067a19e3e17b9e75abecc9eab78e31abdce723c367273a7a71e9c96af384ca266378a251abbe46e99b6aeb2b58b99867e19e3a78ceaa998eb1ab9ce1eaa06ae33248c962aa6adf30b8c4a35d4fd33f48265ab5de8608b9b3d)))) (q (q (q (ReplayFast.packedGroup 6 0xb14c57e103850dad1eb462675b8b6e29faa0d7a02db0eec3a4516c4f28397d5b12cb9209a65fb344a251161c58697e6c4733c86d23a36c433a8a61db0fc3260fc6c3b4028725b0dcc962266c331b586d24cd6c2f1ac86e24f0471f020871db0ac33202f6c270f19369b08c3c6580661f393a61db07c07e0bf4ff32c48ff1b06c3c64fc6c1701faab5b04c3c65ff6c0fae69102940a569b02cbf20f16c073258c92959507336690713e0c23e3e0a605b00eb4e320a769affcc9635e6a4b3a68e4ea926bfb1e297115c1c79e5c16bf70aa93d59dacc3a35e65a72eaa5ce44d90c29694a7b430908a2f48a7a27da769aedc6d2aed6bf334f9b1d905e66e90597adafbcbb24206beb2e48271af9cc5235e6be3356a9aa118847a8126bc71d3abc5af7c7423af6b632ecab61945c0b29456bdb3c68831af5e7029e86bd35888eb5af3c8b28f86bcb0509745acfce721efab3daf1cd623ad6bc3956ab6daefc32639c87be1a36bbb07b97af2ec97adaedccf23a06bb391fa695aebd0fe8e2cff68e26bab4138e81ae9d0a2ae66ba32eca555579ccea33995e5a7fcbbe28fa9fe3906b9f28f8c05ab5c882a76487b21eaad6a94682b2c7a82941cce0641c89bd272c9ca2c06b8b43a913137ecaba37e4e933398b263a44a1f287ab899c7cce69c76b9b1b4a4ddae5c746a9855ef33995edae4c856ae46b8b2ebab89ae1c93eae16b932c48bae29e6b8f72d9b1205f9dc5ae2c856339a3e72c9a3e5979e5e61ff6abf39597b97e8c74695a5ea78789ea617f9fa1a65c13e05093959c7ce4e1e48ea23b4861745290a239f43c70f18616a6566b70c983f9942cb3a2908c018f9ca7a421a3b68fd91028f946170ab8615937ccea3a04953354895137ed0a29ad4abf21488d92a9c7463ad46170a893ea28a8bb618593da24f814297391224198abe9c7461794282a24fa8d5e28a8bb64f48b2633986164f7885693781a63fe46170a893ea4f48ce618588e23578a2a2ed917e461827e091a5ce44891323e390ea37e8e0a363857a167858eaaf93364e293ee2a993ae085878206682852a9cb322f083262a946173578a2a16586164388e09ae1ca0226d6b839c893ddadfcce63846b7b1928b01941cb329416b772ce88a22908925a97ca2a163aa5dadccb3a9dccbc244f652329088a22cea7729484e934288e91adbce721ef8f11adacce63826b6739c8f01ad8c1f64206b5f10f9f8dad6c1f69bc6b573c7a721ad4ce561ac8e85ad3cc823406b4b0ca83f9ad1cb9209d6b3f3cb8f05acccce62878e05ac8cdca904ab1f0948b9997fce8297f8df9ac6c7661e4982dac3cca29c569970f1a995ac2c78a5c36afb00a833208aa3aa1a46adb9068269154cc261546997a65827e0a9a965ab5d0ee9036ac3886860e7da50173a790169736a77309ab31a93d07a5b85fc33158c4e2139fc1a6fcc323108d01a27e89e340658f310884a313884e963691330d8c4634145831ae858284b630b04c9d5588fc49a36059030268169562c68e19f8e6a17944bf649990217f997d0f1c3c612fa23e0a88bc225594422eb958a3c58c0a5018ce6215a9124df8752a3aa332344a3098ccc0928cc6913165aa4d562c3c688f82a22f0945e562aa0650c8a2a0508792a85558b0f184be0a8945e39394425018ce6562667b021a679a3ac88e0208265a35cd3e10d67eb0349ba99d3cc2a30e8d059a7c58e5d865db2468d1178ac07eab159cf889a11a11e9cd53f4c1de17948c33938ed233a88c139ec46a74144bf0f184be88f48773399e29136ce1638c8c2639e40b70cf834202d8cd112fe7223c58b32a0b8d8a2f88bca299827e25584da9fa88269a782023f486ea673aa36976a9da932a74e12f82e2a9490eea35aa0621d88e6240a40e1988e7639a80be318842205d68d7293889203c88b230a8b02a3a866205880bd9d3cc96acf65db08099d2aad84cd673c95636082fea148d66673a2be976a195673cbca673669f2f28b329a784d99b0d07a51765db1199fcd673c00609c9b1ea3244db36289f69c88f16136857a208881697685b216a82a2517935267393a5976c95636082a24df945e35987921cea275445c82209944db9c88f161368fd30a893ca5a1945d136c9562cc8d8aa0b8bca09fa5da080a74e136a6c2a8da8d6a768fd2a2586d646b86d2a9493520cc911610068d720a87a200184361316897896a12e37ba24da14c2a24df44db07f82029c88f162cca82e3628bca6748d82a768c961368d769328d3e12e674f255875225ea6c30a8937e359859604c9ca9976c2662558b329c88a662f28be2941a82e2d7aafa32787522028e3209a8c5a3878e16094a5da2c090ee966910621eaa769d382a24df935235986d2ac8479794c8795083cb2e083823d904c12210d640f22aa4e18e3e4562e6630f34f84318bbc2da0b884b988fc3c688f497b1d48d8125cc9722d28979699da66ab56263339a32988fc2a2513619f10183f2330a38d78ac58e97e59cf33a879297e55ef) (ReplayFast.packedGroup 6 0x9fce45634fa7f1b55ca522a78a556b1ca166b16d5317ba1f9b53cb26ac9667f348810204da48f92384198fed12207b909a090826978bcbae2c48d5e9f897ba07b9e2d563e5027e850732eda5cd411e3fa97c50430519071403cdda3ad49b74109046419a50226d8b4a9734dfb3a787461b285c639587222d4a5529e991222aea67d1c8ce561c8958e37e900db52cef615a6d4772a9caf0699b056c2dcae0699b09b50c11a05c54bf1d9875e1d894bd432d0ca04d6d3f063818267e6d3b72981a66c06d3717f9f69a26c24a46f91ba8ef584b60688565f855e7579879633b9849044c112092816d9dac4627ba637b3749cad5b9c18272a5653309a769593da2e0699bc9587d4c21e096e5524ce4ea88535b0a2961d3d5d64e4d696520ae82a22388f56524629f8a7a37a8a58dd28a6629f8a7a2ae37aa2b97c7df1ea34a89a8135f1f7c79f821129ef53a1ce865d66d1f1ad80ca08f67278879f8e0d6a0213a1d39e3a197621edad1d3a1ce4e4e78b2e9c9875a3a190fe94ca66e5d76d330e1836e7b36ac3ab09e89b4bc81689a6d2b0f4a481b49c6d28946d232c9a71db47c2a2533641f016a9429079a89b10c4aa9f04f8701c83e2a7940b702d865e3e16b9f31e8486a4566ab36781469aa8ecda87cd922858e9a98290de450d06694c91422b08ecda23cbc294f68432efab9d9d8e57236066831afa5ad6e4db929a066b332d8dbe30a8d05930c5c6a87a591846e11a9308806200a131930e11a88b881a857611b207880a208a11958ccfaa2e5965d02ec0ba0d15627395a849585c2268dd56079d88f11442c2260a4505b1e3ac413f3e4c242b4d7f10e8d7d23cc8f23444f7700980160394bdba10a88e122845e704431b3ee8fce002c31a00284192d5cb960a749bb2ce8c011e5d34eb4796260ae82a25769486347a5aa092963257189ba58588be56b8b561e590dd2d5ed1e5898bc226e9616a8195f228c934e0ae95da0a8948609289ba58588be56bad1e5898d1e58c8bc2365858e380962e358932a280c75294f48bf1eb88bd26ed34e0ae95dab4796260a894863479632b488b5657ca5729ac9606451893e280962e364905a2ed8d5e26e818225d4b574d382ba576ad1e58982a25218d1e58ca5aa5718e5e0848bda2ca889e2d58f76452934e0ae95da0a8948696a95c6b479626347a59258c4b57282889eb48934e0ae95dab4796260a8948634796322d59109b48d06e453a6b34d382ba576ad1e58982a25218d1e58ca5aa5718e5e9ac962d4a4e5b64a46b272ecab25b47c2be4d36d03b4091369736d1b059a651a84c9fea846d1720086f17a3c6421765e7f79f860a17fa1bd79fde8e17b9e7da59e9664c182b24f86a176d988d28a4635b3788dee8d6560f27faa1557fd60a58195fe91c960db44d48a3579475b43e4ca90f8c8e24b6d0b0458435b41ce5653394d61a9a849b40d0c2a666cff01d8309b2dc116109565b596a18e377a181596cde6378a329592ce1e177428709182161e08285590cc6e0b3885e40c8fad39ece7ab2d563b2ae8ac62374f57347965a58e964a3d5a472595563f2f096c958ed6564d6963a0a8949158ee7222cb8eca3a68f1e590963e339a5aa58e86be1e1a61d590cd8a95c8a425906caf35384317d3ecae7d3a1ce180a1b9b2becae7e285ee8866caf17a85f67da52cb0b6acae4b2676f2fb824a9db6cfb3c5a721b3dc382a4568ef092829539eecf6a3b846639e68efb3d9caa11fa8edb3dc482121846e7256cb7b3dacb6705848aa3b6cb711dacb5b3ddf3270d84727e06733334a731b3cc7de1b2a371b3bcd4e10a6ceb7afa26a1829fd9b39ca6629b8e3db38ce723c46cdf39c84363538f01b36c9e62be828db35cc861548d0db34c8423eb9032429812e2176ccf0068016127843231285e5b32c8d22176cc7128aac5b30ca3628c97dd92bc2ba23850834208ab692b4d53354842da12cb1ea1256473c58831590d6429319645b2fc22a1a16cbb95dabc1b14c02e00e8169a55c13eb14692b2eaabdda0fe83e1bc512727f91256a9c9866a94a7f2c38a7d095e956a4a421b0958219904cd5290466ef285a6ed34acd2234a51ff21291fd9b9cb0e9b94f5b09e8f59affebfe26756835a08f0d8b8c9463555743050813e5d062df8b8a2de374a2d9911c4c691184b9b2dc47a7086cb301180220816caf0088c61b2acc8e8d96c9b2a6ac993afce9a3af6ca76f681aa76c69df3b68ac2a776ca38e98536b166c9f250aaa5b13ca2eb136c9b8db89a9b25c03200f884a05a89e5b24c6d61a993adb23c17e6de6c8b2eaa5cd9dbca6a9db6c87116a061b20df127f484627106c7f25089e9b1ecd8e3b16c776e48ebdaf7ce9e358abddb1ccb362486c6f07f820243b9589975cbe69756c6b2218aa1143c58e04f879e365850daa7ccd69348a9d2bdc156aa740bf2bd80bd2afc89e2af6597033a595b19cd621658e09b18cbce35c84ce32989a9b17c0ce0006c5b2508a3a9c36c531e2ac51b15ce721ea8f0d)) (q (ReplayFast.packedGroup 6 0x36697115bfc4aa0c356fb2ef8c015bbc46a73b56eb1498f355b6e4b695b56bb25a9d11384c3d6aad461718587a61eb8e125ae56d72eaad01384c75a1ed87ae38486165b58baa4ea96da9ba56d70af861718596d558fc61658f96d5598cbb2973563f384960f2ea93972c78a36ab24e1318587ae5d782be4e94acf12bad29185c7a61eb87b61d68ace4e5976e5bfa49a45290a218597522c4aa85185c75a2b387ae18593961ed976e1e996fe3849732362a72229088122058dc65d18d9258393a61af819a84a53971858e122b387a61eb87b61d6963e4e593aa5c0aa6e5cd53973628a424e596625baa4c65bb53974e4a4c64e556639a6a66d58fce9e3848ace1e987ae1ed963e5c097565cd8bb23578eb244b90a28df93a958fcace3a7861638487ae1d6a66e451a3b694096625eb8bb207b8eba1cb963d598d72e2f09662a819739185ce122b386161eb87b61d6972a5c5a49a451a50241c9725384c6161eba5725c9875a18587b61eba5725ca8ace92691469408bf25be971e2ecabde38456fb1d686161ed87ae95c972a2b3a49a45390ea2fc8d8a27d8a3e5c68d923b18e132808f552b3c6161eb824a2f097229748c09185c7ae1ed96fa5da87ae1ed96fa1858ace28797352b3c7ae1ed96fa4ea8bbe1e987ae1ed96fa5c08e563398a321858b0e297821203386be2b3974a28f8c0e301880a2b68e128f88f520a2a5b95bec6161e987ae1d6974e5bf96fa99b8e4e97296f15d3e59245290a239787a61eb974e5d9a7aa96b574f96486162ec96d95bccb0e39fcce639f56cb9bba605185c6161e987ae1ed96f25d5939a397a59245290a29a0974d185c7a61eb87b6362a7222ee89f620286165c0976a33993aa03386be3848f5207b96c9185c7a61eb875a3a886165bf97662c98ce61a9a61d185c75a18587a61eb96fa397a592452a58a4e887ae1e996fa1d696a1185e66e2c98e4e33986157a0cb0e8eb8a7d78bdaf2697c19a68d575b7249c1e10f9c695b8ed9e09a56db90ba5cd5b5c7a61eb87b65bd97625d6a7b64e756bb0af93855adcb12964a5caaa156af092a7a15a9d6a67a0823a69756a708c822e6cb567b0fca78e10156571e18e5e5a954b7339a61d4dfc89e2818d9293ba6a1416d6ae59e937ea1494b641696d60b0a5aa238505b5b6928a2c996ae59ea85252d937e96aa9fa98e88e259596e21b88ce641656af4df96ae0a894b55abd6ae5b596da395928a4df82125ad88e2aeb937eadf96d95add6ae5b596da4df8212347aa4d5abc2be4df56a7964914a96296a308485c6952567f0b188e1599e5324198d92285a9dd529c53616e51434509121415ce9a2ed8d5e28a893e364aa1e45081b241589754d9e81695a528b4a294a64d9558f56390e14a2d28a529966559ac6b22c4aabd599d16645ba5724da88e22f0aa064db85a2360937e357aa1e4e0937a527a63a4d786b23959e2e4dc86f21d1a126a98ad7216e54a74a2a4ad527c2ae4be528b52794a6347a57296a928a5ab96664daa7b65ac528b5298d1e2ce8bf22f0a5aaa818c0627d928a5b896da5ae8e4e24fad9a3a8960e9aa813a3d587aea3b528b2eda5aa3478d5e59a96de59d96b63a6aa1e397928a1e18186a84566b2eda5aa347966a4e0967e2cb8e561afa7a559acbb696a8bc239396624db966a2cba7a5598ce9a3578bb69b19146940a709529cb3a95c966252d94a22f0a72e2edaa0652c8d5e3c594a652ea6c63a6a46d598e5720a88bf24da83c64de549f4d996a20a8949e347a5aa5a9a7b65986dbb1f0aaf5b6dc2a24de566b59a86be4db6733966a8bd3f0cfc29cc6db3146acb51a1cc3e39d85e61a16daf0ac82be4be50af01790ad840c1f69b586a28406dab0a894adb69ed326ac6da301c8205b67c0822236d9b1e196796b3c7ae6b35b832159b818ebe3ae08f6d970a894b9953c75e9536d932f08c0db63c2a64de69479c8809108dc52aa51405708d80560366d8b234805e35996410c7c08e32a83760c765c32f1a5c1968c3ba9684f6340f8f620366d870f886fd80fc07680f6adb3f4aad9b60c0063616d7f22e80e9ad5eb566224a6339585ce2986b570ab954e0b1987e4b581eead552d709292d5ad5eb5661d97ae936912eae86b571f7ad7ead5987db5fc2c250868f331f88623e9cfa60bc66979a58269970c08697066cb5978b969b2661b3d08b01282c89e28289bd3b6cea23b54a132848d9e9aa8eda2d3a8f1671cb1e3938b5a2d2a6195a0cdda37b99c53fbcfee5a06d7b2eeaa05b5dcbbe28f899db5cc75a6b34a032f38a01b5bc9d23716d6b2f3abea26a6d671e2878e52355ab56a82be4cb6ccb1e395b658a82b21df948e96a95cd909c2e60b7867d42bcc6eb32400b32b8d2613e8009307e4ce91ea42630790ad8c5e3167b583766e263170ba838e6e25dff77f9e056eddbb68d488d28c55dff68f88d277f60cf83388d26b75a0b0179a09b58e2c682e84fa8086d5f1f181663c48b8e2e589f22be829db56cbb256568571b5a855) (ReplayFast.packedGroup 6 0x2eba6855c7c03a91d56cbb25862959ac6cab0c486701b88653b3cece96d8a090cec33a1a3563f2f38bca2264b9f31f8b9e0bc42370288235581c55a83d536731e9a89079c1e68ea52f37d883767b252eb17f9fd94afcbc6b1a52bb293a9ce295436b4ae92be7ca836a7ea52bf0d8835685c52bb80b9ff20e09ed54a1df6611e9c1d49ac2e23de91ea64d842600c815a24d51f72fb8b9a2bb829147cca3628a941547ac2e2005803e0458935471c3020bf8c2a005843113ac75291584ea4718116b2b91f247dacb60b8816618a9ace024851a47a883948ddb4669a85f26c9522f289ab4147fcc7aa4851f72fb824a8dd8bc22bb8b9947cc752471811610c84ea3deacb614691f620791f147dc83a96a86f547ccc4a30a85e60c080065cc51eb8dd8f1a2bf9ab9478c1be0699ca1471c4eaa3b450b751a3361219fb913ac75220186161eb87a6200880a10aacb6109a7d630a8c4a00580361789e7e924850a7b984ea7f5450b7b19f361429d65470c54ea4b51ab0899589425cc2e98f509336dad5d3b8c7c636d81663fbad5e3b89605414cbc6b264cf38caa336374a33927ec3c64a649bf41a914a4df49b33958212424471304c9d390e5c3960e29a751c2dd46061a18118ac62a47092d21c282aa46a470b18a92ee3a791c24b48cf22ea90524a7893e26c92f23578c323138d7631589be2f58046478a5aa1eda57a17891aa2b88b22a0b89fa4b090b6940909695a870a1c4a1d9414c62a26f9272478905278451c326f862a471862a26f8bc23138c563aba76e47051c734791c34a191e146fcd8eb15462b46f9ff618a51bf18a928626f51b73398cea47d506f0af91d9284e0a681584667bf462b26f8a6a18a8be22f08a12347906d284c9be18aa9d633c8c4e3158c4230c8e2e28491c2a6f8ce68d58f1636e91f2364a34d284d1ea2f08c0a95c8f16471905647c462b33c862a4768a0e2c791be47a462b26f803e00ca5aa48b862a1eda82ea3b91b602491fe284882947fcc5630c8e2e01185e20088752924acb25cc51b730c8c4234189be18a90521eda57a48b8046315a5aa17888460088032039810a29591ca60f91b68b6a31e87a870248387528a551b733a91fd414cc4e30c8d762808d7918acc4218a8c322fb922e3138dba315824a29a9fc2a0b8e2e2f3905118ad22ea0b89be96a804631585e23c6809296a8cf218a803e00ca8ee20e8a1316b817118ac75a58f862a2838a1246d462b48d862a4ba51b70af91b5284ce4e6718a1148bc9be00f80322b8a3de5c7a375467cae295e824a2fb8a6a2f29fc1414cc323108d063138f1a35da40926fd0524ae82ba46789be95c90520ae926a0ab915e46c918ea75922e1cd8bb6357919659a91754aec2c641452ab0ae919d49dd276955527f2cda4f149ec7362ec8b123a792b549dc682a88526b46a82ba414522b49ea35526fd05226f8f2e48a919e462a5a646c522ba6fa64e8d582c249e51fb3a78bd624f936526fcbe229a8bc248a89be41bc24a7f049bf48a905233c926a49f92f2478889e28191fa364914e41b814226f526b48a905233c926a47091f2a788d92452914e412906e43a92a949ac2ae414522b414926a462927e2cba9d64a092760a9aba2470912e98e90a2ad4922949ad26a41452b37f49d5a114a0f149ad26a48b82ba46c91aa45d87361689abe1ac875eaea526b008803203aa9be33c8c5600f8c3205ba9d638b926a0a991e20338ce66e9526b3158c3238ba9be45781426af9e21489e0ba854844a8b051bf2eaaac9461cb5ea30a9d9414ccf249a8bea4ac9186496884621292623a7a9d649290523378ce648f8b3a2488a464908d5ead650534969262a75924a2ec8e9e2cb8a164898eba46f913644b8b3a41490a2965923d489c73e49851bf2cb92b63918e5683482a2489822646f52b73aea502988526b49a92b3367925149accf2496926a3648ea29a8914a412914e41b90ea4aaab7248f52ab2858b26339889e5b24dcf08982992d5c7c23ea82262d54d9f0af918518accf2313803e310803218587ae0518d9e37381720d3862949cdeda784462b7729dd618a9d8920bc7b220b4bdba6d8bd9491c25e92c51fb1da91f948bc22600f8032a7e81728f751fb3a88d923b551cb211884e2f38999464c5c61d7a1ad33cd2b647e92be33c924646491ca4aea63a48b8dfb1d78df947ed1fa4ae51934648cf20a9924547ed19233c924647e92aa4ac912e42892724ad52b333c92461cd91fa4aa8bb26cd51fb211a9d24648cf247e924549cc6e252451fb0b092b133cd7264aa8c5630c973648b8e324ad8846a7692b22c792ba1cfac8a2ea913644b90c24288bd227d8cf247e86d646451fb4ada26a3a0a21a2088df684b4cf34ad884621286961ba8e8247e8cde33cac7249c573799392b61a98e56211a9da4aca84a4ae573379ea8ae17cad355c9d2ba1cf8e9e4ad8b12ad891915c8c3deb3f571f1eb81715c6cb862de8b015c5dc1e71a845673957131d897615c0d812))) (q (q (ReplayFast.packedGroup 6 0x86bc5de1768c4a00d8431812e9ae8125f63027a3e97d6c57a0718192b295ea315ea82611b846a7565e931a18829661cce6604562b28f8c0d580c0ce51c434319f8cce0d055ff39c82261a3a6ca5818299573c09a3dd8171569cce657d532f9988a4d3b7d48e522a47251f468716c86862058ede15e85aa569a2f64cb92f699887963458d1251c80f21b5a4754cbc75a0a8932e998813e1e5933a4008a32a2d9f621ea969556ae722081425b2f18bee096894a9bb8b9a35baaed3cdc1528e44edf1a18ede201a88d3b7c68618587b61e985b215e8a023b7962a0af93553b7d9863cd875a3658ea23978ede45390ea98296564d44e034378e01519c3c61e54f3758082be4cf43430d0834639cacbd1a1cf3620895a616a85b21a184ae124a4ca5198266b5a95b2b0581ee93295ce57f95aa7a495c21df85c687755c30ac95c157fcbf23c5a9da1e595fe0f19e93b44aa31573c07e90f8c26b05a4ca19f83468bda9da91f55b301f8fd230ba43d519cf361a188223de824a099807e93f468716c85aa5698f3656c879651986865738f167a455cf573a78e5675e9356a877e661d3320af95c1519d4663c595aa1e2948a583948156dca368d155b33cd882256985aa16c879656d868656b873e56c55b7569882216c95ae1cf948a0a895b556be2067dc95ae182a27a9349e9156dc73e4d455b357286a61719f5a881a1ae183a5125929ea156be2067dc85ee8704f37569875220c46873de82260a691aa1a18f35569c8269dba7229c2881a16a85b2a0f998638d95a61e398a258d55a74cb95ae56d95b256981f691c5467b599465661eb2e2dc99859e3c78656d55cf1e3877e573676f9c2882616a85b256a86f68bda546b328b963ea670b16ca70a9dba5aa8bd676f209880e9c88e368bf56975a5948d9d4e5f6982670b16c86f57d8d3320a894697cbcb8e3be89f10e4df620e183927cb5f63848837e7d866ff3c78c0d9bbcbc69c666ab2d394959a8dc367cca05a1149ca95a2cbb23a686e2393968aa88638f1d9875e53d51931a69191830c5ee7f6561fa59961e0af82a2544561f0aea96552fdb1e8e3477b52f961e1df878a53746df1b7877a7be8462709477b121845671c46df7479f9a114a0c11b6c77a1b786d99a6d71611884867bc46db1b686aa4f1668784ba10e17b9f399a0c2261eea6fd44ae9da44aa505531c54e02689d2531572b31d806621754c704581711dec77a4cd86de4d3477b1de95ba1af95d91dec6ae1b795c51dcc7721dd877a53147735ca877254e664f2748a4d98fcc720e39a89644c4521169911988c1020d7845269d66132fa8be637166072f1a5d5974cbce99265cb2f1a64996ec6562c065b732383d234265a732383d2341659775181a66e6658f32684b68d9657b2c198ae231e6122318b0a2c59449952d416b0393493aad35e5899379369cea63aaa55a36965271df94cd93ddb363f49f4d8d3e27e8d3a1d193bc2de0b885658d3c71682e5f537db85f27d45b932889b9295a5ab38d39ab1931ec762f464b328d96d5876c6a2876649f1a8a7bd91dc0ce6ce64671baabbd7a2c6d607d9e8990bcc8a321a565907c6a25f2640b2c78b0a62963af051858e769634f8d3a0158e5cb3262b637faff8d818d3c38e7b3633728fa649588cd5e5889fa1876c5c686a612b151acb5155cb822998b6a99ea48623f89a50d3ccce155834d137c4dea4f60f729b8a66a24430b0f68309834c07ab0d569f2e2969d630d8c2834a04d636c8ba03c4e3b3278e3929accb629a58c363081a663660d32998a72b685643234964129aca6e29a8c829d460c734c8dc1813cb8a2da82697fccc86b395fc32e28b6a09c5f3729b8a721795edb2b4aae97b2c4427415bf310e844a8d99bf17b1dec67b29c621179c957b2c48a118a04d7b1dcaa816845a8515e9baf8a9aa111a091772ebe28495c3770d846a11e84467c15c377049c3610f9c7d704c44a11b9c11645c46a11e9915600ddca6005e7b324ace5790cc2630a8dbd788ca66aa85dd700c803e05a584728a8a36611495f2579d328c089668c449d72f98ae62758b99257c95e8cd8962756495f257896a7515dcbad59885762c7caad987d56cdeac26cda0c67a65ba736f9a629495b37ab0a0c61809e416c9ccae9075abf8e587c969dcd2613e9a756aecd2613e810269de936927841908dc3b608d5a6b39aa4f55d6d75a69a9f1a1119ef169ac46a114a049682c13eaf2521b168858e48659c72348861587d4be587564301796415cec58e5ce4b9f01b8b9d60fc49e47151e307091e1604c06ea3c56271a996255dbc46ab3d47f729c87f55c7c03e5c7486731f88655dac4a2919576734ca56d5d5c4b2360575319085dd5d3c0c268256cb21396c95d2e58e18a4e1301d8e11254c4a6afc41230488951354c122354528f4a386293e0cb269654a7b2c28a792cacb2a3e05747352ab215cec146a9649ff27faa19022c3ee02257372c9ac45526cb2e5265733051aa5d1fdcaee1fd5727) (ReplayFast.packedGroup 6 0x5aacd6235796a9ad7d41aaa5930dad6e9da2638d8994bcc2e94b6b433538eadac8ce4e3a692b5a5ce9725416aeb7349f56114a081ab4dcd27d584868856acbb01a4b5ab0ce9aa77573f364973d91dc46a91d433b39d8339aafcd62359941d872c5ee72360b37e085ee8725f877e19d0a114a0b15f3c6d61a897cd9d6e75a44b6ab390f84cd161c79e1616aab2ef84b28cd55d303380ca5746aa33658d925c250471b5a3713b3c78e21d49bf411abb5237cce62c98a323938ece26f889e437904a06488dd39fcb2639f6a7b36e89d21586a6f339a14244ea14d84dc812205a1154a4c82684d51274a49125903c4868664a4b299a40e2928b01a97ca06437cce6437690fa4383fda96cb1298d6a57281ab69413c6b2413ab514dfca163399041266cce628ca3e6214899a356abd149dce561ac9275437cd9238190de419a5324df52772ec9275930cea293046c31f786c157fc7c257f46db1f786d9704c47a7046a4f2098f2d671cc6e671663f2c4a645016c05a98f572b25a97295dbcc725db571f009971da8fc5365186a1b014acd1a84e426b1b4f8328c8f8129ecba229e535b2f99359930c78693049b32cb89b15c4c76a5c469e3324ad818c5c0c28c569df2c5ab61a15c1f6a1569d3ab4a569a70c18669469b704eab85a6ce42ea2751878f29185a6bc7c618669ab5d094d20519555a68e15e0619df95cbe5763c44da7212884e5cb461b3698619a62c7624bf69673598d5e416693328cac5d405c5f24054d473ce8d45a4bce66434690b299ac0692e68f32798629a34cd6ea7064b792d8d79a2dc6c64c7567b01c9679380ca16364966638068af28f8e41a24c162af340bb2c08cd202e688f28f8dc5a1ecbbe13289aa2698a469216853059ac7d442c7ba442663798d8a81a12cd72a4c67c73598d6262067b32efa335038c0e20fe677710b80160c1673f39c87c2a6849371f190923de862a24d50931f190920598afe0a666cb129aacd977e04a854655b3cb8f0d8e2cc3e97750d336d862a9564fe39cf81752adc5c6434a7c63f88aba2ada389977cc4a37064c79cd815e01264bf059a3a561dca3226f904a2cb80ce977504322790413eac7c20898e722fa8a46597a6ca0a68b8a2e5a4be3ea8bfe2c0458733a858561cdcb66fa81a2751586f359905961aea7e29458430a893713b3cd923b35043163904121dca3221d57f32ea8e9e1cfa4c55e6cb722e3899d5cbc9f218a553f03c9b49504cd6e10884c5304c7920918ea2a1447a71e9986a30482b254f4c135048c121e9986a61b987296a96265e64c131e9986a0b097f11e9d72e1e9986e3c58c115cbe87a54f98765cb97f296aa88e504572f1f78f1e1e9c7a6a1297f1304d7f2a1e953e61ca63a37e97991e9d412a1e953e34798761e98c12303986e2ce8b76610a546339a7b25e647a7a1e953e1e9972e185a776059932d1e9e87a54f8d1e61d9412a2487a69dd6893a1e953e347987636584d2b5b94121e3a2fa1e9c7a6a23d6565e6687b0a89411a14c73e930684b0ae9411569d5a658b646f91ba84a7df848a70c684b1208486740646f7529fbe11fa2a96abc3626ab6123374a1213f0c65e3f0512b2ee8b3244ea42e44a479b3a6a46e1e6681730da67244a67d72cc99d2b019129275c0b22b98b9a275ad413e9cfa6219679f0d8a0019e5db667e3838e8ad669b1d3aa797ffc4626cf46c359a86c61b0934d5c5e69a82497161149f657c7e1a67f6837e6ee4a132849ffe1139f1d7ffdffe7de60c38309f1611bad51830c5eea0d5f4b830a2017c5dc1a7c5847a7d260c3830a2699e3e79e9e5676b5d6a68617b998d9cccb6e2dd8125812e04a82e8472722604b11184427445fff28484427ca5f1f829843e84f5f07aaa9f06ad7a1517c1e87a1109f3d7bac84a21389e218a5ecb7c79eca7ba844211d9f057badf321179ee97b2df1ea348482a8f5ec77b19ffe11984727105ec77449f8e11aa151798eab2533878e55d5e537b19e5279884467b25e63794a0ae11c9c7d794c47611e844a71b4e2b3168e6a01285d638a593b30f8e76a95459364e859124de6fa24d45938129f190bbc2ee1649f19695da5608b82326b45a57695823a7945c3770d9e619a8cb1e2f460971e494a981ec44679b605f11ea04579ae09679785f281e5c878179c8611ea0ed700dc02111846279a5c036fd844a70063678d98c2e3f4649710a842630aa4957a6e392b33a491772de9a772650f9cca56583fc43e11a9c897d4df3e818845272d5e7f34ca50d798e6a279884869da5e637058456718593ba6c9939663dc3e1119f0d64edef21129f65646d91a64e98d565bde7e7d49e45650c46e73185ee739593b64e846e65b85ee663593b65085ee64e591ba629e62646847a6435e6317b848665b5e3b78e9e6279985fe83f5e6318285ee7985e3b7c6a90a78e676f7109f3e1119f1164fc47a64f670b4a19f1991dc47a7d9639330a8c2e91884318d1c5c687861c30eba4810bfc0760bf41d70759b99)) (q (ReplayFast.packedGroup 6 0xa4f9b660fa8dd6976a2a5432c3ea976507f10e976540fdd1206ca151307e4ca8a44967246907d03bc0ee026a5a1198c65289f433f1988b01072e7320cfa2922598c96a5c8902a39a2a68ad81ca30790c9072c33e8a489663259d127e381ca10e8452910a0b9072c33e8a4a972a39a2b69cc89028a989668348bca01e8846072903e432cdf6854503f31c9d12018939e40f8f6a4819a8a0d8a0220b780a2967503f2898135259c33e8a4a7328b0a972240a8e69a7a2a519dc43a8f2433f9cca9720cf9d128548966246a2b60728bf219d49678549d1206ea2a50cfc33ea5c89668b08cd33268c1f12ba03d259c33ea5ca73222e9d122598c1e8a9891a8ad8cd23dcc43a9f04cd331d81ca2fc885e37480fead94c1f307843a118a03e82e8c2a90d818a77b4c1f31d885e375810203fa2c682e9dee258c492a0c433fa5c9d129cc81ca2fc833e85481ba8a9891a8ad86770618de2ad9433f744a732a5c8f728b09f8e0cf845288fa0b90cfdd129cca9723dca2c24e79f8e31f88ba0728bf221789628a9891a245a2b688fa0ba307a2c65d899a2669809a19d83520e28362887a0225ba85260cf865e334467734999a266982f23e5a4ce91e800a106a02213484fe0ed96eaa57a27e19d8cd1307d1a208d9dee80883623078f960bc485f01990ca2174f737e3806622e89665ca848640f8f7204d810203fa0ba77baa1606da2a5a85c91a531a2b6374a2c5a67c07e09969736d9a93f0699d11a2dc43aab1507f32d83de41f68b32dbabe99ccc1ca2fc8a5a28da2a59c9c43a360539f04080fe4e7a0b99a7cdea8ad666706ba2a5968c18277b4967259896a8a9a583240a291954db667e3a7960d78c82968a0218ffc62e999606b1b2a8b55c1d5025c197e961be8b24c2584b1a0a5515aeec1e099539fa469ded3b8c9d29c145c310e85c1353ea168ad42975aea291072c1ca092a6e20a546db353ad090a5c296612434f107a7310a5c1ca0a5a2a60d386da0ae91f11b6ca2a5fd42970d386da3b8939e059ad1a0928296625875ab0b82ba4f09452960a5914e7ed1a5df93e2595982d3b8c6da0d3824a3b882260a3939e468a2c6365982e0ae94513b8c7ce89f9712a56878e5c346db0d386da8a991f2a4f82ba5fd46db0928ee20d396325d8986e46886da5fd586f0d3824a3b896325d891a261b86db8b1939e1b685a28549896b0ba21e0f983b28adad62374a3fe8b058970ae944961bd77e609982a4f88e561af8b2ead88bb65ee576377b973f0609d114e7d70e0ae939d22fc8be365973d22fd89636697610d3d84a0d3a2a606d9d110d3e06a09288be96a986e0d3a27e139c78ea5c434f1858d968b189d277b828e088834e80884f6139a0ba854a812124880e9c9868561be69ea56a15289f880e61ba21da5cc7865bd695b5f1877e5d8584b294a2a628a9849a4fca2a8a968b3b069401580d6024c280d24bd560303296011bec6fa04fa9591bed50a05194c11b6c6da1bea21d9d9ec221e565bf4f583c64f9645b4e483c64e858b71149d1161bd4521a897c5579c23680854cf51298b659597bd519cd3e904a53610d4e873ce8b99391c57a91648370ab97f5072c1ca3a1946620dab6a44b913242890ea55c986e57995424c68a2a8a98a52a078b2e39194ce163a152916ce0a6e9ccea1a14e4720b85aa9d98db61a5a152391a5be8b154673a181ca20d9465579cd825aaa2c1519d4660f1a81d519c2a250548379c8a6629cb8ade20da2c2360ab36a6795e68cc8c9a51955e7360ab368cc95e5612ca526198a168a956bb5aea2c13a1d61e9c88e860aba66257c82ba4c79316287930957cc2ba4c34e87587a72257ca662a3a8e8557cd1529c8a662a3aa2920f19849454c2a24f54e87a5ca29123ccbb63af47775418d5e54641cb07287768548bc29988c0e23cab368ad8de28b1a64e0669ded23ce6628b08e868b0a15237b8dda8ada2c632d8d0232384cd1ddc1ca454a7222f0a662a3a8c0e983a2922b78ae223ca2c2360aa76ac5a23eacd843a1dd9d127e3a0ba04094660d485a60bc87d66e98f9689fa2c691e84fea4f54678ad80f2345a79651948f32f0a60e2b88ade9c8a662a3aa2923038e865ae877760088f216987d689f8792541877653248f366899a623c95e7579a2b5454c1ca20da2c2454a152360a7228cca662a3aab3603ca2b66d98d16579aa160e683c657c5153360a7228ccab161a1a662acd80f29e5483720d8e873a1905aaaf8d663e4c2a25524e873578d624da82a252848379c8a332998a8ea344a2928ad96ba57941cb58781caa2c8e86854883620fa45a1e8a86e9649146454a5023e4ab6a0668285adad57295a9541916c7da1ba859e8bd4e87a9d8d8216aab167989ba689fa2c63658e85072d61e8b081ca5aa5463904a459072e8b2072a15216a9e6289f8e86365a2c674481b6060a2a65189ded9c9e21e7e3a7260e182366d941cb072819a376a2a6ad9ddee468a2c561bcd5e55056ab5aa986e61e6b6335797f5) (ReplayFast.packedGroup 6 0x27ac9ea2b68b6e301674b03280d250067339cc9d6d97acbb22c4a5e99ccc17e70b5d9376481c27835d93065817e74f5b536d49c760659bc56d4c17e06b9d95197db529cc433f197833d75add921149d696a0da8268059c701799c5958e74a06da5615cacdb618a82e25ca678b2fa8efa5d167773268d75078c1e2176674b73f81a66d567338a59b56234a2816a0dad61149a819c0dc527409a025909cf97dfe0aa1149f7d9b3c07690f669f1119cfd999cbcead1484b212884ea3c661b009a789644d8c264498e9968df7e740845282a5cf77dca09e1149cf5307c072307659f1e3982d02fcafe02f5e2f21a8179072de2e072818e769658322e8a5943ec09e43e5ab36ac9bd20639a018e9cd523719a62a0ca3a5958c1c268065532dca6cd946cb769c064eb16a85ae5ae648f6b5a45f6d7a4531189a01910cbce90dea3637263a733289e58b1d03e946628728c9845834e0d2b69a001834e0d20d7ad327d560d36a0835a6cb5e9f2f3abd55d8d7627a7a2120d69f7d6d4e0d28a188d66d462b7040885d834c8ca2339b597a7de9e5d8602359a86c21b393e5805c18e06780017a7c3720d89f556acc1820699a355d9d7666ac5def38c9f4d6d9de2238f5a5f1219cf5669ecee3c057675d983620dd9a81668da0a53557677df9b5a0d7a0155d8e0167b3838a800573f8a69f7a1219cfd5cac54a186571fa5987a5581e71678855e728e8d0110ac43a10a532f4cbad91573d71e10d539f8f2ad69435c54a5d1503f2fba6193f3cf428f7429f3d0829d3f2de2238d4f6f386ab411a2d0ee1a24d0fa2b8adaa194d0b02189a9334c116198c16e19890d5307e47e0394b631efaaf52b3e67a23f90f5293c1aa74149630938205224e66203c466302a816d002e47a00242379c58f01072c1be69740ef22e8a4d01bc8ba224405b22e8d0d003d03e003805a334a971016c05a40f800e0729f8e01b835203b9b6608da0220d8a9ee8ad44f7114976503bdf8e34c80c20d7a796954a02232da51e8e9a74901bdf8e003805a40f81ca255806e6d980ee82e9d1201884525d98f6a4819a8a0bc8c728a4a2b60fa890e95840ef003805a03b903d04dc45203ed7669f782f103bc49a147aacd01bc06e8a981ae744406f0309f8e00381ca255898e8a49d1231f806e82e84525d9a7dea48406f0039d1240fa91a1989ded003e2c2003a2b604d805a40f80fa6d98236808806e01d8ace0d481ca8b09d1225583462589dee82e80fe13d8462a5a8fca3dba452019a58203b4acf01b903e016a2c2003a2b674480fa6d982368088caa04d823680883ce0d19dee258a0ba259cd221188fcd258c49214785b50d1c53627495cd03ee2c2003a2b603e813737aa2a503ec1368089d1203e903e01681ca8b0800e8ad9d12014806e25599a26698536a8fad6e258a0ba9148f6a3d190360b390ae13ca29289f897e262828a3be8b9904dd03e0169d1201b83a258180fb05f9ded01bc00e8ad805a40f9f8e01ba7960d895e501bc1ca40f805a8b09d120188486255ab9e3e88f6e5d9813682e80fa1478dc9003e2c2016903e0728cb6744806e003a5b6259903e0168352323939e82e8cb696d88ba0728956014a4523da90365ca8c1d003c06e0d481ca40f9d128b089567e38486003a0ba13281025d98f6691ea96a13485b5003c346808806e7e3835e6d981ca40f805a74480628b084860d48cb6255851e8f48ace77ba3a602580fe34281363228f6a003a2912b3c51e8f48942698809a3b8811616f816a2d889a501bc1ca40f805a7448cb68b0806e7e38c8e0f4a5b64e7a0ba2b389676d9896624389a12b3c1ca25580522b38f6a914539f124851e352a7752b3c8ba40d972a06ba29223fa2a501bc1ca40f805a7448cb68b089561218062ae78fa23db976604da0ba03f851e8f49dee274a5ca8a989a206ba8fe6d9400f01b800d0d1c05a32d903e14a83ba0d180263418c8e37284ca16d405b40f81ca25597620168cd26d98ace8ad939e8089d1205f9deea46ad62590a292263a6654e7d03e5d8805a3349b6612b83a2744817e77b852616d4acf40f97622b3805b5d8903e7e3805a5cf9deea46a84d433c11e9e8466305f9b65016df8e07289567a7a2b631c90ce82e805a808836274484ff5d9a7dea45405b5d8805a6d9a2c6349a43640f81ca25583b64ca838a8879d124e797663d9a47a140841a77b84d213f8662a57405b0728956016a0d23e850cf7e39e9e8ad8c725d8a2c640fa91a77b90ce8088362a4e8fae3e6a91674450cf433903d7a7df8e5d8a2c640f81ca2559e9e82e8d26910ad62744939e9239765910d03e8b181ca255a51e77b85023f2a0d33dba0d17a7d7627e3a43634fa56d003d0360b28842219800e29d81ce07cada27a764375d8a2c640f81ca255843a1269d1282e939e34997663da8f66481a47a1068502b5884fe77ba27e947a2b631ca9160d4838a93aa21d88fc48674457638b1a2c25d88dd28ad60d37449767018a45d5d8d03e8b1a2c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c8d5e5dd85c63afdb160699cb926fc0f605e840698e86f21d5a75a2cca82e581a5e5044eb1660640f705e863aa8e840618e817a26f86f21bf87562f0872e2d28fc203d85a60a89516541877653094de5ccaa0654240f739c8bc22f8964e3af8a662cc9152a8180f605d8cd219881120c990a9454cd8a593a7d644aa64e6c24fc395c872e18e817a1018b4a26f86fe1d58fc2aaa85a60a89516540950a4df94c13f0e5721bc8e722f08be25938ebe2998b32a108fc21988cd205d825242ac11a1ef8b9a3b985653afc2a2ac5950d2d2cbc22fc93e696f930695c93d228c8ce63a090fe4409066940a5ce3ad8b4a356a3369a293d926fc17a18e8bf226f98324fa8ebe9ed49bf05e863a26f932a42a9152a1c49bf18e817a1d589be3afe57205e863a1d5932a3af90aaaaa8176169853634495d26cf9b3a3749b4126fcbf24f9a5be95c932a3af93d2aaa81764f685a626f9335726ea66a3c4e033588e01593dc9ab4f964d726c1be06681b26795b0b726ad466c28dd2b4e5c9b06f81b2a498dee6855b8f1e4878e530584b5fe984a5414ea33a888dd6bdc596b5152df30a92dd5c0eaa25c056ef2f08be2941ab5a097a909578d6ee06c81be681546f578946d5e2d78a681818268e578b069818e6f556ef72681a66bd5173ab0950d1e6cbb61e64ebf45c8ebd4caea1606c81be67f526b3a8ac3945cc1a60639bcd454cd5e454877544ed46e0a89335403d1525414ebf67f818268c42ef0bba96e5e24ab73588bb2b19ab8a3af4593299aac913bc1b267f440705e8f1d0bbc7922ad417b20288222078f161d48bc2a6da9d6461817a0bba3760888406941820249a975a4a2932a22e8d1213b4407a3b824a99c95be929aa5204691f50bbc752a6d817a4618a662f08be210182ee403800656fa36e52f8592b65500f6d1a12e7da837e5a542ef4e082ee4d544071d4a9b6461817a101872e393913a2cb96ee52691725e5910200185526e38d8e940a36e895900e84856ef41682ee561c2a252251732cb8e4e526a12e5e5a2c6440513b1d4a9b6461817a1018a662f08be2a28800656fa36e52f8592416928a4be8e9a56144075bb917105ed1863628b322998bc22f8817a44e84055bbc2a252c82ee5215173266917144ee42ea768e3200195be44ea52e52f88ba7729289524c72e52491023f9a5ae07d96ee18765af1e49321825e5ae825624f4e0940a3588ce6896ac02893499b266931da74c2a251569b738da8a36d181be84b675b38da5e76d181a673b65af9d6abc58b1e502403575728c8ce60338f5296b55871e48b2652d54df540a9d2541417b10183f223f8cc205e51934df938945ce11a06f9b31381c0ce54c4ab71e194dd266c792516497f2ec89991f7e56a1d7a5e518ece060928bc218e87de1cb8f1e597acf25d5a57209a81ee25f82ba45c91922ec8ab5464cdfa50f51734f193beb5393b125fce0609287de3c7965e2f087565d5826a944958618aa5721bc8be23628202581a9da25f9e223ba82ba46493c645c93ba4ec89364df9385581cd8a0928bc209aa5722f8a6721c7a2c635c898258162c70928bc209a820224d8b322998be29bba5523d08fce275a3763bca2c55d5c63aa288e361f78e063c7824a597acf21d586f22f0a67694482ba96e863a35785a2a1c975612da685a28c7de18e8e063c7824a597acf21bc8bc22f88b32a4282ba96e8d5ea1cdb3e0699ce596ed41a37e93b546bd30e81a931e8fbaa69381d1ae2afc63a1f78f1e2f0872e95c82ba16882ae81a931e8fb930a37e8e82aea8b2628c9302440910e1d68e72940a3f643a8eb63818d5a363a3363c493122afa55146bc63a1f7872e0ae85a21d582ae9f095f281a8d5e95aac0e37eaa6244c92f646b875a1d890ea4bfa60a169832636385661278a2aa1c9621561c94228fa842a7fa6fe3b99ed93b1cd922858ec523ccd5e23c51af0ab82ba4c050832ec908118ec2ba18e9455409c65a96e4ac72cba8a11c4ca2a359871118ec7de3c791ae1cb82ba2fca1ba082e63a4f28e5650786ca2f085a2561875e1ff902a407902641d8ff63a4863a501820a2b1aa068f7a9b650c61bb50783c64c851afada8bbe86e8b32a48824a95c8d8aa10826a27d82020ae91ae501943224d8ce641093a586ec7deada86ca2efa922092a63a09a86f294482ba38d958686e6b6b1f78f1dad9cea252d6b635faab92936ab4744b8e9ea3c67b7b049519411e8661d696169ed9045acdc75aa19584b0f19151411d04697a9779420ce9a420559b3a68e4e6129599ac5ce9ea776acf5028a1e5116a176bb81a672459771b28e4e65da5ea1e954ef501944253b941da5cc2ba4c5696b2ed87a598dcb122eca635a59c1a206e99e5a57c1ae6f26867393a86699b65bf96f93057ffd9fe7ff9ad1a4feba251169230aeaa01a45cbc28dd8ae230168f32ec8eb9a2bd5160a893e594acbc294a8c05a19d14a4289499a13c2ba0ab92f59f0c2ba0ab931d27ac9ea27b67976909a260d89a21) (ReplayFast.packedGroup 6 0x3018902a17981ea6981ee25d4abf03d8ab2082868e5714ab32f0a57239449770848b2e08f8c66aa1420b082a7c22fc820a2af82ba5248bc21cb86ca0ab95f246b8a2a2ed8d5e95aaa0644891364c49066418893e25d8182ae18ab22b0a7a5524e1ba5154abf0828abd1f7cb3244187dd4add10633587df3af80e9082cfc22f080f639488ba2cea57230189021a38bc21d5843a98eacf21bc80f62f8872e16882ba082a5ba4ad87de4f152b735785a20929fa2b03912e44caa623fa90ea1d6a60a3de82923638afe3c48e9609a81ee01ca6f21878206604a90a88c420b08294553dfc1f69b58f7ea155153107894d450e97a15b50ab4beaac252a509bab095613f0c68e3c74ebf02780a68fa4e530928e5200ca695394c24a9a5a61a004802e0268fcd2adcb2e393a6aaa1541fb07e95051a3c7523c5881e208880a2ad868e62f905a51786d616582a2560a5aa8dd97d2078a75d2d6d382ac596cd1a3c7522f08f16207882203d8be22d68e522ad87523c5881e208880a03d80c21cb8e363af8d621a3897aac1468f38d868e1b5859684b468f95c8e361a3a24d3afd28a28c928a5b3a6e6ad14e532ad87522f08f16207882203d8be21cb8e9e516a9de62a8b5b2cc91863f0a7622d64e0701ca86134ace064de4ab71d48f16207882220280f62fc872e34a905a3948ab625e8fc238d8ebe96aa916426891aa2590171b590a93afe1baa0086d6673949284b4ab72f08be295c909a2ad9152a004ab795c909a29d8ab638dabb27a24ab72c48a7695c868e2ad4e5351596565f2a5aa9fe4d2b1d48f16207882220280f61cb8d2a3af901622ea5724a2897a3588fc239450172f08be242691523968e3640585965cc93161b5a12d405d28a9c794a93afca7697a8e364058d821b5868d34ac80a208881e3c5875203d872e450897a3af8fc250f8d2a595a5aa5ec4fc32f08be22998b3236291862d688ba240928aa76800656f94be70d4d2b5b19562358879234a4ebf3a68f1629d8fc296aa9de3af51432f08f162f8a5724268fc245091532cc91862d6514372e943d426cbc2092a376027a6953f0ca76ab08fc1405ce9a2c48bb2a3cab224488ce694c928a9a98d62378a195394ce36ac14d2b165a1552d6d10629980f203a968e027a9b12add40696bab6526dcbb23a68b12a3cab224488ce694ca6aeaa5952522de5722ef8b324afa5062d7a396a1080ea15488b63859f61227c6d65fe463b6088e9a18e485b2ed8a7e5c9a4da2d6a80918ed8221e9885a60141fb5409516287950d03dcab603d863a07e889e98e89bd07ec1fa18e8ab603d8bf2405a5bd236e7b660c489f2ad8f1d216cd9245088f107ecab603d863a1cb91523c789be98e86d6043d66a95c86964fa93d245e91824c18a323398b260918bde03193de2cca8424f6937e22781424e289b61efabbe44788da087a3aaa5240c73a78b263398a322978bb2598abee8f992b6448912e07e85f207c885a3948e4a401909a9b9872a0318d2a0438c21571c2a254651532ad80f618e8f1e26f93e698e90170a88179381e9de5b14ab71d48f16208880a03d96ee25e8ab63814fff4c983c65084ab71b58bf22ad8ffe42a961686e4fff22e9b424a24ab72ad8bf25858ffeaaf9af53ffec264be4ab72f0872e4548ab5381d6ee25e87522088e0622e928a9f19af5381c0f620288223c587525bb897a3ff8e065f39616a014e0703d880a2088f161d496ee25e8ffe57196169fe82a25518d5e52c8e061659b053ffcbc23ff9792a8190156d0cd626bd4fff585941a5158ffe2668d5e85557932f091523af56ef1d48f16208880a03d9b421b5880a5e4961603d88223c587526d0a7fa03d880a2088f161d49b421cb86965e496161b39f6a4618b3295c82a252c8e065bb94857dace9e72ea9de62a5cbbab0a7e55e4c0f620288223c587526d086d603d880a2088f161d49b4295c97ce571e41e1a5872e72e86a21b38b32461979259d95c603396ef1658d6286796ee6c15cbb1a8aac25ec5b4395c872e1a38b32a1096065858e026d08ea351794063a894316d0ce024618b321a586d26c293824d58596358a19e5bba1956c2ce9a5cc930a23793115ccce4eaa59146452a502428abc639f9289380d45a4de945650b899a3ff8e01581d01642a86a64f393b24ee95d33a688dd405d45a4de94564f1942e3ff8786380468f95c8bc21a58ab65858fc2396855a1a3945e501a71e4c8468f39690164c594469c793f9156cbe2a10a9fe2b48ada2b78ae2ac0a3e21a38d46333855a36f50172ec8e5a537ab22405a3ed537d38250d940a5988596358ab8aa9550172eca4721e482464054fc338d899a3ffa1592adcebe3f090aa2ad86a628c93b142ac6a64f24fc31a993bd2adc6a64f3935e4ec8ce62ad4ebf38d945a4f18ffe1e1a15926fec928dc440796493ad05ec6d654540f703d840698e817a18e89be5e186f217192d69448ebd26fc0f6101a63a092817a2f0863a2f886f29d68b3226fa90a4b5a512)) (q (ReplayFast.packedGroup 6 0x2f0a6621d481f6303985e4168a7e27d885604c9086417a7c625c420b0a1827e03d8bf208294462f0a6620f1985638d956a0338e526ee420b0a1827e04480f61cb868e1d4820a2d6468f517a662a1786d607d98622b280ce7a04287393827e04480f62fc872e1a3a72e0f18ae20a188f2448912e94c90a299b875a8dd949a4c5428703da72e2b887524168286a00468f09f8bf20f1827e2eb8e4e04480f61cb868e3a6a5eaa968eba448913694c908a99bab921d6a6629cb8ae208ca3764c2468f03da72e1d48ae24168286a1793210a1e5aa8dd90161d6861615fa119082c0c603d8132082427f031828609f82a2508427f0a180c61cb827e1a38e9a3198eba44882a294cab5d1a3c2a2507428703187a60448286553988a508a5aa84097a90a1c0c61e9811203d872e0a18bc29cb8c0e2b48ae21a3930eab095491a3e5aa8dda3de1d6935a3a58e4e3b49146452a502962a8f250796a25e9428703180f64cb420b35a9d627569e4a94e411303da72204480c608297fa60680f699897e221593e60338bc20a895160928e525b89b85082c11203d820a99893d2ae080c628793d5082c0f69c8811208280f61cba6620a1983aad898210a1c1120a8872e0a1981e411950d0a1ce4e044a85e082c0c603d8bf26008e4e612a72e0928ae22cc82921e9875a926914a428889ea88411304482ba03180f69f0941a2f0a72e0928b322ce96e238d943e50088568c641130ae8bc203180f69c88c0a044aacead5411303d8bc29c88c0a39680c61cb99762f080f69c88c0a03186ca5178e4e53b40c72ef80f60448c0e28f89f69cb8ae22b7a7221d4a39a1cb868e347820a25d80c650f940250b931e4de8bb20508e9e3588ec24488f8e419828628291be4f140c734780f69c88e361cb897e2f789b64dc928a458916a3398e9e09180c526dc596af1a1a644c880643aac7a3c3497f8fb92fab19ab8aaf1497734794064c89432515905a05090024f2ac563638a0a41a90764128fde97ca9564d4a4664e9420b34780f69c88e369cb87521cb820a0a8897655894b23a78bb29b58d62a0349771b5a26aa5180f25809bb9082cd1e2c180f69c8a7fa0a8955a55995361b581f603382091a3cbbe03d81123038a3e9cb8ae29c887528e6868e25d8e023a89b0a537944525dc75296a824a0a496061d68616163a1191a3cbbe03d81123038a3e9cb8b069c887528e682a21a3872e25d957e426957925dc72e25d897eac5956925fc72e26d90aa1b5a096165a11925dd55a560987654d468f03d81129cb8ae296a824a2ac8292b458806185858e6c4823a84c411304489761a3930603da39a4f48bde4f98ce645e91821cb93ea0918e9e18e93de031c0c6726468f1a380f68e6811225d93d24f9ad929cb824a28f8ae20a493da1f191911a3c97604493e64fb80f68e693d24fa8e9a237868e4f64977044897625fa7c203da39a044897625f8a86339aa020ab897e2ad863a4c54ab73a7872e81a9c9925fc0f68e6ad929cb824a3ea8a3e2b88b062cc82928f7897e1d687c604e85a21cb8ab64ee904e50b4ab7168872e2ad93a23668a0a41d902ab3c87fd2adcce64df93a64e69386395927925fd40650093b249d93f925dc5a204480f68e6872e25d8ab62a182ae2ef931e4c8931228f894243d897e4c54ab716880f68e68a162a182ae4c990de4c74a870ab930925dc1122ef80f61cbad929cb824a28f8ae22cc82921d6897650b943250dad5a50949771cb875a09285a225d87fe09a86ca07b9456516908250f49771d6901e4089666940a93e51748db1ef8619044c2ba04488da0338a3218e82a2545950e05e8ce607d8f523a0491ba0f89be89a48db03da39aa90411303da72e2cc8ab204480ce38d9bb9044c0f69cb8b32b648a3e0aea39a1cb97e25f597da04497ea3ea97721af8e565f988b72ecaa221a08a851a3cbbe03d9629061c18606e9e150bbe9f20bb463b03da721082cce62ca8f522b28e89044c6d63648ab5043ca326e640f704381120828bc21a380f62fc8fc24faa5be45f93d60928e52a8193da5ce938a4d88935043c1121a3820a3f080f618e8ab24fa93e61cb8f324eb810e2d2463b2ac9305044c2a222d88da082868e03d80c21cb81122cc8fc218e817a54595061dda56a2cb8bb644d912e5ee8c1a3a48aca540823e07b8d8a240a9a518ecbc22cc80f64418a7622d88da082868e0308be2092a63a3948d8aa4289be1bc875622eaa064b58902246843a07ba9da99c80061548936370863a357a232895ac4216f9f660d4981118ec9be5fe89765dd411322d88da082868e03d80c21cb863a044817a5458abe543411331980c298e89be0448b2e2af98fe5de463b23688b60828bc21a380f61cb8ac2394a6fea8189f6ac58639319cbb2a5a4ac345c951d22dc2a203d8ab2236820a1a380c2545817a2af950e95c950228c8ce63a08f5207b88b52afcb2e2ec8f7d236c20a1a38abe5ff8bc203d80c22fc98323c788da98e8e525e18b3a1af8e56) (ReplayFast.packedGroup 6 0x8fa81d18de7ca1cf989a6e487a50c6d5720f1987908fc2160c686361a086ea561831a08fa722209acfa08586361a08b2e1ba869603282a25608cea1679ac6556ad7a997423f085831a18d86821ba9586085831a18d86822cb869603282a255981f6ae69102444a3b63068ac608f954a2b2a5725d595351a0c6ea4d4859e33a8bf286ea57250180f234480d245e463718d8b2e0c682161ba87521a586f6b3ea72236288261a082a25238e4e5e5a7a63648bb651e8a3e51d46f718d82161ba86f60a8a7ca51f46f70858e361d486ea1cf8682209a2c918dc31a08586ea1d4869618d92f63a7873e1a08cea2099c9a9c8931518dc31a2fc82161ba87520f18636b3ea72220488261a0933e1bd93551a0ccea16786811bde5721e480f257846831cf8f9d18dc31a0858e363a78bf20f186ea1a586364d1933e1cfa572a7d9c9918dc752167873e8b2861f209a14d0c6c61e0c68635187c4da0c6c31a085861e1a587521ba86822cb8bca0a894821cf8cea032a746b0391024439112550a5028fd8c1a9e882663ad8b9207b8d5a269823eb5a89f658e886a54b4683b2289da8bd461f0c68bca08586ea18887521a58682426931a1cfa4de95290fe440a5323f9a5020998272aa58eb607b8b965148d5a187ab2ab5aa51a0ba882641246831a582161baac8a1a0a2f50c6c31a18fc4da18dc2be40a44db405944d0c6c2161ba831a0af82a22af94810c6c6ea0c68e9e1888696426943a33a8ff10c6cbaa973912eae9a2f5085c216a218216a0f831a136a7fab3e8636595957d18de7222048bca1d4863639844dbb3e94564c78c12516431ba078217a0f8696085831ab3e84da2cb82a253e94fe393a7a65e58bb63638d92539a9fe53a44db2fc93024f383c6aa593b6452a5723a493b10c6c2160c6aa9253c431b3f78217a0f8bca1d4831ab3e821608482a218d84da41e9581136c212b3e8b32395869652691023f9a502171873e41ea7be973a1ce07b822e2ed84da6c692b65534217a0facfa1a582164c88aba4c94217a0facfa0858f329b0431b395869610e91920848b2e46b91be55c91ce4758e9e1bd83529e985c61cfaa862d08b522d1872243f910226c877e3fd90062988fe6940863e1ca86123ad8cb2348831a31e8f4d46fc2a246451af0af919343191830ac96264c8517b6ea88266c051732f0a572998aa065518f16555aa1e55f516b0a894f9458c2b2a16463794486361764ff31cf9c9922dc8b655c8ff262748b7395873e3cc88b6557510744182b255e51070aca4b25585067437906628d95ca5ed8ba2400506741995c251a50df5898e560ac956628d8ba2a0a50c7513931a4f08f3251250ab42a94f21e296f542ac782949509b4d286ea4f0508307ba49d41de1e21c3a0c941aeade1774abb1e1907a2aea6453e7e14e3e7a141419ec8a1a0c68293750632e48b76267505f393a7e13ffcffe516504f8579b7a06a9d25412c98e1334a832c58a812afd56e55c955e0328abd411d44a4c683c650550435ef83c65e7502b0a89571408e76652050170ac9321403c2b24c950032c78cea2f49b7e3a04ffb3938e9aa91aa213f7c2b2a1b479b515941a35787993f0ddd65d2433b0ceacb93eaccea1aea251373cdce8874f93167858e5684f8f8b987068384f7f374a1793d4e4122e64ec3299a6053a8ca0e28b93f53a5c32e150972d2afc6d62af4e8b152a78938ac3528084b5b11e8b5926fecf226f4acf2b3a489380c22ab0a4dcf202a13535ac0f63cb4d4703d964534acb62b374c0f03d8265302c57a8304bdf2eea7d5096ca6609640c7031a8792d6dbf27044b4b7cd8d452caca324104af33158e29275caf22754ac3a31998d2adc7329534ab30d79b252a1c16618aa6f929fe8ca8c38e79282d46612e49b70a9954125fed1a60249777a8a8269039cb525cdf5283fa76d246c76a6e348f372284867c448db358a9c9185c8da1858629227cbce9758f491a3c7c2373463b03d961d13acbaa56da929082cbb647e41fb34cace1044d0c613a40f704480c603d872e07e8752b3e8e36360820a416a35e35787a6ac59369082c1fa1d480c63608112b3e820a04c863a35a8e36755463b082813203d81fa04480c6998ad9227dacfa347863a0a8aabe5018ffa510463b55995363598ff9082c0c603d81fa0448d1e9cb8adeb64820a27dacfa38d89b5185cdb62d841fb18e861607ea8ae185a7c207ec6160318bf21a3889e40383c607e489f031a9220ab82ba46b468f03da661185cbc203d811258ca66239486f2185a3729d6461704480f658c86f238d891a38d80f61b2a26915fe9c268742876e19a1e25a9bb109fc3626b2420b3e4941d044c0f69c8827e0828112031872e1d48e9e0a18d2a04c861650f857e9f9461704c8d6a03d8bc230389f6998889e15f82a23fe953115fc0f69cb8ae29988bc296a8e528dda83e201861615f868d227cffa500468fa85823a67e428750687a684097a296aa88909fc20a04480c662080f651598a6))) (q (q (ReplayFast.packedGroup 5 0x1bdc2161d4acfa3c5a66215fa332224a8ea3448faa9d287291aec2f603187521bd87b518dc21626687daa2e85b21a180f21ae86351edd45a3cc9325031c7529e88b962e48b8a2f08216b3e882e3c58d46266ad929cb8a3e2b78f023a280c612ba0c61548ac51dfc216266a8ba23086851c8c212b4746f79e882421cfa4c11adc2167a4469f0d486b6032953d15fc2161a1883d064eb8e15f819206a9be9160e0126b283867b942f71d482f62f2a53ea0782f62f2875294f85811a0c216af64583160a86e16090c61a095721af8752085873e886964a876468316082a243145830afa8de0af91810bdc75208582f61a785aa16c8f1a20c875a1f68a021a0858238da8da89a469f0bd87520858f1a20f468332c94cd160c77e160873e1a0aac259597b11a0d43e1bd9419160d8861bd98a90bdc75208582f616a86861a088321ed869e1d482161a088321ed85811a0c2f61d4826638d821620586823de820601f8ac51a0c2f620585b21d48266307868616a821616090aa2d1863773581a66cc45830bd868616c8682a0742f71d4821620a87b21ed858218da7a2099824e91f82060bd967918dc8c61c8904639788b618d98b11c8c72244145831d4821620a883e3ba87b22fa9fc21608bce2e8826601f8a0a1334e5f41094f132cce3632c97c262796b662e4cb3a088c661cfa5ce88691221a9a53299a97c51dfc77e90298be5f29882397aa8d22dc6a622d47231c8877e4e547231c882b253e47231a990dd1a7cb4642a8e36b4ba2291a0c6d2419458338d882a1ed85824088b46167a12d160c5821a0877e1a795ca28d86d2400469f20a87b60ac948a1ae9065160c5821a0c82a1ed9105160c82a1ed8e36160872284b82b21a79469160c82a1ed8e360ac8682160ad052e8cbce9e8aa369118b9210d8d3eb18aab11a7c6d21a794f52d1c6d21a797bd2d0d58254d94d621d95792b2d46210d4ac77d3a5126cd482f0858f1620b4abb5d798ba3c68cea365a2529aca265139c4e6a564a630d69a9d289dfc689483866ea49db365a78297da6b926ccbbe301499b03d882a20f8f161f6477f2e98ba21e9472b506943e5008cee6e04723167858e56746f728996d51a0d486520962651a461f5959581085c752085a5aa423a83d08fce36628421708fa7fe08f82161ba87961a0823e085875218786f61cfa72220986ea0a880ca167917203c9af11bde7ca9f9461f167873e187acfa9c8899a2049291187c73e38d861e6284683) (ReplayFast.packedGroup 3 0x3c582a218740c7030945603093225a180c20bd8bf252480c20bd80c6517469f0329b3a084c2a234540c30bd86a618d8f1608486a61d480c2099875207b8b2e1af8e56526a646444875a30687221ad40c31a98e560bd86363c580c252682a2440954e940907118dc752085a6621a740c31d4a5721ae8f160308213595a805030c75295c86ba3c5826607b821208586be2cb86f618d85aa20a932a1d680c2455a6e91bdc75209981ee1af8e5695c86ba3c582a25d595391aec2161a7c69e15f46a70bd86ba1bd8bf23ff86a61e6931d1a9c6ba0bd8bf21bd8ffeaa681ee1a9a7d9)) (q (ReplayFast.packedGroup 2 0x3a6a7a2093a5722f0aa3645d93b201288dea2493b91aec2161f6899a1ad85b233a8d12a2e9d1a06981826dc990277d46a70bd80c24f386371d4acfa3c593c6998857e8cc88924ec8cea344a7e9030c2f62f0875294f80c1187d3fa21d9399031d4224ea973a50d40c303180c20bd8636) (ReplayFast.packedGroup 1 0x18dc0c24f280c24f182f60308bf218d93020f193b518dc2f603086361d48bc2a8da57209981ee1a9a4721ae86f608093bd1bdc75216aa2ee)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,125675),(2,7017952859361398823),(3,67205180),(21,4758338403678032390),(22,16042568011849),(27,15695472822345),(34,4204722223965350021),(36,28504847017),(45,2051487104196962504871),(46,2272956331814239162006),(47,16996028190855),(48,25951820343),(49,4582919244218956312),(56,4186424630343977093),(59,28105611337),(60,52514953),(61,115389),(62,1371525037833603597),(66,15969947823752),(67,17620139020808),(68,1783521939829726980239),(72,27702433451),(77,2678759704513037),(82,27563996308),(93,27694546063),(94,6766265723272217),(97,17620140581389),(100,34405948552),(114,12942921240636),(117,17620149538896),(120,47802007),(121,64317083),(122,23932512403),(126,8989226623138999),(130,4403692131612698),(131,5048292744135714824),(132,13766485398041),(133,50688685),(134,41756302),(141,9024755803217124),(143,34415409277),(149,29980974143),(150,2347157533381035900555),(153,96404),(158,55933061),(159,4617535984146598408),(161,9023443393616392),(163,21381065870),(164,25543128214),(165,9023443407247932),(166,25543126158),(167,1792762621682010100868),(173,14594324342815),(179,20217631100425),(187,17480564685887),(188,20075359784997),(189,30115458221),(190,14315832778760),(191,23129574025),(192,30646816933),(193,15691170269828),(194,31321311876),(195,32928518309),(196,31870799016),(197,31870767271),(198,7895339360121440),(199,20217633197577),(200,10351222040579590),(206,617697087122630746658653334),(207,4006810751190003367),(208,2356272008341423217832),(209,8423451100520073),(210,15829951401606),(211,15210537884811),(217,8174891275718697),(218,4186670920545378345),(228,4185826495331062281),(229,3176313734648058376),(241,16265550367),(253,4185826977996690084),(257,13453648738418712),(262,10492233332577802),(265,23399061130),(266,31452649005),(267,16103756617354),(268,31452124810),(269,31452649098),(303,17622163343508),(310,30106253336),(311,10492577332614666),(313,8952248146640959),(314,16802689069),(315,12662652035592),(317,18427031603725),(319,1804116892665793037),(320,20493313791503),(321,14311925769224),(322,9023445011570733),(323,20770339968031),(340,125671),(341,16249124653733),(342,2346797491840102265015),(343,64349417),(351,17618139437608),(352,4618171372372251174),(353,4476741061726751),(356,4277238524682786970),(358,9023165827416617),(368,25816289325),(372,64326293),(374,47802002),(375,63532211),(376,32528492178),(377,63530642),(382,64349421),(389,9024753371012770),(390,4620673727438872226),(391,1958963882339488267288),(394,105667),(397,13287332068376),(398,50428574),(399,58801276),(407,4186672297880359484),(408,2272956331818531495562),(409,16037320680103),(413,51726893),(415,13081444705446),(416,8952249627277485),(417,25950509608),(418,1163494810061402775557252),(419,34273574542),(423,1097437019004304845984281),(429,13288409750056),(432,44073529),(438,33734350479),(439,8316591373581357),(446,7261198185168911),(450,17620149510159),(452,31729949229),(454,21586252948522),(455,32935873173),(476,4582706074240451135),(477,7190827280662558),(478,13218612853823),(479,279004015284270484218609709112),(485,44101672),(489,28507678796),(503,8670846999957641),(506,13081981837377),(509,28368268966),(525,7895343916161055),(530,54625934),(534,1154870055825410652180),(535,1804118820301838858),(536,11406619797654020),(537,22276404709925),(541,8743633058863),(542,1163753587530411975191178),(546,15696548434117),(547,14595962014340),(549,15696547383940),(550,15696548432516),(551,2310156558147003964570),(559,8952251367874144),(561,58828889),(566,2255465666538922029),(568,25814925356),(572,9018903606090282),(582,13217534901823),(586,15970888681608),(589,17546997218948),(595,27827707019),(596,31859234459),(598,31870785704),(599,17623916054605),(600,28494867076),(601,1967161203803037197),(603,8606203292180),(604,17615853013037),(605,17623907649581),(606,31863177917),(607,2069500551556656831552),(616,31730014916),(619,14937676148390),(620,30255718605),(621,4042413748612268569),(622,17622442811593),(623,50424889),(626,2273262788112292355734),(629,8811238062109839),(630,4477021054869551),(632,16383207118022),(633,14321487285390),(634,16385489084046),(635,16383207115918),(636,16383071587470),(638,7895344325378079),(639,3877438378762254),(642,605584162222916208183302820),(644,3753621669412905005),(646,24202298038857),(647,16262666825),(649,4619861459183128617),(658,1163772196933147022142599),(659,8316445585859081),(664,4617465608959970824),(666,16455825729186),(670,15109241478627925),(671,6626779709117485),(672,23376992416276),(673,6168419049741956),(679,32805067465),(680,15147331848340),(681,51035560001),(682,16797136160916),(683,15696548432533),(684,2003120388528949769),(685,13081980207671),(686,615193826697274055198797865),(687,4042695223579786265),(688,16790412354093),(690,4006951485453448330),(691,9023241145387685),(700,4512201337591106692),(701,3735818307338051204),(714,13979390511),(720,4582706074254081054),(722,16455554414771),(725,17626459618958),(726,8033733789899284),(727,30254925972),(728,17626474049199),(743,2678969353654309),(744,3699578474423734404),(756,24202299093072),(758,16243074091053),(759,16316770916552),(765,7258854982958095),(768,17622442815696),(769,30256771280),(770,4403829002220102189),(771,115348),(772,17078447647),(774,219929),(776,276136600307031751799606276),(793,28507699805),(814,17487962428086),(820,2272956331818534911119),(821,28642218644),(828,9023586226511952),(829,6489412817049899047),(834,8318657665518213),(835,17624188952269),(836,61182120),(837,13766485398046),(839,34284602015),(842,9024754713187978),(843,15828877659785),(848,4530145099213014178),(849,17553716247736),(851,4619862287038059068),(852,27291900075),(858,67469501),(863,16317982808109),(864,62232748),(866,59091664),(871,26222838336),(873,62490254),(881,34154060974),(882,32123737738),(883,3483512071372435504),(894,16808968759),(896,6979104057921671),(897,28501158537),(900,32931924617),(906,50360873),(909,125652),(910,32946890949),(912,16383207119558),(913,6636101421901338704),(916,29580410505),(918,28506649177),(921,34289608370),(926,16243075663917),(927,50497645641),(928,50497638456),(929,4511883240118260915),(930,8988468420640427),(932,56537420344),(933,617715976588561605152034466),(936,14183081222680),(938,6415392272832536),(941,51035559996),(943,16935246172807),(944,17208511928986),(945,25305845898797),(947,17077408303),(948,26267917808190),(949,26267917802558),(950,51304520766),(951,2346561471693562330132),(952,16454879893135),(960,17626477227246),(961,17626477227198),(962,17626477223102),(963,17626476174526),(964,17557085609150),(970,17693042376895),(972,16808963615),(973,16383070518923),(974,61695643),(975,9058839049895598),(976,6836922120737924),(977,203559),(978,2208537054542600690842),(980,4511425704490522266),(981,11980299590700),(982,14663336150150),(983,207625),(984,5857215542374697988),(987,34157226667),(988,23799861805),(989,44111497),(990,49888915),(991,4294757303936393264),(992,25882578424345),(993,12736898866825),(994,4511953607518947994),(995,9021518451875901),(996,13217537490993),(998,201509),(1001,2960719208271909),(1004,16867604394673),(1007,1921456566119264700936),(1008,34142510238),(1010,17212810826906),(1011,6836922118378628),(1012,63530645),(1014,217903),(1016,1206439822641313962605711),(1017,213813),(1018,215861),(1019,9024754719489166),(1022,2292234986791676472),(1023,8950870523297816),(1025,211771),(1026,213819),(1027,17475986571800),(1028,3176525669672703001),(1029,21238956568),(1030,208745),(1033,4006810751191577271),(1035,17280458128049),(1036,201541),(1037,203589),(1038,207685),(1039,1163698193149439382459524),(1041,15420584673304),(1042,3772235647776021156),(1043,17617733619774),(1044,4421775442708093077),(1045,17078459981),(1046,45152300),(1047,4477021452529684),(1048,27971127451),(1050,31863172275),(1051,15419376679961),(1052,99678797),(1053,9020279890672701),(1055,32140284461),(1056,21185630072345),(1058,219989),(1060,34279874207),(1061,63820456),(1063,7083676930625537058),(1064,215929),(1065,7081983121665035268),(1067,22279223282185),(1072,220001),(1073,15417631883288),(1074,31327609481),(1075,27564005003),(1076,8988677133917858),(1077,4512023977606610603),(1078,4205461027464501930),(1082,217969),(1083,6838365632402564),(1085,34418830032),(1086,8670640303837831),(1090,24607800986),(1093,34544640660),(1094,2310120247737570400922),(1095,6697699689193129),(1097,2292126543288753678),(1098,16041893009608),(1102,13216729563176),(1103,17485003862208),(1104,2346959127673351001230),(1108,14248465210507),(1112,41482337),(1114,12528183700505),(1116,2078886403851029602334),(1121,30254913701),(1127,14940766044831),(1128,16454074603663),(1129,47802011),(1130,6697699686039186),(1133,13770111906409),(1136,62740111),(1137,23130362021),(1138,31730014915),(1144,54616073),(1146,25546276491),(1148,30118289944),(1149,8811238468959898),(1151,10281332988987913),(1152,32139233448),(1153,203557),(1154,14044990863981),(1155,27431622765),(1158,26222877745),(1161,4620002473168893997),(1162,4620286978252965472),(1163,15420027607576),(1165,8597655103016968),(1169,8811376984816277),(1178,13484350220817434),(1180,27565851167),(1183,32805065412),(1185,4257883250225338916),(1186,30244114476),(1187,31734471363),(1193,1154438288970005233850464),(1194,30115938369),(1196,9023439911311405),(1198,17621231967432),(1199,14872049166469),(1202,4367733418495402661),(1205,59063956),(1207,61723336),(1210,17624978187797),(1212,2143142813759340562441),(1241,10281332988987908),(1255,16245360515237),(1284,8282440212766381),(1305,4511953608862424235),(1307,4582424186944781864),(1316,14040012210200),(1317,4476815300669496),(1319,11840973461528),(1321,16449771231375),(1325,2292129430986062904),(1327,4511848055746156715),(1329,16452051345033),(1378,6697699686034578),(1379,49559149121),(1380,16796194261652),(1381,4477021454367804),(1382,4477021454381121),(1385,13766476485160),(1386,17622424167556),(1387,6697974697589820),(1388,24069098133),(1391,66713333),(1395,8247255840151188),(1396,8744182521417),(1400,25547575358),(1401,8213794832883405),(1403,7472853358531156),(1407,17548210688159),(1411,32830049),(1413,49901215),(1415,58818718),(1416,4405204094321200),(1417,16808985143),(1423,30659676804),(1424,3699591022661129),(1426,64318643),(1427,46210184),(1428,62246572),(1429,33320473),(1430,17623379173487),(1431,34273574554),(1434,25813905977),(1439,25814942252),(1440,16386429344305),(1442,2292234983697578009),(1444,16792833555000),(1445,17477337152552),(1446,25952075406),(1447,55408788),(1449,6627326236325913),(1450,15420588350048),(1451,53835935),(1454,25278107813),(1458,27968494750),(1461,16802687568),(1462,4277625690750802074),(1465,16241447165967),(1466,15829280312975),(1468,25854794574409),(1470,17622441763021),(1471,16861685436581),(1472,8951012538244672),(1473,2346346144440864768063),(1476,8952247052436031),(1477,8316179056717869),(1478,17281662946454),(1479,14595954629204),(1480,61164169),(1482,9024754859204267),(1485,25854794568233),(1486,16797964847),(1487,4258729338926561325),(1488,14179597565455),(1489,4512023977606601899),(1491,26349670917),(1492,32530854579),(1493,4265427733590548),(1494,6486041952284717),(1496,4185967782859405353),(1497,4185966545633048617),(1498,62215845),(1499,20080192932365),(1506,25538662462),(1510,33743280836),(1515,23381431069204),(1532,8604455579728),(1540,2960444330364965),(1551,25412063397),(1552,14591636559903),(1553,15420595675720),(1562,8389301825016974),(1563,7191377033072664),(1564,17620149541900),(1565,8743634637337),(1573,30096277569),(1579,16659698002580),(1581,9020126581249573),(1584,55399466),(1590,44110409),(1597,17622161185317),(1604,7436844632406061),(1605,8318033647131149),(1606,4259256831534254125),(1613,6063482661833860),(1614,8140671258537106),(1615,3807524119237384717),(1616,4257884211357436428),(1622,8390129547567212),(1627,17616928852116),(1633,2183442360425271333),(1640,7259959078181903),(1641,4620674970290837675),(1648,469962158677922367705783428),(1649,22279225379337),(1652,64346828),(1666,14179598614031),(1685,6485626675287065),(1687,3429357877514492453),(1688,17486885510315),(1689,8316176096614425),(1690,4457805617201508002),(1693,2001149307240846345),(1696,3392699551301261832),(1698,10280714513697284),(1699,14311925762056),(1702,4295601049061874729),(1705,62232261),(1706,4185614698131509797),(1707,1700095637231528856072),(1708,25270227004),(1710,2001149307240847881),(1711,16999530716318),(1715,7507628783387807),(1735,31452124827),(1748,14316505420809),(1753,4512236459305571482),(1762,2143575159334322085929),(1764,8602976819772),(1765,17626477220583),(1769,13286660960873),(1773,4620075868245515337),(1792,8315626316912148),(1802,32528492181),(1805,16241463478317),(1825,8601228253092394),(1835,8315624722817037),(1853,3429362083093313581),(1882,1737062170678562921485),(1890,4620498492505021598),(1892,16383190031369),(1906,8316179863597101),(1909,26218151055),(1915,8530311367451812),(1919,2143576213353649967630),(1924,61971139),(1928,17209721459866),(1930,31854774933),(1931,16042564098757),(1932,34423791758),(1934,6486180196591664),(1936,34154072750),(1938,64345812),(1940,16243075666989),(1944,8952247068704831),(1946,8597655108790314),(1948,9019867575441456),(1949,8316180130506860),(1950,64346835),(1951,17486887375534),(1955,25684174482),(1958,13012051252901),(1959,31730014908),(1960,17623904444973),(1961,9020279889143870),(1969,17617465198637),(1970,8316454741559341),(1974,17209454072986),(1978,62496963),(1979,6626916879590445),(1985,9020142183335981),(1989,4257672983122303524),(1991,9023990472445993),(1995,8989291306385038),(1997,108211),(2002,17624983495844),(2003,16792833582244),(2006,27954536969),(2015,2143215012097314281997),(2017,4294053211561031725),(2024,51035544129),(2032,108220),(2044,64344787),(2045,58820127),(2047,4257883673281452552),(2050,4185825808144715817),(2053,27963232271),(2063,15691842407049),(2066,17617463566893),(2067,108180),(2068,4258306302629927437),(2071,1644936745538219693069),(2078,4401715862334875661),(2092,4258024964297357369),(2097,16455824940206),(2099,1921998196476869644842),(2100,3393192273727485993),(2109,64333477),(2112,16799526425),(2122,25680762511),(2138,11842744554628),(2155,24474638507),(2160,31317905061),(2162,6274920522729996),(2169,24202298042960),(2191,9020133161851429),(2200,9023170122391625),(2209,30118350929),(2215,8390129546786876),(2221,1804118820301854221),(2231,4295746327955415102),(2232,8812479994763946),(2235,25279158947),(2237,30108892200),(2241,16802687508),(2242,16799256058413),(2243,31854777994),(2245,4186670233060135433),(2249,9059178610260588),(2252,9021793737202345),(2257,17617734106167),(2259,9020281235002428),(2262,17624191783473),(2265,24070146709),(2266,31586339477),(2267,32945591468),(2269,49888918),(2270,8385989842329612),(2271,8354806125139116),(2272,17626461465779),(2273,64346803),(2274,32677665966),(2275,12528182657599),(2276,30782871723),(2278,34418825929),(2279,15489718391438),(2280,8388202044153503),(2281,8953282428491947),(2282,64317074),(2283,6626775660263471),(2284,27827715723),(2285,213845),(2286,53839532),(2287,13353362459780),(2288,14177430941711),(2289,64875236),(2290,51730597),(2291,32936921749),(2292,16454879108267),(2293,22860613667),(2294,16383207117454),(2295,41757838),(2298,16935246204054),(2300,31871060013),(2301,217929),(2302,3518072212679150834709),(2303,5299931857844981254),(2304,8811378329081483),(2305,8668436978553479),(2308,53304491),(2309,4477021452532756),(2310,63530651),(2312,32943220915),(2313,25549696675),(2314,17626477198519),(2316,24474638501),(2317,16453532212395),(2318,32805857940),(2319,30645766788),(2320,16451518946475),(2322,32930355365),(2323,64342195),(2324,3391499492874540552),(2325,53303467),(2326,7189581992050200),(2327,4258022064104166920),(2328,63530635),(2330,16860746438821),(2331,8319480007544877),(2332,8744182524436),(2333,4257883250225338893),(2334,199467),(2335,55650951),(2336,31317905573),(2337,28506688165),(2339,4258024410770856456),(2340,30646815364),(2341,23399061157),(2342,51304526398),(2344,55915668),(2345,55918228),(2346,10281058111080964),(2347,25814915097),(2349,4277449768890357914),(2350,4277449768890374298),(2351,14252499099295),(2353,1912738515754624294532),(2354,51728549),(2355,199463),(2356,64317077),(2357,32140282028),(2360,8670639898856598),(2361,64344755),(2362,13288138432165),(2363,16380783058595),(2364,32805857988),(2365,16800082391204),(2366,31323157169),(2367,12939970290820),(2368,213885),(2370,17622442811081),(2371,7755433906362533),(2372,47802005),(2373,8670640303840903),(2374,31730014875),(2375,31319215759),(2376,4187377981426866377),(2378,30253596302),(2379,63822508),(2380,211839),(2381,4511425704497862283),(2383,57768095),(2384,14311925774856),(2385,25952075418),(2388,33750620868),(2389,51035551809),(2390,8988951876567230),(2391,16317849112744),(2392,27966640188),(2393,16797136956100),(2394,51035544124),(2395,31871062700),(2396,59087561),(2397,8989294401258658),(2398,16660235888729),(2399,16454885153966),(2400,30119663689),(2401,17624997100109),(2403,31859231381),(2405,34414334032),(2406,15147331832453),(2407,4583551727797567023),(2408,4185966820502566957),(2409,31333114533),(2410,50687647),(2411,10874755513880),(2412,2180901764420074771004),(2413,16042560676517),(2415,7190827277254680),(2416,16796194523781),(2417,8989020060222626),(2418,16246439517901),(2419,99678812),(2420,31730015949),(2421,8811239547181722),(2422,31327604873),(2423,9020142183282733),(2424,3735817413582200452),(2427,4617465615406617124),(2429,196465),(2430,9020967890243640),(2431,4264882688008248),(2432,1118157522554390081584),(2434,25305573530160),(2435,34418833624),(2436,62766766),(2437,8670640300698771),(2439,2292129433137478712),(2440,3908425483557385),(2441,4477021455677496),(2442,61179560),(2443,8601229867436140),(2444,24070674603),(2445,4477021452531732),(2446,66940575),(2447,4477021452532792),(2448,32944531624),(2450,16247379041997),(2452,24607800974),(2453,14177456163973),(2454,14178802278025),(2456,67224265),(2457,14321217271956),(2459,26267918594622),(2460,125603),(2461,57753236),(2462,28507736741),(2463,1966246616825076228),(2464,1792636978496113550468),(2465,8597655110371376),(2467,27971127435),(2468,14321487286926),(2470,4258023996990183977),(2471,3753615057549023787),(2472,24205521631312),(2473,26267918594670),(2477,4185791312452470920),(2479,100204079),(2481,26267918594639),(2482,31859236011),(2483,30645766793),(2484,17548210693279),(2486,59089097),(2487,4620674419198098594),(2488,59078810),(2491,16246438725771),(2492,4406446555965972),(2493,2256099741154716228),(2495,17485003858112),(2496,1097400197501862840130572),(2497,16454879106703),(2498,4257884089356409380),(2499,16383207118025),(2500,50497634871),(2501,65923812),(2502,16247378249867),(2504,67224277),(2505,62232621),(2506,28878989482076),(2507,67224280),(2508,7329638468569097),(2509,27824827531),(2510,31854776485),(2511,17548210687135),(2512,15829951401605),(2514,26875023881),(2515,61723304),(2516,26336365681200),(2517,3320853823866605703),(2522,2253823701254029731373),(2524,34150396096),(2525,31871047845),(2526,16454074601615),(2527,3500820990655270020),(2529,1951464305409727229342733),(2531,6274935719748653),(2532,128660),(2533,2142818482716334627848),(2534,12528182651929),(2535,1737314440083822105125),(2536,53835930),(2538,12530330399278),(2539,8315766739854381),(2540,31734472397),(2542,12528182650398),(2544,41480257),(2546,32811545),(2547,8740416822858),(2548,31333140553),(2551,150285),(2555,9020279622237229),(2556,4511953608862423211),(2557,17624984544420),(2564,32124524715),(2565,15490524221603),(2566,33199580821),(2567,58801272),(2569,9023440716585508),(2571,56732355),(2572,32123213455),(2573,8601228251519524),(2574,8597104247200293),(2575,55669430),(2576,30255718093),(2577,3753621668585568301),(2578,4367838968524921506),(2579,22590030376),(2580,8388202045202079),(2583,8330916698649),(2584,28501158532),(2585,8744182512665),(2586,29980716206),(2589,17556679805063),(2591,7754814358917828),(2592,8316593791073325),(2595,8953284719385262),(2598,6766068979761182),(2599,4205392174315573398),(2601,55650955),(2602,7331291516149805),(2604,104124),(2605,31852922925),(2606,12530340134463),(2607,32928516740),(2608,32928516757),(2610,12942928594989),(2611,6486037373407781),(2612,2189638751209005598858),(2613,31855302282),(2616,31863166629),(2617,31326309001),(2619,49888910),(2621,24206058500176),(2622,24206058496073),(2623,31328406153),(2624,32140282060),(2625,8316180130486293),(2626,4277238524682803354),(2627,1211282291259095947226760),(2628,61165731),(2629,30253612191),(2630,31856088719),(2631,14321487269511),(2632,41482305),(2634,51035554349),(2635,4602273061310914210),(2636,14317174952473),(2637,10351839440555529),(2638,20218434833935),(2640,10351222039006729),(2643,4581579062337359902),(2644,29980982966),(2647,6202218537557001),(2648,15418974074944),(2649,9776440566280),(2652,14589757522462),(2653,6803527818895021),(2655,67485376),(2656,31317904009),(2657,17622162822189),(2658,6132947161463832),(2659,22592426628),(2660,3716887942216306718),(2661,14179574231055),(2662,47270111824),(2663,49367685),(2664,9020279614897165),(2665,29046966420),(2666,14179607572495),(2667,4620673727434933407),(2670,4295746327951757392),(2671,61182147),(2673,92600924),(2675,34418831565),(2676,32567327),(2677,59091651),(2678,32808217284),(2680,32945576108),(2681,22586135172),(2682,8988741414250158),(2683,32140284584),(2685,13766475698712),(2686,48062111),(2687,32002907853),(2689,30256766665),(2690,4477021452540481),(2691,2851421384130754590),(2692,1968079734860592786058),(2694,1394021749116984053993990),(2697,30106253377),(2698,16929735394966),(2699,4257601787595597836),(2700,8316593793225836),(2701,57768075),(2703,16452052925583),(2706,2292234986794825816),(2707,34552771249),(2708,7507624615810182),(2711,8743634637360),(2715,3609506474736515120),(2716,96277),(2717,62246604),(2718,615265124373372361290634406),(2719,8389301556581518),(2720,64349349),(2721,50497630263),(2722,16315023723157),(2726,50682516),(2727,28642218675),(2729,16383071558791),(2731,32946903764),(2733,32927468164),(2734,51035544109),(2735,27409013272),(2737,31854774916),(2740,4258025376601632813),(2741,16798347274957),(2742,63551667),(2743,63822540),(2744,16317309627028),(2745,64317093),(2746,3393192548585467949),(2747,34157226730),(2748,9023585677041720),(2749,17626474052791),(2750,8672217355080327),(2751,32945580236),(2754,4041992635655683615),(2755,65923749),(2756,15415743135801),(2758,8952249468354079),(2759,8811378329097355),(2761,8601768065044),(2763,17557080081079),(2764,12956178769547824),(2765,13142498538009),(2766,31869474987),(2767,8989224867032751),(2768,34157225131),(2770,4185544952321740935),(2771,31870799048),(2772,25854786699831),(2779,17557083483823),(2781,15489718126728),(2782,2272956331817464852147),(2789,4405476955025456),(2792,51035548225),(2798,23384653361749),(2800,2356471999337510821538),(2809,31869458595),(2813,7190819084730399),(2814,4582424594966674975),(2817,16317309628629),(2818,30230747679),(2819,8606195152937),(2821,32927468181),(2823,23129574037),(2829,16315023723140),(2831,3321100183997335688),(2832,25413634697),(2834,57775764),(2835,7261750340919872),(2836,23396695183),(2838,31998188233),(2840,8071335862427821),(2847,16383207119502),(2848,9023439911279140),(2849,4617890158425954829),(2851,9020274225192461),(2855,16383072345223),(2856,14252499100335),(2857,7330463102278665),(2858,31317904021),(2859,33733826186),(2861,23399061135),(2864,15420056707648),(2865,31854512772),(2869,32944525480),(2870,7332601479902350),(2872,17557083487415),(2873,64342227),(2874,17624983488660),(2875,33734351019),(2876,47743545),(2878,34284612289),(2882,31452649103),(2883,3898195765886259332),(2885,25685226166),(2888,17077408287),(2889,9023166901178409),(2890,31319218341),(2898,2375007017424824913038),(2901,16797673038542),(2902,4477021452532796),(2906,31729223868),(2909,15489719178436),(2911,18423023689),(2913,25818391177),(2914,1967268544432590345),(2915,11835873187871),(2916,67224272),(2922,7893140329486361),(2923,23126917676),(2924,23801714319),(2925,23116929055),(2926,17626474049183)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33585,get4 s33585 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33585 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c2be4dc468b15e868a1a7472b489844211da0f11c8eb0a54446f76ea835e81046cf31e8ab11aecdde3759fbe80e835e6e746b7596a1a28d48df68ce46a71a9a1728618dd686246a71a98dea377a1911a9cf7e85d469fa6e8de637ca3411a2cde237da32d1a1e3166e28fbe6a346836879c420e39d4d18dd8f6649461f25189a516cc48a86645ab6959a6611796a5161c462818457f2f18ec22d28dc107ecbea164ac062e581fa35e455b8f2a50d143c51e1468da5136dfda8d7848675844032c8a8f50d3d44e62e96565f043430d3aa350c6c01a01181de1a24217a3484cd083db1617d9a7d031ec527758fe1030ccee61740bb031821603080ba0838752a5d8bc296a831a55e95825358e4e1638d960d0954a100aa0654d8b42acc875a43986b64289735100c0c296a831a03180ba0858752a5d820e0d0954a56094d6365858e55e955a05d8dc605189fe6e99dbd0d0d4d6560a5721e38b410c6c31a02e80c20318bf296a82a2524431b1d480ba95c8216030a97608380c696a831a16c868603c8342a7482a250193a696b88750d0cd1251798be1b9869d0c6c75202ea57208580c2a5d820e031882a1d6831aa7483420a893a50d0c8760ccc2a2501431b0a8945d031c21603080ba96a80c60c6833215e85b21a1834245c84d90d0c0c296a80ba0858752a5d820e031831a0cc86861008b2e1b983423938cea3a390fe440a532940a6a636590725324343553873eb034333100831a031821603080ba0838752a5da5aa20a875a0cc94d20d0957d100c31a031821603080ba0838752a5da5aa95c840216c8686136cd1203c86ce1a7440395c882a1d68332534957e54c858e365873e28ca14aa23a13d0cce866536858e1cf86d6845431b031831a08580ba0308752a5da5aa08383310d0c2f655143334c9930e0bd92fd0c6c21603080ba0838752a5da5aa95c931e4c9930a3b392fd031c2a2031420f1ea8d45031c0c21d4821602ea9762fca5aa08385b21a1831a0318d1261b80f233b80d26ea8f162058ffe6dc879e91640c72f08bf29988b3aa818f1630180c627d8e9a0cc83c616193910ccd3a25d0942e506879e449431b08385b2030875208580baa5d8bc296aa5729e88b96acb80f20c68a3e1568816b64431b05d873e6ac420f030875208580baa5d8bf296a882a1d687aa083833261b8ffeb4883190ccc2161d480c296a80baa5d882a1d687aa0838bc22fcaa0605d80c60c683c650393921cfa3ad0c6d3a20bd9419083cfc295c820e4e894021cf813e1638a3284f9da628f8175083e7a22e4ac620998bc2a8d820e2e2a5720c6a66e4538fda45290a239381ee905a2ee2f8861e2ccaa5208a8332a2784023af8e7639aa84a131840a1438e7e4e3431b4ea940a163873ea9b40bb02e80c296aa81d0bde6be365858e9d4420f2f3a7a20998ba22e28b7e2e5808201f8a0ab5a40d71b5969102ec0c296a80ba035831a0af84d9035c0ba1d482160bd8a5a0358f1a20f857e16c8cea344a2868ca40d702e82f629680c21d482161ea882a1ad85b233a8d1203c820e1b9a23a6ce80d661142f702e80c21d4821696a82f63c6868220f857e1d685b233a83422cb86e6894895a8978e9e357a61e55382b261f434341191f22c7a8f642ca53299b900d0bdc0c21d4821696a8bea39c87aa90986b6083aa9a0bd8bca2cdaa36a0b88790bdc2be0a88abd083c75203087aa085882a02ea5aa41191f22c7a8f642f90ea3918d5e032c2b24c340bb1d48216032820e03280c21d4821696a87aa20a86b616c8d1202e86e603c869d02ec0c202ea5aa13640bb032875208580ba083cf1a20f857e16c8cea344ad2502ec0ca1d4a7a22e58b7e2e28bce0308216a5d8e721ea882a1ad8f1216c8cea5d18d1216a875209981ee08580c21ea882a15ea7a22e58e723c48d8e1ad8cea16ca9760d095b22e28bce2df97461328d5a37f90e28ed97ae43c90c293480ca344a4262e4aa3608382029068c562bca9eaa8490eea4780ba27d8b06a3dab121cfa211083c0c296a82f5032c0c21d48216a5da5aa032820e3c6883e15f85b213686e60af8ab9083c0ca1d482669e88b962df8b8a2f380c2085a97639c87aa20a86b63c4857a16c8cea36383425d195b293484ca2a78d5aa7b88c637f90f2430820e16ac6e6888a2121c1a08d083d44e5108a3687940cb1d4a7a22df8bcea8d80c2085a97696a80ca3c68fc220f857e16c8cea16a820e1b9a252990a26916ac2662a7886a99cad6a21e8e6a17e420f030875209980ca96a81ee083a4720bd420f4039451032c75209981ee9e88b962df8b8a2f380c2085a97696a8e721ea882a1ad8f1215e85b233a8d8e0d0974656ca4d21328a9e3568dfe43890f28ed8c1a5eb82f60af86e6032820e55742f74c582b250e40c31d482f62f0a53e18d80c29e68636030916a0bd80c218d82161a987521bd8e9a1ae85aaacd88291bdc2a253f46bb2cb877e1f686e61ad46a70858752b3e8f16998857e8cc86e633aa5f9) (ReplayFast.packedGroup 6 0x17b87167c340c702e86be0b882e6042873a31482da30d84ea03180ea7d0845635eaa31042c4ea02e86be205873a04244eb02e86be31482e20b68c3635e9ec9042c0ba1af82e20b682e67e3a1d282e9f0617b843e2038dcd03ac0c602e86be1ce82da1c595ae209a27d031c0ba1af873a0b882da0b9a0667bd85ee82088268d34047309a57d00fc0220b8a77d00cc47e7c0402300c8022a75803e4aa925100fc2c6367803300f80ba008a9d600ca3ba230403f02e86be008a82e2cd803e00c82be457918a49c918e22d90b6940aab900fc2be46c4033008919ea0b402318a80c600f802200c8bc294280ea30c8c42340810a3158e2e211a3566eea31a23488d900fc03e0318c32313876235d403f031862a313928e00fa9be29087e65b29eea3cfa91500fc10a031928e03d8c5630c8e2e18aa522011803e4a08d5e1cda2bd00fc0c64a3804600f810a03180f62118736357a5b28a288564b0404730c80c618aa52204280f63158e2e4a8929e49b8ce61cda2b100fc0c62fc8022011803e00c92ee4a883c61e6aa0d042c0c618a88463138c3204292624b180ba1af84ea36192a248381321c49d2e29088564a044eb0318c4e30c8d7a4a3410b04280c603d8c5630c8e2e0088c4e16d882e4908d7602e86be14384e920bc0c618a8c4e30c8bbe4a38a3e35e80ba9bf45b7031876204280c63158c3238b8c4e4908d7602e8f16482a35d042c95603180f63158c3238b80223138d7616d87e604280ba1af850f482a2be755850e11c830616ba1951f9cc323138d7603180f618a884e290a39e7ba853615384c516dcc322558c4e35d80c63158e2e18a884613a810a357ab76948921a98a83ea86544eb30c8c4e35d80c603d8c5638b803e02e86be482842e8afa0ee1169d55042d25a4928a1e48f40c703184ea49885b6042924113ac2c613a45b73138c327848d7a356895613a80c62138bce21d85b64b092ee4968a7a44d8aa516dcc5630c8e2e3108d020318f2e8d59d6246d8352211a31a31b843a339923e2178b9e16881027f6a1a6124a0f913ac4ea78480c649485a23158c3238b8f2e86984ea3138c4235e849a12c8876436922913ad29a4b880c6042cc5630c8e2e3138d763cba585031c0c604280ba3158c3238b862a3138c4213a8d7a4728a3a4a944eb031810a02e86be3158c3238b8c4e4a68d868c2410b4b880ba35886bd031c0ba3138c3235e88320318f1a8ee920a23840c702e8c4e30c8d7a20c86be03191ca27d810a13a92c1042cbaa2c78bd242da502a4a40c702e8c4e30c8d7a20c86be3158046317920a238810a2129eea43480c6a0c8ef61f9882620885b6143a8820e8a73e1788a3687b8716837410b02e803e0088c4e30c8d7a011803204299361f9410b29680ba3138c3235e883248288e22118c422058822143a5a680f810a8dd882d238cc5630c8e2e8d748df2f3899d20cc0ba1af8c4e30c8d7a20c813278492a120cc0ba3138c3235e92ee1af862a16588de4728a3a4a08ce620c48df02e8c4e30c8d7a3158e2e4839d55236c2ba46247b71eda5dd231c75a90a8779230d2d227e91d922dcb1a28648932329b7121dc62a211884e2f3a87d20fe7de13d48330af919646291b22ec88d920bdff641b915d1f9c0ba1af802230ca49270d47b7812ac8672d450f08f8c4e00f84ca39e850e10b44c779484c608f476318a8846213ad7513acb0a13a472b1ca9226818845e86647532e48b76291899d132c4ca2f6823d1b8c7661d894d908fc23e59f86bf1afa5aa08f905a0af8ea91afedae08fc6be41686e21d487b607ba4721af86e21d4905a1ed81ee5eba3b644090868fd928a08f8f824e047b730386bd1b8c6e2238823e5b7937ab6d94b2092a54659596751b8c7b61b8ad8d1f6c74688747b71b894b21e686bd1dfcf7a2a1a8ed1b8c6e21df86be1d4823e2f0905a03d82a6ae894ba44d824a422abba09b46e31df86e21af905a1d4968a1f9a63d1dfc23e1af905a4e0876a1cd877d08fc6be08f88e21e682ba52747ab03da6e108fc6beb3e8f1641680f608f46bf1afa4ae4dd46bf4dd905a1ea96725b48b2e8408f32aa186be52b91029298fe642047ab4dda5aab6a479f1e4926a926477f416ad5a1d4c6be4a2877eb3e877e1d4905a238a4ae4bea63a37e935d1dfc7524168b322fc8ce628c877e4be938239389da3d5a77245b91666b3477f0338ce622e87524168bba9c88f1e1df8d8244a879e5ac94ba3578e526e7479f41688baa058b32a0b8a3233987522fc8e9a39389da3d59ace52886d62ed8d5e3a4a7291dfcb32a10862a9c88f1e33987522fc8c0e07b877e61d8b2a48494ba6b38f551dfd6be39386d65d547532cc905a2fc82ae23883c6b3e928a1d4a8420a89382574936d1d4c2a24da46bf1af877e1d496c21e6cbc203da53d1afc7525b0905a1e696ce3a688e24a296c62c9984252aa5aa4dc966e1e186be52d479b1d496c21e688e2347984252a479b41682ae52aa63a5b18dfa59b477f0ab94a9)) (q (ReplayFast.packedGroup 6 0x212836e298484b6d2835e7db47af2f98a521b799bd189d8de641846a64c455f78d84466fb450b48b9415121df0a11f9c810a0c28211398b50a0df8e1169c41087c21e7e39c421229fd1087c21e88fa2c1087c48211f9d5907ddfae11f9d39044c0ba1af80f614296aa230884e121850a02e897a1af88b607d880202e86be14280f65aa811215741f702e86be1428282171821e90c81f603d96aa213848620e862692587ae157462702e884a1af41f702e86be142884e121821e07d86268d988da0a085c6212c87621248db02e850a1af80f623096a9189c50a02e86be07d880a20780f65aa884e121821e189a432230e5aa157c55e1ff462779a844a856871684341f7121821e189959202e91c62079e9a202a496447884e14286be07daabd189c0ba1af850a08791c62079e9a202a496447828221384868f280f68da8432189927ea2946278a18a5a85f847a7459cde1899cc122ddc8621dc44a1189cb11c4c0ba1c4484f213881a20880ba087850a03d86be5aa82aa21da5aa90c828217186a286f487714280ba1af87ff35887fd213c50a02eaabe1af448714280ba1af8486aaf4847211884a17c8b5a793484b8179c65211dc02112846217c9c8d121c97a087850a02e830ea30a8be01d884632886be2129c021218b5a404484b02ea8be01da8c21af848608b884a404847a67d484b112846267e484702e86be20685ae9259a5611888467ff822e6fe484708c823a67a448702ea8be005848520cc44672b45d781681b271f450b02e821e25e8832175a25e206850a866483302e821e25e86be208881e8c9a8c2a2fa44a005800610c84db772878e17c84d920be25a7ac85f287e480f8659d56111a0ed1e3e10a731844681d45d78d7a8c29129eb617ca1fd142c1b275644db7009e5907dc0ba1af828207d86a2701847a799443f7c5a10a11a9cc5044c0ba092a8ee96a91ea10f826204442833598d625e9421f02e86be0a084da86b85d6087a45625e80f61e38822b6ca812142478f02ea39291380ba1e486bd175c0ba1e8a6310cecb662df8269087c0220a080ba136a39286b897a03180f61e388222078f1a203803608785d60ce8425203c0ba1afa3aaa0d478f02e84da25e86be25d9c42b6c818275e44db0a0897a02e86be70d8822b2080ba1af9c362069716208860a136878e07987e79288e35136c0ba1afa4d2136478f7978452701455f0aaaabd0a0c0ba1af897a0a09c36208a7ae206971617bac8107dc0ba1afaabe07d971d0a0c282207881a02e897a25d86bd121c00610c428302e86be25e8282121a812b6c882291580f614242830a080baa04adb2208a45625e80f61af850ba9f986a1b785090a0c7e61e380ba915897a1af880e098a3ce097991a20b883a2e6acae386811647aab421578ee69c288327cc9f227599c167c9aabe0a0896a1b5954520cc97a02e86be20c847a70e8dd270c48337f28de27ef480f02e86be78e880ea41847a70685f2707480f02e86be78f847aa8b44872038832121a1ca724483384285ee849480f11a99411f9c806200878e02ea45625e86be1f9880e20c991a3f248330979e3a11a846ea41aa2d203c78e1f980ba2018802202897a1af991a7c5880e0989e4678e85f24a1480f02e86be25e880620b800652f47e702eacee1ec8f6d1e3c0ba25e86be1e387861f9880d20bd90a64598d1203c97a02e86be207a8251ffcd6655247e702e86be25e878e1e4c79211a84868654793755846e72c478f20688227d247879a18c0a91d9ced1d8e76a9e3471392585ae47146df2858a2a28d986518adfde11e9c4516de09a897846273c44c32b0a83a7ce443f915a12ab2b91f5042c4c208f40c7031843e49580c610f917e1b5810a2fc82da0b9925e99c82aa46e85b63c892669fd872e98945b798e962648844d72ea8b1e566443f0b1810b042843e13592da0ab91d216d923237e92cd16dce720b782e61f082261a444d704280f610f80c60b682e699c9f4e1bc82ae98e82ba456443f031924e042917e0a880f60318c5a0b6801e30d82e600b91baa26965e1bc9ded042c0c610f810a1e691ba0a8917d10fc10a10f84d61e682ae45691dea1991e5143c0f609c44d7031810a1e691ee0ab926510fc10a03d80c60b9875a10f92662ad876648e961647b443f031876a1e1878e1e49222485a9fa46e410b031924e4b9876a4b9810a15e80c6493843e4b687463a687fe407a5323b492cd042c0c6135810a0b882da143823e1308d5a4b9924e1da92da1a585a2ae5450f03184d60b882da3c8897113ad2ea7af410b04284d703d80e910fc6ca4b3410b031924e04292323c8919a1b1a4260b882de826a01284c84d648782a61ee91d1042c0c60b980ea03d924e1a685c63c8a1bd03ac2e20b6a2eea32823d031cc5230d80ba35e80c603a882204240eb03a80ba1af8c5a30d8e320b882da869a0fa10f9fd9042c0ba1af82e20b69c3503ae6720b680c620682e6314880630d80ba1af82e235ea7ae1b79716) (ReplayFast.packedGroup 6 0x53cb5a34c8dba30f80ba12984b203191423fe8bee056814e0928a364058a662c28f8a2564b5b02e8d6a2d65017285900f03d9892623a7ca50a500328d8a166024b5b36d80f62d68c0e1b74b5b02e8db60318b5a3feca363fdca163fd4a0703d880a0ab80f63fe8ff6281952d3feca2e28395253fdc0f655482ae602483703d88365504ff31468516a3b4fe7afd97f53f8d3160b0955d3f7e08e89284627384fdb31682693f3c69a1b294f53f0c65215a4fbf1cbab253eacc5a1154f9f19d89a93e0c00610c4f7f31489a93ddc2022998b0a2d980b22e84f6f08092bd3d4ceea3d44f5b7d6aca605f9ca11e3ec4a26a46a7811878e1189c8d1a7cb260a3468b1a9868a37b869d3d5ccda23c450f2e58b721434f4f05986dd10ec43a7a64f4310ea4d5289c43a2894a7b10e8a7908fd15208f43430d0823d29fc43a29f4217085823d07ec43a07e455b10e85593cfd04a08f40bb02e823d3ccc43a5944f1b10ea3a53b4c43a6694ecf10e96b93aac43a5aa4e9b10ea52d3a5c43a4614b4b2d2823d3a4c43a92d42ff10e82fd3a3d41208f4e8710ea39139fc43ab2a4e7710ea49539ac43a870425b096823d398c43a86b4e5f10e94bd395c43a9fc4e4710ea56d38bc43ab6c4dff10ea12937cc43a8df4dcf10ea30d370c43a5b64da710eac1d367c43a9204d9710ea9e1361c43a5294d8310ead290c3c43a0c34d7b10eacad35dc43ab3b4d7310eacb5354c43a3544d6f10e9051351c43aa2f4d4310ea36d34ec43a78a4af32bc823d34dc43a85a4d1f10ea98132cc43aa044c6310ea831317c43a9ce4c5b10ea8c1315c43a98c4c5310ea455313c43a9124c4310ea46930ccd6e08f44b712d823d12bc4ae08f4c1f10ea49112cc4b208f44ab12a823d306c43a6c744a7129823d128c4a208f449f127823d124c49208f449b126823d108c42208f4497125823d107c41e08f430310e83010c1c43a0c1442710e842516ec43a16e443310e843110bc43a10b44cf133823d303cd7208f44bb12e823d1d5c43a1d545a7169823d204cb0a90e472b1efa429138c3ca0f683d60e9843a024a3ca1ca88121ce8266a309e2a8ac9b62853a01e89ea28e8af84e2b62472b099843a78a807e2f2872a85a811e09c479f3dd8b65175c446175400b9338009091c2461e74af735288f1008c0222bd4c0b008a5e12f6c0223a54bd3008a6dd2e8c02240f4b670088fcd0a7c0220a74b5b008a9ad2d2c022a124b47008a4c52d0c0229a0461b00886192cac02269a4b270088f412c6c022af0487b00888792c2c022a944af300899c12b1c02243b4ac30088d412afc0223d64abb008a5c52adc02295d4ab3008a3bd23cc022318404b00880491afc0ba1af9c3620884574acac8211588f12a9c0ba8f2a58e9ce801a94b895a0244a7b0999e2a4e742830a0a0ba722847e7c440c303095a5298e9f65008cee4d346e71b98ff9030ccea0304a2730dabe50dbc48a7d99ede0db9a950e1c4820e19b3e0d69ac10e1c3860d7a00d286ca1a1209a160e19ce5286d9ee703836e7074a0b67b835a67c4a0302e96b927fc37270349fb0e2836271349db276838a9e749db7b383727d541f707d973d266c0ba36041f707d84821229c2d25eca2625e838a0e39b4925ee5ee7db440f206840d254e186850848a72947931e4a835246c0f63c948e3120848a70748db8a886027ed48c3246abfa547480bb1397de28198091d8cf2665b46c3324a42118dd66a1b095d9189ce3639945e73c99f49157d99264785ee65c44c3666992617b997d08bdd626ee81ae8cf401b10380ba94b81121af88c22f3aada006975a9e3876215785ee324a36e0978d3634e9b6618988e2635401b00680ba94b81122f3aada230840e1af80f61cb8d5a8f2aac6326a58eaa0807635e826a34e824a26789f679a9236236822e4058eb644d90c295ea8f5006c0ba94b8112130a3ca963895a00644c302e86be10388c294b81122f3aada17e8761006c0ba94baaae230840e1af84c200880ba94baaae1af88c218d840e03d8f1a0448bce2029652031aac6326a58e006807635ea57609a85e634c824ab389e6a236923608b90c5230c0ba34f8d7a8e4a36e5da840e9a181b270f884f73b85ee732463702ea52e17e8635212cb9a9758bea36e463704480ba2f3884a103a52e1af8972254863609a484b10380ba94b81125da8c9a35e8d3634e80ba1afa9862f388c279c884a1119d61164d8c2659844663c440f02e965294b81121af88222018592aab897a5daa73a326a58e0e892ca16b902e34e8bce0ce826a230824a19f884e89a80f6103a81d25ec0ba94b8592aab88227d28fd2b3a459302ea52e0448bc6164895a62b80ba8f288222a2ace9103c40e9ea45930448bc620880ba94b86be963825e1648a9218dcfd27d24593b01859235e8d3e18d495b2f185fa2aa48e3111990d157e78e78e975a17b85f215748db81e9c05230cbce21ddf363a1484f2f3884b6308b9a491a41a79a47731dc9705160c582))) (q (q (ReplayFast.packedGroup 6 0x3e2a26a83e9fda8c69d62255837a03e428b03d8f2e2f282f20cb825e0a29f4a86999e23f48e267888c3eab7857e3b08982ad3a33eabc87fa202428b03d8f2e2f2832e0978a660318c92674a71617ea44e2a48ec2130a38a788828a3c0894a1918f76281432fb3a996eab8a44d0bcc0f63cb82f2b3a8cd667442f32f28b36b0180f63cb82f238caada7d242f32f28b36b018a6603d8f2e031aade2a7aa9e9c584c2491894a3dd961d08dc0620f0414f263895612984b612c80f60538e3608d832e8c6a0fa7f69d620bc81022e78f9622ea47a137a3629de9e310cbdf3e72da06203ea16d08dce368698e360d49fda7c78382976a355053c992263895603884b612c8a760538ad665a9926212a5660df83560d485526338d2e64b414f02e814e0d486fd053c0ba1bf80ba26089922638c0e0538aaa2a8a7167b680f6092961d053c1fe2998a7602e8982264898e303895612984b612c80c649186f29c5a5662b68ade2b8814e2ad833664e8efa33683ee08d8fa67c49c427f59ee66ae9a9d053c98e2648c0e9c5a5662b88ade2a780ba1bc80f630c80e212d84b23ab8c3e389ab4e05383fa194a376587423785b81b274c414f0ef869239487d5038c0c603d80ba03882360cb8072097814e1bc8b42587414f02e8d6a03882361eb85e62608c32303814e12d80ba21386162d886f1213c1de02e8f6e07f81ee02e8a590cbc23602e86f20cb823612d84b202e8b15212d9263e999b920fcbe6272461726080c62fa90d236b8ab629b924513dc00a3e543c304084f63da8f66481a47a6a28c16106432f1eb8c0e30c85e602e823635a861620f80f612984b21bc86fe0f0832e159483f32d95e636e461703186161bc45e705384b202e8d6a2d645df02e8d6908dc0e21eb895605384a612d84b202e85e608d883e93485dd20fc84a7d7a11e737a08a20fa239212c84a70b81b27ca484b17ba106730a06e87a883f20f976d191c91a8cf9fba891a4d217ba1f108dc7ae0388c3205384b602e898208d891a19185de7d246472469e7a934884908dc7ae26080e230c8c0e12d80ba35a825e0318616186a5127d28bea08d8efa3f245e703887ae0978c3230384b602e85e679ea4d235a8646260884a2faa7160a2484b1308ed5191c0ba1798d6a038a4d205384b687c9fba17ba245179c7ae038814e12984b612c80c603d80ba177a6861798e662d28cc21919fb606c884d191c0f61798bea157825e0a28eea7d245df0979f363f4a51238985de24699e20a2a33d177c0f6acf40e302e8d6a038428b2649119038c7ae30c8c0e12984b612c80c602e8ff626489820a28e1a913acea0388c3e29b8e2617791a621245df1918616190aa79038c7ae3fd89922638c0e02e84b212d84a60a28e1a9138aaab3a80c603d8b4a5d48cc63338cb636c8cca158863a2fb8a56177864a1bf89160388b0229c8a85245c0f61bf8b3e245a6b5386c99226380f665b84ea38c8e1638d8aa22b886fe1bc83261a4832f1ee961d0a2c7ae3fd89822648c0e12984b612c80ba0cb996e13a84be79e8e323868b9a03d86fe1bc83263ef85660a2961d0cbc4a612d84b202e832e387acea3f086f10cbc7ae30384a612d84b203180ba2d28e32b3a8fc25d4832e1594ff71eb8c0e05384b67ee9eaa17fa33e913a1f13f0c64619085650cbc32e1bb42370318aba08d4fbf3f0856d2c5e6b61bf47af02e814e1eb99d235aa33d296c0f62c5495b246a33d1ebcff612d80f602e8d6a256900209787ae2cd8a591ebcbca03d87aea42495b02e84b6053895a3fd8d6aab7aaae03d80ba13a81ee2c5c2aa3ef8b164c593225b59319403cfbe2c593164c8a3064c64b170b08b153efd51a3ef9305400d9d213a4fbf9f2950d2c5c0f655ca7ca55742ab03d82ae40082aa605982a2c58fbd400c0f64fa93de8c193e13fece721a444eb13aa201330ccb633085653fdd06a05384a612d84b202eaadea9d8fd2906a4a29e48ff61b08d6a1caacea19185621598d3236e89d22d6439b0e683913fdc7be190891a674ace9256c95aab7a9fa1774b5b75181b2860495b02e8d6a256814e2d64f6f2fba9fa1bc89be6658ed765b9f4aabb92452d6c16603d8a52674a33d256c0ba12d8bee994824a8f7a8ee1f18aee03d891a1bc85e665b8c92098a4b9142dfba7aa85fe87c414f03d80ba053895a28a8b5a3b586de20d80f627da3a20ae85093b5cb5a25682ae05389f603d80ba28c8a163b58ff6b16952d3b5c0f6a14985240380c62cd8f6e21a8cd69a381fe3adca862d94b5b0b1895b02e80f6053815b28aacc228d97f6b169001053ca3628a80ba2d6814e24689f612c815a20d816606d9871056c0ba27d814e03d8b5a1cb8d8e356895a60a982e3a78eb6544ab1a0564eb792facc1256c9422568166092acd9256c2ae3638d5a03d872e55c95763a7876a056ced6451a5023ad414f2d6814e34caa7636e414f2d68d3236e8c3e3ab8b5a34c8dba03d80ba3c984b60538c3e3fe87ba1778552b459f49) (ReplayFast.packedGroup 6 0xa79826600ca8aa27681ee24d80c22638bfe1eb8e9e38c8796959a6f257b49ff02e836e27ecd3e8fc495b007801600480ba20885ae0db86d20a688260998b0a01c895a276e7265aba2f618f874283449cb0db85ae02e8f320c4499334f8e45260c5ae02e8f32957495b209882202e87aa3a6aaae9069f4d1ebc7ae02e4937276893611f845a22783727b049371f889fa27f436f20c836d030c63e95c80c120cc5ae1fec822280436f1fe8936146851e0a685ae205882620880ba0dba8ee8bd436f07d8832256836e91b47fb24d851e16b88221fe89922608bfe16ba572a108d121e5857a16b8f1627280ba2818ce657e95ea9b1a5f63b14a0702e882291b49cb57d961a58baa5e58d499302ea6da344a29e26089921208d620309fa9264cd12084a31d260c80a1e547fb20880ba07d80ba0a6882620885ae24d836e14787fa91b436f976836d1fec9da1fe895b0dc838a7b78dd27b8493720884c90a6c29a208851293a84c9238c45a837429b20882de0a680a202ea726211c2669e880722ac429b208829a1499ab11b4c316099434b75a88450c5cc9a01f83050a6c52614a851216b8816209882215e80ba24d895a3cca7260c5a572a7f80f208488e20a6834a1b4a74a6b8845a684434b26087950a6d69a0a682220d249835a589824d0aa5e4ce498308e82a2a649ba1084ca625ab8211256c0ba2468526205a8ed24dc5ae20980ba3c58f3224682de24d95fe9d0491b1d0863d245c91671e848a8394917117845a75248e3823a2121169ce120cc7faab4403396880321168831227def271a847e820480b20280ba03da726133480b20285ae02ea72603d8bc222784ca09c851e09488be10c8d66358a74e5828cea91b489f2f0880a16b80ba9c980f61328272094843230a8c4a9d38e3291b8dd222747df2f080f62f887de13248bf754a2ba11f9fc9227dfce755847e8af484f08e9b5d1f7c2722e287dd1ffc7fe0a8aabd212c42a132480b02e880a109811e1ea480b02ea72620248476f19bbe1139bd120cc44e70c480b03d84c91fec8e2739847e7d947e371a844e70747df3548d7694d84251ebe5729c9436f0dba0d100cc03271e45b30088cd10e1e15216c9cb50dbca1a0e1836d1dcc0ba1bacd3a09946e72b1a61601246db2ee87dd08dc45208d44ff11484fd1afcbb21b9431b00d8319104c9f6104415b0658159138c4e202e46a70dca3fd195c6be13246531d580e1192c0baa544647389ab410b5c2e20b5443b10e849d08fc15608f463770d810918ccd42038462ba3284b9185c64ea0645fb2ac8271179e61222745df38b80b9133ce7a13345d7905a6361f8905d15fc3626ad450b14299a1157c4c634ea8c9142da0a2fd44df8f0a9964bf44db026803d112c0fa0be844a0569a2d053c0fa000815a1049a2d03ec14e03e44bf147a435112c4127d682f90e9c6763168e36a698ad62f28ca29c58006ab9ace611283a61a58e5e1368d961d586962a984d9112c44a35683a63168ca2ab9884512ddcce17c9c090e9c756013c30e0e9804e316a4a202443a70e99dca112cd460058f8110bd8e664f9989104df5aa5943a732883a62f3800635f43a73f6804f0138e9aaa0404f1d58d462dd8b9234281e601d86760c38c5a0018c1a77283a620786ea200a7ee104804e1a9a05210b8832816442f118862a25a901218c93b5104c412756844a722441311e85d50b5ccb62bd41d30018d41013cd4601d99fa3169bf601380160c38676727884272a8c76aa08c4a3838e1e72382d617c81d272483da0e99ca671284b60238caa134842e7188d221048c210bfc3d60bf44b7384867667ead8a72744b30978226a7e828e90486da49144a738a86350f0c2c651243bf3728d290e6c22607843832ad8f110dec37a6c0428b2a48e35068e4a638d415b068818a67e414f0658f5903eeca6071a95d038c0ba35a84b60a2815a4008bce99d80ba12d80e2056828a03e90027a984ea32480f605385fa9c58e361428e163c18cd67988a2e1dc40fb12d828a05684ea79e84be03e80e203180ba05399d217e8e361428bce3858cd60e08b92092899e1f28a062a288861958b0222c8ab10e0c15a12d828a1f984e90a2c15a03e80e212c80ba7cd85de0a2a3860e086425d487cea1a8c3e3888e26ab7889e3c043830a2a2fe0e086f219282910e0c28a1de864e0e082690a2cb96093824a46981e67a3864e3c182890e0cb722f28f061b0828b869a2fe1fb88c1095c25666b414f03e814e674425b32f8b49056c0ba35a84b20568e3686981b2758415b03e80ba1bc80f63cb81fe08080e212c80c60dfa63a089a3768f78b461968dc6096ad56256815a1b78a9e0a285a222fa1a1096c0c66748a92174825a3dd437f02e86390d5cbee2fa82561f599ad0cdc3920e6838e7c6432f7cd855d0a2c2c23a840fb03884b612c80f602e8f2e03e8bca0a2832e0bc9f4a38585f90bcce223f440fb02e80f63cb84a612d84b238dacea7d2a1a6678825e7cd8fd2389aade)) (q (ReplayFast.packedGroup 6 0x1209c250c7da5e7dc43031328ff25874213084aae90b4dfc67b983766a741f321d8e5d052c3720e79a6d014d7163f79dca014814a7ffac4207c9c6a1179cd107cc462122a081052c052772971605281f21189fe20e8830230996ea05f9d8d07cdc4e0e8830e73b414b014814ab6284d277285b603085b9052ddca5c581f2118848a821814a82041f377297167369c6a052845e1a9405377297168249ce60b4845a040a216b10814a7ffa23223480522108c6e89696fe31683a27a1a00e023831e3ebaa1a40c81f2671431f0238caa0b4831e0b386221058c4286d85ca1738c2110be38e54587825e043af02e8cb23c387b23b4427798e961d081cb8a43e8ab1052c67612a408b022814a19d80e215584aa02e80f63cb99ca6768dee659414b0228a6699e8b8a9e8408b18b808a01d814a351a8b667586be63b414b22e814a83d80e212798c266c98ee6758c7625aa2b5049c126012414b081969d022cad22b9892e3238926081862e0528b8a2da82760eb8c1e3678e6a0228112164842e1fd89bd164c112a388d6a16446bf11e99610ebcad22b9892e08180ba3238a6e2998e3e2da8b8a09d80f60eb84a61bf99910ebc3da0eb87f63cb89be66542072998a7201f820518bcb8a2da862eb10827118bc62e01f8ae62b4892e0f4ad0d18bcae62b4862e24b8d8212a969d18bcb8a2daac4209d414b05286062918b822b98b6a2b489aaa2d8d3a317807624b8d82022969e006862d111d8c211198ea11098e1111c45a111994918bd76a3cb8591052cb8a2e08b6a26a80e2052807e2e2814a2998a7208146072e08b6a2674213084845a227444f11398d1177c6067be847e177460773d845a177dcf671c844e70945af1479a6116ae13e11f9f29156e0a69a7a13d121df86121845a1139c390e5c39e0e544e7195836f2078019074dd9e7668dde76540c303088220db882602e8e9a074a4f5084c7e273440c302e80c20db88221328d5208484e61f7823235c986913cdf9a747847e89d44e720880ba0db84ca35280c2212421302e80c2208836e1328d5207d82123188f1a3c582328a1a6921b742130db88220308211109cdea37788bd084c0ba07d84ca1f7823217782110dbc0ba208836e1fe83ce20584e610984f26b99ad612299f513cc0ba0f3a45e02e845e1c19b75109c82220988160db87fa10984e616b83a20f3835202e860618b845e1169c5a02e845a117895602385aa15684f25909d2d156c55a1afa2d518bc606208882613980ba18b86a78858462734462f13980ba208836e18188161fe842616b83a20f383d20d4862e8068462714462f08e895602e808e1af867602ea28a89b846213ca701181c82220988160db87fa109895613985ae0e880ba181a0827f9a09e02386a63eb867640c90ae828460702e84e60db8826181a0921229c69181c0ba139836e20888161fe842625585ae0d4862e181a8811afc8d242b805e3d8462f02e84e60db87fa0e89fee1229c45181c0ba32a862ea508fae181903219d90ae7958c5a83545af0f480ba16b891682a45af02e85ae8aa846274045af24580b916ac67602e442710984e72088771109c7fa0e883ce0f4836e205882620880ba10985aa31684e616b845e1229c6a08e99f516bc5ae881823a6d345af16ba0028849b2e82084f2b62867688245af08ea4526b544e7139884e88544e702e84e608e9bad156e22608e9b75139e0921169ce5109d1161fe83a2205882602e8c5a01f842619f89ae077867693c8205109c0ba109836e205882294484e63c58eaaa8c44e7205836e02e80c21098822156a8821e684e5156c42615680c2a2e8ffd156c8160db80ba208a881109cbf20db82da205882202ea99e1098f7aa3b8c0a28daabe2949d3a238a299109cbf202e84262f291f2aaf91621568b065fc442702e882209988160dba99ea18aabea8c436f0308e7602e43337388dd273a42339e88252109421327d86de8f6a285030c23220580c20848822a3b96ae3d3423308480c227d8816a45421303089f616b82123c58d8a08c8a2a28c836e0cc86d295c8bbe3018b061af82a2500940a4fe8a622ecaa491afd52a54e930a1af95311b4cd8a1e98c661d3954e1b495451d3c2a22f08c062ce93f11b4ccea2c4aa490ccc2120308a3228a89f60cca6da613436f02e8d621ff833395c829b0cc953508cc5ae08487960308a3208ca57220c880908cd4720a89339084c5ae8bd8832084882202e863e358a699074c1d202e421302ea72608489820a685ae205882620880bab28907e3918d3e15da65a27642130a6882620880ba2469761030c36e02e882216b86d2272829a209a7265ab80c218fa2f61d39761030c0c2208836e02ea7265ab8c9216b86d22728d5a0a6882615e8f161ebaad603c8232084a00908cd6961e58e4e396877e382a60243990a208c933a5bc934508cc2320a88edd1dfcd160a88a61030c0ba20885ae0db86d22728d5a0a68816209895a27f8a263a6a7263d0877e2f38576) (ReplayFast.packedGroup 6 0x224a3528d28dda86343032fb8bea1f5426b04480ba0db8356044849e046a41229980ba1bc864209a87d609284b2788827756f830109ac112127811a02e8275047c11e1eb41f3904839e2b28b9a3a9a461044c42a044840e1d541131d5832e07c81122f38f82047a71a09a8a9aa29432f10a87562018e2e32c8c52031836e0eb8f0a2f48fee2b78b7235e81129c689a621b92b907cc42a20687120cb836e10f99e20448bce19181f110fc42a20687120db9f4910ac75610a8dce10fa6ca18c836e005acc6869846a06c9c4111ac36e11a9d6110fc01a10ac42a1e388021e487a23988786143867610f81111e4cc5639d878510acc5238d80062998bca306843210a80368ea879221d9e223a9880e04447930e98632646478f1e382621e487ba04447930db89751e3c36e20e879219d983e1e3959202447bb3148f9d18ec36e7d2a512b3a45ff038836e15fe1328948dee89743f7031854610783f60808b6618e43f7038854a127857e1f483f6190836e21e889287d85fe7f143f70db83f6129aaf115fc36e1eead1615f964ab3a48938d6a19a3748dee868430b01f830921edeb67ae8dd27ab484f03d84ce3a5884d21dc432abb8c5294d484f03d8bc2a67884b099896209c483332489f90e1c5f20e1482f0699ac920ac36e648997a17b9995209dd5a37b9d4d208dbd606c9da9205cc862b0480f2e3a5529e48d6e38e480b2029b6e8b388d28b6480b2029b6a235a2d1202c8ce22444e33c8847711d836e030880a28084cd11dc4e20db880a03084760f584cd11ed95a5a09956374995d11dc36e030882a20588261528546138882202e8d1e2028476254880e374847a852480f5b99db911ec48a8de4477203847a11d8dee740480f20b8472203482f7548de2752482702e881639d88230db80c220284cd138c36e20280c213384e202e8da60db8265138c36e13880c259380ba205836e0308dfe20a481f3bd8dc5205c0c20db880a131480f851a2aa378a2b9202c0c20db899a02e82669e88bce2e28b7e2e58e5615746c7815845a72844e799ea572921443f02e82623df436f10f8d6a03080ba098836e19d83a6963807e1b18d369c681110dbc36e0448d690dbcd6a02e84e6314880a10f826220780c20db89aa17487850dbc36e35a480b10f8d6a20780c202ea4d2006879110fcd6a207801a04480ba2038d6a20780c202e84e610f80ba3a1880a1e4480f19d878d202e422079a4a10e7df360e742ab03d82aa40347ffa6293051fec2be0b193351fdcae629b8f551f8c0c63ad414b802838a052471b74e9d363749d3d184c0e20ab8fce1cb842e9eea556448912e4018fea1c6861210282ea04247df6cea8ce69f47af3ce84351b1c8b6203466f5c4a59e5c343c303d86c61b283c1199c3e217045b33f8950d10ec43a37a8dde7f2443b7eb8dd27ec41f331481f1046c5b21eb80ba10e80c603d84c27d28c868f1ace69c58e364918a925878f76046a3de08989be776818273c45b31eb843a93499e216c82620979f363f48e262e68c3e30b82f294480ba03180f6587839a0a3811a21e8d0116cc7ae3f48e267cda4d29448262097843a6788b9a16c84969048e06b0f909516cc7ae38187ae3f480e2042a4d210e99e23899f360bc81de944826209780ba03d87de199866e16c837e0a3a9fa2758b022cf891208b466f03d91aa587466794480f6199866e0eea3768bd47df1eb8fd20d490951ecdf6e604a2351ebc43ab3aa4e610e996d1e5cc0a2d9427703d82761bc443b35a843a02e881e030836e1e586361e1991a10f8c523219ff29c592451e5c36e1e580b910ee4e635a80ba030836e1eb843a1e447af35a836e03080ba18d879739f8676044878f2f3878d1e0cea63f4a7911dfc0f660aa7ca60547732ac82691d8caba3c4466b275828d16cc66a078450f20b850e11e85b284b443f10f9e39143c50e701474f2f389a917cc57a7a885f2756847674483a675845f315e847a11ca2c20e9a35d11bc1a66ec443f10f9e769c29f1611e85f2a8b443f11a846e73985ee10f45b379b85f2843450f73285f273b430303d8f2613a41fb18c80c62fa86fe0c08e361bc8a662a5820239c87be0c981fa158a4d2abe86d22ac811a18aab0e2e641fb031828a1bf83021bc8e36299820207f84f21ef8e722a58bea18c85b21438c5a07e84cd143c3261ef8e722bca4d21a443031bf83ca169863200186f235084ca0c0851e143ab6d1b4cac63fe46bf6aa9a7a0699c191a9cac61a44633001869618c86a602e881e206804e25d46a703d86f2a7e961d18bcfe654145df82d845274345cf1d6ace21de44bb12e946613345cb7e785f687745b71779cf513dc4f647f439f1918b990dcc39e0dc45ab7489d1a3749d1d164c5aa7284023008aaa6012457f03d8761155cc2a10c44f30928b410ddc3767b044832ae8f01117d9fe1169ad1105c4167fa835e6b844170e383626a8439f0e7a0260d79b710e7c38e15f43737e59ed20dd9a850c7c4f20c7848a)))) (q (q (q (ReplayFast.packedGroup 6 0x16f8526146a01a82b800a9768f9692aa2a903fc01a01880fe6d782aa09b83e2006830f13280c214685bd0aac01a01880fe6d781df885801a0269f8282c860a7a58072077803e13240ff00681c28a640630069dea74182aa01881a66d7406300684ce432801a13284ce7e0a2aa01883520d880fe80640630069d06018817e6d7406300684ca13380620ed80ff14480c216f4063006830e8a288427e0a2aa741806203f84ce0b2a01a025a93a3eb8f9a429a4aa07380c2199a21698ba3aa82c40c300680c10c3c01a133830e0cd9b5e24083e203c4337006817e741430f0069f82885860a7a5801a885a62e934a0b10bfc8ba1c742ab0069dea8a6818a74140c3030a2c10a1c01aa9c427722e8d1109bc01a133426b006a29d097c01a5ab424700687468a8421f006a8460068592119847270b41e703188f1068caea1fd414b006821d046c4763cb41130069f4d042c01a09b40f70069e9d038c01aa6740b70068265013c14a01340930cd87dd013e00a0139aae69f404f0e392f1006c11202d80f602d80ba0068696206804e024401b00680e202d80ba069825d006c01a02d4093046826a0248c5d038c0e20db9d61038c0e202d811203dc65610381e5038c0b602e836e316830e31383a60f284b673c40b7044836e068865202d9d623ea810a068836e02d9a1e75885d274c805e9349cce1949d5a03d818e07081be9659bea72d84aa71085ee0919cf24d9a4fa3e89d4e40e90ae37489564689d5d02dc1a60db81a2044865209d84560aa810a6ba98ce6329bba6a7810293485d20188c7a6ca9b860a180e221785ee13f84d222e9b4a0d4acd60a29baa02d836220b4277194810a0db81a609782750aac10a0db865211b40e3038810a044836e6ba9bb20a1a67d068c10a0db81a26ee81a675841a303d81a2587427712a81b26c442633e2ac35024c99a9708091097c10a044836e6ba84626ec424768786820d7a51e717410b042836e091ac4201d972272d826a0388825091c10a091836e73c9c4218285ee7589c0a9349ccd079c1120db81e5091c1120db82461bf80ba20682fe25c4247044836e0f883d6079c9720aa410b0448276038824604281e60f880ba1bf41e70d38276091836e079996e0df85d2091836e079827602e996e01c882a130834e04480e204280c603d825e0988356394855238d835216988ba0378a762c287b28eca6ee26f8f4a1b78a520f0a6d25c0a3390d5c0c603d961ea79879d079c34e0798e1e3f487e50d3c11209d80e2091810a02ead8609d82460db99e2b3a9f4a077807202e80c603d961ea18825e2f28fd294482f20e68e5238984f219aa4e109dc246044836e25c827611542ab038810909dc40e19442470918076aadac420db81b28694247b10807609a80e25c881120db824683aa0f237ba061091ec4201d824609ae8b604642470eaac420db81b27fe97228638caa040835203d80e2866832e31a896637a9dc686089d24688a5625588ba240885e85b41f30f5a6cd046c1120db85f2866858672d411307c811a091811212580ba0db8355091c1f2585811a0b182aa09a811a07c82760ab80f61cb956e0d395761da8246565434f38d8a760ab80f655b86ca044849e038849602e80c60dbaaf639c8d8e3c18ea6205a7161668c9e95488362578d5e27d9fd297f99868c4427704480e2125836e09d42ab04682ae07c836e03d82aa53c875e171a1e2592834d0d5ecf21bca1321fba22d0d3c36e8bf42ab09a8baa04682ae3f382aa9738b1e04480e2125836e44d912e43090a23a0a8f637a8df686642ab2ea811212580ba184426b09a811a07c836e03d82aa0d397c28e0875e8d142ab04682c2046826a07c811202e836e4f2869a1d786f288b426b09a80f6a898119091cb4e2d481120388496102836e1cb876a857a2f21c98dda40291463b6411b07c811202e80f604682465e19616a5842470aa8246046811202e872e0d597820e797fa6e48b224f9439f2ea811203880ba0db839e954874e24ea412250872a603a7ce60d439f04480ba038839e3a78baa1cb886a5f8a8fa42da5023ae439f27d8a2228397fa972980d0d5d60e09142ab04480e2125836e38d82778d7a1a6376a3624709e3109ac1f2585424704480ba03d93e260a8e9e046977e102872e60986d62cb826a60b8246525a8665448d9225f866d09ac11202e80f660993e21df811a5df81f203880c60db8e72abd8f064708b5654483c620da552220861a9c587228bf411b04480ba03d826a04693e109ac26a046c6a2188811212780e212580ba0db86f2046857d09ac11202e93ea58993e507cc11212780ba07c8e3609a827607b836e67799e212c82a909dc36eb3a864213a426b07c8e36044849ea0f863907cc112127849602e836e07c854a09a8b621bc89be04685fd09ac11202e81f212583f6151849e046964e0fb86fd07ccbca299811212780ba904830209a87ce1f5824a12c9e2207c827509acbca2998e8a09a811203884960db832f) (ReplayFast.packedGroup 6 0x6af4b43003a97d0adc00e0ad4b3f00395d52cbc00e49345c300385c116fc00e16f45bb00385b92c8c00e45f4b1700397852c4c00e5fb4b0700395052bdc00e5fe4af300397f52b7c00e6034ad700397092b2c00e4f64ac700395092b0c00e6024abf00393dd2aac00e6054aa700398192a8c00e60a4a9f00398312a4c00e5ff4a8b00395dd29fc00e4f54a7b00393e5298c00e4fa4a5b00393e1293c00e4eb4a2f00393351bfc00e1bf4a1b00398391f5c00e1f547cf00387cd284c00e5c34a0f0039389281c00e5454a030039511276c00e54349d700394c1272c00e54649af00393051f2c00e1f247d300387d1269c00e609499b003982d260c00e5df457f15f9a911edc836269476f771818a860408b299808a921457f6c885f615f474b1cd834d1b6c74a00246b324a82990aac00e3cb82671ed82665da82a91abe5720a645f3250a70e0a645d71279b6e1c08505171ca3289844d7077a7760df429b1db84d6260829a1cd85d5135c9821ac86ad0a6c4d626686da4b5876e0a686f294485c617c46f300386f1135c4d627593091dbc76e0a684d61e694e1135c2ae260429b0a684d6618829a13589821cd89aa50282a61e6953926ac00e3c9834d135c9820ab89ca26089aa135a63a4c289ae1b689da9f2952a2cca8422f7952227fcd5e00249db1d1898126ac9aa98e9531272c9d650145d70ae94050a6c9ca0038eca1db8bc29bf89822768a3e0a682ae17549ab26a9401276c76e2fc89da61795360f1984d276c00e1db8bf261b8eca3c7a72226089aa54c9522a829529275c2ba26049cb1e6876f1db898126bc2c226049ab0a98981266c2c6260c00e26086da0af93d1260c00e1e695020a893d125fc742002476f0b186d91abc6ae50046db00397de0ae93fd175d532135c4d617582c654b44d717586da135985a25f875a1db96165e3497fa1993fd135c6da13582c250246db1758dfa98e978e0b093b1175c6da175879a9f29529175ce5a4fe930a4b581ee17597ae502a3b698e9102ad493b11b6c00e2cc8bba44f87361e68dfa5388e721e68b322ee8a662f8827209486da25dc66220349532549fd925ae042234a029259c00e44e4963107837d256c24a0a746371508635254c60e7af46ef00386ed252c00e56e82ba4cc493b20d89f124dcb722e58271246c00e5874917003a961197e3d2132401b006865d244c01a99942970068295212c01a21248e30068ecd09ec01a09e48db006a48d0d2c01a0d2448700684851f6c01a1f644bb00684b922fc01a5d942130068211156c01a15644470068445177c01a17745fb00685f922dc01a9c040330068031211c01a21144bf00684bd0a0c01a0a0431f006831d109c01a109489f0069a81157c01a15742330068231224c01a94f46eb00686e921ec01a29e48770068d4d0d0c01a0d0485f006aa3507dc01a07d483b00688d903ac01a03a4837006a8b120bc01a29f482b006a4f5085c01a08540d700680d5209c01a3cf45b700685b5207c01a7df481b006a441205c01a95841cb00681c9203c01a6ac480700695cd1edc01a1ed4803006a46d1fdc01a3a347ef006a34d1fac01a28447e70069fc11f7c01ab5a47b300687e91ebc01aa2a47a30069eed1e7c01a2af4793006a7f51e3c01a93f47870069c511dfc01a7b347570069d011cbc01a743472b006a2a11c9c01a89e47230069cf91c7c01a7774713006a2091b4c01a8a446bb006a0a11a8c01a84e469b006a2811a5c01a7784683006a14919bc01a8ab466b0069d09199c01a7d046570069f8d194c01a7bd46430069c2118ec01a7dd44cb00684c918cc01a6ff462b0069cbd186c01a8714613006999d17fc01a89c45f3006a1a9166c01a6604593006994509cc01a09c4587006a29515fc01a6d6450f006a14113cc01a88444eb006a14d133c01a6d844c70069f89130c01a84f44b70069cfd12cc01a68044ab0069f79127c01a6d544970069d7d11dc01a883446f0069c9511ac01a6bc44670069de5118c01a6f44457006a0a5113c01a7f9443f0069c6d10ac01a68d440f0069cd10fdc01a6cb43d7006994d0f0c01a74443af006a2a50e9c01a8b240bb00683a5003c01a02e873a11d800d0e9d0ce373439f833a0d90e6c94aac7438751b8766a53437f00686290dbc01a6309912116844d0d5c01a9e8434f006800d0d1da9a1ae86850cdc532207421b086852e3de430f31c836233d42ab0069ec5099c01a0e140c31ef86d101acef6018c4763c7400b0068062851806a00680c2018a146002a2ba09994c62939b5d099c01a01884c501ac19a77a4063006806a6d7801a0189dea002a2ba03094c60d183ce13240c300680c1018c01a01841df00684c5030e29a06d9d05002c01a741800a00681b2851400b00680c2006800a0f38266b05a2bd018c182741400b006806200283520c384cd002c01a00284cd03fc79a05d400b006800a030db5e01ac01a0699d05002c01a01881de00680c203f80627e08f860f886667a5806a)) (q (ReplayFast.packedGroup 6 0x22e888d0a6c9320a6476b24882991d5c9260a6472f28e82991c9c8fe0a6472324082991c7c86a0a6471721c82991c2c9060a646f723d82991b8c8ee0a646c723a82991b0c8e60a646bb33e829919bc86e0a6466b21f8299199ccfe0a6465f2478299194c90e0a6464323e829918ec90a0a646332cd829918ac8aa0a6460b229829917ec24a1e345eb2f28271177cbea3d445cf9848f49085c82e085412b0b78129131df5e17a9f450b4c4c66e6427f0b486f60e3827d0a3cc0a0a345cb831865d16dca460a645b3749ac8e77e45871619a060629a39161c19606b9bd5156ddf2745817e6db443b10e836280c8dd280d4473193ab79110c55a1b184721109c750ade0ce23288d66b6405324a829a0ad85860149afd161c8ca2359af90adc92a0ad829900cc0321f4453b23288d200042b785c9b02233a1650a9c5b20ad943a0a98aa9143c98eb0d445b24a845a0a644c78ca88d28c044978d29bb2234a311123c17e1c6445b003848e114845a833448f1238585121c486161448f74d845a83644877ea847e74d44672d884e1118c19e06d9be9114dd2a6839d3624a8c19113e39a0a6443f2908299103c5ca1c943a7108837d0bbc75a07382ee44783850e5c5ce07343939c981490dec99a2969656260434b0d281be0639dc10d2da4e0669b0d0c3c9520e942eb6caa11206a9ccd0b3c11a0b2c70a785409302483960e4837a6a442ab20286b1073c1ce230423b09280b601c878d073c76a1b84133143800904ac53a2f640db7749b3e05f9ce5023c96a6b2405f0b68bce03885f9015c836267405385888d285c4033b5287c9003c05619b800e2278032014817e0d240330038056227803201482aaa46805e1348526153852e12185b617081320d4808e114844e1ae9642a4d881e3eb83e640c821221985de17b8a761b087a1023c35204aa3d65d3863a194877e210808ea4d8fae42981ce1c586668ea84c5017c5ba0aa400f0aa8886118800e14985b9003c0560aa8886118a91a10f80321c880521908c7e0b28842227974e1e1808e0d7805e1d588d232a85ba00384d219aa93622d8d263eb8fb63ee90324278f5e40699c6036830e392a85d017c05219082aa17083e6103860a17b872e18ca4d218a4057014898613240530aa857a0ba8052356823a1238fd6422889e236878602380321c8805e17085ba0d483d20f284d21d5840e22d82ce2348fae3ed90323d799c603680562eb8a8108ec1a6227405322788da00c823a0aa800a01484661c78721119c5ba147846619a8dd21d5446716e851a134846605fad8a125471f16e817e146871d119c5ba05f851a119423b36082a9014c2aa36082aa002889e00c80521f7823aaaf405301488e1236c2aa0e888e1227c98622786ea236488704e880d00cc03222189870aa85ba146880d221c676132449f1278b3a1a5484f02080b500cc84e9c98886325868200c8c1e2274033213a72621a829a22189962638c966a98f321a082aa00ca5b62de403330787ae2358031213cc96213a486222898e265898627e8b79308ca321278b3a28c86952dec29a1eb889e2358df24b78031113c44e1148785155c98e1554b3b065817e12d492f2e18b7a2e58e91213c5560d3a5720464557aa280b50b0c92e0a640cb15582c203242ab0aa884e19b86ea0df468332589f919bc0ba9c9450f308868237b866d11ac46a309850d1d4c7522ce84c206b846d2cec1c606a84b51d4c46a12781ba12c405313283ca014469306581ae11840f303c811a1bf84a684c81b273c462f09b8c92305455718b94150c5cf121a482ed0c1d64e03a81132a1891903cc7aa155826e0448bc202d80720c180f20c58c1503cc98e1d480f10c1cc062ce80f1044c7aa15582521e68306044837e593816e470a9fe3054113155826e02d8c2e3f48c92044482314f964d044c6fe04443072f0855609b80120c183173248c960c543071ea830609380121558b8a2f08b9602d95aa0df8be212e964e15191c209b8d3e1be8f1201847b310886fba1d806119fcb461ec867e1be877a208455702d80e2b05a43e0388bc23298317a7688490c1c25202d882e03883160c185560774c432ae84e126dca7e3578a611fec7fa2cf82ba4d2462f26d8af10b0cbf20b0862d309c8d21a84713a13896513cc71211d88ca13c4c233768dd2143401b24a801a0a644e736284e5306c8d20a6461363099aa1c18611305c26eace837d037c0de0a64bf712b89a1228c8a20a646db35886d92f7d7461324bbb2ce829926ec9ba0a6454f15385360df4b8f1e6a7b205d4b8388e835a80b400f0038d850c0c00e0c047ff00387fd1fec00e1fe45b300385b12ddc00e3e445cf00385cd10bc00e10b41fb00381f918bc00e18b44a700384a5095c00e09548c300388c1231c00e23142ef00382ed0e1c00e0e1417b003817926fc00e26f440700384052d9c00e96f477700387751bec00e1be4b63003a5592d6c00e9bf4b530038f291dec00e1de4b4f0039d892d1c00e) (ReplayFast.packedGroup 6 0x17806e99e963e0b682f200984ae02f808a1c986c6a3999d2a409aa62788306564408b02f802612b805ea3882da0218ca658fa67a0bc806e932808aa409aa6044812618a80de27c8a5211241272ac8125044c112ab7879e18c862a03780aa0a68272ab68b7e0928a4a2d1811a05c41130bc8112a40856a15b832a0c98ab2192a4b9036c62a037832a22d40bf017a67a329808601b879a2f8802612ba8e218c963e932808a0b6879e139a60e037843e22e964e05d80ae94585663bc8061009c2ee0b68086329963e017a67a0bc806e18ca4ca022802612485a60f483a208380da0cc894e228804a38080be2e8815d0ccc2da29486de0a6860a0be862a2ac85ce0fd40db036889205d40db0bc86322f988a2302829aa8f89c61e7893635580d9083c05e0218ca658f82da932a67a01b82ee00985a60f482f2217820d0bcc02a07f8771083c79a18c804a18a829a10f8176058ce02057c7ca1de9789009c2ee329808658f808a0b681de0bc80261e6964e2f8805e99e8ca6021806e18c808a0b6a516057817610881e22b3820d057c62a10f8162225402700a833224680262c9824a05784090ccc0b60c1c78e593824a11742f3017a67a0b6879d0bbc05e99e8ca6021806e93282da0b2c0de1e7405f01780b5036c0ae9458b4631085da05c405f0178ca6021963e932808a91f8a9a2a3871e0b2898e00a878e2df893609782da0bb830612483ca16983d20e882f202f8466983a84203683365e2a4061de40db203848a03681da0698331122c7f223082a205e4467202811a22c831a38087ca5e242f3a8fa5162e3a2e20bc8b4631081710c1cb7e24d825e00a81de59391c294584660c18b460e595e1119e60e1ec8b8d0bbc25e0d482da0f383aa07c809a08181de0bc82ee983a8421ec867d0bbcb7e24d825e0b6880ab27881aa4b90d61ec82ee23942cb021805e00a878e91f871e2a38ca60b684e694684ae30c8a3247882fa026820631082c9117c30605d440b8dd819217784e10fdc48e08d43f338d822d08ec25e246420f12491c20cb41e705d85b1078caba01841db6d183f60839b3e076848a67f41db0769ad2079849269f83f618381e269641db083840a132aae607683f5083c1e608384ae5da845d083e386083422329882a227241e713b9aed078e4d208341db1c39b1500fc072081401707982e21e680168dd822208981daa3b803e08e879e078807e79282ab04687910a5c6561b482962e7423b059ad09079c79a08e80168dd82220898afe2be8ae203181e28ec8b262c2808201f80720df84ca1ef83f216981e60b082aa097a581079cc821198d3232d9e7e18981e50fcc5be42484e108ee37608981e205cc4fa1fb40178dd8222076824a08ea8ee05c80161e3423b097879a29486de08ea37608888ea1e6811a965423b08e837e01fa37607685f908ee3760888226076a8ee045803e08e817201f882214680f21bc83f123ac07203983ce169a72607d48e7a689d25234c5d6127855a0adc7066d442ab1ac82aa00687061c082b681c489790488950b4c2d21ac44fb23490750b9c2e60b887ee13e88d31c1870281f44fb0b982e241d87ed12cca2a28d92950bad04e1c082e90e7c39e00644131048bc6234442f339842d104cbc601543bb2ee8b321e142377839e063749e09074c072b5f410f3008bba033810d067c5a21638ad5056c19e27d83ba0568a2a08d9be606e9dbe16f85ba0f383520fa9d767878dea31c9e2613f849a07442370ee815a3798dd637782367869dba0edc3ea16f42373778de627d8a320ee815a28a823616f81b66f242370d4823676d86520f7866676b837e75989fa2e742370d485ba0ed83ce12683ea0749d726f7823676143bb27d869206b819603e9d9216f85ba3758dde6f89bde12b83e66ef86026f3415b10a84b23758dde0ee818a0569a1668485be16e84ae0f999ee18099fd0eecdde375841228a9a2e6799a4669085be16e849a12b83ba0d488e26889a2608dc4fa08d44b3686818a692442b12c818a10a48e367d818a68a45071278506631870e2e6a4126b748db76480ce235873650c8d9a4e948d72b28d9a28348d302d8d8a161c082212455b161855916cc3962d385b10e7c6b20aa8a321c1839d233c73e1cc8a9e27283c62a448cb1e1860b18282990b4ca320b448c70b08a3296082d1230c7321cf8a6122ecc9a263a901176df3600a80b202a85da11c95891dacae22be876922dc29a1ac83fa18ca67922accb601648a71cc873e2a2489f2f08bba301489747089e1223cb6eb12488b16d89b9221cbba16d8c051b9ce722fa86e51f1c9421f1487f2eca6f504acaba04a487323482c11efc73a00346a739c87be2c6832638786a521bc8a227b486b2288299219d0fa03947c722889e5177c7c617742072df8205210ddfe1ac420f08383f5117c45e00348231448821207cb7224b439b2f383990c6c8c6073404301083190c0c5a22dd42570c08255202c8ba29547a322e88891e1c8ba225477f))) (q (q (ReplayFast.packedGroup 6 0xcea04e22389e205ba51604acaba2ca8cba0188129069c1a202880da159841e15c8036013821a0698cbe9f4421b00d80a20368572159841e93b82072f28d8a09e827202d879e0bc8022026830507acada1c281a62a380b5069c7a21e18e42004816d068c0da00580b504ace220ba40db02880da00983a604a80260df82e200d804e01ea8fe1e1889a068863a227868a01e804e1ad81e213882062fa8eea3e240db04a807a2f28026258803601383a603a837e0bc854601281a6a39806e03680f1069c0ea00d804e06990f6079c1e23af41a700d871e28c82cd04ac0260df8036151814d028c02600d80a201e81130df853e05340a30b78036013802658f837e14f81121dc80a205341130098036013963e25882de03c832a2c28125042caba0e0404f3258c8a1a2403700981a609b812a16980360798bfa013885e1c492d608680821f8404f069812a04487261c8802601381ea0d9853204241eb14a8635042c36622f837214787060dd409340986ed013c02604487221c980920d9812a013837214581a6132404f00d81e60248bfa1d6804e2bb8aea29b8b862e282920428fd20c5404f04487221c9803600980921b0864222f804e0d48be21c086ee11c86bd024c35200d81a60448be21c986c21c8864200981ea11e833602441eb069812a009851213241e70448036190a72d069c02604487221c9803604a879a058849a2088325058c37e16986fe12981da0698712738838e707415f05089d5054c4721bc412b04a879a00d412b057815204480362f0843e16d802609b812a05d808605882a2a6589b62359e25057c0362f0885e009a8d6057837d05cc22a2c08e7201841632758b065ce8ac5057c11200d85b610f86c21c885be1e680b605d815eaa24153044803610f87221e681761cc880d04cc73627f412b12f84c902bcc7213f40370cf87fa00981121c886c21c9812a04c80361c78bca29984ca29480ae0ff834a17a8be62e48b965d189f102bc036044871e2948be60098132132826e2f28a6604a87261b086421bc90260fd893612f8396103403704480ae00d872e0584037294898a00d8b7e09c403702b8a52262811204a813200d802608884ca1c882722e5974604681e502bc0ae04a802604c8c2a05c84c902bc11219b8a5204a802604c826e16f84ca00d86c21c88b6a2db8b7202d80ae27c9e42054978a0468319054c02600d812a04487261b0872219081e902bc11219b8a522f98e3600d812a1c987221908026045816a02ba5160ff861605442231c882fe1cb811a05d822107acbe62d187ca3bd9f2e088883e409a90d054c0260aa403700d825e2944037044872e058824a0448c3619a80362bb8a720a34037046811219a8c9e30d8c2e1c8824a04c812a1c986c2190802605481ea7908b560a7803617887910a7cba23bf829d07ac02604486421c886c21c9812a04c811a327866a0548c360928f361a7415330d8c2e2748c0a054832e2e885be07a830e70a879107ac2ee0ff867a19c81e90bbc64e19681eb00581e9058caae02d41330468131057c0c6058879d04cc556057813204486c226385ea2e483a227c415f0bb812a044813216f849a29987220d38be626387261b0864200991a20d283fe0fd85ea094815e093816a13ea516388847217843f72f288910d2c0ae0b7879d0bbc98e325802630541332638a5104ac1121c9872200983f6102812a14f832504ac3f60448722009840a1c9813210883fa0bb812a327834904ac2e204a42ef10281121c882ed04cc026102844a044833e209845e143872610588a604c4417044802610288260cf83f6117841e0b8854a105445f19a8c15112c3f60cf81121c986c21c880261c7844a294845e1468939117c1121c980261c8833e11783fa1fe445f04487220fd853e0468191112c51e15083fa2948db622989a9105c95a8bd440f046a2ea8be8dd28bc43f70fd840b0cf85a61fe43f7009837d0e8cc96a4043771059a720dd9f010cfc35204487261c8802604686fe25e43370cf86ed0ccc11a09f43270fe80f10bfca662aba04d0bbc4e206440232e4824e008415f2e5824a2d341130448026202a582263898a20984ca0b8815e146851eb2782722138ab1057c25e057422363c98ca05f98f9057c15e07387d602d82fe138a2fd057c026132885e046815d05cc85e10d41130448c96263806e09e87a1044c1120bf80b5044cbc20448125057c2e237283be10d87ca30a8bd1049c58602d411302f80262cca43a0208112220812605785a609d415f16f83e6057411f0478646788415f78b8c3e20a4127132879a0318b322f0835624d84be9c881262e385be04783960578936031808605c8ef2081820f1cf880d05cc5aa5e2ace206083e226f9dcd057c7d6103412713285a61448516146842263681e25e28f120e18cee034a7960609a11044cb3290e808201b8c2a02f80ee07f80c62f08026132885e20d84be008843502fc02609b408b39c86f1021e92208840273298086) (ReplayFast.packedGroup 6 0x78835600f80b504fc23a16d802a63680a600d85a603a87f604f8bfe0d587de02d8c0e078803d04fc0a608e85b600a98da1698a3e1e680f204f9dc60609cb504fc1b20669be903cc09a995ad7d02cd2f60ab8a2d00ac02a02c823a1e685b602980361f780f209d849a05885bd04dc136768411705b86fa19840ab137850a1cd80aa0a889d502ac14604f8ac500ac0b208e879a28f85b6029820609b837e0728c0e05d8116151853e05ba756ad2802a02a86f264ea7d1081c5a605d820620341cb072820704382a223040e31cc873e2a740b30b6823a02980360d587de02d80e20938ab23038c3212b964e02a80b256aa47e078a3e9079c0de21141df2f380a600d87de217a8d5076c25e05d40bb33884fd029c0a602e81cf09b81de2f387b902ec0a61ba80ba0df41c31d08085029c0a63dc814b00387420d5824a02140a705280a60468281029c14a0a081c21e68be2052836e28985c22ff80861d0800e0f88846029821205c89bd070c14a13241af358897d052c0ba0528b42069851614781ae0468bce06985b61e68936adb8f122ba8e6e900843230aa7d20c7842e20041af018814b02e8149069c5ba02d823215741a30d5825221e882d067c78a1d98a0d065c07a062c3ba3014167268825a1d5415f0098bf504ec0468e28cb60b5a0c604e89a1055c21e5da844102fc0be268413b00984c904acbce015410f1cc873e27241071c586b1040de7e32d8ee63be82e62ad40c3a07863e25b82a5027c6ae1e6806e00d8a32030813ab1f84de033809e9508c21027c6ae01ead7e00d806e1e680c204eac7e027810a2f3810232587b5040c02e01e81e61e1409f02784de28c8bcea6a810e17183b686040c31ab8a321e6806e00d8026040812a03090f6343878605d807a041869504ac02e0b7803a00782e205aad7e7659bda75b9e0e760a62268f41033258c8a2e38235030c6ae28c879a2f88036042806e03080932f3ac7e39089422b980b222b816a23c8116094839a3898ea602481ce040410b2f38c3218740c31e6806e05d80361ab8a321a580c201e81072369a3d030c4121e1409f163819e168815d024cb9a3ba87d501bc04e213806e146809202780c21ab410387585fe1c3a0bd030c026028812a1e140a300d8d89027c09221380360278d8a1df409f069809301b809228c8a2a28d809e19b86de2bc81660ab9541027c09201b884e02786de12c889a055802217a409f0278036013809228c8a1628d806e146852e042884e16980261328c3217c96124ab80c202884e2a79827d030c0261b88331027c04e0248a32194806e146852e046834e0709aea1c19b79024c11a013806e146852e00d8f8e0eb406f013809202785a68bd8036013809202780c201b85a663686520868ceaa0740c3027809200d8a322858a3621b81a1027c04e169884e01ba3de02780e501bc10a00d80260308102000806e0639d8275b9e0e7829d960d784f501bc036040806e322809201382e2108851624da5961d884e1040c0c2024803628c8a2a2858a3621b80f661940c3024810a01385a600d80260308a322858a3621b9612040810606b9bbe0d79bc1041da526889a26a93835a68c4103062819628281daa939a1d030c10a013849a01b85a600d80260009d926d4822a040835e0889d6d01bc092042804e1698036009806e12680c200086867649b5208a810369d81060409bd9030ca322858a3621b96122b088be025c736624406f024810a01385a600d80260d1806e0258a1628d9611025c036049406f213803627b886eb1f823e2b688b21df806e30d8c9e204409300d89ea00da52a07a810a0138036009809215d849a0258206030800208a835e9cc422b760817e715420710e9e060608719030c0f6a394097042809215d804e126841e07a884e169803602580c28b7855a050d8da19440c30b8875e0e1894a0308782adb409701385a6259409301385a61c4809601381ea1698036009809275b82227ea8cea28181422b74097013851607a810a16984d200d802608180927ec9d6e7b59efe32b80961408fc63d1832218886aa1bb9f5d088c276194a015024c1ea042804e1698036024827619480020d7a0167604093009803601385a604281ea1458be21a1822233b838a0d88bba1b8992a024a005088c10a00d81ea01385a6134a32280b9e062e0a0da32b80961408fc63d1832218886ed086de060609d35081c04e1698711042c04e14980360428a3221b884e08181ea1b7871e58f8849081c04e14980360428a3221b8a1628a8c96322866e09a87322c441eb28c81a700d889d068cac20ab955104acc9613241278058235042c04e1448522149884e1698036a6380db15680020ad849d028caba3368109013c0a2036856600d812a013a4ee15c80f200983fa01e84da58f82f2049412b06880a20368566107857293b803600983a6069820600d86521d486c601381ea009826e086aa8a390816e02a812a5c68f1200d80620fc421b00d875201381ea)) (q (ReplayFast.packedGroup 6 0x7ee84fe838403f015811a015801e01a8046860858e1688a12097803d011c01e01a83ae011804e05785be0f89fba180a24501ac046015800e28c8a3606d9d4e0f08df672d85be0f880de73c87f22cb8845011c06a01180b501ac056013800e007802602982d22d4839d011c056046801e00380461ac80821c781ee015a6122f3806a37185ca1828ad202780160928efa0988bdd027c01e05d8462965406b2f3801e00386b21c7a64a356825e030404701a801e027804609788de2508175011c01e011409f28ca612007809e011c0821e18c969748045027cbce03d406b015800e007811a0b48a9a08b4057984801e2ef809e01180ce015806a02a8a3206280f502ac06a015800e00786b21c780b901ac056003801e0418056033809e2efa6120138a3203d802602085ca013a6122ef80ce0158a3203d80260038c3a33380aa01a857a0fe830101aca3201580ce007806a03e9afd02ac806132406b28c80ce007805603c809e013849a1e688d202a806a78540f7003801e5e6899e21084522e4817e1414057007805601e8161015c01e03d8bbe01540f702780462ef801e06240cf02780fd02ec09e011804e00985ca003801e0ee88c9027cbbe013801e250a7b22678c0e065801e2ef809e36a8b59027c09e007806ab64409f1e6a612013a7b230c8dbe02785be0d4849a03d8a3200780ba17580ce06787fd03dc00e0078bba21a40bb013801e2ef89422678026003855a02e89de2ee829902ec00e007895628ca2da745a0be02e9f91027c04e0078bbe250899e009a7b230380ea2d28ab629b84b9017c53601b404f01381a2170814a0178a26079405f06885c205283ce069800e00781f620084ca1478425013c1a206985c2003801e28c804e0f3805e146851e5da8125017c1a2170804e0f38a32003801e19d8459013ca32003801e1218a3200787ae06885c200781a6013853a0f8885228c800e147805e09a84f220c8839017c1a206985c2007804e14e83e22148a3200789a220c9d4211f883a7d7404f28c804e01781a2069851e003801e1a6868209a405f28c804e007805e1a081f5017c01e7e9847e74a404f00787ad00fc2b20af89ad003c00e00780f5003c03e0188156013805e00f800e018801e0428c8202783e616f807601b8cb636e88aa15387c5027c00e01d809e0fb8141027c01e06481d6051813501dc01e04a405f003801e017830a244404f00f800e3cc899201384e201d85c209940770f983da25c404f00f8c822f380629f4888900fcc82013811a01d8f3200f407701d804e0468bce0078097027805501dc04e0468c8232d803d013cbea3208bce003804e32d807603a8a6a2ad80960f6837e5ca9465025e9ee013407732d8075013c00e0138c4603a80770f98311013c04e2e58355013cc820039b961208c3234183e6099400f007800e01d8b42025810a01383ea040813a19486062688912320813f01c802a039413b0fa8275040d8da197404f007804e20540f3127869210a404f0258076003804e16f80f2007811a425a9122ee8166322920201b40f3003804e16f801e28c800203488a5013c00e01380f204f404f0038096169807600786ba046879a013810205d813a056410301d811a2ee80622d08bce007894217c87c6992899e3bb8ee61c580c629a818d026c01ea4c409700385c20fa87bd01dc0761ce834d01dc04e2858a36055834e01d80962b0407700380f2007810a01d81560138a362858a32947809a1608186169ad0a132825619986ba2f3894217c899e0408dbe1c5870a0318a6a2ae818f179a5162ac418700785be584853617c409b00783ea0268652039816301c891101dc04e28c8a1628d815600787c62b0874a624404f00380f201d400f003804e055c01eb64404f013800e00780ea04d8146075809a2114147168858e1678a3607181ba3798a122cf9a1e75783de1534137007a18206d9cb5013c00e00798721db801e061400f00381360138bce046814628c8885051c992165801e1fa9db2347818e0be400f2d0813601389921118136320804e2078f422f3801e370839a092800e17c8a32055400f05b809a070800d013c01e013837e0178129013c0ea04d8c822f3801e128883626781460138be202791c229a814e04084b9013c1460078bce20d899e04d84e2058804e0538cb636da705058c4a22f3885e08541470078bce20d899e04d84a2194813f28c807504dc01e07380bd03cc01e0f485c205740a7007802612889a101dc01e01d847612a883a17b8c86913861901dc01e01d9f5e17da242939a1b101dc01e180883a93984c500fcbbe9f4888500bc62a0b0402b00b81e243e401f029803608e85b600a801e01d803e30c89461d34077029803630387dd007c02e007ad7d00fc13e08e85b628f879a00a80f26368352029803600f80760f381de25581466fa9e0204d9d79051c0aa06083c101dc13e00a8076051823a2f38b32212414708e803ea73407701c8076201837d00fc02a08e8bfe) (ReplayFast.packedGroup 6 0x1589ae043802605e859a08240572f08be2090809a0438009014c0062ed893e2f58bc22978e9e9bca3fa3ac404f0018046007ca7a00f801d012c00600e8bba2cc803e0128a1e276404b0018047b028039010c0060f18ac500fc79a00ec0060008aa200180020af8a61005c00600f8a2a0058abe00e8a5a0aca99a26b90b2092a5329af84064428a0d00ec00600f80162af8a620288039005c03e00580a600f80161e68a59005c01602d81fe080803e2c882b201089ae2b282269cd8795005c03e2938046001803e3b28406451a50202d81fe0808b2200587ce2a18eb60d0aaba298404700f89ae3048085010c0062e9893e9f3403b00f8a62003803a2b2403f010879a00f4043001803e0108046a7e82f60af8a11011ceca0af8379010c2be2a8403f0018eca007806200f8002245403f0018bc20a8a72298389da2878bb900ed056001401f0a88a05004c0060008a9d003c43e2274007001804600182ba00f400700382ba001400f004805e1e6800d004c2c6001400f00182ae00e400700180421e68051001c04a28d8baa013a9c69a8400300480060468d5e00789a628a8002003a25d000c9a6000800f1b58a59000c0aa003824a2fb811a89180360158bca0258001015c11a01da269007c006007811a1b287d9007d896004ca220048b1e35797f1004c2c628880121008a79004d0b694080e295a40070018092007801200980320238119007c08a018401302480b20048bfe0464013024802602c8746001811a01886fe1bc80120fb83e6007401302d80322f0885e98e87e616880361d18b42031a47e015801202e843e25d40bb03489ce2034013217a63a0b086e611a85a6004405701580721bd86e502cc0261d18092001811a2278a321ca4027024802604640a32c38d5e2158e9e21f40530a88051004c85e004816a083405743e81d202d4027015802602a81ad009cb32001a9da2f08025015cbf202486f2018a63a029a7ca0158aa60f189d9000e4f2a76800218c40931cf834d023c0a2a76402700d8c05001c0063218fb20018c861548d060f680bd001c0ba2f08be21bf8026018808e0b68ca20f2ace69c58e3600186f202b8b32900a59a1a98435023c02601880ba2f080b609c81fa094807a001808d009c0bab64809202c803600940931bf8e120f2807a154800602b81923b8832d009c0ba1bf80be16980c20098b5e7928076023c436132402703086fe02f85a60ec83e202e8be20a28026031807a38d85521bc8b0a13286220ef85ae037809200b84966ed808e374857d023c08e12586ce6ed409338d811e05489c202440c31bf80be0f880ba1e68bc22f88bf20d4825202580c203640bb02d811a1bf85d20a280c601e8e362a58272032824a02e40cb033800222882ca032409732480762998095037dfc67f58dd27f440db21d829502ec95e02e4003000a581034c00203b40cf0008a51032c00223140c300088cd02fc00218b40bb00080c902cc0020e440af00084d502ac0029c940a70008b65027c0021dd409b000a909025c00292e40930008121020c002a9d407f000aadd01ec0026744077000aafd01ac002a40405f0009415015c0021e940530008b05013c0022bd404b0008af1011c0022a440430008a7d00fc002507403b000930d00cc0029c986d900ac3aeb428f8d009cae663299b621c99c9007c4ea06f84cd003ca020008af20f189a5000c04e003801e0008026057802a28c80320be805206a845100cc02a000823a007804e009891201f89a23038606042ad7e0118b3291f402b000825e08e801e0138026244807e2688c0e5e68bbe1819062975a68e029815e0b6810a2f8803a003844e2ee86b21da81e200a811601281f20ea804200c8561000c076013823a00f807a007803a000806e14780be30383ba26c404708e8be2007802a5be403f000803a013800e007803e01b89a21ac849a28c809a01481120da85a20fe8a2d00fc03a007854e147814d000c03a013800e00784ca0df8c0e0008a3201586b2011805e15680f21c1803d015c23a28c8bba00e804e16981ea012c04a007804e08e810a2f88069000c04e00e837e169804a1328c0e007823a0428be200098da2ee805601ac60604f8911015c23a6368bba012801e013810a2f8804601e80e61848029000c04e0df803a003801e00086b2011805e0364003007803a000804e0df85a6097809a03480b1012c23a2ef803a003801e2228a32636809a00080d2171934d011c04e00e806e0098532152837d00fdb52238403b007803e00e8a3205685f2076403b007803a0c085be72880460609db1011c03a16f801e003830200fa17a596995201380be30c8c0e03a81da097809100ec03e007804e2f3809600e4043010aa2a012403b00f835200e81da056811a013800e00789561ad8cf2751a32a057849a7ee80ae838403b007804e0428bce0d4803e2f9ac7e17c8e42992825e28c88b2303816a00e809228c804e003801e25586b633c9d468ca815e1268ce2))))) (q (ReplayFast.packedGroup 4 0x9f040170018a2a002800604c800a1cd800a00780360028006005801e00684b600b869a00c849a04b802200a401b002802e020803200e85a66368026006403b002803716884c100ac01e00a845500bc00a00c806e325806900ac00a00180321069fa23468d2644c80ae43a857a9824023002806601f80323f1903616884c212b84aa31f886229daaae091401f0058022001800a00085a22ee843e007803200d87365888cde00a86f61ea800a0019fa24488e9e1cd80022f0a60e00c85a22f880122ed82422e280b601c802e12685a6a638866039a9e615d8ef205c87d100bc0061a885920f5a78611b402b0008bc22178bba004802e05b880d008c02203440273208059008c00a0018016007803200d8d5e00880261cd82862164027004800a0aba971008c00a00c823e0008bc22f88b322d782020318022026401f001800a36385a2563a609005c00a00482ba0ab92fd004c79a000c002001400b001801e011800a004800600280022728006000803a046801628680262c58a2a2a88ba69a890ba428a711009c0064248a2ab6e87c21a38da22748029002c79a26b809e2728a060438026035807a002403b001803a00f801e0128bf2010804e02789ca01489da) (ReplayFast.packedGroup 1 0x1879a0004007046834e1cc8009000c086001800a00080165ce8a2a16280120ab96220ae93120038ce6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3115:=zu 60 0 [61,44,28] (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  intro h8 h16 h26 h29 h56 h58 h64 h70 h76 h78 h90 h93 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33585 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 4 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1040,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),Z1040,Z1040⟩,⟨Z1652,(zp true [31,37,62] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨Z2482,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2482,Z2482⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1164,(zp true [14,31,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1876,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1876,Z1876⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,37] [16] 0 0 (by decide)),(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u78 Z503 78)⟩,⟨(R u26 Z1318 26),(zp true [19,37,47] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2053 8),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R Z931 u90 90)⟩,⟨(R u29 Z1467 29),(zp true [22,26,62] [] 0 0 (by decide)),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2241 107),(zp false [3,23,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3258,(zp false [17,20,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 0 (by decide)),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.2⟩,⟨Z1097,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1097,Z1097⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [35,37,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z309 8),(m.conC 6 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨Z1187,(zp true [14,37,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk109.1.1.2.1.1,(zp false [23,27] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z618,(zp true [31,37] [32] 0 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),Z618⟩,⟨Z1387,(zp true [21,22,37] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2080,(zp false [3,6,51] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [9,17,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z984,(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),(zp false [51,53,54] [] 0 0 (by decide)),Z984⟩,⟨(R u29 Z1528 29),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u29 Z1528 29),(R u29 Z1528 29)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,27,54] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3321,(zp false [17,24,29] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 2 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1113,(zp true [14,19,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1774,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1774,Z1774⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1207 8),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1972,(zp false [27,29] [40] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [6,18,39] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(zp false [29,33,39] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨Z1408,(zp true [21,31,35] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R Z2178 u58 58),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R Z3074 u58 58) u64 64),(zp false [9,27,29] [] 0 0 (by decide)),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z1002,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨(R u29 Z1584 29),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3436,(zp false [17,29,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,(zb 47 4 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z141⟩,⟨(R Z1144 u70 70),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1841,(zp false [3,20] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [14,35] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [19,26,47] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2023,(zp false [51,53] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨(R Z2836 u120 120),(R (zp false [6,23,57] [] 0 0 (by decide)) u58 58),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R u16 Z796 16)⟩,⟨(R u26 Z1424 26),(zp true [21,41,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z3183 u58 58),(zp false [17,18,20] [] 0 0 (by decide)),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z1024,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1024,Z1024⟩,⟨Z1617,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3519,(zp false [17,51,54] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 4 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨Z1045,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1045,Z1045⟩,⟨Z1658,(zp true [31,38,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨(R Z2486 u80 80),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 59 4 (by decide)),(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.2.1⟩,⟨Z1175,(zp true [14,31,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1880,(zp false [17,29] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,62] [16] 1 0 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R (R u26 Z1329 26) u58 58),(zp true [19,38,47] [] 0 0 (by decide)),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u8 Z2058 8),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2916 u58 58),(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨Z957,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z957⟩,⟨(R u29 Z1472 29),(zp true [22,31,62] [] 0 0 (by decide)),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3263,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1101,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1101,Z1101⟩,⟨Z1731,(zp true [35,38,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z341,(zb 62 4 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u64 64),Z341⟩,⟨Z1191,(zp true [14,38,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1939,(zp false [23,39] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1391,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨(R (R Z2099 u72 72) u120 120),(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨bk43.2.2.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z989,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u126 126),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z989⟩,⟨(R u78 Z1559 78),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3335,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 42 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1122,(zp true [14,21,22] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1780,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(zp false [23,53,54] [] 0 0 (by decide)),(R u8 Z359 8)⟩,⟨(R u56 Z1214 56),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1983,(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),Z1983,Z1983⟩,⟨(R u56 Z2795 56),(zp false [6,20,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [37,41] [32] 0 1 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R Z773 u80 80)⟩,⟨Z1412,(zp true [21,31,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2197,(zp false [3,17,51] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R (R Z3078 u58 58) u64 64),(zp false [9,29,30] [] 0 0 (by decide)),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z1006,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨(R u29 Z1588 29),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨bk109.1.2.1.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3465,(zp false [17,30,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 48 4 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨Z1148,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1853,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,47] [16] 1 0 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.1.2⟩,⟨(R u29 (R u26 Z1260 26) 29),(zp true [19,31,35] [] 0 0 (by decide)),(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨Z2032,(R (zp false [53,57] [40] 0 0 (by decide)) u58 58),Z2032,Z2032⟩,⟨(R u56 Z2841 56),(zp false [6,27,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(zp false [30,33,51] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u26 Z1428 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3234 u64 64),(zp false [17,18,30] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1028,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1028,Z1028⟩,⟨(R Z1621 u93 93),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3531,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 31 1 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.2⟩,⟨Z1072,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1072,Z1072⟩,⟨Z1666,(zp true [31,41,62] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨(R u49 Z2505 49),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 61 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1179,(zp true [14,35,37] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1884,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1884,Z1884⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,31] [16] 1 0 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1360,(zp true [19,41,47] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u56 Z2063 56),(zp false [3,6,17] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,51,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z962,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),(zp false [39,51,54] [] 0 0 (by decide)),Z962⟩,⟨(R u29 Z1489 29),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,24,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [17,23,30] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 4 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨Z1105,(zp true [14,19,21] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1755,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z345,(R (zp true [11,21] [16] 0 0 (by decide)) u76 76),(zp false [23,33,39] [] 0 0 (by decide)),Z345⟩,⟨Z1195,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨Z1956,(R (zp false [23,57] [40] 1 0 (by decide)) u58 58),Z1956,Z1956⟩,⟨(R u56 Z2749 56),(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u64 64) u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,54,57] [] 0 0 (by decide)) u58 58),(R u78 Z716 78)⟩,⟨Z1395,(zp true [21,26,35] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk43.2.2.1.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z993,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z993⟩,⟨(R u29 Z1574 29),(zp true [22,47,62] [] 0 0 (by decide)),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2312 45),(R (zp false [3,29,57] [] 0 0 (by decide)) u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(zp false [17,27,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1128,(zp true [14,21,37] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk107.1.1.2.1.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [11,59] [16] 0 0 (by decide)) u76 76) u124 124),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),(R u8 Z363 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(zp true [19,22,31] [] 0 0 (by decide)),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z1992 u70 70),(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2827,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,39,57] [] 0 0 (by decide)) u58 58),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u26 Z1416 26),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2203,(zp false [3,18,20] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (zp false [9,30,57] [] 0 0 (by decide)) u58 58),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1016,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u124 124),Z1016,Z1016⟩,⟨Z1603,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1603,Z1603⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3495,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z183,(zb 55 1 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z183⟩,⟨Z1153,(zp true [14,26,35] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1863,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1863,Z1863⟩,⟨(R u56 Z2640 56),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.2.1⟩,⟨(R Z1304 u90 90),(zp true [19,31,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2043,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),Z2043,Z2043⟩,⟨(R u56 Z2847 56),(zp false [6,29,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(zp false [30,39,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1432,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3238,(zp false [17,18,54] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1032,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1032,Z1032⟩,⟨Z1626,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1626,Z1626⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3563,(zp false [18,20,27] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 1 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z1093 u93 93),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1674 u80 80),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z263 8),(zb 61 3 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),(R u8 Z263 8)⟩,⟨Z1183,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1183,Z1183⟩,⟨Z1888,(zp false [20,23] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z577 16),(zp true [26,47] [16] 1 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1371,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [3,6,27] [] 0 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z970,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),Z970⟩,⟨(R u29 (R u26 Z1520 26) 29),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3317,(zp false [17,23,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 4 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1109,(zp true [14,19,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1770,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1770,Z1770⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z349 u72 72),(R (zp true [11,26] [16] 1 0 (by decide)) u76 76),(zp false [23,39,51] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1199,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z1966,(R (zp false [24,57] [40] 1 0 (by decide)) u58 58),Z1966,Z1966⟩,⟨Z2779,(zp false [6,17,51] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [35,38] [32] 0 1 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1401,(zp true [21,26,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z998,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1580,(zp true [26,31,35] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.2.1.1.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3380,(zp false [17,29,30] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1136,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1136,Z1136⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(zp false [24,27,39] [] 0 0 (by decide)),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1238,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1238,Z1238⟩,⟨Z2017,(R (zp false [33,57] [40] 1 0 (by decide)) u58 58),Z2017,Z2017⟩,⟨Z2832,(zp false [6,23,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [38,47] [32] 0 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u58 58),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1420,(zp true [21,37,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3179 u58 58) u64 64),(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z1020,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),Z1020,Z1020⟩,⟨Z1607,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1607,Z1607⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3501,(zp false [17,39,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(zb 55 4 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1159,(zp true [14,26,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1869,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z1869,Z1869⟩,⟨Z2648,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u26 Z469 26),(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(zp false [6,30,39] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z906,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z906⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(zp true [22,26,41] [] 0 0 (by decide)),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3244,(zp false [17,20,27] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z1036,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1036,Z1036⟩,⟨(R u16 Z1637 16),(zp true [31,37,41] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2435,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2435,Z2435⟩,⟨Z3570,(zp false [18,23,39] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 0 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1041,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1041,Z1041⟩,⟨Z1653,(zp true [31,38,41] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨(R Z2483 u80 80),(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 2 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1166,(zp true [14,31,37] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1877,(zp false [17,20] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [21,37] [16] 1 0 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1319 26),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u56 Z2055 56),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [6,39,51] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z932,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R (zp false [33,51,57] [] 0 0 (by decide)) u58 58),Z932⟩,⟨(R u29 Z1468 29),(zp true [22,31,35] [] 0 0 (by decide)),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,(zp false [3,23,53] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3260,(zp false [17,20,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 1 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1098,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1098,Z1098⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [35,37,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 62 1 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨Z1188,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨bk109.1.1.2.2.1,(zp false [23,29] [40] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1388,(zp true [21,22,38] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2086,(zp false [3,6,53] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2999,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z985,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),(R (zp false [51,53,57] [] 0 0 (by decide)) u58 58),Z985⟩,⟨(R u26 Z1532 26),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3322,(zp false [17,24,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 3 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1114,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1114,Z1114⟩,⟨Z1775,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [5,20,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(zp false [23,51,53] [] 0 0 (by decide)),(R u8 Z356 8)⟩,⟨(R u56 Z1208 56),(zp true [19,21,26] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1975,(zp false [27,53] [40] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(zp false [6,18,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z750,(zp true [35,62] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z750⟩,⟨Z1409,(zp true [21,31,37] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R Z2179 u58 58),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R (R Z3075 u58 58) u64 64),(zp false [9,27,53] [] 0 0 (by decide)),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z1003,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨(R u29 Z1585 29),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3437,(zp false [17,29,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(m.conC 10 (by decide)),(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),(R u8 Z148 8)⟩,⟨(R Z1145 u70 70),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1847,(zp false [3,39] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z372 8),(zp true [14,37] [32] 0 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),(R u8 Z372 8)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2026,(zp false [51,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2837 u120 120),(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u26 Z1425 26),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R (R Z3184 u58 58) u64 64),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z1025,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),Z1025,Z1025⟩,⟨Z1618,(zp true [26,47,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3521,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 5 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1046,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1046,Z1046⟩,⟨Z1660,(zp true [31,41,47] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 59 5 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1176,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1176,Z1176⟩,⟨Z1881,(zp false [17,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,31] [16] 1 0 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R (R u26 Z1330 26) u58 58),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z958,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z958⟩,⟨(R u29 Z1477 29),(zp true [22,35,37] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk43.2.1.2.1.1,(zp false [3,24,27] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3300,(zp false [17,23,24] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1102,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124) u126 126),Z1102,Z1102⟩,⟨Z1742,(zp true [35,41,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z342,(zb 62 5 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z342⟩,⟨Z1192,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z1943,(zp false [23,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2731,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),Z2731,Z2731⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(zp false [27,53,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1392,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1392,Z1392⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [3,9,20] [] 0 0 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z990,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z990⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(zp true [22,41,62] [] 0 0 (by decide)),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨bk45.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3337,(zp false [17,27,29] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 2 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u58 58),bk1.2.1.1.2.1.2⟩,⟨Z1123,(zp true [14,21,26] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1781,(zp true [38,47,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),(R u8 Z360 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1986,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z1986,Z1986⟩,⟨(R u56 Z2796 56),(zp false [6,20,39] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [37,47] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1413,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨Z2200,(zp false [3,17,53] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3105,(zp false [9,29,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1007,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨Z1590,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3488,(zp false [17,30,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,(zb 48 5 (by decide)),(R (zp false [20,33,57] [] 0 0 (by decide)) u58 58),Z161⟩,⟨Z1149,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1149,Z1149⟩,⟨Z1856,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z429,(zp true [14,47] [32] 0 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z429⟩,⟨Z1296,(zp true [19,31,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2035,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),Z2035,Z2035⟩,⟨(R u56 Z2843 56),(zp false [6,27,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(zp false [30,33,53] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u26 Z1429 26),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3235 u64 64),(zp false [17,18,39] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1029,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1029,Z1029⟩,⟨(R Z1622 u93 93),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3533,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 2 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z1089 u93 93),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1669,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1669,Z1669⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 61 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1180,(zp true [14,35,38] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1885,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1885,Z1885⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,31] [32] 0 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1361,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1361,Z1361⟩,⟨(R u8 Z2064 8),(zp false [3,6,18] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z967,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),Z967⟩,⟨(R u29 Z1490 29),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,24,57] [] 0 0 (by decide)) u58 58),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3314 u120 120) u126 126),(zp false [17,23,33] [] 0 0 (by decide)),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 0 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1106,(zp true [14,19,22] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1756,(zp true [37,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2522,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z346,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),(zp false [23,33,51] [] 0 0 (by decide)),Z346⟩,⟨Z1196,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1196,Z1196⟩,⟨Z1959,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1959,Z1959⟩,⟨(R u56 Z2750 56),(zp false [6,17,23] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [31,62] [16] 1 0 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1397,(zp true [21,26,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,9,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(zp false [9,23,27] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z995,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨(R u29 Z1575 29),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3372,(zp false [17,27,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 44 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1130,(zp true [14,21,38] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R (zp true [11,59] [32] 0 0 (by decide)) u76 76) u124 124),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1228,(zp true [19,22,41] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R Z1993 u70 70),(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2828,(zp false [6,23,29] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z783 16),(zp true [37,62] [32] 0 1 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R u16 Z783 16)⟩,⟨(R u26 Z1417 26),(zp true [21,35,62] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2204,(zp false [3,18,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1017,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u126 126),Z1017,Z1017⟩,⟨Z1604,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1604,Z1604⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,51,57] [] 0 0 (by decide)) u58 58),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3496,(zp false [17,33,39] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 55 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z188 u72 72) u76 76)⟩,⟨Z1154,(zp true [14,26,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1864,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1864,Z1864⟩,⟨(R u56 Z2645 56),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R (zp false [24,33,57] [] 0 0 (by decide)) u58 58),bk65.2.2.2.2.1.1⟩,⟨(R (R Z1305 u90 90) u93 93),(zp true [19,35,37] [] 0 0 (by decide)),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2044,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R u56 Z2850 56),(zp false [6,29,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [47,62] [16] 1 0 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1433,(zp true [22,26,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3239,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z1033,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),Z1033,Z1033⟩,⟨(R u16 Z1628 16),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3564,(zp false [18,20,29] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 2 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1675 u80 80),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 61 4 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1184,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨Z1889,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z579,(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z579⟩,⟨Z1381,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1381,Z1381⟩,⟨(R u56 (R u8 Z2069 8) 56),(zp false [3,6,29] [] 0 0 (by decide)),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [9,17,20] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z971,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z971⟩,⟨(R u29 Z1523 29),(zp true [22,37,62] [] 0 0 (by decide)),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3318,(zp false [17,23,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 5 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1110,(zp true [14,19,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1771,(zp true [37,41,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(zp false [23,39,53] [] 0 0 (by decide)),(R Z350 u72 72)⟩,⟨Z1200,(zp true [14,47,62] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1967,(R (zp false [24,57] [46] 0 0 (by decide)) u58 58),Z1967,Z1967⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [6,17,54] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [35,41] [32] 0 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1403,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨Z2155,(zp false [3,17,23] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z999,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1581,(zp true [26,31,37] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.2.1.2,(zp false [3,30,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3403,(zp false [17,29,33] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u58 58),bk65.2.1.1.1.2.1⟩,⟨Z1139,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1139,Z1139⟩,⟨Z1833,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(zp false [24,27,53] [] 0 0 (by decide)),(R u16 (R u8 Z368 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [19,22,62] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2018,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2018,Z2018⟩,⟨Z2833,(zp false [6,23,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u16 Z787 16)⟩,⟨Z1421,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨bk43.2.1.1.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z3180 u58 58) u64 64),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z1021,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1021,Z1021⟩,⟨Z1608,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3505,(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(zb 56 0 (by decide)),(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),(R (R Z193 u72 72) u76 76)⟩,⟨Z1160,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z1870,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),Z1870,Z1870⟩,⟨Z2652,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u26 Z475 26),(zp true [19,35] [32] 0 1 (by decide)),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1312 26),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨(R u56 Z2859 56),(zp false [6,30,51] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z921,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),(R (zp false [30,54,57] [] 0 0 (by decide)) u58 58),Z921⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(zp true [22,26,47] [] 0 0 (by decide)),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3246,(zp false [17,20,29] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z1037,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1037,Z1037⟩,⟨(R u16 Z1639 16),(zp true [31,37,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2456 u64 64),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,(zp false [18,23,51] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 28 1 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1042,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1655,(zp true [31,38,47] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨(R Z2484 u80 80),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨bk1.2.2.2.1.1,(m.conC 8 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1167,(zp true [14,31,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1878,(zp false [17,23] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R Z2677 u120 120),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,(zp true [21,37] [32] 0 1 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),Z512⟩,⟨(R u26 Z1321 26),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2056 8),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R u56 Z2866 56) u64 64),(zp false [6,39,53] [] 0 0 (by decide)),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R Z933 u90 90)⟩,⟨(R u29 Z1469 29),(zp true [22,31,38] [] 0 0 (by decide)),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3261,(zp false [17,20,54] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 2 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1099,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z314,(zb 62 2 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z314⟩,⟨Z1189,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨bk109.1.1.2.1.2,(zp false [23,29] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [31,41] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1389,(zp true [21,22,41] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R Z2096 u120 120),(zp false [3,6,54] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [9,18,57] [] 0 0 (by decide)) u58 58),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z986,(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z986⟩,⟨Z1534,(zp true [22,38,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3325,(zp false [17,24,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 41 4 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1115,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨Z1778,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(zp false [23,51,54] [] 0 0 (by decide)),(R u8 Z357 8)⟩,⟨(R u56 Z1210 56),(zp true [19,21,31] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1980,(zp false [27,53] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [6,18,54] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z764,(zp true [37,38] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z764⟩,⟨Z1410,(zp true [21,31,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2195,(zp false [3,17,33] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R Z3076 u58 58),(R (zp false [9,27,57] [] 0 0 (by decide)) u58 58),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z1004,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨(R u29 Z1586 29),(zp true [26,31,62] [] 0 0 (by decide)),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3439,(R (zp false [17,29,57] [] 0 0 (by decide)) u58 58),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 48 0 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R u8 Z158 8)⟩,⟨(R Z1146 u70 70),(zp true [14,22,37] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1849,Z1849⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [14,38] [32] 0 1 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u26 Z1257 26),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2028,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2028,Z2028⟩,⟨(R Z2838 u120 120),(zp false [6,24,54] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [41,62] [32] 0 1 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u26 Z1426 26),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3211,(zp false [17,18,27] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),Z1026,Z1026⟩,⟨(R Z1619 u93 93),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3524,(zp false [17,53,54] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 5 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1065,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),Z1065,Z1065⟩,⟨Z1662,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1662,Z1662⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 0 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1177,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1177,Z1177⟩,⟨Z1882,(zp false [17,53] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2681,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u58 58),bk107.1.1.2.1.1⟩,⟨(R (R u26 Z1331 26) u58 58),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2060,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z959,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z959⟩,⟨(R u29 Z1487 29),(zp true [22,35,38] [] 0 0 (by decide)),(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [17,23,27] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1103,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),Z1103,Z1103⟩,⟨Z1745,(zp true [35,47,62] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z343,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),Z343⟩,⟨Z1193,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨Z1950,(zp false [23,53] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨Z2734,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),bk109.1.1.1.1.2⟩,⟨Z1393,(zp true [21,22,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [3,9,27] [] 0 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨bk43.2.2.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z991,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z991⟩,⟨Z1572,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3339,(zp false [17,27,30] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 3 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨Z1125,(zp true [14,21,31] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1782,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u56 Z1219 56),(zp true [19,21,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1990,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1990,Z1990⟩,⟨(R u56 Z2797 56),(zp false [6,20,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [37,47] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨(R u26 Z1414 26),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2201,(zp false [3,17,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u58 58),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1008,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1591,(zp true [26,37,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(zp false [17,30,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,(zb 51 5 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z165⟩,⟨Z1150,(zp true [14,22,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1858,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1858,Z1858⟩,⟨Z2626,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,47] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2038,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2038,Z2038⟩,⟨(R u56 Z2844 56),(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(zp false [30,39,51] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1430,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,20,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3236 u64 64),(zp false [17,18,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1030,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1030,Z1030⟩,⟨(R Z1624 u93 93),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3540,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 31 5 (by decide)),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨(R Z1090 u93 93),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R Z1672 u80 80),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z250 8),(m.conC 7 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),(R u8 Z250 8)⟩,⟨Z1181,(zp true [14,35,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1886,(zp false [18,39] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,35] [32] 0 1 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),bk107.1.1.1.2.2.2⟩,⟨Z1362,(zp true [19,47,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u56 (R u8 Z2065 8) 56),(zp false [3,6,20] [] 0 0 (by decide)),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨Z2942,(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),Z2942,Z2942⟩⟩,⟨⟨Z968,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z968⟩,⟨(R u29 Z1491 29),(zp true [22,35,62] [] 0 0 (by decide)),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(zp false [17,23,39] [] 0 0 (by decide)),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 2 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1107,(zp true [14,19,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1768,(zp true [37,41,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [11,21] [32] 0 0 (by decide)) u76 76),(zp false [23,33,53] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1197,(zp true [14,41,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1962,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1962,Z1962⟩,⟨Z2754,(zp false [6,17,29] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [31,62] [32] 0 1 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1398,(zp true [21,26,38] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,9,57] [] 0 0 (by decide)) u58 58),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z996,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨(R u29 Z1576 29),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3375,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 44 4 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1132,(zp true [14,21,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z365 8),(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),(zp false [24,27,29] [] 0 0 (by decide)),(R u8 Z365 8)⟩,⟨Z1229,(zp true [19,22,47] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R Z1994 u70 70),(zp false [30,39] [40] 1 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2830,(zp false [6,23,30] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z784 16),(zp true [38,41] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u16 Z784 16)⟩,⟨Z1418,(zp true [21,37,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2206,(zp false [3,18,24] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1018,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1018,Z1018⟩,⟨Z1605,(zp true [26,37,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3498,(zp false [17,39,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 55 3 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1155,(zp true [14,26,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1866,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1866,Z1866⟩,⟨(R u56 Z2646 56),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z455,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [24,39,51] [] 0 0 (by decide)),Z455⟩,⟨(R u26 Z1308 26),(zp true [19,35,38] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R u56 Z2852 56),(zp false [6,29,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z883,(zp true [47,62] [32] 0 1 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z883⟩,⟨Z1444,(zp true [22,26,37] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3241,(zp false [17,20,23] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z1034,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u126 126),Z1034,Z1034⟩,⟨(R u16 Z1631 16),(zp true [31,35,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3566,(zp false [18,20,51] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 4 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1095,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨(R Z1676 u80 80),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z300,(zb 61 5 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z300⟩,⟨Z1185,(zp true [14,35,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1890,(zp false [23,24] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,62] [16] 1 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1383,(zp true [21,22,26] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2076,(zp false [3,6,30] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [9,17,23] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z980,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z980⟩,⟨(R u29 (R u26 Z1524 26) 29),(zp true [22,38,41] [] 0 0 (by decide)),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3319,(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 0 (by decide)),(R (zp false [20,24,57] [] 0 0 (by decide)) u58 58),bk65.1.2.1.2.1.1⟩,⟨Z1111,(zp true [14,19,38] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1772,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),(zp false [23,39,54] [] 0 0 (by decide)),(R Z351 u72 72)⟩,⟨Z1201,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1201,Z1201⟩,⟨Z1969,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1969,Z1969⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u58 58),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1404,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1404,Z1404⟩,⟨(R Z2176 u58 58),(zp false [3,17,24] [] 0 0 (by decide)),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3047 u124 124),(R (zp false [9,24,57] [] 0 0 (by decide)) u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1000,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u76 76) u124 124),Z1000,Z1000⟩,⟨Z1582,(zp true [26,31,41] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3432,(zp false [17,29,39] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 2 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨(R Z1142 u70 70),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1837,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z369 8),(zp true [14,31] [16] 1 0 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),(R u8 Z369 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [19,26,31] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2020,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(zp false [29,53,54] [] 0 0 (by decide)),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1422,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3181 u58 58) u64 64),(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z1022,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1022,Z1022⟩,⟨Z1615,(zp true [26,41,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3506,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,(m.conC 2 (by decide)),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z194⟩,⟨Z1161,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z1874,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z1874,Z1874⟩,⟨Z2664,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u26 Z479 26),(zp true [19,38] [32] 0 1 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),(R u26 Z479 26)⟩,⟨(R u26 Z1313 26),(zp true [19,35,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨(R (R u56 Z2861 56) u64 64),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z922,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z922⟩,⟨(R (R Z1464 u76 76) u124 124),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3252,(zp false [17,20,30] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z1038,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1038,Z1038⟩,⟨(R u16 Z1642 16),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2475,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2475,Z2475⟩,⟨Z3574,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 28 2 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1656,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨(R Z2485 u80 80),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 59 3 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u58 58),bk1.2.2.1.1.1⟩,⟨Z1172,(zp true [14,31,41] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1879,(zp false [17,23] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u58 58) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [27,29,39] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u26 Z1324 26),(zp true [19,37,62] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u56 Z2057 56),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2893,(zp false [6,39,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),(R Z934 u90 90)⟩,⟨(R u29 Z1471 29),(zp true [22,31,47] [] 0 0 (by decide)),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,23,57] [] 0 0 (by decide)) u58 58),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3262,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z35,(zb 35 3 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z35⟩,⟨Z1100,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),Z1100,Z1100⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z340,(zb 62 3 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u58 58),Z340⟩,⟨Z1190,(zp true [14,37,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.1,(zp false [23,29] [46] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1390,(zp true [21,22,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R (R Z2098 u72 72) u120 120),(R (zp false [3,6,57] [] 0 0 (by decide)) u58 58),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z988,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u124 124),(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),Z988⟩,⟨(R u26 Z1537 26),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk45.2.1.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3328,(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 5 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1121,(zp true [14,19,62] [] 0 0 (by decide)),Z1121,Z1121⟩,⟨Z1779,(zp true [38,41,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),(zp true [19,21,47] [] 0 0 (by decide)),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1981,(zp false [27,53] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2787,(zp false [6,20,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z772 u80 80),(zp true [37,41] [16] 1 0 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u58 58),(R Z772 u80 80)⟩,⟨Z1411,(zp true [21,31,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2196,(zp false [3,17,39] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R Z3077 u64 64),(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1005,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨(R u29 Z1587 29),(zp true [26,35,47] [] 0 0 (by decide)),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨bk109.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3460,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 48 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R Z1147 u70 70),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1850,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z406,(zp true [14,47] [16] 0 0 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u58 58),Z406⟩,⟨(R u26 Z1258 26),(zp true [19,26,62] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2029,(zp false [53,54] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2839,(zp false [6,27,30] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(zp false [30,33,39] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u26 Z1427 26),(zp true [21,41,62] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2225 43),(zp false [3,20,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),(zp false [17,18,29] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1027,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1027,Z1027⟩,⟨(R Z1620 u93 93),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3525,(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u58 58),bk65.1.1.1.1.1⟩,⟨Z1071,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1071,Z1071⟩,⟨Z1664,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1664,Z1664⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1178,(zp true [14,31,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1883,(R (zp false [17,57] [40] 1 0 (by decide)) u58 58),Z1883,Z1883⟩,⟨bk49.2.2.1.1.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,47] [16] 1 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.1.2.1⟩,⟨(R (R u26 Z1333 26) u58 58),(zp true [19,38,62] [] 0 0 (by decide)),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u56 Z2061 56),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z960,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),(zp false [39,51,53] [] 0 0 (by decide)),Z960⟩,⟨(R u29 Z1488 29),(zp true [22,35,41] [] 0 0 (by decide)),(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [17,23,29] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 3 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u58 58),bk1.1.2.1.2.1.1⟩,⟨Z1104,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1104,Z1104⟩,⟨Z1754,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1754,Z1754⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z344,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z344⟩,⟨Z1194,(zp true [14,41,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1955,(zp false [23,54] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2748 56),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),(R u78 Z703 78)⟩,⟨Z1394,(zp true [21,26,31] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,9,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,20,57] [] 0 0 (by decide)) u58 58),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z992,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z992⟩,⟨(R u29 Z1573 29),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3357,(zp false [17,27,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 4 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1126,(zp true [14,21,35] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R (zp false [23,54,57] [] 0 0 (by decide)) u58 58),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [19,22,26] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R Z1991 u70 70),(zp false [29,39] [40] 1 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(zp false [6,20,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z776,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(zp false [29,39,54] [] 0 0 (by decide)),Z776⟩,⟨(R u26 Z1415 26),(zp true [21,31,62] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2202,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2202,Z2202⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1009,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨Z1592,(zp true [26,37,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2329,(zp false [3,51,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3491,(R (zp false [17,30,57] [] 0 0 (by decide)) u58 58),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,(zb 55 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z177⟩,⟨Z1152,(zp true [14,26,31] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1862,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1862,Z1862⟩,⟨Z2628,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),bk65.2.2.2.2.1.2⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2041,(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),Z2041,Z2041⟩,⟨(R u56 Z2846 56),(zp false [6,29,33] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),(zp false [30,39,53] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1431,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨bk107.2.1.1.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3237,(zp false [17,18,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1031,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨Z1625,(zp true [31,35,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3543,(zp false [18,20,23] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 11 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1091,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),Z1091,Z1091⟩,⟨Z1673,(zp true [31,47,62] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z251 8),(zb 61 2 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),(R u8 Z251 8)⟩,⟨Z1182,(zp true [14,35,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1887,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z1887,Z1887⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R u16 Z576 16)⟩,⟨Z1365,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1365,Z1365⟩,⟨(R u56 Z2066 56),(zp false [3,6,23] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [6,54,57] [] 0 0 (by decide)) u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z969,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),(zp false [39,53,54] [] 0 0 (by decide)),Z969⟩,⟨Z1519,(zp true [22,37,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk43.2.2.1.1.1,(zp false [3,27,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 3 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1108,(zp true [14,19,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1769,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R Z348 u72 72)⟩,⟨Z1198,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1198,Z1198⟩,⟨Z1964,(zp false [24,53] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨Z2770,(zp false [6,17,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [35,37] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80)⟩,⟨Z1400,(zp true [21,26,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,23,57] [] 0 0 (by decide)) u58 58),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z997,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1579,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨bk109.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3378,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 4 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1134,(zp true [14,21,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z366 8),(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),(zp false [24,27,30] [] 0 0 (by decide)),(R u8 Z366 8)⟩,⟨Z1232,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1232,Z1232⟩,⟨(R Z1995 u70 70),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2831,(zp false [6,23,33] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [38,47] [16] 1 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1419,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z1019,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1019,Z1019⟩,⟨Z1606,(zp true [26,41,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3500,(zp false [17,39,53] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(m.conC 9 (by decide)),(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),(R Z190 u72 72)⟩,⟨Z1157,(zp true [14,26,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1867,(R (R (zp false [5,57] [40] 1 0 (by decide)) u58 58) u70 70),Z1867,Z1867⟩,⟨(R u56 Z2647 56),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z459,(zp true [14,62] [16] 1 0 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Z459⟩,⟨(R u26 Z1309 26),(zp true [19,35,41] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨(R u56 Z2853 56),(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),(R u26 Z894 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [22,26,38] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3242,(zp false [17,20,24] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z1035,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1035,Z1035⟩,⟨(R u16 Z1633 16),(zp true [31,37,38] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3569,(zp false [18,20,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 5 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1096,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),Z1096,Z1096⟩,⟨(R Z1677 u80 80),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,17,57] [] 0 0 (by decide)) u58 58) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 62 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1186,(zp true [14,37,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk45.1.1.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z589,(zp true [31,35] [32] 0 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z589⟩,⟨Z1384,(zp true [21,22,35] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2077,(zp false [3,6,39] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,17,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z983,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z983⟩,⟨(R u29 (R u26 Z1526 26) 29),(zp true [22,38,47] [] 0 0 (by decide)),(R u29 (R u26 Z1526 26) 29),(R u29 (R u26 Z1526 26) 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(zp false [3,27,53] [] 0 0 (by decide)),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3320,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 1 (by decide)),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.2⟩,⟨Z1112,(zp true [14,19,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1773,(zp true [37,47,62] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),(R (zp false [23,39,57] [] 0 0 (by decide)) u58 58),(R u8 Z354 8)⟩,⟨(R u8 Z1204 8),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1970,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1970,Z1970⟩,⟨(R Z2783 u120 120),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z724,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z724⟩,⟨Z1407,(zp true [21,26,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2177,(zp false [3,17,27] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z1001,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1001,Z1001⟩,⟨(R u29 Z1583 29),(zp true [26,31,47] [] 0 0 (by decide)),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨bk109.2.1.1.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3433,(zp false [17,29,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,(zb 47 3 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z139⟩,⟨Z1143,(zp true [14,22,26] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1840,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [19,26,38] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2021,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z2021,Z2021⟩,⟨(R Z2835 u120 120),(zp false [6,23,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [38,62] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u58 58),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1423,(zp true [21,38,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3182 u64 64),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1023,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1023,Z1023⟩,⟨Z1616,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1616,Z1616⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3517,(zp false [17,51,53] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 59 0 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1163,(zp true [14,26,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1875,(R (zp false [9,57] [46] 0 0 (by decide)) u58 58),Z1875,Z1875⟩,⟨Z2670,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1315 26),(zp true [19,37,41] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u56 Z2052 56),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2862 56) u64 64),(zp false [6,33,39] [] 0 0 (by decide)),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R Z930 u90 90)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3255,(zp false [17,20,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z1039,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1039,Z1039⟩,⟨(R Z1647 u64 64),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2478,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2478,Z2478⟩,⟨Z3575,(zp false [18,24,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
