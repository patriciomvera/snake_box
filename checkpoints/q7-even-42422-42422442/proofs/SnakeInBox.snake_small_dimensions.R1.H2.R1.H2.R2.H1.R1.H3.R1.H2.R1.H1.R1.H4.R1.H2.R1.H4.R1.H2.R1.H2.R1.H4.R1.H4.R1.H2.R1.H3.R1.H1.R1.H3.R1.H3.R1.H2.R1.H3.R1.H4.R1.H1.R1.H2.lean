import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s36755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1153055656032239652) (lf 90117)) (node (lf 10671579275) (lf 8265069165716397735952) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 9371900854828492554298) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3219847) (lf 1044949475913236548) (lf 110510650499207)) (node (lf 3825524773) (lf 10603446300) (lf 3825524773) (lf 3825524773)) (node (lf 119311039013061) (lf 1004396184787566604) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 855771899526365196) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706443) (lf 139648916504604) (lf 13892706443) (lf 13892706443)) (node (lf 1071953479747289230) (lf 94568603549726) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 130856044986478) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1044949472289357838) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509573) (lf 1144019869408149568) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 116560312827956) (lf 4362543157) (lf 4362543157)) (node (lf 2023641) (lf 1004403883784994864) (lf 2023641) (lf 2023641)) (node (lf 3178765) (lf 855780696961564720) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3539277) (lf 1153018273038991402) (lf 1204363)) (node (lf 105014166282383) (lf 7084261376612771282968) (lf 105014166282383) (lf 105014166282383)) (node (lf 869299194036617376) (lf 9371954901322555981888) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457315920) (lf 7674584199774221926408) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 954857684640038940) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 116009215311886) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 1044926382410612748) (lf 2056427) (lf 2056427))) (node (node (lf 10035389090457605750796) (lf 837764099630121004) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460881) (lf 113260301500446) (lf 12953460881) (lf 12953460881)) (node (lf 6510223433) (lf 950373881590972452) (lf 6510223433) (lf 6510223433)) (node (lf 2056315) (lf 1044925283435839508) (lf 2056315) (lf 2056315))) (node (node (lf 7822230218758660702340) (lf 8264825971336519286800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341803) (lf 8265042163909842763828) (lf 4228341803) (lf 4228341803)) (node (lf 5973385241) (lf 127558315556914) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 127555698163768) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 7674674293757002055728) (lf 10000343173)) (node (lf 123708011454609) (lf 102264782405656) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 950349690455752712) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7674647250169005228040) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 13087473688) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 13825064988) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 950350790772703252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960527) (lf 9002803818478277361676) (lf 7449960527) (lf 7449960527))) (node (node (lf 97317584773261) (lf 13087752250) (lf 97317584773261) (lf 97317584773261)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 1004407181648838694) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 1153052356423565332) (lf 2007261) (lf 2007261))) (node (node (lf 31337759285257) (lf 6862963493724590800912) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 116561118134336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 127558315655230) (lf 680011) (lf 680011)) (node (lf 3522847) (lf 140753461575790) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 1153022671622438962) (lf 11208302727)) (node (lf 3557138469) (lf 7527136356769936703512) (lf 3557138469) (lf 3557138469)) (node (lf 15503794375) (lf 936823495659749384) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 140753058725896) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 548892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637135) (lf 1144019866924613660) (lf 11879637135) (lf 11879637135)) (node (lf 61028197523471) (lf 122606553661476) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255348851) (lf 801728704132038670) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 7379535393577343860780) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 950360687853895722) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249067233) (lf 855775199403425830) (lf 17249067233) (lf 17249067233))) (node (node (lf 119309428007061) (lf 139647641436176) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 7527136375461634375738) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 140753462091886) (lf 2056403) (lf 2056403)) (node (lf 3227955) (lf 9002803831672416895012) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1044932981225308198) (lf 155655)) (node (lf 837756402512576650) (lf 810731499300290584) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543153) (lf 7822320312737077985344) (lf 4362543153) (lf 4362543153)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3408255) (lf 1099005866386817104) (lf 110511187370117)) (node (lf 3825524745) (lf 918821190502694940) (lf 3825524745) (lf 3825524745)) (node (lf 119310502109321) (lf 950360685840629772) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1098966279404814348) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 837759151492251678) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 17181696160) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023543) (lf 747685509006147604) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 1144024269602144328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 7379535397975390371892) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 950373882396278832) (lf 1728663) (lf 1728663)) (node (lf 3326221) (lf 1071953479075741744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490127) (lf 1153022671085568042) (lf 1597587)) (node (lf 8191210140627843104910) (lf 7822131139562495524888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027619828400288) (lf 8265096218100487585864) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191888) (lf 1044926382142177288) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10403045515) (lf 918841536031588368) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 837768490630152220) (lf 15772115115) (lf 15772115115)) (node (lf 99740291179273090748661770) (lf 950352989393338382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 6789167508031340363788) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992845) (lf 1008913530458210348) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289668610479358230546) (lf 7084387480700872769566) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912858317001) (lf 1071972720797663268) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056435) (lf 1153014973027663892) (lf 2056435) (lf 2056435))) (node (node (lf 2080579607) (lf 810727101253779472) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 9371900851529957670964) (lf 105015911276715) (lf 105015911276715)) (node (lf 729161) (lf 950367285863284792) (lf 729161) (lf 729161)) (node (lf 3490073) (lf 936853186835775550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1044939578966261808) (lf 11074117765)) (node (lf 1008911880453079184) (lf 113259898847256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 950352988990685192) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 7674674271766769500168) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136196747268) (lf 900827138058944536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234469) (lf 864793387331960860) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 1004399483859370004) (lf 14027432139) (lf 14027432139)) (node (lf 17114718443) (lf 1044936278015410188) (lf 17114718443) (lf 17114718443))) (node (node (lf 114909770817673) (lf 13087801408) (lf 114909770817673) (lf 114909770817673)) (node (lf 3557187605) (lf 9371900839435329765406) (lf 3557187605) (lf 3557187605)) (node (lf 679955) (lf 127557510152230) (lf 679955) (lf 679955)) (node (lf 14093884496544902398014) (lf 792723705108496420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573028832560988168) (lf 6862999522521609830416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3959857197) (lf 116561655005256) (lf 3959857197) (lf 3959857197)) (node (lf 1007643) (lf 140751649931332) (lf 1007643) (lf 1007643)) (node (lf 3309861) (lf 6494019616045590200356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 1153035865762168882) (lf 13355835527)) (node (lf 99517413499013) (lf 9371810764144247308312) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 1071979315988381704) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 7674485122781442850828) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 105564055535644) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468623) (lf 1008916274136809500) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 122606956314666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 1071944681774759950) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 927843788759089210) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 7527172396562072010796) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 950373881993625642) (lf 729159) (lf 729159)) (node (lf 141304291655872) (lf 140748629737510) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 119309428007049) (lf 9371783738148436525072) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 9371810782835944980538) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 6272523563778688778248) (lf 2056347) (lf 2056347)) (node (lf 3244349) (lf 9002812838871671652388) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1153035864956862502) (lf 1138821)) (node (lf 10551960965571011592206) (lf 918817891967795224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744825) (lf 7822338327135587500096) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 855771899257929736) (lf 1827023) (lf 1827023))) (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3825606665) (lf 1144001175226662940) (lf 3825606665) (lf 3825606665)) (node (lf 128107132035209) (lf 1004417075508805644) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249700) (lf 6567779557548658819084) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361898509) (lf 918841536971112478) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 7527082316872943042590) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 1004396186398179364) (lf 6510223439) (lf 6510223439)) (node (lf 17114783975) (lf 828750302298963988) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 1008922875703066708) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 9371783757939645825076) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023623) (lf 1098994319367241776) (lf 2023623) (lf 2023623)) (node (lf 3490065) (lf 855781796473192498) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1153029268155433002) (lf 1409359877)) (node (lf 106113677910169) (lf 7379472332187444281368) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 9371900865823608832078) (lf 1630403) (lf 1630403)) (node (lf 9445746397715736690848) (lf 7674611221371986198536) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 13624500363) (lf 1144021517400522768) (lf 13624500363) (lf 13624500363)) (node (lf 3288703019) (lf 927840484519739420) (lf 3288703019) (lf 3288703019)) (node (lf 13893197963) (lf 127557509955598) (lf 13893197963) (lf 13893197963)) (node (lf 1925325) (lf 1044928581433901068) (lf 1925325) (lf 1925325))) (node (node (lf 97316511015049) (lf 13087703092) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213615283) (lf 9371783745845017919518) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 140752454975524) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114816747) (lf 1044932980017348628) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 918813493921284112) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 112162668904506) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1071972722139840568) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 127556503470148) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 1153029268558086192) (lf 13221798021)) (node (lf 319523) (lf 7084387477402337886232) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 950357387037261832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1153022668803866632) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 1008913529116033048) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686285) (lf 954865381221548060) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 950373880517230612) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1044949472155140108) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674566190327676371080) (lf 14228414548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639461) (lf 102266124582956) (lf 3825639461) (lf 3825639461)) (node (lf 1728659) (lf 1098994318696153126) (lf 1728659) (lf 1728659)) (node (lf 141304358985975) (lf 936838893184614436) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 101715094462613) (lf 9371756716550672252944) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362510365) (lf 123158993305676) (lf 4362510365) (lf 4362510365)) (node (lf 1810635) (lf 1071979320820219984) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 7674611236765148987428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1153029269094957112) (lf 1122313)) (node (lf 1026919682631049378) (lf 9371846792941266337816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101460473106039095364) (lf 950340894631034892) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876165) (lf 6493920523659648335884) (lf 1876165) (lf 1876165))) (node (node (lf 113809185431691) (lf 112161125400604) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819193999) (lf 1008918473160097820) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717255) (lf 116010826072120) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679253) (lf 6789194530728616263694) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 679959) (lf 1071972721200316458) (lf 679959) (lf 679959)) (node (lf 3252619) (lf 855777398426681386) (lf 3252619) (lf 3252619))) (node (node (lf 7969822186296669536392) (lf 8265006115321614434320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117051) (lf 8265042167208377647162) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 1044912088490803208) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 9002839860469435924516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 7231916403891613597738) (lf 1138823)) (node (lf 88521357615247) (lf 1143997876691763224) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115288670369) (lf 8265069192104676802624) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 140748226887688) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 9663963152) (lf 1006739467) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 864785690750451740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560226109437932765320) (lf 1098994316951322636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638233288) (lf 1044925282898968588) (lf 15638233288) (lf 15638233288))) (node (node (lf 26939175837705) (lf 1144021518340046878) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 102265185058846) (lf 401425) (lf 401425)) (node (lf 5436448841) (lf 950360687451242532) (lf 5436448841) (lf 5436448841)) (node (lf 206716105818168) (lf 140748226986004) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 117110136283269) (lf 5829855753602429288464) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886417560) (lf 7822284277342989189172) (lf 12886417560) (lf 12886417560)) (node (lf 1777753) (lf 950360688390766642) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 1098976176351641650) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 1153055656434892842) (lf 2483200005)) (node (lf 123708011454623) (lf 7084360455804573614104) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1004379691844468744) (lf 55531042086981) (lf 55531042086981)) (node (lf 827427) (lf 7010555456314998652936) (lf 827427) (lf 827427))) (node (node (lf 24740957921293) (lf 878288798956634136) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703013) (lf 12482723868) (lf 3288703013) (lf 3288703013)) (node (lf 44535388872717) (lf 140752454795278) (lf 44535388872717) (lf 44535388872717)) (node (lf 1679533) (lf 7010555458514021908492) (lf 1679533) (lf 1679533))) (node (node (lf 114910844559503) (lf 864790088998453300) (lf 114910844559503) (lf 114910844559503)) (node (lf 1089973376486105250) (lf 7822284265248361283614) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 123709085556881) (lf 950357389050527782) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105595) (lf 1153022669609173012) (lf 2105595) (lf 2105595))) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 139650460008506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 140751649833016) (lf 14564270233) (lf 14564270233)) (node (lf 3408159) (lf 140751448309840) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 1153035865627951152) (lf 2617319431)) (node (lf 1368227) (lf 7822257240352062128152) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 1004407179635572744) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 1044949471886704648) (lf 1925283) (lf 1925283))) (node (node (lf 918813498284261508) (lf 94562496643100) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243179) (lf 918839882200645660) (lf 12819243179) (lf 12819243179)) (node (lf 13758931085) (lf 1098994317488193556) (lf 13758931085) (lf 13758931085)) (node (lf 202317522141232) (lf 6493920524759159963662) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557072917) (lf 113261241024556) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 950356289807319082) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445881521099733975230) (lf 140748495519780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88520954912905) (lf 112159850332176) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423172670513905708) (lf 139651802185806) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1827019) (lf 134155989573748) (lf 1827019) (lf 1827019)) (node (lf 3309867) (lf 7010555471708161441828) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899086345) (lf 3473785) (lf 140753059119160) (lf 4899086345)) (node (lf 1324114368157466630) (lf 8265096191712208519192) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455614661) (lf 1004392886252634124) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 765699906978791436) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671497359) (lf 116559171977244) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 1144027563506122780) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 116012436684880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662549) (lf 1153018271159943182) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496389) (lf 1008911876090232867) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 102266661453876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038938879508502) (lf 140752455024682) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3350935) (lf 1098971778305130538) (lf 3350935) (lf 3350935))) (node (node (lf 2080612379) (lf 7822320286348798918672) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 7822347331036307374138) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 6789041405042750504968) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 1044949473765752868) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7674638259462424887334) (lf 155653)) (node (lf 12550660251) (lf 9371954874934276915216) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 9371954898024021098554) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1153002877594271752) (lf 1810645) (lf 1810645))) (node (node (lf 110511187370119) (lf 3416479) (lf 1153035866970128452) (lf 110511187370119)) (node (lf 2617548809) (lf 837756396002066460) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035269) (lf 950356287794053132) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 882793497290637324) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 139651063988252) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731369614) (lf 6862963501421172195358) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523156041) (lf 130856850292846) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443416757) (lf 140753058775054) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 123157382692916) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 1004407182319927344) (lf 1777815) (lf 1777815)) (node (lf 3244301) (lf 882802294725836848) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3359055) (lf 1044932981493743658) (lf 1335435)) (node (lf 87421577519247) (lf 7379409281792660979736) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231119024) (lf 7600977402648716738632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345441489) (lf 1044925282630533128) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10403029131) (lf 878304191582781456) (lf 10403029131) (lf 10403029131)) (node (lf 15772000427) (lf 1008900880973791260) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 122606285078542) (lf 5302231115) (lf 5302231115)) (node (lf 1925323) (lf 1153012773467504652) (lf 1925323) (lf 1925323))) (node (node (lf 10035389090457605750792) (lf 878304193461829676) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 116558836432926) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 1004417077119418404) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523833459) (lf 9002749779680795328532) (lf 8523833459) (lf 8523833459))) (node (node (lf 954862087049461892) (lf 9371630615761105649680) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8254906427) (lf 9371846808334429126708) (lf 8254906427) (lf 8254906427)) (node (lf 6510288969) (lf 1071972721737187378) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 1071957877122252856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 1044936280431329328) (lf 11074084997)) (node (lf 864779649745617040) (lf 105563317338136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 112713432342661) (lf 1004392885984198664) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1153019370268934152) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 837759151089598488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 14227767324) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493458444) (lf 1004393986301149204) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449927759) (lf 1153018271025725452) (lf 7449927759) (lf 7449927759))) (node (node (lf 114909770817677) (lf 12885426211) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825639475) (lf 7822347315643144585246) (lf 3825639475) (lf 3825639475)) (node (lf 1008921229322158224) (lf 950367284655325222) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754267570396) (lf 1153055654958497812) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 10330428896601853558792) (lf 7379472327789397770256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362559541) (lf 123158187999296) (lf 4362559541) (lf 4362559541)) (node (lf 1007699) (lf 1098994320306765886) (lf 1007699) (lf 1007699)) (node (lf 3178789) (lf 6494001601647080685604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 1044939579100479538) (lf 13355786375)) (node (lf 6778429477) (lf 7600923333064909127704) (lf 6778429477) (lf 6778429477)) (node (lf 13490512007) (lf 1004417075240370184) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 720654015100207116) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 1597468) (lf 1171471) (lf 1171471)) (node (lf 16040468647) (lf 918844280247222300) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 116009618112550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 855771899660582926) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 900822190994817082) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 7600896322462261133356) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 950363986388828202) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249067201) (lf 936839992696242214) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349897) (lf 7527109330774125920272) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 140753864745076) (lf 1728667) (lf 1728667)) (node (lf 3277107) (lf 1153018272636338212) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3375433) (lf 1044936279760240678) (lf 155659)) (node (lf 1946329101) (lf 10200776728) (lf 1946329101) (lf 1946329101)) (node (lf 1441187619047669808) (lf 8265042170506912530496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 792721504474628104) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3441023) (lf 140753059315792) (lf 110511187435657)) (node (lf 3825606693) (lf 927828389891653660) (lf 3825606693) (lf 3825606693)) (node (lf 128106595131529) (lf 1004403881369075724) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 140748226920460) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 864780749256523806) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 6862999530218191224862) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 950350791846445092) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040503) (lf 765699907515662356) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371656237060) (lf 1144026463994478627) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532537) (lf 7600896326860307644468) (lf 532537) (lf 532537)) (node (lf 1827015) (lf 1004417077924724784) (lf 1827015) (lf 1827015)) (node (lf 3375377) (lf 1098975076840013872) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1044939578563608618) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 8264852997332330070040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 9371900862525073948744) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 1153012773199069192) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 864790088797028380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 1004396184921784334) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 7010528436916257636364) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 1144008871808172067) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920815357093109794) (lf 7600896314765679738910) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 123709085573325) (lf 1071979317867429924) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056427) (lf 7674638249566820237332) (lf 2056427) (lf 2056427))) (node (node (lf 1677910023) (lf 9663905808) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276699) (lf 9371954894725486215220) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 1004410481391730744) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 127556100816958) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 1153025970023153712) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 116558433779736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289221) (lf 1004396184519131144) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1044936277746974728) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136398098436) (lf 918841536568459288) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611234445) (lf 900822184887795740) (lf 11611234445) (lf 11611234445)) (node (lf 13758980293) (lf 950357387842568212) (lf 13758980293) (lf 13758980293)) (node (lf 140203773452495) (lf 1153022669072302092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559497) (lf 13423370312) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852171315) (lf 98967589650476) (lf 7852171315) (lf 7852171315)) (node (lf 1745107) (lf 127558315458598) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 801730904363253796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573028832560971784) (lf 7084360451406527102992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3959857181) (lf 123158724870216) (lf 3959857181) (lf 3959857181)) (node (lf 104576584825608356753915930) (lf 140752455237700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162407) (lf 6567806592340562624548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 140753059070002) (lf 11208417415)) (node (lf 125906229502117) (lf 7600959361861928157208) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1098994316682887176) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1152999579327774732) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 107215269134364) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819194023) (lf 1144024264971190300) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 116010289201200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 140748226936846) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 7600959372857044434988) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 1004417077522071594) (lf 974937) (lf 974937)) (node (lf 3187075) (lf 792727003643379754) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 7379562399781945344016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1432213955031851066) (lf 7527172404258653405242) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 9224371956932425629850) (lf 6493884492663606050824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277117) (lf 1153019372147982372) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 140753058971686) (lf 1204357)) (node (lf 10551960982613777399830) (lf 927825091356753944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 2089183) (lf 936836692550746120) (lf 2089183) (lf 2089183))) (node (node (lf 900803497552822404) (lf 878285499884830736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 810742494416699420) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 127557509939212) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 6789140486433576091660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854089) (lf 927831144039825438) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 7600869293167915466782) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 950356289404665892) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654554599654) (lf 936836693356052500) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 99516071190661) (lf 1008922877850550356) (lf 99516071190661) (lf 99516071190661)) (node (lf 12886417588) (lf 7379562419573154644020) (lf 12886417588) (lf 12886417588)) (node (lf 1630359) (lf 1099000916437008432) (lf 1630359) (lf 1630359)) (node (lf 3522833) (lf 936846589766008882) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1044949474168406058) (lf 1409392645)) (node (lf 123705863954585) (lf 9371720692151699734552) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 9371954909019137376334) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1044928581165465608) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 89620398440472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 954862082686615580) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 127558315261966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925293) (lf 9002776796880513089548) (lf 1925293) (lf 1925293))) (node (node (lf 114908697059465) (lf 837768497676632116) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602810945683) (lf 7379562407478526738462) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085573265) (lf 950352991003951142) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114816699) (lf 9002812830075578630164) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671562903) (lf 927820693310242832) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 113262180548666) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 1071979319209607224) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 127557308776528) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 1044949474571059248) (lf 7231862348606289805445)) (node (lf 352291) (lf 7379535382582227583000) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 1004400582565707784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 7674701293364533772296) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 1144021517937393688) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185293) (lf 1008908577555300380) (lf 11611185293) (lf 11611185293)) (node (lf 14832771277) (lf 127557510004756) (lf 14832771277) (lf 14832771277)) (node (lf 1144045712696983758) (lf 9002947933666353479692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7674638247921714299016) (lf 14228676692) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3825639445) (lf 105564659515436) (lf 3825639445) (lf 3825639445)) (node (lf 1744981) (lf 1099000915765919782) (lf 1744981) (lf 1744981)) (node (lf 141304358985967) (lf 127554355986468) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88520954929289) (lf 102264245534736) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362444829) (lf 139651667968076) (lf 4362444829) (lf 4362444829)) (node (lf 2056413) (lf 140752455336016) (lf 2056413) (lf 2056413)) (node (lf 3162411) (lf 1044928583044513828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899020805) (lf 3408249) (lf 1044949475107930168) (lf 4899020805)) (node (lf 1026915284114751620) (lf 9371864807339775852568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 116009215295500) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1876133) (lf 7674512144379207122956) (lf 1876133) (lf 1876133))) (node (node (lf 87420906365063) (lf 112163272884252) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583339) (lf 1144026463994478620) (lf 16040583339) (lf 16040583339)) (node (lf 113813078204559) (lf 122607895838776) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852564565) (lf 7231916388498450808846) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944596496403) (lf 918841539252813888) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 8265096202707324796972) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 1071979318270083114) (lf 974919) (lf 974919)) (node (lf 3285391) (lf 882798996190953514) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161576584) (lf 9371810759746200797200) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 9371846811632964010042) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1152998479547695112) (lf 6510321693) (lf 6510321693)) (node (lf 3375425) (lf 1153022670682914852) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 7674638261661448142890) (lf 1204359)) (node (lf 105014166282395) (lf 6641539518842936737816) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197695665) (lf 9371873836529263165504) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 6272631650169745866760) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 900814488306286620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 140751649472524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255299691) (lf 9002749775282748817420) (lf 8255299691) (lf 8255299691))) (node (node (lf 44531361882121) (lf 810742501865848876) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 105563719991326) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 1004403882979688484) (lf 6510223437) (lf 6510223437)) (node (lf 1693418338862694456) (lf 6493992585651732906004) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 8265006135112823734324) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 950363986925699122) (lf 6510288981) (lf 6510288981)) (node (lf 3277077) (lf 140749435043890) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 7674647272159237783600) (lf 4630683653)) (node (lf 106113677861009) (lf 7379508360984463310872) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681079912863791333380) (lf 950340894362599432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 7674638242969750470664) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 878296495538143256) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 12885426204) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 116009215361044) (lf 51132458639373) (lf 51132458639373)) (node (lf 128658162942124) (lf 7231916387398939181068) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 88520417976457) (lf 1144013272338382900) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089970077883973778) (lf 8265006123018195828766) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709085524113) (lf 1004400584578973734) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 1044939577087213588) (lf 2056437) (lf 2056437))) (node (node (lf 711652314142883974) (lf 6862900443329807499280) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004372998078618) (lf 109964048269376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 140752455139384) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 130857454272622) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 140753059053616) (lf 2617368583)) (node (lf 1400995) (lf 8264979098121896673304) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 950367282642059272) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 8781587002582412951560) (lf 1990851) (lf 1990851))) (node (node (lf 7527046280383705464964) (lf 107213926793244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879669903) (lf 927847081589604380) (lf 11879669903) (lf 11879669903)) (node (lf 14832738445) (lf 140751649538068) (lf 14832738445) (lf 14832738445)) (node (lf 202317522141232) (lf 738678309348737038) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 7852171301) (lf 116559775957036) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 1004399485335765034) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445881521099197104318) (lf 765703206855852070) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715631349909) (lf 113259361976336) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423172670513905692) (lf 123159530176596) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2056415) (lf 17181769811) (lf 2056415) (lf 2056415)) (node (lf 3326251) (lf 7231916400593078714404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899151881) (lf 3506553) (lf 1153055657374416952) (lf 4899151881)) (node (lf 15503515783) (lf 9371900836136794882072) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 950350790235832332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 792721504743063564) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583311) (lf 1008922871206674460) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 122609506451536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662517) (lf 7674674275065304383502) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 1008911880586788928) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 105565196386356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777875) (lf 950357389721616432) (lf 1777875) (lf 1777875)) (node (lf 3514795) (lf 140748898172970) (lf 3514795) (lf 3514795))) (node (node (lf 3959660571) (lf 8265042144118633463824) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 8265069188806141919290) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 7674485120582419595272) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 9002947946860493013028) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 1044931881713664038) (lf 548869)) (node (lf 12550627475) (lf 711652306021744664) (lf 12550627475) (lf 12550627475)) (node (lf 4362592313) (lf 7527172407557188288576) (lf 4362592313) (lf 4362592313)) (node (lf 1810637) (lf 738678308946083848) (lf 1810637) (lf 1810637))) (node (node (lf 84122371432581) (lf 3359103) (lf 140753059217476) (lf 84122371432581)) (node (lf 3825606695) (lf 864777994168942620) (lf 3825606695) (lf 3825606695)) (node (lf 114912455598217) (lf 1004399483322499084) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 936836692819181580) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 10940039198) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731336846) (lf 7379472335485979164702) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412365) (lf 134154579869812) (lf 53331750412365) (lf 53331750412365)) (node (lf 134705544077493) (lf 1153052356020912142) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83417800140907063963435012) (lf 918844288233209928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466997) (lf 139650057355316) (lf 466997) (lf 466997)) (node (lf 1728711) (lf 950367285326413872) (lf 1728711) (lf 1728711)) (node (lf 3260685) (lf 936845490254381104) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3440975) (lf 1153019372550635562) (lf 1597579)) (node (lf 8191075032088930599054) (lf 7526983234382605828120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231119008) (lf 8265060189303468556360) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 1153011673687425032) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 11476770955) (lf 11476770955)) (node (lf 102815948431499) (lf 1144008871808172060) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 950349690858405902) (lf 7181279307) (lf 7181279307)) (node (lf 1925291) (lf 6494019602851450667020) (lf 1925291) (lf 1925291))) (node (node (lf 10035389090457605734408) (lf 918841537910636588) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 123155906297886) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 127557510135844) (lf 5436416017) (lf 5436416017)) (node (lf 8523833403) (lf 1153011674492731412) (lf 8523833403) (lf 8523833403))) (node (node (lf 954862087250813060) (lf 711647907975233552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959840811) (lf 8265069185507607035956) (lf 3959840811) (lf 3959840811)) (node (lf 794713) (lf 950363987328352312) (lf 794713) (lf 794713)) (node (lf 3424537) (lf 1098979474886524984) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1153022671488221232) (lf 13221568645)) (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377215173) (lf 950350789967396872) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 7010591485112017682440) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 864780748853870616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 15033171996) (lf 11879686315) (lf 11879686315)) (node (lf 12249052438445024641036) (lf 950352989795991572) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523735119) (lf 1153019370537369612) (lf 8523735119) (lf 8523735119))) (node (node (lf 114910844559501) (lf 12886237248) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579221) (lf 8265069173412979130398) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229187940496) (lf 1004410480183771174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089087) (lf 747687708834709540) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 9371720687753653223440) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362559533) (lf 139650862661696) (lf 4362559533) (lf 4362559533)) (node (lf 1007691) (lf 140752455188542) (lf 1007691) (lf 1007691)) (node (lf 3227941) (lf 1044926384021225508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 1153025970157371442) (lf 10134610055)) (node (lf 6778298373) (lf 7822284261949826400280) (lf 6778298373) (lf 6778298373)) (node (lf 15503843527) (lf 127557509906440) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 6493893502061884063756) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204107) (lf 102265520603164) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819243151) (lf 927851479636181020) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 122606687879206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 936836692953399310) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 900827140340645946) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 8264979109117012951084) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 1004407181917274154) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304358772929) (lf 127554490204198) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 119307817394313) (lf 7600896307069098344464) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956091) (lf 7822284280641524072506) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 5239505895649074839560) (lf 2056395) (lf 2056395)) (node (lf 3309875) (lf 6789203550022498926628) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 1153022670817132582) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 837753097467166744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389105) (lf 9371846814931498893376) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 801728703729385480) (lf 778271) (lf 778271))) (node (node (lf 684626317392527492) (lf 3473791) (lf 140753462165614) (lf 684626317392527492)) (node (lf 3288637449) (lf 954849988058529820) (lf 3288637449) (lf 3288637449)) (node (lf 128107668971721) (lf 950367282910494732) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 6272631652368769122316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 9346855575561) (lf 9346855575561)) (node (lf 401453) (lf 7084360459103108497438) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 1004393987374891044) (lf 5436465225) (lf 5436465225)) (node (lf 974951) (lf 792721505279934484) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 1144026468625399884) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 7822257255745224917044) (lf 4362543129) (lf 4362543129)) (node (lf 2023647) (lf 127558315540528) (lf 2023647) (lf 2023647)) (node (lf 3440913) (lf 140749300826160) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1153025969620500522) (lf 1089541)) (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 8265069198701746569292) (lf 614467) (lf 614467)) (node (lf 9445746397716005191840) (lf 6494019600652427411464) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 900818886352863260) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 950357387439915022) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 7231889365801174908940) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 1144021519279570988) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319405306755432466) (lf 7822257243650597011486) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858316945) (lf 1099000915631702052) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 1044931880505704468) (lf 2056379) (lf 2056379))) (node (node (lf 2080563219) (lf 864770297587531792) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610995) (lf 105565599039546) (lf 138001528610995) (lf 138001528610995)) (node (lf 729113) (lf 127557510299704) (lf 729113) (lf 729113)) (node (lf 3375389) (lf 140750240350270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 7674728336952530599984) (lf 11074183301)) (node (lf 1008911880453030032) (lf 123155503644696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172896167502018) (lf 950356287525617672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 8781478916191355863048) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 927848735823216664) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 918836583665713180) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 950360686377500692) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 7674701295563557027852) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844690577) (lf 13691805772) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412517) (lf 6862999537914772619308) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 1071972720931880998) (lf 1728707) (lf 1728707)) (node (lf 14093884494345342271550) (lf 828752502127525924) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88520954929301) (lf 7600869285471334072336) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959791645) (lf 139651399532616) (lf 3959791645) (lf 3959791645)) (node (lf 1827037) (lf 127557510496336) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 6789167521225479897124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 1153055656971763762) (lf 13356032135)) (node (lf 125906229436549) (lf 7822320290746845429784) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 140751649439752) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 720657313635139596) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 109962102112284) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 927853678659469340) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300615) (lf 122607358967856) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 1153011674090078222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 1144016570873266234) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 729111) (lf 127557510185002) (lf 729111) (lf 729111)) (node (lf 3195139) (lf 801734202898137130) (lf 3195139) (lf 3195139))) (node (node (lf 7969714099905612644488) (lf 7527136352371890192400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575611) (lf 7600959380553625829434) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 6789032397843495747592) (lf 1810525) (lf 1810525)) (node (lf 3211583) (lf 7674674287159932289060) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 6789194546121779052586) (lf 1335429)) (node (lf 10551960982613777399822) (lf 954846689523630104) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744817) (lf 9371864829330008408128) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826975) (lf 127554087354376) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609030) (lf 107212047613968) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994520700901422022666) (lf 11543085084) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769540) (lf 127558315245580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 7010501415318493364236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898505) (lf 954870333990141982) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 8264952079822667284510) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 1004399484933111844) (lf 5436465169) (lf 5436465169)) (node (lf 7986913337) (lf 127554087452692) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235077) (lf 1144030866671910996) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881048) (lf 7527136372163099492404) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 140751649767472) (lf 2023575) (lf 2023575)) (node (lf 3358995) (lf 127555295510578) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1153035865225297962) (lf 2483134469)) (node (lf 106113677910161) (lf 98966247473176) (lf 106113677910161) (lf 106113677910161)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1153014972222357512) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 107212584484888) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 1008905279020367900) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 1071972719321268238) (lf 1679437) (lf 1679437)) (node (lf 1876173) (lf 1153014972490792972) (lf 1876173) (lf 1876173))) (node (node (lf 97317584773263) (lf 878304193998700596) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213598867) (lf 7527136360068471586846) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556937) (lf 1004396186532397094) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315707) (lf 1153019371074240532) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 1008885487810871312) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 116560715481146) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 1098994319904112696) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 1071971071261786192) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3309923) (lf 8781587024572645507120) (lf 1105927)) (node (lf 417827) (lf 7527109335172172431384) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 950360685572194312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1044939576281907208) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 107212987154460) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1144016568389681180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432077) (lf 127558315311124) (lf 14027432077) (lf 14027432077)) (node (lf 7449747505) (lf 1153035863212032012) (lf 7449747505) (lf 7449747505))) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852204085) (lf 109962706092076) (lf 7852204085) (lf 7852204085)) (node (lf 51132995510293) (lf 140751649685542) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304358887615) (lf 1071946882005975076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715631349911) (lf 105562780467216) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557138461) (lf 116562057658446) (lf 3557138461) (lf 3557138461)) (node (lf 1810587) (lf 130857453862995) (lf 1810587) (lf 1810587)) (node (lf 3244331) (lf 1153014974101405732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 9002947957855609290808) (lf 1677860873)) (node (lf 1026919682161262724) (lf 7822347312344609701912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460473106039095304) (lf 122606285062156) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443547845) (lf 738678309214519308) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956871) (lf 113260637044764) (lf 9731956871) (lf 9731956871)) (node (lf 16040419471) (lf 954876376337989660) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 122608298491966) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852433461) (lf 7674638246268285353998) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074131) (lf 927847087293972544) (lf 46730922074131) (lf 46730922074131)) (node (lf 828761849185206420) (lf 9371900847131911159852) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 581655) (lf 1098994318964588586) (lf 581655) (lf 581655)) (node (lf 3293443) (lf 936842191719497770) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161560200) (lf 7527172381168909221904) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 7600977394952135344186) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 720654014831771656) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 1044939578160955428) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1044931881982099498) (lf 1335431)) (node (lf 88521357582479) (lf 86871619387416) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695649) (lf 8265096213702441074752) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 6493992579054663139336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5033271307) (lf 9664225296) (lf 5033271307) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 918828887084204060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 140752454778892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1153011673955860492) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398541) (lf 11544059948) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 109961766567966) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 950363985986175012) (lf 53331750395921) (lf 53331750395921)) (node (lf 206716105588792) (lf 6567779561946705330196) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 954846693886673028) (lf 6862873421732043227152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 9371810779537410097204) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1004407182454145074) (lf 5973385289) (lf 5973385289)) (node (lf 3293461) (lf 855785095008075832) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1044932981896396848) (lf 4630814725)) (node (lf 123705863905425) (lf 8264952076524132401176) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115941660810297348) (lf 116009215262728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1044931879700398088) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 10200834072) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702989) (lf 13422362652) (lf 3288702989) (lf 3288702989)) (node (lf 12249052440094493458500) (lf 950349691261059092) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 1144021519816441908) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 9371810767442782191646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322191048) (lf 950360687585460262) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 1044949472692011028) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 7084261372214724771856) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 112163071557696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 950367286265937982) (lf 1007709) (lf 1007709)) (node (lf 3473695) (lf 134155989155956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 1044936280565547058) (lf 9597689991)) (node (lf 1466531) (lf 9371783742546483036184) (lf 1466531) (lf 1466531)) (node (lf 4899528711) (lf 936823494854443016) (lf 4899528711) (lf 4899528711)) (node (lf 1597603) (lf 9002947931467330224136) (lf 1597603) (lf 1597603))) (node (node (lf 918828891648401546) (lf 98966985670684) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468651) (lf 954868679756480540) (lf 16040468651) (lf 16040468651)) (node (lf 8117504253868195217548) (lf 140752454844436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696717360) (lf 765699907113009166) (lf 24696717360) (lf 24696717360))) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (node (lf 7852171285) (lf 123156845821996) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445881518900173848766) (lf 792724804620124198) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 119307817394325) (lf 116557896908816) (lf 119307817394325) (lf 119307817394325)) (node (lf 1423169371576303644) (lf 139652204838996) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1826971) (lf 17181769939) (lf 1826971) (lf 1826971)) (node (lf 3162419) (lf 7674638258362913259556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 1044942878440718398) (lf 79791760533807327459983364)) (node (lf 126455045701766) (lf 774706000279355420) (lf 126455045701766) (lf 126455045701766)) (node (lf 110514274869385) (lf 1004393985764278284) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 801728703997820940) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892722831) (lf 123156241842204) (lf 13892722831) (lf 13892722831)) (node (lf 855780697633505422) (lf 1144030862041055260) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 15570985120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 134706483601589) (lf 1044936278149627918) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190542357) (lf 1008911876090257472) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 109963242962996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827033) (lf 1004400585250062384) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 801737501433020464) (lf 3547567) (lf 3547567))) (node (node (lf 3959676955) (lf 9371846788543219826704) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 1152999579059339272) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1153035864822644772) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1153018272770555942) (lf 90119)) (node (lf 12550627467) (lf 774702701744455704) (lf 12550627467) (lf 12550627467)) (node (lf 4362592305) (lf 7600959383852160712768) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 747685508200841224) (lf 794719) (lf 794719))) (node (node (lf 110510650499205) (lf 3383707) (lf 1071984268622544976) (lf 110510650499205)) (node (lf 3288653833) (lf 900806791724777500) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906181) (lf 950357387305697292) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 127554087387148) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892837519) (lf 13087522846) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176328683662) (lf 7822194193255813709854) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436465229) (lf 17181179987) (lf 5436465229) (lf 5436465229)) (node (lf 1103514964915290292) (lf 738678309751390228) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 954873085252239432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 7084387492795500675124) (lf 3825639449) (lf 3825639449)) (node (lf 2023635) (lf 1004410480854859824) (lf 2023635) (lf 2023635)) (node (lf 3293453) (lf 127555161292848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1044936280028676138) (lf 1335443)) (node (lf 8191210140627843104918) (lf 7600770210677578252312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231053472) (lf 8265069196502723313736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345375905) (lf 7674593206973476683784) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 12080021532) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 950350790370050062) (lf 5167996939) (lf 5167996939)) (node (lf 16846282987) (lf 6567806579146423091212) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 954870334929666092) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 127558315442212) (lf 6510223377) (lf 6510223377)) (node (lf 2089211) (lf 6494019607249497178132) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 774698303697944592) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 8265096207105371308084) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1004407182856798264) (lf 6510288921) (lf 6510288921)) (node (lf 3473689) (lf 140749837697080) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 7674701315354766327856) (lf 10000375941)) (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853765) (lf 1004393985495842824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136398098442) (lf 878307490654584856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 17046683676) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493409292) (lf 950356288330924052) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773485263) (lf 7674674273965792755724) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97317584773257) (lf 12885450816) (lf 97317584773257) (lf 97317584773257)) (node (lf 3557187621) (lf 8265096195010743402526) (lf 3557187621) (lf 3557187621)) (node (lf 696403) (lf 950373881725190182) (lf 696403) (lf 696403)) (node (lf 14093884496544902529118) (lf 765702107344224292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330573028832560988180) (lf 98965710602256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362559517) (lf 113263120072776) (lf 4362559517) (lf 4362559517)) (node (lf 614427) (lf 127557510398020) (lf 614427) (lf 614427)) (node (lf 3260709) (lf 1153012775078117412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 1044949474705276978) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 127558315212808) (lf 13893165191) (lf 13893165191)) (node (lf 1908965) (lf 6789041407241773760524) (lf 1908965) (lf 1908965))) (node (node (lf 17043571204103) (lf 107214866432028) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583345) (lf 954873077803057180) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 116009886548010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 127554087403534) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 918836589504331834) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 950367284923760682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1071947981517602854) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428072601) (lf 8264979093723850162192) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956063) (lf 8265006138411358617658) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131)) (node (lf 3178813) (lf 1044932981091090468) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1044949473899970598) (lf 1106053)) (node (lf 1302559) (lf 864774695634042904) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 7600977398250670227520) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 828750301493657608) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825508361) (lf 1008893184392282140) (lf 3825508361) (lf 3825508361)) (node (lf 119311039013001) (lf 950373879980359692) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 6493992581253686394892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854093) (lf 900809546275553310) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 7379508364282998194206) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523123217) (lf 950352990869733412) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 801728704534691860) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 954876383787122766) (lf 117108257235091) (lf 117108257235091)) (node (lf 466969) (lf 8264979113515059462196) (lf 466969) (lf 466969)) (node (lf 1826967) (lf 1071972721602969648) (lf 1826967) (lf 1826967)) (node (lf 3457297) (lf 828760198708920370) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1044942877098541098) (lf 872488965)) (node (lf 88521357598865) (lf 94568200896536) (lf 88521357598865) (lf 88521357598865)) (node (lf 1614019) (lf 8265096221399022469198) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 6789167505832317108232) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11476885643) (lf 1144003925214478352) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 918833285130780700) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 950360685974847502) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 7674611223571009454092) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 12080930868) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816485367955) (lf 8264979101420431556638) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573321) (lf 140751649669156) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114816755) (lf 6789203541226405904404) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080563207) (lf 900799095143366672) (lf 2080563207) (lf 2080563207)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 127558315606072) (lf 15101272277) (lf 15101272277)) (node (lf 3391773) (lf 936856485370658884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1044942877501194288) (lf 13221666949)) (node (lf 303139) (lf 139648178307096) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 1004399483054063624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 954870333587488792) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686309) (lf 927843783054671900) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 1004403881905946644) (lf 14027432133) (lf 14027432133)) (node (lf 16040911055) (lf 1044942875085275148) (lf 16040911055) (lf 16040911055))) (node (node (lf 6493974569610265067656) (lf 13826023502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 7379508371979579588652) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1071979318001647654) (lf 1990867) (lf 1990867)) (node (lf 115457101795695841518534718) (lf 882795697656070180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84122774184073) (lf 8264952072126085890064) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362510381) (lf 116561923440716) (lf 4362510381) (lf 4362510381)) (node (lf 1810643) (lf 1071972723750453328) (lf 1810643) (lf 1810643)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 1044942878038065208) (lf 7305658333200028598407)) (node (lf 810742502000967812) (lf 8265042148516679974936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 140752454746120) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269))) (node (node (lf 9731956875) (lf 109964249595932) (lf 9731956875) (lf 9731956875)) (node (lf 16040419495) (lf 954875276826345500) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 116010423418930) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 9371846803936382615596) (lf 134702591025317) (lf 134702591025317)) (node (lf 680007) (lf 127558315491370) (lf 680007) (lf 680007)) (node (lf 3227907) (lf 828755800662409258) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576596) (lf 7600923328666862616592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691405471) (lf 7822320309438543102010) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749)) (node (lf 3244351) (lf 1044936279626022948) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 7010555475006696325162) (lf 1597573)) (node (lf 10551960982613777367054) (lf 1008889885857382424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744801) (lf 7822347334334842257472) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 1071944681372106760) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609028) (lf 810737552788455440) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10994736881380184383522) (lf 837764092583575580) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7969930299079227113608) (lf 1071972719187050508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638249672) (lf 7674584201973245181964) (lf 15638249672) (lf 15638249672))) (node (node (lf 44533509398543) (lf 1144003926154002462) (lf 44533509398543) (lf 44533509398543)) (node (lf 532529) (lf 9371756724247253647390) (lf 532529) (lf 532529)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716105818200) (lf 1071944682177413140) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 117110136316053) (lf 1144037463741677664) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416614552) (lf 7600923348458071916596) (lf 12416614552) (lf 12416614552)) (node (lf 9076798002143725928598) (lf 140752455073840) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178773) (lf 1071954578587369522) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 140753059004458) (lf 4630618117)) (node (lf 123705863954577) (lf 6862999526919656341528) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734412161093) (lf 950336496316022792) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 6789194527430081380360) (lf 827459) (lf 827459))) (node (node (lf 15944059559941) (lf 734173610880778264) (lf 15944059559941) (lf 15944059559941)) (node (lf 3020251149) (lf 1144013269854748700) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 1071979316391034894) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876141) (lf 6789194529629104635916) (lf 1876141) (lf 1876141))) (node (node (lf 114909770817679) (lf 864790088797028387) (lf 114909770817679) (lf 114909770817679)) (node (lf 837768498751226002) (lf 7600923336363444011038) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912724066449) (lf 1004399485067329574) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671546515) (lf 6641539514444890226704) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 123157785346106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272217) (lf 1099000916973879352) (lf 15101272217) (lf 15101272217)) (node (lf 3359007) (lf 1098992669026058320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 9002947953457562779696) (lf 1006706695)) (node (lf 1351843) (lf 7600896311467144855576) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1004403881100640264) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315))) (node (node (lf 774698310208405636) (lf 94568939094044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879669927) (lf 900825483422728220) (lf 11879669927) (lf 11879669927)) (node (lf 14832738501) (lf 1071972719723921428) (lf 14832738501) (lf 14832738501)) (node (lf 24696963152) (lf 140753058758668) (lf 24696963152) (lf 24696963152))) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 140752454991910) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106334) (lf 1098968479770247204) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462601) (lf 109960827043856) (lf 101715094462601) (lf 101715094462601)) (node (lf 11658630516849915559964) (lf 123159127523406) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1827027) (lf 130857454788718) (lf 1827027) (lf 1827027)) (node (lf 3260715) (lf 6789194542823244169252) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 1153035866164822072) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 8265069170114444247064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 950349690724188172) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443547813) (lf 747685508469276684) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 113262784528412) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819161231) (lf 1008919572671741980) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 116011631378500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724904574675183108148) (lf 9002803819577788989454) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509587) (lf 954870336271843392) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319140) (lf 9371954890327439704108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974871) (lf 140751649718314) (lf 974871) (lf 974871)) (node (lf 3318163) (lf 127554758639658) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 7600959357463881646096) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 9371864826031473524794) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 1044942876695887908) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 9002803834970951778346) (lf 1597575)) (node (lf 105014166282391) (lf 6862900447727854010392) (lf 105014166282391) (lf 105014166282391)) (node (lf 141300197630113) (lf 9371900858127027437632) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348688) (lf 6789140484234552836104) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 13087408144) (lf 2885804043) (lf 2885804043)) (node (lf 12550774955) (lf 927836086473162780) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 950340894765252622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1958123) (lf 6494001588452941152268) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398537) (lf 13087637548) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 112160789856286) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1004407181514620964) (lf 5436448785) (lf 5436448785)) (node (lf 206715971371064) (lf 6789140490831622602772) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 954862087250813074) (lf 7822104113566684741648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341811) (lf 7600959377255090946100) (lf 4228341811) (lf 4228341811)) (node (lf 729173) (lf 127557510250546) (lf 729173) (lf 729173)) (node (lf 3326229) (lf 936849888300892216) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1153019372953288752) (lf 9463472261)) (node (lf 123708011454617) (lf 9371756720948718764056) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943859833552900) (lf 122606285029384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1153018270757289992) (lf 942187) (lf 942187))) (node (node (lf 42333143932933) (lf 10201096216) (lf 42333143932933) (lf 42333143932933)) (node (lf 3020201997) (lf 13690830876) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 1004392886789505044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735147) (lf 1044931879968833548) (lf 8523735147) (lf 8523735147))) (node (node (lf 114908697043081) (lf 12483584058) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376418857106) (lf 9371846796239801221150) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 941365585509941392) (lf 1004403883113906214) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 140753058824212) (lf 2105565) (lf 2105565))) (node (node (lf 31337759301641) (lf 94567664025616) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126002723126591642) (lf 113262583201856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 127557510348862) (lf 761883) (lf 761883)) (node (lf 3490079) (lf 17181769888) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 950373879711924232) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1153035862943596552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891447050372) (lf 1335324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243175) (lf 1008911876090232860) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806735) (lf 116009483894820) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 792721504877281294) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 17047249022) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1004400584847409194) (lf 134704470204565) (lf 134704470204565)) (node (lf 9408965512754617893054) (lf 828753601639153702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094446217) (lf 123154966773776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423172670111186972) (lf 139653010145376) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1728715) (lf 17181769951) (lf 1728715) (lf 1728715)) (node (lf 3195187) (lf 1044931881579446308) (lf 3195187) (lf 3195187)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 140753059168318) (lf 84122371432583)) (node (lf 3288653861) (lf 810734797835190300) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147913) (lf 950352989259120652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 828750301762093068) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 123158389325852) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369638) (lf 1144037459110920220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 15571083424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 1153022669206519822) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 1008913531800387648) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 1777863) (lf 950360688256548912) (lf 1777863) (lf 1777863)) (node (lf 3227913) (lf 828759099197292592) (lf 3227913) (lf 3227913))) (node (node (lf 10671579283) (lf 7600977371862391160848) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 8265096210403906191418) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 720657313366704136) (lf 1843421) (lf 1843421)) (node (lf 3178821) (lf 140753058955300) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3964342827d0032006c035806d066e0cfc1a0836306ca191c32a86e91c02397489580390cc6099c3e48695108611ac23d88071cae0abe2158557087901b671d815d1c4209fc713825d1cb21a1413e80671bf601ac036801f0036317c631839d22760cec1a0836306ca380472e80390cc60abc718913f855244f6333865e855f093c157809f052a1f5443787c504cd44ee32386e90662165c1cb85b90d2944e672c91378cce44b2849c69d212544d60b481a28dc319bc0ae8e21005a00f401c80351cae38046f7842f0abe1b82898c099021e030a897ce5709761152895c15d1c420ab415782ab1c6144962d88596a247199c348511380da09f2881c04f219943ce1a0825902ba38844ff834706b6390472e86e7212131861038205005531761f683b690db094c1d084072235015602a802a90d31a7472d4841840a0eea401c25106551db63b6800c8fbb1b9c72e479d830a0f5c0de840307291dc62a985571cae1dae21786e189b2115236fc42b0cc2155c21f46398b62159225dc4d7099617aa0aec79d1c76095c0ae82ad21e64494139415da256397431c876b002600b40248051009a37bc72b815d1c01057e43f87dc82bb155c330820b1c92444c12b8c6118ba05741ee839d02be1ddc0b08e4106c20cda0afc2570dbe1b8c7208361067505762ab866108561fa43b88799100621a40c4818b087a10fc37b815d02be16ac25d84b70dc2172c42087ab83921df63be87aa8eef1bdc0c487738eee21b23b5c76b1c0218e4724912b1cba444c12b867304e609d416483611c62390412983a50dc6058419691230fc221bc3ea476b8c72392412b836d21e609d231cd12b1cba444c3ce8e3b081244bc6f787730c6618d431c86611cae43bc89482c91c62026c14c87d30faa1dac3b887e70fc2440c70083671c820e9419551039bde444c10583dea1ff0bdc6fd406980d2165a3b9c673225e37bc3ce8e3b081244ac72e911304ae44c488190ff04ea0b241b38e311c02094c04d820b00660f7c3f387e90fd61dac3b887730fa621a43c28299019218fc25a86f70aa6155c72b9133885e1152881d12f1bde1e7471d840922563974889802d00a2013472b8e010856082c2ab83df0fd21dc44019102a26319cc1bf912b04ae390489890ff04e201341bc513184aa1e7471d840922260b248988e3090d710ac21f86f7100a21644355131874a448c88cd11907b144be02482d321fd44b63428690a25744ac164912b0cee444c3ce8e3b04ae09c4139837306de0da400880491c0239247208def041610248968257073a1a94155512d84aa0f5c3f3876b0fba447a895c67722261e7471d82571c62094c895827104e60dcc1b78369009238047248e411bde10241d2911aa25738c433b825722560e741d28e4106d243d40098274a2570b4c6f78e3104a6444c3ce8e3b22560dcc1b78e011c92102488d512b9c6219dc12b827505a637bc0268e01041600b404d825322261e7471d912322361f4c18a876b0f02030a3e5c87f0f95444e1a082570ce609d40268e0106ba444a894c25700a219e413a51278cfe1a423e7c7710f9d215e3ed87798c821de442b512580920af46f746a18d421a8c2f551238f3a38ec89082d31bdd448604d82b30529447e0b08328a23b1dcc3f1511584ae445288dc20b01360adc1eb82952233441c3f3511784ae09ca88ac04904e51e763ce91139cba444639e8e5ea21f441c3c0510d885e014433c8450a20b1d543b45101885e014433c84528f3b440472c47778eee1e72880c2cf21de395c8808e010aae19b412b8273009237bc1058e5f0dde317c882510b8d7644263268690a20f21fc3e951058e7e159c5615103887a11ac34b8e588fbf1f3444087dea203013416790ff84ae43cc139426f84ae09ba87ec5b9093943ee4218786a1f31e0c87bc86f100543d6373833ca1e719b472c50f184160322877c25700a219e413950ed90de1f12058c6af01620aaa875c77110a61902874c5fb0b5e18aa873c78b21cb221c3db50e38dce0da438349ff9c420d6470049f793ee149428c89fe93ef438c4ff850713ed438e28f8515184543861c78a4293ff27fc28689f4a1bf0d6c1ae8f20a1bb02c42f550db8e161c74205887510ee1fd286cc87921af218c40846998c1e16d429d862a8d2f1a643218696a1ab09fc71150d38c1e14ac25584f8a16318448584487814a0b0c06b447b890e11ec2cb4d879b0e36142cb50d1877e1cd639b87350cbd433e852822d093f08040154499893e15fc24c50cd885e157c33a84548d4f1aa435385eaa19716e40f850c98b7207ca863c847218b220c41650c38bee156c106882f905e430643b87b0a17f17cc106861b217b1ebc4418846a177128c25f4829896213fa3bdc77b105142e6308845f095614a427c50b78e5a42d614f83bca167183c29790b188be13f2857c45f0c1e14bc27c50ad8e661d6a855c60f0a6a17f431450a985ea0ef2853c7b7110e1e821dcc60d03fa1c9410a81f58e921efc427888e83d707d42c181ea876f0ee42f483b6a14b06dc0ff822ca1471ac4850c6b50cbd2d965b28ad3078a2a8a5b2c3c707a62d9284fc31b0a3e02ec090509d8d661adc32f509b8406089a84cc39303dd425e303859b0bde187284ac6070a4e169c31040a78146029c2f5509384a60e8414b509182d20cea847c04701b1) (ReplayFast.packedGroup 6 0x17a43a1517386b63faa8b8c5f30b4e394c0e3916f909245b643b87a4a2d717fc8b4c72d0e85459e30a83f92135459630a916387f21e1a8b0c61307ee089c2f48758a1d343a43db515f8b4e181c0fe809704254576023819b0042037a8adc54f0e5e1bb28acc6130e660ff43af51578a9615928aac4410ac1454e29684ab09b945467ce84091f01453e2a58560a29b213c42651478d3e001a8a2c169066d450e3d787a2812f429c0e34095812a003c04b51398c260ffc3ac512f8bfe1d0a889c67f2223199c349510b8d7a1b6a87fc56d0c3943ce36486cd0cbd37ee3058dfaa1d3221c4224dfb8c3a211444387b7110a37ea866c20101da0892713c5a10a8e389a849c84d109e1fe272ec8451cb7221c4424e57821a0832729c5a70c39390622f849c9c77431c2ae4e318c1a0f8c0fe8212905b11dc406c82d11062032713c55d038e380641688830f4537ee10985770e9137be1fd875890d319fc3ab485381d2048a3dfc84f0f7d1ebe44187ae8fc71c6c3efc84d109e21ea3e8c7b7110e1fca3e2c7b7110e1eb23c3c1b321351b8630790e88d170804113463b8c0211042b14637871a16b40e446358d161a242cb445598c61b9c014865e869b09643459112853b011c06f426590f6038642787a88073057c3e14005800a38ec0ae8e2122720382003c6670d7500160028e53007239041cf80072272389a003c2651c6200e472091111cba1b8c0ae8e21069a093c19587e310b21f443eb829d1bf60ba472d869d0cfa001a14ec09f00b6115414e4265807239048888e5d0dc60574710834d049e0b6c16b82dd1bf6389c72d805b0cfa0cac3ef827884c719a4348415b8256035a003c279000e0a72002c15d1c42056c71882b50009056e0ae8e2105b20bac71d80e184fe389a002c15d1c42093c002886f0faa18ec71d827f1c4e0be417b9092800b00e4720815d1c42093c3e2885301c2056c16f82e71c4e396c140869d0cfa392420680051cba0e4c1a086e104cd0016127834d0dc60014133415b81c21f843e2815d1c4238ec13f8e27007239040ae8e21049e098c72e834d0dc6099c001815a84c70574710824f0dc243cc13340e18fc21dbc01c8e4102ba3884127863504c60384700816102b70e9419640e182ba38843318e5d0cca395c13286370c66093c027855f219a12d426c8def01360a643ec88430f0e03140708e3b05be0b947138dfb0502016c724800d06e2056c0d140e182ba388413f810f21fe389a002c0050c8100e60ae8e2100723924070828b1c751f7635280a505960aaa3cec0af0bd518ee173886902ba388412782e50fb9038607080391c920574710828105be389a070c63b02ba388415a8e3100721e7472440dd81ba0044070463ba216394c31d80391c9210145a9510b9c26107c72f47dd8fba37ea31dc0391c9218ec3ce8e308c7700e4724815d1c4218ec01c8e4902ba38841a882ad049e0b8416f8dfb1ca6027c20283a122320a52849ce5b1bf6317e34e87dc8fd721643f5487f8e4e1d0a3eec09f05311f4e2fd85648f3b057471082d70c770a0471344558c7609e21afc683092d01b60a0832480730574710803918c63974331835f073a01b41278c5f0f3a081c1d983ab1c62394c3ee82b52216099c3e1887f0fa6424c22a8294a2170574710802d007a00d472b8def09b20b4406f4c6384ba0d94373833a98bf1cb41af479d807201b40ae8e2118be318c3ce84b50976062472b8def0cca00f48979145228645140ae8e21007a19942158039049e1f7488582670aa61f2421f88079086201a8a2c15d057e38828a1c15d1c42093c064878310de1f143ee8266a25f026c04c8e3105b637ea885c20b1c02384c1b181db033d1e761af839d00da442c15682c505a20ef47188def0f3a44ba3eec25d02ba38841a0835b0fba0cea3cec15d1c4200d412787d510de1f1472c914306820d943ce514380720974895833aa25f0574710824f05ce21a414b510b9cb227fe333910a8f3b3974331826680730084009816d00720ab41af815d1c42317c63182bf056a37bc71883b50ee3037c0c4c4cd09b617aa01cc15d1c4205a4700803906be0cbc0b6815b0052004c010839d00da093c62f8c6313fe1dc43ce8e5d0cde1cb41ee87e910de1f143cc8267031219942a9912e8f3b05747108039049e198c13387c50f8e21bc42c87e90f361e728a0c46109391dc61058e13228a37ba22ac09f1cb60ba46fd435f80da451c0ae8e2108aa097419c86e71cba0cdc0b48e0106be450412786630072099c3e388590f36056c8a18395041606f46f78771030d452e0b49149808e066a8a3c41b1cbd450e8a0845504ba0574710824f06720cdc373815b02d23974700866300720d7c13387c710b21e6c0c281bd072945060ae8e2104ba4504036445580da09740ae8e2108aa450615f82b51bde38c405286a522851156036825d2282115419f80210026384c8a2c14105a2035a3b8c5571cae19c4009877088ab45040ae8e21049e0d9472e866306820d8c700803904ce1f1c42c879b0f8a21bc3c1825d18be318c6f7820b1cb20cfc009802902b605ac0c485530aae395c22a866b08a611ec340865e88ab19148a284b508a94516064809b0d4a38c28a1c2c3055545068958e58a277118c015512b8c9e191c348406d84ba0574710824f18be318c71d827f1c4e)) (q (ReplayFast.packedGroup 6 0x479a434c71110d148ce0bf9232a2fb07bc0f9818f2365433630a90cc9ca7155c6c84def8c1e17f429a862a909b0c6436d48118cda1a4a406c6130e6637ba3d4c80d08e11e963038e53109a2124427887710f61e9491d45618c0e45f2239c54b00f616b41c792490aee15cc0e487a70f52218c427881110f611cc38f84350dde1582927c8630ae6204423a40ed81da03cc015523b8b5a0e3c03d923aa49b126424b86690d061a42925c1b3232d1876303861ca493152c2d6838f248e1c742ba887910f6218c42788110f5211cc0e1843502e2158a923c5ad071e01ec922c1c92487099438e5241846607ba3c3c60f04661e1a8c1c60d0352084a5a9c257230527165a983c7138948fe2b687b6938b27145a8523d8e561ca432f480f90ee203a3fec6bd05fd1ed63fe87b4a2eb17548ba523ba456072291cc1b3045e022c0f6523787161c2c39283e5246b1c744388885910e182c4428748a327183c8c947e190de1f82918c5f30e4a07ec1f48dfb9bf615b42b581f4a44f01e491352298b4a1c941f48dfaa3d310dc23b51918b6646428edc0d30055156e2a3855a946718542ff85b7046618b24e2d1db16a647a40fc89c50ec228cc5af44458ac2455422286ba94670e2c1f3831723ba1f424e2d1e923b6083c2ff8b53138a48c43968317245216bc2c0838b0c1e37bc8e78a32a4630e2c1078317246a16649185235862e48a6307862d0c52090c0a6853b245128ce51991bf16e948ce37a8e26a4630f9c86d52238bee05f471349c5a3d227143b0922316bd1f4630687d08feb177c2cb47b78c1a102c3f987f5110e21dc3db8875042648ae2bb871ca447476c5a991c58c1a0f9c18b92230ada15ac8e288870fe648aa917c85b0db5489618b90da938b47a42db860f0bfe18b411e832516a60c5c8ed81f9244a27142b6860d07ce084c3db88870fe648b618b922b8716102a912d1e90b6e183c2ff862d047a48941928b53062e2716396838b245642ac82289c507261d0c38086bb0d3e0fec85651f3a3e63cb24e2c0dd138a3b0a915c31724531a5c82d5227a3d6048c3c6c80f10ee1e32912d1db16a6488e1f383170716436a910c4372109487e03d921d88b211d290dc8230f1547262fc91c8a4331b7490bc87510ee217a90ac23d0d31484e18c905aa4230c5c205520f84ae0dda1bcc43708e109ce1bb827306f147a68f48b5ca3c30f9c3858843871618340d485ad23c247123bac00d10861dd2903c5f303f245e63069178a3231c0c8c851e9a3b62d4c396920723d21da2906c1a9038d482e13f8f7e8acb152c3018564a3d3184c306919b109a213c432887b0716169418b90930e3a0f84384875f0d7a1b448f45209840e12bc2f5520796a6476c306919b109a213c43d872d240e184c1c585a5062e424c38e83e10e121d62903c38b16be0c5c1f3909296e301d40e449c5938a02ec5b85205937e02ec5ab52038a8e05c42ae4273809a09ca900c39303d547fe2c981eca3fb11d48fdd0d70f4d47ce1058ebea3b7476c8f98b00a3f31c7436291e510f147d634b8fbe8f271ff43c94823910e208a8f9cb5307162d4c101872d22c60fe48f9823723e947de33f86d2a3eb17fc3078399137e0c548fa8627064a35fc82085eb0a2a147c5ac84ab16ad47d64df8399064a0c5482251f38406183c114839901f20c9418b8f7ea3e301d403c8a30839700fc06b41c3839615b40e151638c1e08cc8b151ef8a8e167c0c186f50bee15728aac54b22a947b605d8509024118ee2a5863aa3d716a403c84590a1e11d28f2c6db10c3218c43051dba3b6479458050938c0e424a8f2d1e516b9479e2228560a3cb2d4c39683fd04060ef430383fd23362134427886523ce47942ca91590d7a1b4418b91e98db614445ac51e78c0e466c426884f10f60e2c2d2820307fa184c0d9822d05ea4564384871c8c73152c30187030c7147961018615213645ec11651a18b4246828c8c54b0c0646428f1c04306f9476e5af91db16a5478644391df90e21c728edc70b0c16476c5ae51dd8ada436a8edc38b0b4a47648cd5093a126466a8ecc84d109e21ec38e51d7870a1c728eac72523a70fa40fac60b03e9470e2d691c2a1831e94860820ca3a346d438d51cf8dde1d0a8e6c199032200aa8e5c07708e9472605d820ca38f12ac2f547e38b4a425c37a87e2a38b1edc44282130b921d228e1c1c72383099438d51bf8bee05f40d48e26a37b461438b41f583ea084a8ddc5b303dd469e3098763234d46e62e985d507751f4610987d1081546de04590c8a36b431443951b3810a01fc01551b18dea1c6a8d7c6c9235938ee2a385ef212e1bd471d4835910e20d42bc51ad8e1e1c4432f51ab8e861a7c33786baa127424c20545658b6615923fdc7fd0ff546a6446882790c6209a8d3c7270eb1469603b81c8a3471c0c3018742a34305f40e351998c1e46628cfc391085146761f88426a33716942f9861ca15342a48ac51998ece464a8cbc61507fa426a8cac761232717fc3165191832e15928c7c5a90e3918662d185210c31463607d90b8a317153c2f5518980ee00128c3c7290e8546162b98474a30719b413851818c2a0fbc84d517f81fa42e28bec5f31ca545ee07c824ca1ff1fcc3fc8887109e1edc42690ff04251f4e2a587d2a2f3394c0d4885104261f063fe87c0a2ef17f429c862aa2eb) (q (ReplayFast.packedGroup 6 0x1b2c363865ea64f19c422853258b521c2c30584a308b21b142718825104e4c3c44685c30e8d4c8e0fc8212a643156498fd1b50e2d4c7605d931b886e3a0a956c82511164ab2987c81b101e1e5438e8475034e0dfc98740ff840203fc112476f8ede21ea978d2f104214c66233810521a50d5e76383571d2d42f685e861ca62f028406b531590361c6a989c7330ebd4c462c8849ca61f01c40f9530d88be13da985c5c509854c2640d880f23394c1e2c0859503d94c16025844ea60711648b852798bde166c28b843724f149ee93d855ca60319c422952ff845a129e07f81030055129625384a50c8146f603c91bca5fb43a430d52fb8afe164c0f8510b81c6044c88584fea5f312ac27f52f78cf244ca97ac59503e54bce0d981f2a5e315d427252ef8a0a45c2976c6c509d2139c2ba92eb8b8e0842974c45f0a814b9e1f092e58d7a1d7a971c69f0d754b8621a86ef229d4b7e3d7820ca5bb164427f52db81764ac296cc3e104254b5e21a84bea5ab209c446874c905b10dc2fa882d0ab54b4e07483b8a3a347442ae52d18d7a1d1a967c3e923054b360258450a597138c8d48746910f06a407481c522da221a964d0c50ab94b1e2ca8226a58b116407492c5110d498e931855ca58b203c23a52c38b561bbc2b3843508ed4b0640f87b2a2731c9c89c52b38e164aca95fc08f257b006c0cd52bb87fe4ae63998758a56f209c3de40db89aa036a901c6ef24054ad61c381c70aee1c6a959c6c50e8d478e02091e2a56317e43d78809041a171c25f52af808e035a956c4e3255717143a352a98b921d22953c2a7077942fe2d790be898b171c26252a58e161d1a951c3b50bd54a86101822ca53f0104047529d8042066a443c7bb104a221a94dc80910ba1b6294cc019011d4a5e39292958e161d2227ac6a709ea12ca949c45f09f14a4625784dca51f0114227528d8b0608b2945c3ff04594a2605080dea50f03f427d52858e7a4552941c0fd02ad4a060d481f9042149fe8638558a4fb17cc30e81f9108a439410847c58f8a084293dd0c5108e1872934c5ef0dea49a293cc55b218a49de423861a8f5317d421b87a90ab549d627186d70ef71dec4325273836e00aa938c5e709fd49be059802aa4db19d4228526b895613da934c61b218e1572933c1b702dd47f68fe81c8a1ff159c886837c8e2b17e40be91a1086e43fa320c7750c8115e638a8578a4cb16c48ab522ba2da206c2d6922b2341498e70081c4a4c3029406f519da33a1c5a8cdc81b23361c7c21a86ef0acd497e35582aaa4a7014433c8276a4531c9c3ac52278fbe10fa8cec57308e1466e407881b08e215cc38e517d8e4e1d5a8b8c4a309c5448641184e2a23f453c8ab819908a1446e25584f8a1ff38042ad50e1899217aa86ac6c509c5433e335844c9533271454c50c3808201142b1406380c6165a85fc5fb0c51221e3049252910716cc8be44458a961112440c50f244d21de303917090eb181c87f486b8cc221aa437c2532235218e30a90ce90b3151c86148558c0e42fa427c1fd245120fe18b905a88ab097422a43b987d20ee241ec763233920ee303919a90730e2c8704837850e435212ac255223d18861299120842b183410a443f8c0e1882195c25506550cb612a832c86530954194427984a209e214cc25305310a5612982948537094c14d429784a60a5a21dc42b087510f6215843c84cf10ac21f424f849e099a272c60909c915762a3855c8ab3151c2ac461f8c0e187a3a4c60b0e9108463068210842f183410b474b8c161d2a3a3c60b0e8d1d3e305874e89d7182427544e98c1213a2271c60909c5139e30484e68edf213c3b74791909e1e42409c84f10250036437800c8f3321bc3cc477f90de1dfa3b6c8810ed920064408800903f218c40f478f90c61e3a3cac8770f29206e43b8874902f220c40b48099106206a2e5c8870b95058e44381628fe31fc4404479b90b21e6a320c8550c81172e41e85ca902f20fc2e54579907615e23cac8370af11dbe41c85788953205c25441638f2a058a006c76f0019497638591d38e4a07f48e946198c0e1862109c60d0425186e303861a82d70d94373816b067545562d8860122a9496e0d982268e9b182c3a651e78c06479a434c61310d145de3079176a47316e491c468b8c2a1a2a8a2c25d2289465630991948dbf00ec36f4c5f84a6317a871c67721c543d612e90f4a15b184c85648298c2220a213bc25704ed09d612b8274889b10bc2264453885e114a376c54f0dd905be2a8816e84e3095c138427d84b209f2317c60f0c5d18b6307862c8c57183c31546298c1e18a22b3c54b0acd158e2a58562896710cc259444f885e113a228c42f08a113e630884f88c63183c31842ab84b60aaa27dc61109f513de30884f689fb184427e44ff8c2213fa3afc6130ebd1d5e30987568eb7184c3ad4e2182ba388219ec25d06790cfe12e833e8677097419d433784ba0cda19cc25d0671424612e90908457185411542258c2a089284dc6152135089e30a82268453185411447598c261d623aec6130eb937be2da8deea2b71c3c8ad47dd84b61f72058c25b016142ae2da90aaa14b18548525259836207b292bc0fd21a5495602284dc845b185411652538422171c2725251894612f23d5c7ab10a1457e0d4915ea493052404a523b8a6e125a8f3c54b0dfe) (ReplayFast.packedGroup 6 0x20f4a0983d511cd504ea09893528a5517e11f9198a8bb19dc13853d983064f62a2cd4590c0617b4193883d234e1c245bc83d506960d241a191d115a1516e73c82b51ce9516630282ad0ec65164a2a945107920e7c1e689a9155e02f41858eb8a8b3181415687630e4e1d6c16e832128a20f241cf83cd074a26a455780bd1d55515e024826ea8ab109c211823b072d514e8d385810ec61c9c3ad933f289246ba41ed1a70b021d8c393875b076e46e412d86ab267e4ca4a1c842f05ba158c41e81db084551468d385870b021c9c3b1861301ba1814a1d933ea89f4bf4108544d8d3e19cca178276a873160430194492871512e05392aea893180ca1fc6ff0ce2453aa1cd439004a50faa23c861061a1b6a9c5d38b0e3950e630191ad0dfe50e2a22c5a52887476430e54418042068a835c69120d550fe2c0942f286a46b400f9424a87b24841e588d6a877029c9fa80d6a8731604a04914f0ce250d2a1bc4f50bd54ef60c480d7277a0822a1ac027005246b2a19c67304e150c602381a2a85f005400b91aca85b17ec2d7862ca85702e44f354298d021c4aa13c745271150960cd802b085e158aa11c5a50c3950862f8861aa83f17c428d861aa83b1bbc8aa541b809a159aa0cc04d00a2158aa0bd05902863b0a913c5a50a42489c38e5415a6fe211aa09c25d04b60edc49952df8f7202ec2fc92de838f16b40e345c58b8a138aa08c22b0bce164c27f540f8b5e17eca04d14f2812455a8d5c41d234e46ac3878711213950361018244a817455c8a781692813013c0cd54078ba617541de540585de0ef2a01c40f1f1950062a1863b0a8106e685281b9045a218c2f3846709f106e62c981b909f24ffe258802a8c7716c431d53fd8d4612ca9fdc5b109394fe6326868ea7ef16048ab53f5808e012c2b140eda7b603b424fd3db045608a40dc849ea7e746b43ae53f181de03d4015539580924e529f7d3410eb14fb62d3861ca7d7191c19c53e9846a4ef293bc4370bde42ec4049276a7cf1c949b253e59efa0e947b553e387de080c1dd53e1840608a29efc5830b26126a9d7c46701ee13e2787cf0f06924eba787cf0f06b23d2a9eec2f504594f6e0ff81b7044d49ee2f7927aa4cf07fc93350a18d3e42829ecc59b0bee147405d861b10aa211c2e3937ea7af00fc06c53d58946139a8e1c6ef23854f4e14f83b6a7a31cb41dd53cf8bca1d6a9e6c6c50e994f2e2ff933ea793081419d533fa34e1c9c387933f0e8549ce0dc9272a1ab1464251845921a94f1e07c8228a76b17f49da53c58a6618ba9e1c3ed084d45863b29160a78306a454053bf8e162b1a9dec3f3258f03e41155161a58e18b42c0858322c11dbe3b7871ca58f17542e983f7258e0fdc3ac53bb87e608aa9dcc5b50a7618c28e8c59f23a14ede0fc9182a76b14e431753b3820e08a29d8c6550d754ebe1a38f06a75b0c4c7c653aba1da1e0a9d4c9f70a8641a27e4c5830c593a3674682b9056a0afc7524e8d9d1a3a3c15b8fc89d1b0ac415e8e8ca74f199c347864f0e0d407e76082b7203d4e96026867704ed4e7e2d2939e812f06a404b9182a747013c89953a18b7a18729cfc59f0b5a29e29cec6830d02165a9cdc6d306014e5e9cb84f8a7331464416539785f613da9bfc809098545ce15a82b9204141b6836834b22e541b683690009f334dfc7cc5365a6ca186a9bfc34b26fd4e5633982d304ed4e0638589e09f334e047cc53938b3e4e4637a85f523a14e3e21b855aa71b1c2c5ee538b8fbe186a9c4c70b149d4e1e3858bdea70b16b440d916d0e3a15dc0e35383813e0a529c0c3471ead4dfe1ad8f4aa0db0d1c836537d87da42d29bdc29f05a93b7e2da862c9beb398c6fa81191dbd4de6293861ea6ef169442a5359a6b212529bac17b10ed475638581a903f247529b2c8851089431e86391ee834b0e3c9b2419f834a004c0cf53738a3a02ec42a534582fa21da9a1c1072171221e4438b5aa6531c9c1f8934322d146ae393840f2356469c3a186b10cde46b2443ca992652221c54a531f90361c5a931d31f0ab9395e0d481f90b4205f42fb92630aba20ac41990e50f6a395c1084887945e08e41209373160216840be87670bfe17dc0d489bf110e2d5403b9263038a1bbc8b691690f764d129b9c239160209044df93730e4e2d7a9b9c1a90b4205f43b385ff0bee221c5aa8077239e498a443c1a903f216d431488870a5e08345ac80e90f89221e90285fd215618a45aa85010a5601dc5ac8459110d4ca69948b5aa6e305ec1c38876a6df1bbc38b536d8092035a9b3c38f212e48ac4245329952a4ca49b38a2ea6d702ac015536990361c729b3ca9916ba0e3c11a9097109245b44df817d26cb01d40e15329848a2d749948a2ea6c70dfc38e532982162a640be932926c30e3c43b535fa56e13a29aec6e70e0d4d6e8b681c496e30e3c5b85359808a44ca9abc4330bd54d563ef9096a6a701e4091535187da108a9a7c5ef0c3546ae393840f23561d6a9a6c59504594d2e33f86690cbd4d26338849aa68f1c2c38d5345a59e2d429a1c66f234e4d068d7875aa67f19bc383533d8cde4cee34f865ea6731ccc1dd533780ea4cd41c7887b01c2072299ac38f0e3d4cce368875ea5d703a497584e6a6630aa41de532f81d20842967c1fd259d4cb6007827ca6570a348225329835226fc11a8b008d8f)))) (q (q (ReplayFast.packedGroup 6 0x3a9c8d387270ec61d0c32b80290c921d6c35e87110e1e1604201892308aa0cec212842323460c24443892711b6517c2cf85f71252186c831d1e51095248e4908ea700061d8c1db8923204a0e848325049a33208e4104503d8c061814899503782520bf2490d1a70e22448c490502388d61a3a804c0150046035a490c00304b609741db825704b23f9c804906320460ad41d0892104fe0c7481e4ea78ec61c9c82486b50eb63a9c2118427235617fc36891a70e1e1c449e591230ce251a429e9435206e4274a2a89f728d7414c807827f1ff15156213945528b250f409d946b28db40147ef82831c7951ae15c8e23050e3f12a34c5910b02126c24a81490a8149de28b9276a8cb51947f182bf1d85519e7f082bf1d81519615c82bd1d3950d6388870f0d3e4274a1a5453a8a60ac415c8fd2a8a73f7c15a901ca87b50f475f82b91d3150f615f82bd1fbd4f2e39387630c06468ca294ea7a0921ad41908ea6a05738547b282831ea53f2e02080929d4f41243b18727234e160433380030b221d6c753902b0e021d0c2ff8fcaa0571d8c39391a70b0251249e58667000616443ad8fcb8ce21b442a0849520553a9ea1e9049234e1c3c7539453280e0ce2753c7630e4e469c2c086670e1e16443ad87010e8617fca038673067e4ca400d801306fa10641c886d1011a150424e89f71f653a4674882b5057e3a9a748cfcb056e3a42a31d42f1faa0afc75a542f856e0ad474e53d9856e0ad474b4eaf9d5e0afc7e8534186fa4ca60b4833ea1433a2c15f8f58a093469c3b18727268140de3b187270eb61b248d387110e1e46b484e87630e4e1d6c17187630e4e469c2c094490cce000c388870f0b221d6c213842305de09f400780190036018436891ab0bfe1814a0380df067e19cc746945928aa150424e902b93ee419a49fc19d06f524d6095814509f1246e008802103391fbe007801b03390c9e49f89412359000e8d3871122461d8c393875b0d3e000c49a891b064e469c388870f286a1fbc211837705ba1c041db86bb073e24fc4a090a08fdf469c49a87630e4e1d6c34f9435064e1fbc16e83b727b22d44790d037056a3ffa3f7c763123624d439391a328b20e441bf91a70eb61a7ca1a83270fde3f7c15f82b51d7e40743ee825b077646e410187432652241c3778953118246fc47147ef8ec6246c49a8727234651648d3875b0d3e50d40018341064e1d1420182b9073e0af415883eb1d323f4c3f787dd0fc246e412a874306e23c82001c935234e1c443b187270eb61a7c001902b286a448c82482b91fe940ae00187630e4e1d6c34f8935234e1c4416e902b285e5192815c6670ce6518a001c7630e4e1d6c48d91a3126a0d04201945905ba519c33386730ce2000c8155467a34e1d8c393875b0d3e0c9c1db89350e221c3c35d946722464f62a33c92112464282a32d123222e518e81582b51fe9513612d86ab289a0aaaa2cc403084e108c1c88886a8a313542a04fd9a02e0ad47ec54358ce650bc88b507d8ce6445a49ac91b234e1c4438787090ec61c9c49a87430d721bbc381907d04b60b1484e842306fe0e444a9894d118217d48e8817d11c541f68d3870f0e221d8c83e8327076e40b41cf9434a0fb0c9c1db91a70e1e1c443b18727126a246c8918743235e1adc35c87030eb61a7ca179133055a0d04201945100073fd483e8665074a0f6400187e90fce43b4883824f00020a6aa28c3a7286b24fc4a0909ca40b096413e801f2139000e31f8633074a0f643f490ed0fc2093c001832ca35f0b3c1b78422926b246c19391a70ec61c9c3ad9205126a09ac8d78935234e1c4419391b90592448c9ec8940926b180c48d83270ec61c9c3ad91a70d3e1d0435b942f286a24d2a26c02523594816301874104ae009c00a893586ee0dec1c8819c9237469c38787631236180c49a864b0e0e24bc12b832720d93cee9028a94926b3cec8d38711224624d49ecc39f074a40aa74ac79310a124d68d38711064e246c8dc85ff0c0617b474a870f0e122de41c28934969b08c41134935a7b224d48e8834916f124d637a8b4d126a42729ecd44517fd3cee48d85ff0bda469c38887090ec650f4213842328aa0dfc1cb81db2246513419391b90c0a17fc30193d906923ceaa26d445170550f63b1872705ba1d6a79dc39f1e754f664e98ab9176a2ec49ec8bb6a86f02ec092491ba34e16043b187270eb64cfc34f891b04b6514c217856305ba504e8d38763084e108c0ed943892370c9c1db91a70ec61c9c3ad869f0b024cfca2494350b0e1654309891b28a650e401284330bd60824118842705d208aa7e7c5f32889246e74a891d0d721d8c99f91a70b021c9c3ad869f289250bc74a891d04ae008c48d80d9063a0b5248dc327076e469c3b187270eb61a7c2c0933f289250d474a85870c26246c19186b9084e08ec11a943904b2008c104943705f9246e19087630e4e1d6c34f933f234e109c11d9439287a246a74ac327234e161c2c087630e4e1d6c30982ad107a516499f94490d3e5134a1794351f9e3a5419082ad084e3a3411a80a704121dc274ad1a70ec61c9c3ad9413055a5134a288e949f9f1d8c393875b0d3e096c155802528a53a561cf83a51d2a0ae415f8eb905ba3aaa74ace951f9e0af416e8fd8a8275164193883d282624fca2954618a5618a2a09d459064e) (ReplayFast.packedGroup 6 0x9ac156834105220a143918c4b1a7632cc89687231b560b4c6618c7d1b56311c15682d30e460b24148828518960d046a08d3b1966100c437820b074a314ca3a83691aa6261c6a28557158532cea578c951b82335417b82f9041600cc6598dd72262443c62f4d3b87c234d464a886d19a934d699f913705fd312e6258d35292235ba391cdab050a0a4416485db0bba35049be8367071e1c8c1f08d3b07420e7c6af4d3b94823a4418c89d28e47176c2ee8d4126fa100c15683410c26183c30a8d6518a60e945dc8b19176e2ae42f981f91bf60f64391949f0fd1314e6ce8c531b42528469d4d659aca312c69a8d6f29430bdca544dab85a60b2415683411ab6321404d8dab06ce0dcc6be8d930dc60e9414a87d5293f1f841954dab85a632141648d5b1a82100c1a08cc910de082c1d08d831b02163c2be838f1b2e282c20b81ee9a7f1bec32f4c47988e0a141438c56988f34fc1488c469a833504a50949f0c2618542008cf49a835284a4f86130c2a35042008d829a8336aca50949f0c2618546a0947f03c610046e08c590d0a0a3468f826b0d21524e0ed8246a75700d404c93ab049d35066d594a1293e184c30a84011a820a1c62c81e328fd36aea4f94a12962184c30a84011b06369c1428291292535166d582851a8952c6309861508023702a57cdaf050a352aa50c5dd0bb60a7c1df94a106d25272a50d4a1294552b661f828d19c152ae328827b005552a699f94a50602529e342827ca94b018402e8300a9473fd489b8d0ca94317742ed829f077e0d94a4e549f8bba176c1f090b5292952762ed86130c1e1734a4dc7690e85526659c84371665525e0748ca2a92b513430986151a6f2c6c5e283e9175934366868d811a2a0a0469b4d0da92a34341458d3ea92b0a1413f8d1aa927350462c94918d0a333e030827c9987333c1428cc2a91f04ec125524583524912a46c035049d522e6728ce1050630faa44cced083a365aa43cd83081e33b26dbc413082a34226a9cdb7050a354aa42d4831a6e313c1418d14a907520c13f82871885520e623828d1a1952066e2841f19e951fe3078615048d51f60208090a8f731bc1478d30a84b00cc1059424a8f3105c6794c8b9b1a352c13f8d2698fb322c1428c7ca23344643105477881e104468454758b9a15f41b3836922ad51ce235853ca8e34f2c6e2546f880e10146c05469a0d633d2a2cc6c51bc1513630a944d28ab0f9c1f28b18a89b184c30a8bb907c62c9a9d5d3ab018550e66dd84091b2d50d600f865ea84b43ec06154138c1e185418f8248a797184c3078768a78f1a7414c53bd821603629d4c6110c2a2c84308861307d22f629a7c61117654cfe33f86110c261a7c3695309814204228f2c1f90be608328d7c1f1048d46ae2d2843ea34f166c9a7506b8c1e1854124506980ba04227facff51b5d41962db862c9feb36341458d269cab3fd41478e548abf0ddc2af8374a09312148864f2fa0923cbc1ac8fe4a0930d241a38f1e9d4f0fcc753503f8b6e08f48bb4f3188b2142c2724ea7846a4f1a748c32104761082611c6e70675263e28d898e93ef141c2868c24931f14442908c22930f122c335804508a520be2ae882f2391248e0b380a9005524862d1843e91ef15a42ba861b21d2084a468c5a9261123362d1852126c9200e3718802915b0114335848b08a117b6352867305921aea22ac2c70092037a001c4550c0a248475386490cae1aec8d385d50bda17fc217802900061c4438787630e4e1d6c89186d1063a42dc213833f047651a49d445ed88aa18144908ea70cae192435d84550c06248475380290bfe175400191a70e221c3c3848763115a108c1bf91230bda42dc19f45ed8bda2334a2288fe919b00a400b819d288a23444c9817d1e6122b60148649058a501c19f906a8f6b0cfc1bd44558f6a248475391a7085e195c32485810ec6115499f8563115a504a22ac4550f6a248475386570c921d8c1c88423115b0c7435d44558f6a1c9c3b187430c2624847538433234e161c2f5842f002e195c01480250c92007c00187110e1e16442c0875b08aa0cfc82488ad267e1aec8d79123041206741ba88cd08323e52466c427046a023424d85450da227dc83448ad92423a9c8d387270cae1d8c8d1943888ab248475380170052009400f91a70b021c9c3b184552346509222ac763267e248475391a70e4e1ed43a180170cae192400f87110d7646bc13e912308aa108c191808d110320f47f78fc50512388a41ec83d05020a3c714483d9c9620ce141900a88ab195c324845527a51ed639387630e86184c4908ea70866469c2c385eb0c92000c3ad86b90f6a51341d982dd107a108c8d1836f28b240fc15c8fea8f6b1ae44908ea7002e192488b86b90e4e1d8c30989211d4e10cc8d385870bd61d0c00b86570052009432487110b2a1ed4419842508aa0edc9de483381ae08d40a08209084611541db47b58e4e1d8c30989211d4e10cc8d385870bd607dc3a186ef085e195c014864900061c4438785810eb6137428089231d223a3422a833b067e0c2421291a30406053483290ab0a56517c46688330f6a235447b8895110223ba419c915115a261c440898e8f6b16b42fb817d0aba20cc3da820d0172227a466c8b9119a2324449888181d22202832c6bd12b61694831843e9253218442549239242)) (q (ReplayFast.packedGroup 6 0x315a5b1c7910e4601b454c85d920d6315a597cd1f0572360a581cd8b1a452706307861503c6523a3c8c7910e4601b454c85d90ce6445c024804d0086368467682bd18e91e461b7949c8bb3184c30a85d913822c0c19087911a4e10023c8c72300da2c0c1908a991382176416c8d7d0f212c0e2ec8db71a811e4667482b70f2127062ec89c1081a104c16f8c529383176416c872300da2a649e58c5893770ad46bc45d993761764a3849bb8bb252023c8cce9056a26ea2ecc06d0e4617742ed861307c2270454c8b030bb20b6c5b145d980da184c4e086111606306c30a8b3d0f2217644f9906b18d117665b38b2f00da184c4e086111606306c3078c210e462a6428885d919452cbe036879113822c0c59786130c22306c3078c210e462a646a985110bb2339467d814b291630fc1448ae119e60f346938be88bb317642e68141029a324415f8d5f1a452d9e03689c11606184c3918a9907c217742ed8b63877a2fa41e68ae0965f184c3088c1b05c60b8416b8cab1ae6354c26f8ce9029a35aa581c9c100da185458d89c100da2c0a595c5ef28892c0e1f085dd0bb652541de82dd05b6183c5e18611177e1b142888d03196e3744074814d13a927063c88723064227045978b6716560fa49a789d318d2106420f8b0296572d9c39186110c2a2d8c16e8b21193a1b1420d8d4f165636ca64ec6110c2a51645904b2f93821e445978b6785ae2d8e674841f1af12cbe190861316c62d9c4f08c690832107c5974c69a92e0b6c6744b678c22184c9d48bfc96c7184c30a8b26965f1c8c58149c18bba176c1f083bd05ae1c8c4e08b03083e33cc6728289050230fc6708da719fd2cae144828118d234ac6d38dd69607355c6dd8289050235ba4e0c41b083234223c8c3e10bba176c3078293077a0e845db87230bba176c1f08293077a363419083a10f222c0c20f89c1056e184459589e50a223272595c52719392706308861313822d9c5b180e90d8a32e41748de0960717742ed83e105260ef41d0872316a21c8c15a82b7137733848878c748f230c2439186110c26183c2c786150afa2cc45818b2b165e26ec15b85110d8a1b64432914d0f22425450f8391193a107c0f9807102493276308860f1ba6514464e4d8d8bba176c1f08293077a52526a9c6110c26185459e8c1b01d227ca036cd5300da37ea6c0c5dd0bb6352e12e825b077d315e67682b919c101b66c68c570806183c30a8de31b1a315c201872300da04f4192406d80da315c3918d4a9a4f17742ed83611a4d352ea458dcb19fd00e601c832c9a4f36041dd4c679a4e319c1418d4a80db363403685dd0bb60b7c16b83bca4ef01840464ddf851a30fa6c6cddf24ee100c1cc8d8d03c6325664a8cec9b1b44dc627cc4f1b1947062ee85db238149de03685dd0bb60d848e0c3bb05d60efa6c5c2b91b1546be6cb82b91a61377e20186130c1e1da43918dc59aae365c13f82871adf34c46378da71bbd34d600a80de80db18543098403080201b267ac5f1109d31666bc82b51a6101b662b84030e4631646b78cf5080a01b46794cf59ade371462b4c5998ae100c391944d19ea51fc0f18c59235e347c1468d83028234d28d7c723221f012483e4de3828209226b7d46f1add372e33691149b8b37140a08cf49b8b100ca344d458dc60cb263cccdd190a0ae463c4cdd857e0af468a4c579a8a443c6a9840318ae365c6e291af18de327439185d90b9a15f4835814d1ba64704698836d06de43bc66e8de322ae372c26e820b0aae12e457751c185060b7c6ab4dc58806183c30a82470806371464e87230bba176c0ed949519ba0eec1058361152a0afc69851af8c1e18540f181470495315e8878c9d0e4617342be82bd18ae34c41b6836f21de33748ab8de31a76372a62bc27f051a355c62b8c6ea21f354c6fdcd451bf535f62ee85db20d6051c6d083671af937ee2018723287241ac0a38da11bf6095c1b9836704e619b46ef4dfba8f636ea6e0c1fd230536ae2d492769b4f19b46ce4da18c1e163c30a857d235d367602191169afb35f46c0c2d9077d35f63098615080135be6c184091b4d359632686ba9abf17b487784dc9aa734246a2c4032795350639183249a77082c2ab8aa09a6b100c1924cd58cc65232629cce119ca0a046794c4b8bba176c85a47238e46312c68447238e460c749e54c4b8e460c74a0947239a821c8c6298c4b06de3354a56841d18de0a346984d1b85460a84a55943504f9313e633828d1a4d312e3918d410b9a176c3a1841d082233b4625913718a6313c1468c6698971c8c6a085cd0bb61d0c2088c532906097c6258c4e98a7314c66acd4129121c8a659c2a10055314e6a0872319aa52446598c53082210746258ce098a7314c2ed85cd0e85335666a872328ee350266accb3189d330e343827c989f1c8c1a08d271b820db466a82c905a6313a659cd410e46097c64a841d18f9314e39e872306de31f46294c9599c209fc672949119fd31f6698827f1aae315ea488dde98a71c8c2ee83650dde35041c8837f0bb64df46be948700e2184c30a839f14822ee458c870b0b5a06a48e081c8989f35bc4368c9498970b2499f82fe8e471c8ca514c439896310c68a828f189d310e148828b1885312e6c08d1b051a315a391cd4105921c8c6d78d3528f236ea623c49101211c8e6d582d30592) (q (ReplayFast.packedGroup 6 0x19c422652358e161c941f49234a9c321a489151098c8a4422a6fc36d29bb013413a54db8cde27da954c71b10e2439472d92a92305536603a9244a9af124434b54d58a624a0aa69c04d04dd4d069a08376a9a33fcc15a9028a99f1c2c91a46598c96196435d54cda73a448aa65c6971f415326277853ca98f12148618450a98b118c6ab53b18c8e4ec2a61c6a50555131e12b825b05a9130626085bb098d53065db83e917bd41861a49060a97f1c0c87f54bd871e292aa5dc31d20b552e60b48363067552de0b483baa96b0b14a0354b38ce609d2a58c70b295f06a492354ad80ba0232a55c67729530b3488a54a383524cbaa50c57d0bd5527e33786710acd527618e84209853167c2d48c28a8431414a10549781ee055aa4ac0fd02a9523e15283bca91b19dc13a548981c6053a7ead02105723f52a43c7bb22da2dc2a41c46709fd5206385945485ff0a7c17f547f8e16491aa3dc105005551e62d285f10dea49faa3bc3e9252d4ad62d2861d1092206c8b692b4a5d3126c9748498a8eb19c49d140f188be03c293fc517086e49fc30d54719b6620daa34c4fb09fe117c2a246a78bd61a9ca34546f8c261ccc86e83bca8db0c7421154698da212ca757c3871d5d43fe8ab85b121fd518612b8374888b16c4222545f8be24fb2a2cd0c303d928ee1c0838d147551560d491d29b8b0f8c5dc4b31a8aa37145984eaf9d5e15dc9194e418b6a14bc72051dd87ce4774442523f83fa0f8c91f9450a56f128c0748211256e139290cd2190e3951360d4870b289a51268728e5b289151460fe83e30fa14c2e2de930aa46717d4919544d871a16b443887a10e360d740e348858e160f9c20587d10fe61724442544987ce429e94a85c9230541168208627208918de1f181a91b82429c31b54398b5a0e3438e52458b5a4912914c761245150d62518459224950563858bc4a737194c12d86592735504e218854d0b2d4ffe06680d1005549662d9818f24b14f6617182df0ebd4ea6197816e9d8315ec2c481ec9ce33b042ab8e7082df06c40b753a58af616240f751ff836a01ba83dc57f23fd41c683d8f390aae41c265cc08b1a1a32e26e2c3e31b894e6624e8497272319ac89951b18b3e46c29a7c5470bea205a47dc8f911f600aa99fc8e311be00aa890c6c523f21b6c2b4912110b51dee3bd86daa3f31c2c8fc47198e3215ac38f53358d8a1d348d493d4a4d30df41ba86e7067d479e4828907005547060da808303d945e61fc93e0a2c3464c2c091389f9308a411585d51f91454607e913f8a624a4a892c70b0e4a1b1496550e98e4e1d649f78581289141ae387833a9feb116493a4f318b6a14bc3154eaf8b5a05fc9c84dfb87ca2b1a6f1c57f0c55378607e86d109f9377e36285070db1375e299862b0afe160c27c85e70449374e2fa938e9ba3194c12c825b0cb21b4c17f4dc587ca2c9a43fc76310fd2dc62d68b709b7716749cc4db78b5a4cd2634c5a524d120b62ce882c8f5316743d449f78d4a31a22a4c259295512a628889f682c715240b1442d885a12a26d9c67f224536862fe9460969b06cc5a64455814a11526cbc04304dd357e0d98d5e987f16bc61f4d938b6e517a6c6c23922c1362e1b993a49b0f16c48f34d838e4a0f9494a4d818e5a468a6bec33122b535e627e84fb08ce4ffa6b9c6190a4235be4258d6b90c21b726afc2312301355e2a591249aa7142c22c84e289eb17ac05684f49a9f080c30a872d0c0a17aa6a0c203044934ae11781b303e643348d94d2789463cc268fd151080a101c7bf4d158ece50b21fac3f5000533a621784310ca219242d88ce89a230fb42104d0d8ca219243484d098b5e17ec8a74d03886610c429980fd09f133ce21784310ca219242da853b19d31a4424a4ce58a6e31f2670d07320a60a148074cc98a72137241bd46d106e3f141468e28997310bc21885b9093532de9ec8eae8e930fa43a48cab8aee084a651c323085132761d785ea992b1cb42f54c918be214142519415234d31f6217843118eb022c637c5b9092d31a616286ba98b325cc21b8976989f26344c484371329071e1c681c681e303c425884f8988711642d5817d0f5130fe2fd856296cf0a7c13582d496c716dc8ca4b2f8c3e43a410a49c18b7a17248bc47918f220ac415c8d108f23345415a8d5a8bb70fb43ee458d80da17642c68d0d290a176c20e8c948bb71c8c2ec8dc50b1b176c2ec858d00da310c20e87908bb717642c685da8f2333846ef8cec8bb734c4637828d1b2d1636036858d0bb2325420e8c7d1b2d16362ec94911fe9092e335869080db1764036872315321e4463c8b2f1b02092c5b18c570276521462791c10d0a0ac415c833104fa344400f913e84971764391806d15321e4468a82b51ab6092c17594850bb21c8c0368a990f2231e468a82b51ab6092c1758d0d1382315a125c5d90e4601b454c879118f2345415a8d5b014a2cbc6c085dd0bb60eec197894904962d9c8d98c4306c61632125c5d90e4601b454c8791165e176c2ee83bb18f2345415a8d5b014a41ac125458d999201b42c5858d0b1e17342be836522ae364c5e085571b0e1dae02586710ed5092e03685d90e462a643c8824b18f2163c2be8c3f06c6072c0f64c3f8e46072c2c7857d20d607ca125c60f0c2a092c62b4b2f8c2618542009495165d2d9e3078615048e) (ReplayFast.packedGroup 6 0x2fbc579c6ef0fa52bae565925d15d528f631b838d0ec254e251dc3e3175d285e0c086408fa31b547cf46378c6e2bcc3e88a3d07a2285a3e8caf30c6e28ec0d485ad071a1f4457f92a92892513437787a1156a48348d0817118562e9a57fcbab07a22bfa551cab5079e2a8a579c637149a28ec31b81a90b5a0e343e8950517be2b14a2481f90f42025c8d081710c722f6a569c7691f591f461c686370fa20fec56983991f392b4e2038ac507323dfc1e9831f16b91f4631b87d114b60f1c50b47d183520e34a81831728a21f440fc8ad28c6f2bcc31b8a3507a2282a579caf30c6e28ec674884910361694921838b27121c72921c3fb14160e641e98d1f063e28ba579c63714762bcc92183c707862822921ca3707a22832579cce907162bca674c5a51076425c30e8a150be21c0c8aa8a1095e721443fd8a4107c6484247ac3170db51b2694a85c9042518de51d863715e61b241c6876926b11b262d2872d07f6490ca2f883b212e10fc561850119d21444364875f157e2b042c8926a8d93361c36886c90d9a2bb447a865f0df24552921c38d0b4a06a4424881b22da48340b8924329964dd49a28b80a99716941c68849103645b4906817124862b0c0bf8aa6a4870fec3968d870c0616c48ab85630dde1be4217871b0e121d7c8798b7584ba096c1db4af3947618dca95838d0b4a490c57987692a560e340d48ac7240e4d141e9840716ea0c7c7c653339076425c57e4af383521c0c31c915502e2483443b916d15e62124a2f5243a486517c41d909715861c0c8aa8abea4870e341fd85a50e5a06a44228849109643948b68861241a05c431c92430bde4d14a658abf0a6e0e647cf94450a221c249998ac0a99706a41c693450b4a45b40e4807107f6532c54a831f053e42dca6a81f71582084407183030d7a0c5caa154cb8a360c4436e52439586481c20383d316b60c7c1cc8f7ea2bf19c48994637871a06a48af9243078618dc1e283c71c6251440388a9321ca0c24932884528be2aba921d15f071a06a492193751571490e5549515240d457e1c681a924860f8c31b83c5078e38c4a28915f00e243941848171108a18e4a2f909715de49945505243a486517c41d9097159a2b443819154a4870e342d2884922da48340b886392485499629b9528a4870e340d48ab9268a2ed2615c60324c928ee51d8bca94df490c8d04a3b94de28ec1cd94ca94df29bc6158a44aa670f4c4e24c2b83520e346159345157954b634b95329857556ca95838d03522af40fc883b240e21dc422884907c205c4872916d0422072407180712a5a1da46c08c2aaa5b2f2439687030c06159c8ab86710b021d7ca9684cf09b20542a96c42f1afa54b4228555b83522ebc1e28e31078e2a6c872884528be1ae45715559878e2ba2537c5a50b5a29ba86cd0d9231d555e038817103d555561058e8aaaa74ebc63051b5a36a545a125c24b092d5546181806704f947ee8fd921caa9f011c0ce554d879a2a6288dc52d22354b5e25192d6aa9714842888beca71f14649c75549817610dc42c53a1a7424a529d4c20527514c0698084dcaa8f1a5c7de8f150416155c7438fb109a24c12aa2c5390dc1550e28386db10b6217c411881b22e215cca1c5541a54e00aaa9fc0cf02a154f6324802aaa7705c49c2553987323e9aa9bc3fb27a554d6332824eaa670c5c7c3553187323e82a97d3f501b1111e22390c327ea506402953038a064c0a960d2c1097d09560af8254aa5b0054879552b8b4a0f9c38581a9289227042dfc8450b7e07d2926d1550882022c29b924caa5303540ac55278bfa14ac6f1926aaa4b14ac31555238b6e18aa2dfc5bf0c3954861c6920c8e3f16a440d871f0ae6463a418c5191061547e14f9406aa3b0e2ca22551b87160c5420555198e165112a8bc3850e3154561f18b78aa270e145c95121862e4482418c5f5086e20c2a62c1b52989544635785ea9df33b0c71f810d1df148fe18b838b247d20c62d48830a733117c29893989a7f1c0469f52e18b520de2720c45f0a5e16d49708e40a643167c990550f8e160fa43929235252a222c40d83550e2d1b6618886d8a8df14641bc50cfa19e2992410c51f017a208492753158b6a14bc314519d8e16360c8e9888b0ada4c52418c5591062431486b887323391abe399946f077a1abc25950bb8a1242ea867c437219d1f4e2d787d2aa1b16d422f852f092d44ee218913a904304843c98820aa171cb41de90b705521aea091c78b02454e3e2fa938f0f5243142b98873231d54263858c1ea9fb48f4a7e5359872a3e9a720c52f08be16d49ac8e40a5c319c433384948e3f206c407871f25c211c2954c38d0b5a1c2c1f392a8a49f147c05e84c2a19f3ebc8678fb2a48b491492787a6a56f183495b456f8ade205a95bc4a301d2142495b82110ade205c3dc42658b5a01dc0e482650e31541e18b923eaa0b0f9c5ef550387c62eda6dbc6ef1b6d540638086fb21e5429e8728e5b214d53fe29890b0a9fb1d0c37c909ca6d31b5c93a885f0ae64da290bc719242e1b5aa7dc15909de053aa7cc07b039153de1ac8ff0a9eb190c3238712a9e718d413e54f18ca2196c3899412a73709649cd54ef8c92194434754eda73a1a3a670c06119c153ae34b8fb2a9d3192c3298690933f01e44cf52f780a24bdaa73c4371f61539604a8e18a9c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1c545348ff514c614cc37090ce9feb14642518d0788b21b1493a47158bfe1a6452f85190e4e1d848ca862f0b0214cc3ab8a630d7a128c7fa45798d3617fc34c9333078615e497283c326661a6c2ff86990af2341c8fe81a90b5a0e3c92387152a1147f60d48c0d18121c2c537c5ad071e29ba683cd070d3616bc2ff84729a0f1a6c37085330a024ccc2bc85ff0d320f0c6068c05180e1b1425185ad071e4da22bcc5ad035217fc34c81f9078618343938761232a2baca16862f1a0e16041f085330eae460c35e87b90f761ef43e090c522da209c8fe8c051822303c2fb817d234211642bc855ca3fb16b45dd9303182e05f46e94eaf8ed2360234dc3c30d36290a6dbc0a701bd25f60b8863892f3180c0b894be8e1b0e6c9648fa68d3706a499983c30d3651242d691fc8d3750741ce85ad03524ccc0fc83c30c1a36dca28897912fa304c60e838f0bf23abc0be92232456468437886f30f62217c3d1877d041a431443e80c107b2156c38e87e9096e12e438690eb269e1a6c36b4db783522f0c2b0884910364d846db541da6660f0ca0e85ad035251248fecc13248e0e3c03d85190ae647f2a24c5f30f4950761e193330b5a06a40fc860d28925074a288c1317ce30741c785f902fa48ac8d087b10f46083486283a30ab612dc9a75451871e06a49a28bc0a89320e45e181a90ac221dc4248171103636de6db8bbaa6c305c49b04db78b62180c6db9156a8870e3c9a2541d835207e48c192070f7630748b6838f23414ea628c90d50d8a128c22c88252596170c3ca53a1a2ae159c2d8910ca6f74e1442452b58bde05fc37a92b4a6b312ac9d752e78e124b9a9a4c5210a3630121bccbbb06f22f02999c3c315754b9660a8c0529622982970c30d0db94b261c7838514714a9e02681a2924324847d3524380e211d2434c8692221477e1c68a4c9a3f03540a74c2b8a4210fa51dc57f09f124862048f8c8fe721c451d887a8d93158c93691568817145c97043c3878616a41c5840b03f21fcc1e186c90817102c1c58c2b158d102e1e1840b08d61c9c5b18d1f0d2e24848ef8d1f07861b2623586970d9124862d481f907161fcc1c583e11242540a364c4070d91347e20583c31a3e11ac34b8b630e4e477c1c583e1158a248691389210e124b928efc3fb1f5524862908a3d1241347e1c5950715711fce18b87b68d930f4c3648f868c6f0e342d4870b2892477a205c3c308d60e2c34b953087870f0c31b838b0bfe1a645b18c2b17990f0e20583c30fe52b4e70c8f5905063da23f9c7f3158921d60c693a8878718dc43a840b07862b4c68f919d87a22e0a68fc08b0716347c18f95329a3f0c5c1fd872d1efe3e1c1e98b5d2a6e0d8c6d993070ebd2b4e562840b90ea18dc569840b0fe71da418b83d31f1a1b2618f89c48817169404586c916aa2b1c38587f3154e0e042058309079e2a549328abf0be2510a5aac3e7158d1fce2d287f2965716949998ab715fa211c2f786f525911b268c88b2b06fe46dc5638ac3034e0f9c84b884521ca396c3644b2ba3222b1c561870b16552b4e31b88750786467468f8b5501160e4c8db81eb0362068c023804d15a52d563968b549a3f20ec42290e503f2490c8db81a707a6084c4e283e1063e347a921c83b108a439492183632a6e54ca921c3fb03f216e40459307238207b498981a70d9a084413e80e307a62714908c31f23c30a7c17e519d8c6e0f0c43a919d2422478431b83c310ea467490885a50b72022c92191b703d6164c0d881a3009e013424b8f4d0a0210fc424881b0e320d6c5535243878618dc43a919d07264846045872d248607ac0c991b7036206d465c83fb2421490e0458cb907f6490c0c9930726261af43688ac315820c5c84b851120c5490e30985b90e5a0fec921818d03a20d8c1dd83b70bc6081c12d82a92276165c38891ad22464d22921c3fb0b724ea48e0921191be4cfc63092a6a3c30e04553519d8c6e21d41e1872d23222d566c38b54888f16e40ca844696ab022c1c583931c1e46dc0f58595032a09d47a68283051a3d7c9ec8f7e95a70f4c4e28ab3863e4dea3fcc70b2a391fce3f987f91477396c8a693a090eb1a5c55e83d3062e2d5418f8f8687870f0c5db83c715890f0e31b8a3b10ea2b4c1e38ab30bde17c4561919124220e041e14ab3909e2b1a1e1c3c3156e2acc557941d23392b4e107840117720f9c56948758c6e478443a9229878648461e38aa690eb022c8c8921110ea0dfc8db81a71c624394422883b212e2b0a43ac3c7157e0f8c0fe8ac30bde21d420583c50612499454a52118b4a17c430e884521ca38c40d391b706fe541a8f0c6370116478455c8bb107a62d4418f9264a3c318dc2d285f10c3a211487291e106fe46dc55c81a703f2101410951e18b4a17c430e88510ff648442f8872723c21c24a2251e18b4a17c430e884b10c20f843af86bd0a3623d27cec31f291137161f38dc498570c5c8ee4a3d947a212a51dca3b18560f1c1e18aac98572e241e88aca947718dc1c59191147630ac7ce81fd078e2b9c2f7887524213e765658317212530aeaac8bf0947b218447a46378c6e28f42ff8699148928f631b85ff0d3228f457f8c2a99d31c0c3e94c2ba3c22f3257fc3fb15d746542c09228947b0e342d681a90c6e17fc34c8a3b147a2bac0fc83c7012e2fcc0b8817d2552) (ReplayFast.packedGroup 6 0x208c8a6861f087e16ec2b484e28e9f486c8f645c782ce066a274c40306f1139e27484e70ae64aaa275c0fb1bae08dc2e885d509f2164c1124217842e08542ba85770b8e172427591a90e9d4dfe251850901d217e405d81f904224dfc3dc553f836608cc115553b8026003c19d864f04f954e6164826e9e6f042c291852518153c7e79b835b1e3d54c60ff8d2aaa5705f404b537183524dc23f1c3850fc554a62f9861ca58705c40e092c2a6a74d4c1f483e318354d4e5f183e717f92fa63628be8a467208c8729232a2c30c549a94dc58ec24582598cdc51661375e11b8dd68ab3166c2ac4c298b4a30a26e9c59d1ba547062dc91c0a61f16a49874d1b84b2346a992c5072649442e08a910a905f17dc417543b8a9650ea99bc5ad266d46f62d491bc9887141c621475da5ba1d72968c4570ae64b4427f474983fa396c87287250e91545e1f386c50e95545636683312145544e1f38bdcaa131b4465553138d9e13fa655c3fb26251d2e8728e5b0e961d342e48caaaa0f1af49b45505a9660b528b7d16f03893bd677a8419083a3f8a77acff3083e3f5a734ce6902323bd2a81c5510a9e0ceaa65d0b905d214a2a5fc4ab290552c685c8b96a36314848d854898b724ba23f9c5a50fe5270615c8ffc8b7f27040d485a50e16429c2df547fa94e0c12a3dc51b261503c629880f0a8f3146c97054618096457a9abc54d26ad517e1c58718a8a3149c21f4c0793d6144c60345238a42149c4f5450b8a46142c4f754498a9e1c1aa21c25d28c1507604190caa6d303f49b0c52d266712ac27d53038352071a97ac38d148120163cd88048ab317bc2ac52f18aa2153c19f51c78c22471a976c44b0ac54bae07492eca38718ec8aa81712385466e2d28c2b0a422124a9d919a9003200421d52d589aa133427b52ad820251ea926c6b5222d48ce0749232a48f0e3ca225233a5d615d4274518b80f238f285ec07908e914a62558529261933961fd93ee8e6b197c39a918a8e2b128c07492f087870e1c91943798af20de481f83c31786339438a846b07861a5c55d83930b5217cc30e8fa11092206c5bd83552a2d396672c8ff920f70a0c8074ce58af20de481f83c31786339403883790e2a16a423583c326661a5c2f9861d1092203c2908fb3243a14b45df4ce58af20de481f83c3178615e48c887150b520de41e193330be6187442388490f5e206c4078ce502e247942f986b91ae60af454c4ce58b5211ac0f5869706fe1c7438c857317821484923847098230c3454c4c058be642f48f2471599ca0de438a85370af230146084ce586f215e481f83c317864ccc0fc85790e2a022c1bc85370b4a17cc30e8845108e43943d78ce502e2479405a815101c608440d38577244646da672c08b0b723f2c29b8ce5238207b483d81a7093a125c10894e90886038ca9f802aa36314446034c118b72022c1c99201236e164c0d884970886068a602c57906f216cc926871486f315e41e1860d23624b5460285a906f2304c60885ff0b6e2d8c3158547182a1404299870b181e1164362930f25590de62bc83790b6e30145b185ff0c56140429983c3178a4c945df52e582e21ea21bccc0525aa46c41e183791736307437a8830980b0f0c60285ff25c94b5697a83c30af246c496a919108d60e4c34b83851f414bd61e18603180a4b9634c8bbaa5ab16cc301919117362e545b186990dc22e745c985010a664c945cb51b187862ef496a91b10c2e30141e1947917814b5630b837907862dea863d0c7212d46c630b8c0506f216942bc83c30c064b5456c85f32362187296ac5790c06185c60283790b4a0f0c28b85f10c3646c6424881b0b6611ac5bd95170dde453c8ab9129009e114432390911f3130161e18c0517853e7636292d522e130369ce8690980b3e741bc83c3180a2ef460685a506f20f0c2f891b116f6187442390c523de2f028d8c5f10af20de460683c3282a022c2d2851b0c36212440d8aab23620dfc0f5817125c930361bc87690af2180c2238d8701160e4c13a8fa71c320a3c7ac4c058786303438583c3180a17c4a8994449c77169471d52e596f631a45e051b1a3622b7293ac725299d0de61e183791785433e2c092f486f34ccc2f990cf0b521874424880f103611ac2bc919107862f045de9279086e145c0b8847706f201c42b9936303d5491e2ab8f14a3fb0e947bb50cf87862f0c99985f30b4a18744228e5b078615e47ce871523fa1cb4a0a8bbd178a25244a287690a363ee42988bbf0d8a1d341f090cf24470dfca2251fd97862f149188bac9f3b4ccc7ce8714a19f022c2dc8fcb236e07ac0da81931feb3184aa04f9d87863e745e14fcb836206340f64f9d8e4e07e41e185a50be6187442290e510463f2c1e18bbd0a360f0c4a289490b4a18744258861108a43942bc808b288a4b841bf8a99236e069c0da81b104224ffc7ce4fcb8e1215dc2b98213177a0f843af86bd0da24bbc5df471587862eea386c6c515b515e62bc83c3148515e699983c30e1a15e49da87610a721b84302869923fa1c540d4947f183d1c560be86971e2a1fbc7e5807b1c2915760be855c8e1b1c543864a5f879a2f9a38ac46b0d2e0e6441c8fa08e1b0f0c999870d17822f0c0d494428e1b15e41e18bbb22aa1c0c942870c8d370054013819a8af30f0c34d85ff0d3215e45308a5f0a32)) (q (ReplayFast.packedGroup 6 0x322353c6130ea61a9aa6cc38f29b1566e1008224ab33037430280a6a9ef004c19f54e18e4e538278fcf1f06ba53da7f2c35b1fc9565e1a58ff0ab2b020c044948f80563184a47524b845e492aac9c2330c6156460f381d50b2d563e0d982331a815636385957087e30fc4001537b870e15840bd937aaa4b17f4a9251d78b4a17cc30e88491036475aac5d49f077d56262dd917d0e024b8aac3c3e12529561618e8428aaff080cabf55818dde16eaabfc3f9216d55f62959332aadf08cc2db953f2ade089aabdd55f108955360da808321914d369a6875ea2f7089c8bd822ca93f0fb41554f119e223dfc21082b1057a3dbc2ed8e7e9e233c447a682b5057e3dbc73f82d706423d7c243803f0506383a788d49f1e22082c8878e7ea93f013483e4633878e553201cc295052e000400586330c7e00e412749f9a93e159c8ab84d90b624b324cfc99f00f601d44fc499f933e29b2318c5b70c6105ae34b866902d60d943738691273a16c4383557585a213644ff5565855a1aea7b8c58300d50d361cf83a51ee101ae1a6827d00d6165aa72c3ed27a5525e27f853ea90b006400880909fd30b246d34f079fd23c34783827f1e113fa67f4820b1ce93fa61058e7b04fe39da799cfe906b20d6c1a38f329fd352141a4835d1fd1521678e834b1e45513e00c801101191b9637286e906f54f0e01f8486891b123434b53b380220a8488b53998a7616d43145393847a41928d2c5ab23494cd62dc913b0056020c24b52e9821601dca72526587e64eca695c1b303e634ac92cc133238307fc11251b7847e419238ac82321ca07e438a44eb8a6613aa8cfc08b0b721804220863b0a6e111c24b818f2276033c948477383d6531c37046f78a0e4cd20c3c1610aae1b8c0c387730ded06160b08184a26b0a0c14690069b0f4ba42a24aef95de3c941a48fea95df0d641a38f3490ff0dac848464b84760c8c43f93c30c9621fc577841127a5192e43f8aef19720e443258d870476022c2dc9135233e07b40d8833b0c8e193ca4b91291565467e11d8d870c962bbc1c88cb9226a21fc0b481a3009a2aca89ac0d1226a470243fcaef0722467c43f823b1b0e192c8db80d124b24ee45c1525999720e441bf823b082203b46c98b15171e55d43b1923517553e762838f9ca33f08ec3258aef197246dc8e081710646022c9328d8710fe467c92c8d9317a1467e11d887f233d470604585b9238207b40d893fea33f4ee48cf525986fe10446c98003270e4e4c5ed51b7811608ec1918aef072221fc0ac853b1706022c11d832310fe056429d919f958a0f2c5db4e3b82ce0822577c64b0476022c19190c903d606c40da8cb927fe053c9f881932aca3a4253fc3ed293921fe2d2823b01160c8c9328d870c9632e443f81b503624ffc53f81590a6214040a780e30366069c30d8845108e208c8628aef1c76513c8f780e304762c8458f8b0927aa467c3628763164d38ee0718ac1157e4f543628b2b87ea2b1a577cb232b022b0a53fc5ef0be217cc577487f8b72022c11d91b71656003c0f6804f14fe0c8c06881590a02053c026817107220dfc6c3887f0be60b5417880031c75479639e86ec94ff0d3413e8685093521fe1bf8391106e55f433385cf0a9e17842f195030e0e21fc3a18411169a0eec53f4b2ba4b208ec045832324ca16e46c3939903da05c48db839106fe0c8c9328b2b23ca52145778c69155d52163a285f11c752cae1fa8b2aa4b30fd492c8643047646dc1c8808b0b7207b46c381a3003609f42f99485064605c41bf8837225212642808e3aa90b199c92c4e3ba71655cc9c58c69271929fea428a8d1c7629faa42cb2b0b4a521491a8aa8a90b1694634923515a1496611d91b70722022c2dc81ed1b0e0c8c93293a304ea4964230849b0d0a55eca42939caaf715440d15259847646dc1c8808b0b7207b46c381a3003609f413a808b06464962a4bc08b0d224f7a6c3cd870c97022c191825704b2194c32592598d2220da6c3ccb90476022c92c832324ca55fc06880cd27fe44ec8e08d870c0655ec881808b04760c8c9ff9497036a46dc06880cd22764fc48ff8549247a1d0c35982cb0ec610443698302a71716949c551e59582141455f47c583f21f148f254978a62525aac1c5f323ca1ebc423861ea89f07e42d285f3289d56062d2927c965f07e4597557f811608ec191814f24b2180c22393f0aafb5214a668836aaf7022c2dc8497093604b4348868523fd55e611b8698aaef15a474ace95024146a68d48f52a7bb0ff410192b9215a16549ee55758b3e16945d355738e162e121fbc3f7000555c62d286190fbf1f7c38b556f83e607bc02e8041124554f612b953d04e955b633682749b5702f46d553bb836608c49dd54598b660654a2c556b8dce0ce2ab4c1b327d153761b994dcaacf078c0465565aaca0bc416a5565809a52caab1d1cd0fa555861fe82032a231ccc309951089eb13d49a650a98ada15d423a505f84061ccc85441bf8b5615d40df84748d5b1ab41554ff19fe23fa41a8905e9fe30d0c1a38ff0aabf208c72d84e68e3716b41c6871a95e705c4579555d8eca50b2aadd05920ee0a2c7fe55598066082c061554386de5232aa0c0990189486e0308092a3533e1c1458fa09baf3d5c78385571e9d16ee39385ff0ec21d0a2b4c5f10a3a187a271c85b10ca) (q (ReplayFast.packedGroup 6 0x342294fc617048d49fe2178017086600942fe853509ba1ae406b525f8b3649fa7c8c34d1f213fc60fe94a29fcb3fc47f283551fe147c697e9322a3db07f40fd88d49cc703a473151dd87e62d328ddc4a303fa18242fa934f22ca1ee496788b0a34b240c4ca8c43131145960d492b6a24b1cb4874c61504064d5a86bc1f925be4c8a847c38f11a51e2e074878b23d93ea6301914e9e7717f43144e9f83524b12747c14301b93976337865e9b4317fc3144b6f8be651142bb887696db578c7434b6b86da423c16a4b69821e379a5b0ce09074a383242cc1fb0b5610dc05d817d10b12d660cb91ba96af1c9494a8e5d28452c1674f8eb705023a3a3bcc6c51f8109ce90782728cfb094433e877884eb4fac13a4b0187e6080611a861501f256d475393e906422c042f182010b061654035864d0d0e0aac1814b01846a03e4ada8ea706420bf4182820124bd29f6190825b04b203e41f982fc946318148e347a18a221b14955471ba6aa1c6a395c2372b690f0e518872b041e17fc3b38d93278a3b7c51783c30c5a4ba44df462d8c5a5712395ca7d160228c420187671b260904443872b0b5e26fc5178a95169606a40fc817b0b5a0e1c90687a10f4643943d7932f23922d646d08b56954b0fec8744a7d94fa2c041e185ff06f21d9c6c99233285a4ed45178b5916b62d5c6218a9494fb2a944df85ff0b6e18ac2808d9315322d8c1e1846b16022d7c18d8a7d23ba2d641bf83810a562d2c06e8b571e7646445ad95ff26352a965528767078611ac4df92e9145d2a961e18a99160226fc8d28a2e90d31c9c43445c588b2143436285c525492a7e20189c4953b01dc292918f10f221ec86b80e12bb91cae121872b2c052a6e4ff8ed6952f0a0482149c3871e39423c3c1b3045e459a273c51514f90f0e1e18d9309ce0f0c54d89c50f0e2a944d38def153a2a641f3851f042e2a7c2978f311f522a5c2e882e726191e1e4e28aa513861d143c34aa58bfe485254dc3c30b6e46544e28aa4952f0c6c7c2474f81d20c6c9bf85750e9d29f61f382169387459453e47ef9032130a2b7c6c50ade4a923c3ca97153217fc79889a70b6e18ac2808aa5153e360c362888d10c2213237bc1b301f208922b7d1250ade2222273cb6d1536139c3198b6089cf139c5b491f116de2db41e187ef0e16577c58287872b1e13ac1f080e30dee2daa3f7cb6915322a6c4e180dd0fdd139e8f88b6f16da2a6454d83c30b6e17f481f862b138614042958b6b078e2d848b28b0503f20f9c07484e7042947c65b183c296db364c1e142178d8a139c0748216969f080c8cb83fd0b2a417c11443c3878628c64e28a948fdf02ec19283171cf51d961f3952a87870f0c2da9198878728c454d83c3138646643b385af16da05f478c87ef253e47c470c43c387862c148cc862d8b064fa21e1c5ff0352581c5b787652aba18b49da8b6d0b022da41e19589169d581e0d4925d16c20c841f68767084d58160d4937ea6bf116436280e926be4cbaadbc1f92b6e4722b01c2430806221aaffd5ff251e07aa8dbc5fd236d398e05d8e62a58b16ac03b92c49da70e34a95435786ae3b4a43fc6e710fd4ca6994833f06fa004c88b52bf80824afa8a1d143234158061468f44abff013c227552b83f21684a9541e183c207442cb55fd804a00a41049356905b01ec0be882c8d2b193c34a53c584722c02919c2412789048e0749233024518c611e8630abf74f74ad655f983f2025a03ec1bd00f957de2d9914eabeb00fc09e9316855f00ec15755f3855a43ba402c6df0076155c40255f180be075c0464d4582c235120adc0a102b557be173917cabdb077c1cd55eb808a4c9aaf4c2b7057e3d1aaf3c36f2865579615b8f7aabc70adc7bb55e1a48a578415e82b11cf157869228f6b056e39ea922c2ad01b92016402818a8eef155c01d81610dc60d3c3bb486b9efa155c01d86e3069e21aa8d2c1a90b5a0e342928077248a4692aefc23d06f1577685491a4904f129c43147c1832e1f4a3dec3e70e95139e3e088910f7a209c07486c509cd506e028941aaaf7093412481b325414aaeabd91a69aa74aac6a955db8be602e41878e948ab705f42ad4579848e15e2aecc3e7240d06ae071927c80af015c0d581c4a18703e407693f52186053aaebc3232bab08d421055d3840617aa951c3b3254515762fb855ca79f1c0c684475da79e1d72ae8c17d0b4220ba8c0c2392302160cae255cf807e023cae6c01901b1572e2fb817d041957263b3862eab8f05a41db55c58472466285dc5f9017642eaae1c6030bd535060d9822f1a8157060d983f9254156fe2ff862aab770edcadd83bcab7b010c0f555bb840a308a92cc1b3045e433492c91b2ab730a7cad64e959d2a187aadbc7150f5922160d4838d110912ce35484b2ab6b03e48bc55b38642109aad8c591092d56be2f385d50a6e110c06984dcaadf06ccab74c0d8cda3032a6ec67729b911fe2cb847f03e556b6101873307fa0ef2ad5c58b0afe164c2c2939d08fe1a4a3a7c4a30e9e1392ad4c3ff020e1d7c2f285e909fe164c11650e98ec243a2ad3ce8d05aa2a62ad2c4a705e24f6aad1c6f5070e4742ad0c0b10d4a1e74155472b8e06180c3b390bf1a121d0c33884cf0e561aeaacfc51523f156760b887d28783097412d83c098230c5c60850f99cf604347054753a1f2) (ReplayFast.packedGroup 6 0x265c48187950c4e1ff441289888f2b083c3ca90ab19e620944c688b10a021d3a109c70b07ce545c27393cd10e2223c3df88a312b61cb42ff8c9503ee084c3a1856d26dd228e385820f0ed2189c64a87fd03ee084c8c185751f3a209446488a7207e2612449c1c7129120966798d0d04851ff6235850d29de421a3cad4ef211918260e38949002e00a4012801f267e023c0e38617041e092430485a5129e17d43b48511087e212c43083fb104a0a7c18f8651003e09f43fe88f48c1318240e385f5129e1e544a483fb215a1af42d28511147a10fa412c3d3123d1e564a785110c2e023c10782490ca219244c18795029a1a4484547958ca21924348883e8c13071c30b808f041e092494f85a5129e144421f88451046396ca8b85c5197225ba0e3c08f129e071c30485a5104a224c288843f108a439441187949127005c0148025003e4cfc11d83210b4a54a4424881b0e1623042df83e126c6108a412c5f507e2257a090c0b9024118260e386570ca217d41f886d30e5a023c30489970bfe364c12089030e864c6c46988b10dde395c4ca4609811e083c4a780170052009400f86c512b6364c120931b021206747828f4101d2224c44a817d13b9071e3b3895b083e105c32b86510bea0fc4369808f041e253c012801f0b4a071c460823b0212144421f884521ca208c00b80250ca219243ca8303053e182449647958a224bac44f460981ae1a4488b943c838f16941f881bd0352071c97e86092a5221144118e5b12be17144a54609a9de182448188ef0d8a1c2c22c85131baa1e520e3c0170052009400f81c7120623ec38585ef248d071e0d485f3071e4d14a8c8994811f023c4a081c712b646ec1018c948a27209444585c4838f46ec30a808f0cb619440e385131abe06cc45189650b72504c1fb87129147144c6af85a5011e253cab488a311ce17cc30e8849101e47aa465c73d06f9144e2fa82031d4e17d4282894f0a22238c2fa8513002e00a40ce889f0c2e10cc2a68d4f129a005c01280d901761504739817d12a5144e46d85f50c2e253c00b84330a9a00a401288930a26141446791a7108e353c40488cb01b2067445a90bb0176155c5b748db8bea141446089530b4a238c45dc17d24f51b662ea85e92935071e8dd81c70beb023c4a041c7838e14163019124838f071c2c182030c2e253c219854d1a9e14144b9897707f242dc8bd8787153216e44528dab12dd1416219854d1a9e071c28288f307a655fc49245058b06253c28282030c2e005c0148025003e4cfc1fc90b722ce08b48bd891f045e038caed889e838f1b642fa894f11c6236c10181c707f242dc1e98926838f20ec424916d04061854a7881a70366071c1fc90b707a622ea46dc5a50c2a25cc4758977284221248b694f1034e06cc0e388c68db310cc2a68d4e8beb10cc2a68d4f129a1ccc874860307fa080c2d2894f0a0a5084424884b22da218469392a1269a069c0d986bd0bea45648cb81c711d61b6446d519792ee1b644935159918e1b6445d41c782fa071c4a44d27929e1694a10884510461414219854d1a9e185c0718d2727aa1af48ac85810b2a465c4a5842f0862475409b812f092d47562a08d0d049946ee00b8029004a007c8f34c958c1e10cc2a685ff1929085e28a8216a34b07e410a516590b6377a847d57b22f1354e3628d5296df150473945f58e6643a41fe951e811f4f144a7934f011e16942f985110c36211472d85550bea45948d2895302fa0fd48478b6ea34b023c9a785f3129e0e742d285110c36211472d85550bea459497e8603122a1e944c4516587ea234a7e0c38f16dd17d69a783f50bea253c04785f30b4a144430d88451cb61554424880f11623f048f589889f83253c04785f30b4a144430d88451cb615542fa83cd125a185c68686b90a8134362dc842f0862343424a45f5997217d248ac6132ab917d6047839d269e17d430b853d0c0a53bc11d95691f7e33fc39c95fc8beb4d3c11d894f011e144463e94ef1f65155639292b2811f256c4a7934f011e364c2aa86570ca217d43699165132a1d9c38586c528aa3f0411c8914a2cb4d3c488cd93263517d69a7839d22c9155698d88ce811f563c9a7894f011e07ec00b85530052563c0ce934f073a253c32b86510ece459436985550bea16d485595c51196475448845f5a9de3cfc0be935511a515561ce9165002e154c014819d0aaa128c283856f0bea469446951658bfe183c6c692c48beb17fc307839d0b6a33ccae295fd2b121c8439391bb11a5023e00b8553005206742aa860f073a22d42ff8767011e23cc2fa85b519e6571444a91ed11aa57f439091648beb10bca77922111dd023e45a8017003e42aca7788ef0a1a422c29c808f1129155621785f50bee23cc3b390ab29de3cfc2aa9084ab1f364c9a7456f8c121c942b75589a58a2462aaec3f725894bf62d88603085e005c01492fd0ac5475647991d513193f4680d82b91fa1528e3b48778a58f08bc0d992c6a7d7265c93f8bd2a78b005c0148025003e4cfa426c6bd10994d5e4a686b9123d4bf697e914e9e0303a478052c787fe4b1a9aac6c521194d3e4a480170052009400f83c7267d4c6e2178017005230fc68492fd8e06066a047c08f00ee3982974c17d1e7d3b9e7dd8ee70d8a4b7e07488b0a58b1c9cafe52b7846e4ed2955cc3f1b16)))) (q (q (ReplayFast.packedGroup 6 0xa1c6994ee798fe2fa46ac82bd0696092c6878d6108122a6413582851ada44b46994e739dce092c687834b17d235641b68d61052231221a5c5510a9e17842f1834b15270cec1df434b869631fc1258d0f009255b46b6434b8496343c1a58c491413010ca59434b816a153c2a8833d1aba2fa41258d0f1e4634cc1a58a0915260134a82891e95272fa46ac82bd016a33141058a932a0a003c7394a0980e2092c68785890af635847a08cc503e2082c0e08a089e83152c2a892a69e472fa41438d589ae30d8419d434b8496343c1a4834b198a53746ba4be98496343c1678be91892092c6878d710cee445ca2e800f06de35841448ee99a6639cea538d6c9ae335d46b8824b1a1e013488b866d1ad935c61258d0f198a35c46b090ef1ace35b46e58b5318fe0d846ae820b0eed35c65f48cc50b1215ec1bf81f117d231240e0824b1a1e17842ef854b0b0a161c8778d670aae0a2469982e105c64f646b884ff14f61b1453a4d69873e2ae25f4c24b1a1e0b3c1258d0f1b4e35b20d0c0430a9615441b681df0341092e1258d6c880b01148af424b84961014662424b8496010473944059dd2092c2028d6117d235a42488ebb01292fa65f48d591b663c8a5f4c50117d20ab4125854b130e359c01e866506b2093c3e488071dd2177c2e782d118fe137410584b91362149421d4ee99dd2339c12f8be90496051c16a4ee99dd2092a78bc46b0129092e78b8d5917d20c7462482831a663c5c6ac824b0bc2161c9ec87691aed3c8e36a8d709e2f0a34624424b9aee3c5c12549f38cfe27ca78bc62719cd092e62485850af60a0c6b68d330d2e1a141254f058cd6125a5f4cf171e0a2fa41e182bf18fe0c9478fc5cf0af605140a0862a9e2f35b46bb8f0517d2178c2f085df0a9a15442c3869729d21da419293d91a660a0c6248081026204f4043926e9e0b2fa42028d610832339a75dc1e319cd2fa66ac8d6d17d209fc6994be9851a52446244405880a0a2c6ac49f38a9e1534333933a880b101475d8ce6880b0a0469982df1ac610142f185e1077a1624170822d195216142ef82e309fe35c42c393d917d227cc59b86c5167927ce9a983e919ce137c0748d69029a27ca5f4cbe917c53c0631385449dd304ec6734ee783b2339a227c5df0a96173c980844e9ce739cc6734ebb883e35da739c54b0aa207640ce4e718a961544aa74e63998e07046264e578af652824fdce570a3e146c4fd4e5793ea149c61244f38c22161427985ea9c53177c27b4dd5872632726d5cf291c6a07048144d45ab2e3f92693c6690e0d327678f835306a20d5479143b187623272681c169033933ce7388eba99cb080c99c41218626048265cc5951ee132563998ce4989f0ff482f498d8a322632447c2b1111d22ee2cd88ba922b0fc448a47778cc21dda2adc5a10ab530ae2f8925e96df0d3c6a2455d8b421572157c661055d2cbe681808e952f010caa142cd859a372a51ec2d3221d265e3018444932b182c9d446af8ba21aba4c6c59f23d1262628a92ea9307167c9314821862620824b2c59f271d253e28394348b47168c615494b87164b22496c5f323e1249e28e9576924b28fc0be8ab6923f01341b6826e91b7012c3b584d927f64c9a469c60125d9233e46788d3200a0a4471448d3a016233e46788d3050e392a469d043119f0a141448e3c9193233c4648fef050a3f7a467cfc520160a2c80248c984fe2a5a458ce5105063fca453c6150bd6162411348a384b6004401280ab093d224e2dc808903d9223e34e83a5052d220e2f98b2e8ebb1b44ad4475187fe1b44083875d2b521d449a648258da206cc1ff81072b5208b43fec59124e106060d1802b036a220a05bc5f7016e060410647bf87da56ca2fac5130e164c7a273c3ed1d21138e2ff81c78c5e36842db8242811f17d427183f1129217d427183f109ce023c10781c706f2007c0128109129e227c07485151dca150425a80170052009400f933f07a64d5a271c4e7038e023c107894f0cae0094328801f0da6138c201876906f20424775877925bd138e32b86510da6139c0e3894f09c6528c4c144e3929e023c0e384e7278a257c4ad870b0d8a1694288952909c621143a583e10f7e0c2436d47bf8be610843cac37f2715182613e830489cf071c4a786570ca2182436984e70f2a23ac48187670ef11e56047820f129e009400f87951b26260c3628379021222940748ee88f2b005c014931b033a1e544c188c712ee1b140be8f168f2b1d9c3bc895e89cf023c4a787950806240c1bc84e711291e5604784030cae19443698617041e253c00b8025003e0de4084879524fe03643df88b11cc64faa3dfc4e7113d1e56201837929de3b9a304c1c715fe17d2109c58122f9071e047894f038e182444982130f2a256c47187bf113e14541e9874f07861ae44a647bf91c6005c0148cf32bbe53bc98d88c1033a4ba44a947958ec2256a109c6570ca21b4c4498609038e17d4047894f04261b144cb89030f2a140431387bf215633cc4c6874f11611efe047820f129e10bc012801f29de42143df8109116203a478147bfabbe14e498d8c4e8f2b253c04785f5038e182444986570ca21b4c10986c5132e240c107801700522094a7789890a1a1e54aef931b11a606744ca817d1e791e56047820f129e009400f81091e0222c2109c20f0426) (ReplayFast.packedGroup 6 0xd042a587d71a3221b410583691b4a2a8417d8799195e4bdc880810f0a6e269a3ebc2b301360d042a7855106c20c64aac886d0f02347488382fb067e32941ce9382852b32f41b08ccc8317092c03e82b3068200d40c58ccd06ca3364331824f0f86441c14a418b84ba062c4f98365056600d412f83410f121f2487d82b301360a4c18480b51bba33f4aac841d0636569a3c4c24f0cc637620c5c2b3006a0d04436820b1b4a0bec65791310f0a1fac0c5429584960acc04d854f0aa21e6c14a4693806a00cc65e43df8a9616142bd83de8697092c12e807d069618f64f98cd287bf457ca71804509390d2e125825d00fa27cc6e6824b00fa082c04d8033023a0acc06187850fd60d04436818b84ba27cc6df818b1a4a09fc17c8d4883170d041b0818b1b59092e03e878905660a4c18480b51996082c1a582d504ae092a1a5c8d7049727cc6cf407d8d2618f43c482b301360d0403e8da3199634e49e3803304161f643eb90fb0fd60a1caac913118a233bc0858cad00ba0d2c6cc818b88120f7a03ec6930c7a0acc04d829306120d042a5836106d21f84134807d0fb636c469e8db50066082c9e387d921f60a1caac80c918aa047425a818b25ee36a203ec63d00fa0a146a6407d8c7a1a4c1b483610566026c149854b278e1f6487d8285198235446a48033041601f412580c88fc31a4c1b483610c7a0d043f087db050a33023f0c54f0aa21fc43f08db08fe3152c159820b154200cc04d854f0aa24f1c3ec90fb019212d497b87990fc31024437879b873a0cfa3cccdb50aae36a2349c63d0566026c149830906821e6465e8d291a5e21b49e38d1d0fb20c0487d955919be042c08e841704421a4c1244799861202d4149863d0f121e6c16a82b30a961e641bf83650fb609fc1468d511a92311410589871542155c6a1479b9a7209fc68b4799851609fc69e463d8f120acc04d879b0806102420387db0066082c3cc8da31b36366467793c70fb243ecaac9131023232b462881e30c791e66105840905660a4c18480b50f3236c41b082d515291e66159809b0f324f1a3edc7890566026c1a08ccb19ae33349e3836106ca1f5465e8cd921da33523cfc663049d1e6e3c4879b0d0a334c159809b068200cc436820b0fb60e743cf47db868221ba3cdc78906821e6c3ed839d10dd1f6e105834110da00cc159809b0f3f4bc46d18d9b278e1f6487d913105ee32b23cdc7890a9e1544665833f0526178c2f083bd07da1e246658293061202d4ad3836104fa3334030829118751e261d2879b0f121e7c66047cf88d61a5a3cfd13719a51e6e1a082b301360a5443787998fb20c54a12478986820acc1d2809b052a1f543f087cf001118f6110878880130ca419580090c7a09e23c4c12f04851dfe2a7854d26791dde11082468dc71e640c2424b8496350a349c6271a4119f68838294865b2dbc88e87d7052901f612b89f303420acc33e8661006e10ac04d83410cda094c2a585510eee1e2462a8ccd1b62046402683670d3a4f1c6cc87d5074a1b8c3f0877f21d60cb433d80090d2611ac03e819c8f1319f43368291050a44b462247778aae1d4e10586df8a962b0a33ec1a101360d0412b80431b4e0ab416789f30cfa1d4c36f84b90317155c01b81a10136082c3bb87f1055e11ac3c495590f061e043cc910703164f1c0de8dcf249234023c4c10b294a02423bbc09b0f121e7c3ed913103164f1c6808cb5037a339a36fc03701361b7c3f8878921e11d4e01b820b0eee1d4c36f47778972535c6c4467d84ae27cc6d382cf055a198421581a10136094c3bb84b90cfa363c6638d890d3a0d9c2488d7b22220e94371867b10ae0a6a33ec79b1b4e0ab433e836729ae334233ec1a1013652449e387d50fb61a74129867d0dc636641428d388cfb43ac33e867b1a8e200e24891108f37095c4f994d71b9d1dde12b89f31b4e0b3c15680430cc200dc21a81a1013602d41a085df0b9e1e6c1b3877709ba1244888868518921e0c3c087e1220e4f1c6d18d4d074a200a624c0c50216025404881d900ba33ac5f4c10f19411e6e01b809b19ae331c34e82990faa1f6487b90fb08760314235810b021e024402e8c9e8eef095c4f98da7055a198401b81a10136178c2f08367077e1ddc1d28da30d3a0a643ea87d921ee43ec21d80c508d6042c04a81d919dd1dde1568661006e026c2ef85850d2e11ac248843b09ee1ffc3f88bf5220e1e2414d80c50d3a14546e7434b8086559a125c4b525ed06861258d0f147a0d2c1258d0f0bc617842a58c7f0eee1e6c5f481a106c20dbc6628d5d077e35d41058ca90a96155c568839f1aee10446b14be98f362fa46ac8d611ada0a14a488d328f3731241258d0f06962fa46ac879b04d635b48968f228f372fa46ac824b1a1e0a1c6b68d330cda1a1499691168eef2fa46ac824b1a1e1ddc007804318920a1c77447778a9615443cd819d0eed339e09794ac8eef1e6c5f48d5918fe092c68782570bc6177c2a68551198a082c3bb8d610812283c0e08c4919ce0a1469980610056023409780b28eef31fc662820b0696092c687854b06c20dbc6ae8d750eee32a66b392f70d7243ba3cdcbe91ab231fc15e834b0682092c68781bd1ce63314019820b1dce0d841b78d5d1aea05840c286e30f2e1e6c0af8785065a44c41cf8ca91ac63aec62482f71e47)) (q (ReplayFast.packedGroup 6 0xd4c1ae93469b9f13fc0474989931237361f88bdc9b8712ac36892dd195526266af8b2303f220ec422885110964394411879310c20fb435c8b5b07aa2e041c88e9113ba149c4c480b906264ddc0908bd5024a05c4255807125f6442a6decb710aee491a6d8cda5180136a62f98da58e16491a6d1c0cf23b529ee5e78a7b1586367e5e083d30d722d6a6cdc3d1170129ee5da83f117ba2b0c2f9870b297a51122e1ca7b07e229622e0c5c30b81363e101861507fa4aec27a90ac9aef17fcae44d758a1a0e3c86c8d748b8317049654d758b56487a68ac2411a2935b62db8233036607b262ec25b04ba3172507cc3f09a242fa1a5c61506760cdca8186eb2ba50a8e1a582a3141d35a60ab803f02a9359e9d784ab1aa1359639691691ac717541df4d619ac20ae4a334d619fc20af474d4d5d9e360d747f04d339fa20ad46994d5b99860bf234ac6470d2935661a183531e69355613e8d51801e006406f4d4d856a38b269ec2b505720d64793468d8afe16043464d3b8e5a0efa642cd3b190a408269dc2b1057a3ad269acd351fe63f8c1488e249a6b34d4728828b1c7d34d6147932a9a673f441588fdc9a37346c692c2b505723daa68dcf4905623d1a68ccfd522e60ac47f14d17886210cc27b808e9a1f0cbc4204d0ba9822c925c7c3cd171d32be0528cae9a03029415546e58e5a0cc437d86e50dd933be052949e99cf339c80a82b91f99339e15a82b11fad339630187290df21d0a671c015004e0674a214cd783f206a48a195ca99ab008c69a4cc5a03e0af41588eb299833a841438df0990b0adc7614c819902321415b8d5a99030ac415e8c80997b008400980de996b152cae14cb3802a009c0d14cb1830605ec52c449f894e127a61dc2572776041c0478c3b094d1fc62d987f0995f00fc06f4cad820e023a654c1f70b92561c5a64ca78ece4ed23f8c6030fe132863018566993f20ec5db4a3782fa28da3b8c01302da1dc263fc0210026035a635c0112881316e020819a98ab0c2408f81131cd11b363668711195531467b28fa105023d4a109c2132325312629386dc9883080c1de4c3b809a56f2612cc2506b60d547a64c259f4a0d447ab434d9f220d341d08f6c97d30e4404a4aa1847602140f54a07836a50724d3c72d1fe9236646c828f05223f7a46cd043051a3fba46bc83b109621842f9838b062e547447a92e7212521be0f881eb0366092242bd55713191fc6a0c826e8fc3067c68183768fb7029c14e44f58b0e13d23ebc3fd19c91ed67c28e1302323a12227c045089d1e661418c7a8eff1dfc2cb8799059e43ba3ccc2e1026a04c461e813519c604d41418cde8f130a0c671477f826a04e42cb877f19f11e163218d648eff165c3bf812b0272177c2e784dd0262125c09a862b187a33dc23784b9184a03f44c7477f825604d463947318bfe3cc2397c66d0d211c1630284dc8d571c148ab46938e5e1cc487993f28cd31484961919a8c7b3c1434b43d7801e4af21a5c18302f6299215dc01125390a8e0bf8adc852b19ac334914e84a7004c048424b846641920c5d399048505d6242928e80fb1cf41bd405580fa01540d085850b0e05d41258287057a062c13582c90d1a369c6368c3b04161cf41298c6a8317092c0c5827f050e310403e8d2929ae1b54690424b857a092c0ba8cc100aa06842a582c921de350c6aa873d1a763542125c1750a96342c15d828d1a9231144c38d43049612e4a6b8d4684970d046858cc10066199412787c9100e1f3c21d4175849605d402a81a106820af414a86430d0a082c15180331a4a0bb42a78551196244c454a87831a3643b4022824f0cca371a151cd25051a319214ac24b057a05d402a81a1052a082c54a42958a9e154414f87b504b6153c2a682a31cb9092e02a81a1049609ae12d854f0a9a1a94339865e849705d402a81a10a961a1412582911b5a0dbc6ec82bd04160b248778aa10aae371a125c68504963192129c54b21de2a842ab8c5a8497190c02a81a104b615342a8804300c232cc88b417580aa068412d854f0a9a334c34286a5227901f602a81a100fa05d465e827f05de33020bac05503420bd40ba418b84fe34920bac05503420af41058175031601f43498055034244c43c190ed04b627cc125877f0d0e3522125c3410f120bbc685418b85de329a0bac07d00aa068412d827f13e6349203ec05503420bcc03e836100aa068412d86ab02ea0d0417a85e10bc60eec6df8cd30416062c6b48cac8317101c1058033057a44c43c287eb07ae0e7c6cf407d80fa01540d0825b0d5636b40bac54f0a9a19fc336865e80fb01540d082ef00fa01540d086ab04b6153c2a6818b0cbe19b40ba418b8cfe05d203ec37f00aa0684355825b06120df417788c90a9e15349a540558496097403e863d03160d0402a828b052901560c5824b04ba01f42a7854d00aa09ac34f89f30cbe1a1c0bac2851a9101561258369031601f41a082b30b9e0dfc12e809b0526094c2f0854b10da082c2048aa1153205d402a874282eb370c2ab90ef1b7901562a5820b154223640198309016a178c2ef854d0aa2105c17d8be9274a02ccaac89a7140e1e0c0a78175008601540064295816a0a4c184886d08123474ad38d2f082e337a0c5c24b04ba01f41498309016a062c16a836113e636b20c5c2b30496062c14a834b00fa) (q (ReplayFast.packedGroup 6 0x3ec88d4951878e29023b7c50f182d17d63b785f5132226248b18b2312a2254c8e28bdd1b36249e1fd8761215a54048b5482181e601ba2fac9910ede048c7ce899f1586277418d80bb0bea208449380e32b822c8a410c9dd0bf2048c5a381b322ce0fe4abd80e3020e55fc6178b7309462082561c1230bea1e1c591499f93223e742fc899f271a54748e28c34933f267c399899517b529d618c86c52abe48ba52ccfa51531292e1fe908e9453189c839418b83163b7a4c9c2030e5a0fe41e085ff224a1d846c786b519291dbe5258991132626243b78843aafe14723b7c9890b5a26441c68993164606a43b7938d17ba544c421476f964618342ff81230ec22bfc1fd90ad2572090c368870927322f545e4886908b2376c3b74989931226424c9ca4b13222f6c4c9856113ba212440d916d03fd264e4c883d3132628a4abf8b5a9453048c12383791645264e4c88993078e29624c9c9911f3a17e45148993078e36c2514c9911f3a267e3938993132b146c46b4993878e2ffa4c8c123178126261e38bb48beb3a6c5da4569ab5e318228ec3d3078507fe5b885772871048e561812303fe357c5918989024607fc2fa8991179e264c4ee83f10a3a02ec2b495831092206c4ca8bdc932717d44c4812303fe26445e785f90a36187c424881b1326560c6e689959702169472e499386420fb411d89910c2e2f3c05a80c116b64f4c325829f2a0a0214a9d8159029e532417f49918fde27745e785691096218428e894f86321b722fac5f502451fbe1c884e68b87064c55041ff8b86262409181ff1b260fdc4a78bff1802277477488510f26212440d88451cb62f3c05d851b03661694654937302e239745c683910fdd07fe09185c313122f3c4ca89dd133e364c773899113260f2c5d3823103fd267e1fb8d930a3e02ec0fd8231186a3ba442388510f5e1e4c8e4817107962ea41c881eb00e204941848f70932b170c4a7d56902451fbe18c812500e201e48658bee8b872ed40918d930b8626245e785f90fde2d1c28d8d93168e1c942d2870b1f8a4d923f7c5c3024648c42facd9317b5170e1fa8bdc84cb022ca6a41238b862bec0918d8d15fa08e44c48bcf23021d9c2ff8ad11dbe2b9c4a78b2d15e9048e57d85ff0ece170c3f78ad107e22bf44c48bcf0bea277428f8a8d142a01d418c8265262a048a132c5f513ba170c50a8afb0bfe1d9c3f78ad122d21bbc54681a915ce0e3c13247ef8b863c142e18f308beb2bec2ff87670b8609049dc923323322b9c57a85990fde2b441f8916915fa1bbc2fa47ef93122f3c4a78f048c5b003cae645c38c5a2bec8c089950b8628a23dfc0bb0bf2128c38a87ee8b8726245e78afb0c5a1d9c2ff839d0b861efc4ee83190a3e02ec4cf931514ea1c548b249958c5a2bec4ca862d15f61d9c4c48bcf13ba02ec39685ff0e861bbc1f885f90a3e267c98a8bf916922d0c25186c506324a6c261499f95f61d9c4ee8989133e02546f980dd05a20c6471f4bf983524cda4cac7670f7f09043df462d8c5a2652596c23907e6041c7e4462d95f61d9c2ff82391dbe26245e7862d13ba02ec74595cf1f2126567f98c3114b22cb40d48afb0bfe1d9c4c48bcf132a2fe491989dd07ea3f9460049958ece4dfc4ee8241277246645f785991f7e21a4600870b132930c65258afb200a402c79a83f513ba2bec2ff876718624c541e683c306321a5ca5d500b93122f3c80289dd0bf240541fa900aa02b14242b7c4a30add402eb028b48a00b09043b393b923e93fce0fc81fb16593f9661d8b2c9fc302ec4934fd5a8d215027d2c0e302413c8e0a681411da93a862f285e707753a7e2e88b078bca1d0a57dcac314962f6c4c48afb179e17c49c6924695f70fdc00183e11d41262674f8f2313123e948c08767194e35dc54686b913ba135457d8b069d3f3e947918def041e364c3b38ca71aee1ae44ee85010a5613541e18e8b01723a7a7e8c5e50bce4df2091caf50d8a048a791c9891f4a08e4591823f149609044ee83f1271a53624c4cfa51b26262452c8fa51e4637bc5f785ad0ece329c6bb89dd0a0214ac03b8bf91f7e4874434880f0a263002791c98914b22b447d282410472277459681f903521d9c8558bef00ee14941fa8c0126be2fe429580951cbd30ee38594d895f702e4745498995861ae44c483cd0785262635c84b51e462bea0ffc391036647741f9898903fe064c61d926895f72bec1e68b729f8b0fa45914fa5896a3e767918bda9f23267c70c4f7187e610827b6c3f329393cd6a408b229e632854a408a8c9d3f28545468ae71d3e2bd2791c1c9158515ae3a4884528a215b42b591d29e0b0fd457e4989a7b6129c11541c99312072474d4ee98be64de275dc5d30bca13720e4c3f51312072475d8bdd1dcf08c40d987250be62d5c41d83e1108a08ac72d810725662f52759d24303d507264c48e9b13122f3c1fa81c8840304647bf41c994961584424916d0b4e3acc75d81c913ba2f742b08849101e211472d85a70e4a149c95292b30d7a2f542558529020e4b448e58bc883930c849f4823501f23b9c0d3837f0392080468fc0711a3d3b9e19095d49d772c8c9188bdc9d670f841f98ea1a40e2c8a74dc3c7178126265618989176939ce293872711ad1fe62f987f89b3f55fc4e24a7b86163a524c4cbcf1b3e29ec4c48bce9cbb) (ReplayFast.packedGroup 6 0xe343858a9c8497210c6c7851d1086025c2fa831b078e1ae43c68a5481e7092c27a823d16c62c9c11e8b630bfe48541e888b7174603cc6c648b7812e17fc81f85f5047a2d8c5e98b2f0b6e18ac45b80f3078e14cc280896d17fa496422c92e51ad903ce39680f2916f100c65944f5878e13d446180970bea0f4445b958108e522de45c8a1f143622dc49348c3964e13d61e3824b046e3714125823709d617fcabc80970bea13d452e8bf317fa310c2868bf70a7253aa27ac72b04970f1c5798727132617fc307876109ea28ccafe83d1049624245da851c89eb0f1c4e983c71632025c2fa87270ec217fc30783ff227225043ad87110e1e147488585bb09ea1bbc84e81f7118657444b34b8baa7e32b4ab74b89aa7e038c8b04af3932630d2239c5f708e5264e39689930ec20fec366880d0eb61c3c368808f154b14745ba909c9327264c8b18b269327100c5528aff1326090a552c51d2afe2c9a4e4c59f02fa54824aeca451062291a482c4af260121a6313849688e705f41c68e270aee474204bc3c707a211cc04b919116f1092e5858b910ec2092a271c76109c51b6e3138ec6898b1b1436d885b1046396c2e2447388e6471404b919107a224bc5c28931154911ce04b919110860f4458441ffa5ae30fa04bc9c9071a25741e38097098a2c6426285fb0b5e11cc674817113920f1c381914f086a21a48aa9579176207fc4e9486988e633a40cc870310d208dc7f286e090d313144e4895d078e1c2c1c6881d975e2a744e944c5971611cc3818b8922aa21a44e4895d071a025c98d8b1f120a1474674819103324fc42fc85fb0e0645542d7914f086a05c481080b515e61ec440e84c5041921f63be887d28712e2e23987031712455443485fb139225741c680970b5e453c21a8ce902e2100c12186e10e6214044dc831b163e2c8496d885d1bbd2e262fd85af08e61c0c8a786712216447a0ffc0bb0a3e4ac443987a303fd25762399099186a14745c4847319d2066438185fb0b5e453c88588691b021d844e4819126362f4c2fc8171164e25740fc93030f461ebc9f8820d016a40825c4c47319d2066438185fb0b5e453c88593271b021d845e988690806090c398874f964e27843a78bd89393254443489c9238a28724e4c47308062e244e48a4e971311cc84c8c2f10d311cc2fd85af0e06453c67481990a96183c101872d10d21a849938bd508892726846900a90d3080c843447387a221a44e4838d08e6025c5844473880617ec239886903161d841e88b8493930f4420185fb08e621a40c58761147e471450d486987a2210c1e38b7888e727241e8911b071a16bc2fd88690e8a11cc887486987a2446c1c6840310d216bc2fd8473174527261e8911b071a210c5fd870b078e2e2454e918f1392206c275851317152fee88d8843071a100c4348bfaa2370f4451a48698ec221a41ca9078a21f2c3c04b8ba297130f1c5c4510b8d72147287cc5092b6d061e01d81868d5f179c3574d799a2e35e265cc58919711c5628487148b870e442e142138ec2084a653c241194d43ce16795e68ab717dc2ad4add82462b72469c5b311a543c62a99546a1d74ca419c50e996ea565286ac25d2a2911fe2dc847e9feb2dd47fa474f8a0e1d3a788c2ad1e2134ae1178d2a830f19840c346af8bbe1aba6fac25b2b4905fe0bf95a296d337d487c811316d14336053952e812f16b40fc92a907ce1bbcace80969bfb043c6fe50c387022c2285ac365076d2bce40d938515e61c62856d2532555426638185baa1270ffc349508d8ec242fc38184cf1a11421e396854b0c1e1c0c25d8d08a0bf49cc1e04ddb81f2376c8615021863e131c14f93270a762acc1b38d3b02a60204630501f8e7a453a80acda302a51dee362877b21a9402e3818d0919d206642ff876103164c9a7f9c4310866373a349c69327dd3f96684853b0a724c9a3d4c29f0f513f1621884f891a706544694fa5876e4f241de4f9d968632aa7c8c51f25b5247612e891c9e6b14948c4491da7a624721e0c20307f20f02798d15b16850f061e092fe8def08bc37b4f0580a21262773c4f9011d3a6e5dc8e0187962e125d5c3cb1755376e12c825b05f935062c1822495f72bec3154cb3836608f42db8e0119664262079c8751a82080c0798d4b1bb5397604793f09bb708f40d990cd09d6023c6ed4e018b6e06cc07c83932a6208926edd1b30056064c6b64dcda9e200aa5eecbdd06ed36c607a93f127fe09a45594d9b87ce2c924f3c9cf0796279a6c7c3c7133930c61e38c309b1b0f1c5f94ca98a3e50da61ac3c717712fee1e38bfa98630f445bc4c2f878e297260bc51b0db930060c98bf897ff19fc18049cd93a21e844e64bfb87a22e425fcc26906f92fc6302915297df071408d95ca8f1b147c2ce8079086e50dc3c6847697bb480c1ba4bdb8a5649aa092c20b02492f5610183f921692f2608395c0924b060c4924b41968236ec59f4bc184060fe48bd4bb5971a16ea5d4c59d2a912e9e37d8d7c8f53554417f450388b2140c3d44b8d8e0254045a34b818ce212625b9c4032a652dc62fb91a11c02156a5add0a506752d26393875e968f45f435991ac8f7f14243df4b438da2023c8794b2d878e0f444e44b23878e274a58ac51116412bee2ea822495870f2c58a499faa962fc4aa5850d17f5262607d936092a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53ca497c03f027e311a484c5271211247633982cf1b39242628d852113e9241633892cc91af1e0488386209187304c60e8437181522e611b80f907fe3f22386c70d15c122de55d8dfb1571228e1568324895312a4613851918590f8e4518c1507c62fda451c3e707d22f8243eca2528ee295242bce6d1d06155c74448439146530a40ec37916511edea4c8b348ecb16dc3b24773987e16bc2fd87728ecb06cc9204709835229ba2e3c19b0b8e52da256c4ad0162527c75046db807e4a6406b4637850e3f1a305cd9704de01340f545c18a5a12acaa991c68adf025c05c80c113d9147642b8dd289e3196c7d244e98a964332262ca432bbe275222cc5070add101e36d8e7e87a70fccaeb43d182ca50221e3c4f10b2d0e3638586c5071a11642e0438d8e16182c2898459261d06ae1f98239084d03ce1f99265020e504204bc4032a660f1c04b838d01e6101a0c5c6ef0e0622ec2fa40f38e4e03cc2d683fb2afe42dc5ba85e703162e9c3fc86490862023c4838b4309fe06a40d5418b87a2062a1c6c097055a13a204bc0f307a620ec424881b012e2ee43859438812f20ec42480f3071a025c201957f098a3abc91585f4898b03cc1e88b092bb22e121e9c0f30b5a0e3404b8bdf176e55fc5928d9b289a1d9431b95f9170617d44be8bca831720ec42485f301e60e343d28fc111ae48ac5be81710a3617d431d8b7e81e70f1c1e98a9f0a3a062c07984078e4e101a0c5c0f303162cc43db40f396e61edc28e883b07c21314424881b0be6025c15693d3123a0cc485b80f307161c223fcc6cd21391c26a2287090d6e3e72079c40301e61b623dbc51d107621443fd922c8f4f12ac29693af20291d6e0a982488e9f1b6485b44c59862147441d8849103616940c5874f0eb607e41f384c48eb71c2c861871c8e9f147420183d107a62e144e2872d0d7226545bf451d8e9e471428e47599c7617aa274c097080627142748bb7012e2e9c1fd86cd16ea256c84e44c5862e13123a7c18b012e2c92323cba70d9a428a28ec0970a3a13a404b83d30c8e0fec5ba8ba70d9a256c84e8b5c8c8f025c5ef44e9812e46720c5c18b0ff20f4c04b86470a39062e1e9818b09d2191c3a792c71ce62c8a3a7cc350c8f100c6cf44e989d2025c28ec3c7176d13a620184e92b722712274c0972afe2dda239c0dd0c0250ea203c8d70a361ae45d84295852a1a420d2c0111209062e1e98a9f03161c2c0d285f32a39062e4a88a4f0316025c201957f048e13a439981a51336149c46b41a5812e29320c5d57f143903ce377945e812f025c07985f503160e340d489c91da611cc66b876516e21e9c20386ef0a3a21842dd86b917a612e436e418b81e6471428e8097080603cc2ff81a52bbe17d40c586470ec216ec9cc86b90dde0f1c529883114a9191e0c5840301e60694aef8c2e8317025c20180f30bfe0694aef85f5041e1ae4323916b0dde062a323c40301e60694aef8761149d069607991c503490c9e2fb85f9179d0696079820f0bfe183c0d283270c8e1d8439395fd078e147459685bb11422e32193c0970bea167c0d280f303f20c6c32387610e4e0f1c28e86b70d660c9c3ac83e10989191e0d28c34898b0e2c3db41a5834a1314323889f1136249a323c1a513c113160d283d1138d062e0c5895c834b0e2c0d2872d07a60f0c2628761174e16ec38083fb123a2d0c3ad44c581e60c6c04b85f5041e1ae45e9874f098a1e342978bcc898b17fc079831b012e17d42628a4f0b6e18ac0fc81a50d722f4c28f80bb10ea257c2cf872d0c1e1e343db8bcd07c243a4720950d08be42dc895942928c2178cac88ec6898b03cc66b80bb04971ae45e941a587a22e143b083d1125e24c464a83fb0d9a191c55240f3871603cc12580970bea167c0d28745166248920d2c38b034a17fc2629215047a147418f952c898b147440e81a5098a21d439685b7012e17d42cf80f304961ae458e89b9163e241c18d851f244a47e41f08b21216e43a4720852f08be179c31e912709ed207604b85f501e6092c1e983c30d7226e458f831b0f1913161e880f304962c220d2c51d071603cc12580970bea0694262870b0c1e2c742da8a1d063e100c1cc831714de35fc82181a72999131628e838b0d72025c2fa80f3049628740be8965163d0696079824b137203cc12580970bea069450e424b8bfe025c12585b7046618ac2fa881d098a55e42758b2f207e210c1e3850112c62fb45f58d2b09460dfc89048438b3e48dc1c5903f09d61c2c8c7881b0a2625a45fa925912ca05c46b644c5898a207459144c58716092c2ff82330b6e18ac28080970bea207418d83c7098a167c38591f921b61c741f088792a7e1e3c0718107213e2fb46f78bf4898b0c6c2cf8233036616dc262884306fe07bc979817100e236ec5d995251761210e18d870b231e436c43c83e10f1e2e2240ed1630497092c2ff83c7103a55e45d7872b103b22dc04b85f5108620720d2c17d0e1621f40d2481d878e274c1e3838d0b3e1c2c18d881d11722ecc9a18bb10a3e486245cc31b071a167cacf48b79086254227ac50d0989092e12584eb012e17d445b838d078e13d49158513176522de12584eb09ea22dc1e392f4916f1c2c1e3918f14ae206c28944f58e56092e04b85f5049605f41c683c709ea210c1e9896507861ae44f144f58496) (ReplayFast.packedGroup 6 0x224c08c811d0a863882450c5e3106e1a5c2dc94cc907b1a5c2dc8c0c906707145a685e3046206cc115810b0c2a185c0338107294e53cc2dc852708ff150c7d943a787e6071411881b30c2a2d349ed822b0d16178c1d3847f00ba117421082e118a21a9e021953c88bb117434b447f874e071411881b304564f6c0f981eb219216cc34b81a3009a10841708c50874f071411881b3084202445ac8123212e212c4308309189102460e28d5f1142145c35381b30c2a0e9c04881e929e20fcc0ef8231036618545a693db04561a2c2f1805d00562cb401f80431e0e106c44b409187e60e9c0e28d5f1142145c3538231036618549ed822b0d16017404880890b723732048c3a7038a08c40d9822b1156145c170805d0d2e02440218c5088bb44aca14847e874f071411881b3115e0e9c20d840d169a08ac8ba90f305c22b4a1d3c8af038a357c4508517046206cc0f990c903d616cc34b914502460fcc9dd8107063a0b8416d80e308ba534c419883d1fa63f9c1d38e54915f0fcc0e28d5f1142145c11881b3169a4f6c11585d501c6041c081808f1ba2209ca2c812308ba0f2c4e648ab838a08c47b848a19156145c0e2823103660e445ac81230722357c11881b307e64eec08193db114207bc2dc80910026010c93448ab838a08c40d9839116b2048c28b81eb031a22860c993bb020e038c25388af0f4222aa44bd5551e311a9e44b83cb1141145eab481c488bb27a43d089e4838b145c35381c508ba252c4e846a7838a117435349d18c2e025c617451788ba025c0e28b7a88bb0fdc28b937b08b91e5668c87dd28c9117622e85f310ee145a22ec51708ba07142f98da513a1145e1fb879488bb30ac28b81c50c2e025c4a5845d185f0f2c9ba81a717822eb2615c1c50a2e025c5bd49798a22292222ec51708b91a9e04b8a3907962944abf8a99012e07141ea8a388a2f08d40e283f306420e5c21044a58a424e2a0e2c6a7038a12949b385f50d720e644bc8fc0894b071422ec0971485116e2f99279086e145c615845b08ba05dc25f86f10de61292353c097038a185c6178bc10b1216545218c350e5a080c1fc83bd054e0eec3ae93dd0ebe023c86a873f0d4d30d62f98097186930be04b81c515320f345d649fd846a0fcc9f48c2f1d4d07161fb81c490ef1584236c84922da36f20e2c1c50f2a1584424916d0be636f20e2c795038a11b443b89fd1b521e526b3d1df17852dfe0518b7e932700944c944ad895e12b22cec59d28dd2a8e04b8aa282eb531c0ba41b996fa06e2050c12d0141259e4b3910c869f359c5914187869e061a5aac09716a9309e1198c2693d7048c4f547f1a3221fc265cc58f1971241626c8904830306040cd477180421dc23bdc5070ef51e3618c878c9983330475f487787e63a9c9f495d70baa160c0d3837f10ee4d140b89157024511b66d48b0113f90716377870308d906fe2b0884922da203c40d8847218a21142d386070a42463c0df81c4894f041c04784a69a5709a41be804705a91cde39b93308f2b1e542938ee914fb212c430894e9347530c7464835aa9e0df23cac3f30be634ac53e89a32712575c41a879494fb266ca13831d07e608d407c8a7d2bae0dfc0768501271503b65be8d6901d934ae580899a93fb158442485f3071e3f043d2922b02e234ac4fe4d8d82e218e45e64d3788363e1a695c639024520d628d86b914e511b645d8122838b151c0be855b106a11b40e24cd78b5a0e3ca7c497f87d22c9247fc8ff012e25fa659cbc3012e2b12656ca91012e2cf2547cb3b012e2a3a623c38f0e3930d66d28bc498631b44a344c2f8baa160c6ed4579841e15e2616c2851ec92ce607d89530b2608aa334c66903824614ab84b33a0b2414425c8ec28d3f00c434f4b319bfa37ca529c553012e05f452941fd83fa2b22546cb311a6d214e7f890e710a516862d0817d0389214e28a885291e325c404b88f093d72ce404b8a8c935f2ccc04b8a868ee727ac04b89ae8d5716dc2fd81970d561dca594c1f91651309e2db92f29067392c4198fee97fb3624626811b19052fee32293f88403383c1008e7e97ef0fa455c4bf58b52533a24fd3db093d03ce35e80f297e71b145094bed812e0f9c5404beb90be1b725eac0f902a12ed675c811b1c712e8e08b811d1bc92e4608d8e64971b146c4f64b898352169c93e495189aa25424bdc1910c7123f64bd88fc96ff31fc104498fa47a1bb484e44a9931e12a24bdc09712f506de0db91c096fb10c42198ee696ef004c19b40db87620c12050c2d30142036a583c605160e1c125b9c58903e1037680490a301b92dc6a038742968f1adc5a34b2d80c2075c0f494f29647003c00c80d6963f04ec9eb4af3814a0b1c9b6406388d6151202fc05f00c52a9615680d682df05bc8d94a9fa2521c0c97b4a53854628e2512c1b3045927d6126822893c7150ca5f854493931a14397495d8cb610cc5a1895c938b4d0419c49958b0256c24c9c017165e03624bec557024525b60f281d30b2d25a63369126819749cc11640c7808649da000c0c70002032a034c10912c601a24b3d2f7090642fa4b1c0650211123e030803f027e123a4afc46b0a7d25762188dce88a311ac228469f83820612192c69f0cce19fc19295ab07ea13e4369492f80c224ba4a8c14505a203724a0c4832219123eaf88091091e)) (q (ReplayFast.packedGroup 6 0x996091807326ce28d2039c26500ae01cc1f889e0837f19244ae407380ae09942f981230b36425c42390c508b6212440d872d07da1c2c1c881bf1096218438b86ef00e60c24239841f0e86181460b89d888e7227c43a8439134e55346b989d68873064c8f181ea80e70994091859b00ae10e42f98745212e211c862845b109621841f6889d1092206c44c870b0e2e1bbc23b89db113e0e440df8875084211cc25b8505134e142c4ec92f70a364b8403991e1137d01ce00c86170a92018439780732912275a285c6b92499141600781931802012413689bf061a47cc893947e896f184439681bf10ea2f741be8331032607740ec81cd134e006423391ff0a921c4c2cb85df0bc6501427f44778d8a144436b44738b361c2c84b884910361c5c3778847113e17cc86281bf10ea038c93e87a1034e276c08289a70326478c600837d219626fc0248697061a47ca22dd367133510e60e289b884cb015c3f7805704ca048c1f89367149d099602b87ef0be61c2c911812307da338c3968d0f0642108438590970be6491c21c81230be61c2c92390971096218404b826522a245fc7e88a4728f2221a132c70b212e17cc923884b10c225e41328a488873166c385884910361c5c37788451cb6208c34b8a450a42171452480fd087205248f18ce1012510e645f88bd11821e9c0398a46842b0c849a841bf84ba095c5ee405787ea015a04cc23b1945015e09180570132431c5bc409980ae2ee402b8099037e08540919097108a07e4872839113a6022c11d90c9034e4b6474842158246425c4228849101e211c86289d307221c2c72d882304762ebc6a9851d1d220f845d98bb12a0e1d2a0dfc12300ae17cc0df82151b4a267210ac5f31b4a425c4258861042a099452b845f0a6203f41e0c4fd07471af436b42658d8a1b5a10ac5110a36295c8bf8a54837f048c02b870b148206fc5d7409980ae071458c40578246015c04c809da462380204cc1c5164e02640e2809d08e6071411d832104ca2c240c18b1518d102760e285f3163a563437a8b088133026491883cb124a3f0451f409983f6151c0e285f30c0e0f04282872501320f2c84b88451cb6172c2aa84a122a22c4a04cc70b038a0f2c50d81bf161d015e02b8099246202744f0416388ee413c148906e813b048c84b884521ca21244078847218a48c41c881fb04760f345af83230c9610845e683e10a42147410a932321522f4c0718d1e813307145938057024607144dc859b038a17cc38585c304761c941c883211d220f849f385010e1623342888b1d0b72022c1328c7d1f96055c48993f080af02740919231149e425c424916d108e43143d7884521ca48c40fd859b0a8e17cc303817d240e06a494095cb0ab60e8c1cf8163079a015c01b80990856172c25b95410f0600344c586b9125501ce424880f108e20244c692790b3a01cc105845a818b10e43798558813b048c0e2809d26ce28b204ec1c50be602746d28998813b07ec2f987250c0e048c2a39097108a172c2508849101e211c86287af1cb6071428588bb0ab6572c1e68661006e12dc04e80c50f0643dc38581bf0875142e3928555254a289c35e915126d203f4511887d25a2102a282c1c508e70f2c4db43c1838a0f2c58b41c98a364f9a0e2c1c50eaa01740e48617074e492c52580e3012e17ccabf8a990172149c53d436b86d60d9450341c980ba025c5e281c50a1607243018447074e14143968755021606cc02e8617012e2f241e0818f0c76500423f84728e33025c38c41c98eaa07141d3805d012e1e1c0e4957f2b822a64071830b1fc11e1e3aa9097074e21443c981c500ba025c29387868a170e9c0e28bc90a1511ce0e285b3074e1cb4085874500ba185430b80972afe2a6423980b90ed23b52285c75500ba042c04b850b0be6187c4288793074e07143c3d57f14b257023aac3a7038a017404b878713a90e9e1d3805d012e2eb20bbc177142d142e2858c06874f025c02e83a707962dea38cd1ef16f50e9e04b805d074e20ec4ea86f790962184293894e88ff149c5c643a7838a0e9c02e85f3012e48e40cb85f5247205c430b86f6874f0e9c0e281970bea17cc04b805d0e3205c42d285230c36212c430847f177649e45de4719838a025c30b85f300ba0e9c0b881970bea1bde96387690dee50548ba86ef13050e9e2f985a5012e01741d385230c36212c4308849101e206c0e286170d2e46442fa87190dde2eec8de89d48e3311fc2a28f3d2112155c1059081260a3b4223fc6b918221b721d3c47f0b4a01740e281b30be6025c11783a70d2e46442fa87550c3621247d9881b101e43c437787188eab14048d880fb045608943aa85e709f51c6638b87190ae60dfc7598bba8d17441459c447f838a017430b8769074e025c29187690d2e3cfc845820b0a8a135476b43a7845e47d219bc25d241d097e015913b104101761fb805c81230fcc24f405d87e60e9c0e2825f03be0e446af823103664f6c115868b066e0174353809108363c3c7d68f9b073e2de2048c1c504be08c49ed81b3045602440858617020e374429384a701121a5c23f425f87e607141d38231036618545a6822b0bc6097c20d82e115a620f47df425f838a08c40d98b4d0456041c6e8808f27b61a2c081802b012220cc2f186150c2e2284085825f107a01240268f871982) (q (ReplayFast.packedGroup 6 0x27422d451785023892252cfff20f20a3c730447383521eec8b685a0874f02747b642ff813a29fa0d5c57f0b2607ca079c3f5157e2b1c67a8a8081db296c2398a1e813b0e9c04e8d15024603b407981ab03f617dc1c882411a2a0c8c1bf859f0bfe1d9c3808ca7233235dc1fa86992466538c1f08501091a0bfc252882d0b3e12943b385ff2466090434c8bcd08b22f1a252c3230e020f84653837f24ea2f4a17fc59f03f617dc17f94e714e2116453542ffa4ea29ca0d5c3a7013a345409182410bfe1d9c65391991aee1a64a71848d157a488455f40f3872e364c04e40ed874e027468a812305fe03b455c839104820c8c17f837f0e0246646bb83e1091a03cc520817d2a5606ac1b88f1483571d9c2ff824106461c041f08699194e0dfc3a187210356167ca6787ee81e70e442dd83711e2a05f452040ed874e027468a812304820bfc0768d93033e46646bb848d1e2a32c451b40ed85fe2ae204ec09d07ea0e9c0769569094a4e1c1bf85170e4a08d452685ad0e3a21c472d85550e8e03cc5eb4517813a0fd45ef40ed813a0fd40768517164a0bfc2e5875597be520452645cb86fe300c52d870b0b5a209c38e4517813a0fd407683a706fe0e4432584a517560f2c392897f17ea2e82252c09d05fe2eda04ec3a701da0fd404e80570a2e0bfc2f9837f072e12942de8a1d1b4a2c9a2dec5f32462293c3d28d8d1f8112962f995191771027628b82ff06fe0e4432588410be602745938b1d0e161292076cac5074e0fd42de839106460bfc1bf8ab911c6237c5638a0b0e4a16b49df871d246a533c43d8a8107c203e44fe914d046a03b40918501234d16f656283f5158e16f41cb9569074d16f65538a8105fe2ae42d2950e8b3316f4a67427596ee09d21f4c72723450e9e2e58755074e1e9c1f487670bfe0dfc38585ad06325364389959f0d2e16d498a95c516410fa63b3839105fe2904392859907d20c740d58a1c8b331d9c1bf8319299e16648c984190f55172e3aa8391074e1e9c4cd87670f5252042e589b88f530bfc4e947a785fe1d541d387a70f5201d41fa87670bfe2ee44298833164d214e18c807510a62f6498a831d0d2e2fa471e483384723b7c5f48e188f531d541fa8391149d1e9e1fa89e08dfb05c467481228b970c740d543a7915e1d5417f837f0b961bf43d383a70f521e3e41985ad0e1601d45928319153a567c38e8bcb17ae21e49a1878f19522f423d4c37f0f510e9e4ef83a711391e9e38589d30f4e2eda37ec39106fe509c5208a4d074e48c437e45cb85fe1d5445783f507220dfc527888700ea2f7c1d385f30b962c9a457c37f07ea26ac56293bf0f4d1d5618e8755072d22669bd8a5c8eab1d541fa82ff1b2622640e288a1038a2eda44cc37f10823804385889911561e9c56148aba46222861e58b829133226444ed231137122661e589ce910f280c9c08fce90832ee4413870b0e3a16945db482790f6453464f47a98e161e9e2d291d928a11d561cb83f505fe0dfc6c98755083a079c0ed88410c0633942b1833922522bbc553475587ea0bfc3aa87a91f191d566c9837f08221d540d993db169a4eec2ea8103020e023c6e8882728b2048c562859b13562b1c3d4852723f22b023aacab90eaa21f4562475595221d543d3487d935615ae2b58ac69083048c56285ef277e5112419d2cf0352521a3d5d40320951ea618c89aa8f4f3e043c1c3e915011d5618c89a488db11b484a47018ece090421346f7a256349a32dc7551ea50bfe1f682ff0e5a1bda17fc3ed216e08149e9829f0e5a181c5ba82ff0646196c1cb833106c22acc06886a705fa03f40478db08d4f1524902465ba16e1acc8ba841d040a0a7c396860716ea1ae417f832307e20e443258fa50c3a538c327865b0f521b4c8d994fb28620b4c09186970f051956068819b13f1187635c86032bee1594277c04f264d0bfe39684ef05fe103420d8d0f0d7220cc631870113ee0eda17fc4ef05fe17fc3b3861d22d118de1b693a085ff13bc17f861d86ca539217fc3ed2afe13bc30e84ef0722091439686070d72048c14f93d316d60d8416a876b27ae1e0c89b8db305fd18b63d587a7226a18da277c72d07e20fb485b829f063a4f4c37b83970c0e08147d286b922ea364c32786550cb644ac20e87a90da618b417e84ef020a3fd442082d522521a9c66084991f663e1c08e890913bd210602493d7106d18b6661953b0c5a5412419d4b522d11fbe59f807b16811eae3d38e2504fe38aa3d3ce3f226a3f8a3d0c6e929711e1e02085c68c0f009400c80110042181a3c1cdd70eab3e1c1468e148e97144429389b28e271c4c20e841920b5187618e861c8e2734dc7df46fd94563f3c50246f7853e4df41db820518c51bcea058841281119a6a0d8ab28c3b0fb414f94e52a3e0d941b1836122ae159c16a85b11209181e5ba948e837f2dd439981bf1a1e3fd22e5c5a703521eac9f645c58b4e06a48b793ec8b3b1bf46be41bf811e03f40df4559894230c2129c25303e1151e290919b0b4a19a2282c72d26f9139e3a48b78896f2e1423bd23116f1015e09185f30b36015c37b861c80e701cc527447380e62972129c01b04a5116e1f6946c84cb05f43dc87bb0f5e45b45f74073a462290202bc123218e01cc4e38123218e048c84b8849103601cc02b859b04ca0fc4ab9936309cd) (ReplayFast.packedGroup 6 0x169425982a10d7211dc54181c9151111de2f785a508ee211442388491cb6431440794771596147456644778c32507c57142a181e6464402b857081e712cc07982a109de071425b8b0885430a8407983f700060f845538b09240e28d2150c5cb0c06169425980f3001a0c8c04e823b0132192c210876307c255cc55381c50be61ae43068195031e0a8423b8b0b03922c42150c00d013a02643b1823b01e624f449d859927e20a822e5c05709df03cc55344b38966015c30183f1001a0c8c04e84ef0e060cdc35c90ff0d6606640c8850514fe0fb414f8fd127a60bcc10382fd06620d9c181854915661b4c84e81431f8913be25980570c06139c396800d0a0a0fb414f82052b761954559941b296512ce259860301e6003404e8aa70e060cdc35c90ff033206442828a7f07da4f4c179820706620d9c9088ab30a92050c5be909c8967048c2f784b30e16139c9238a0a89670fc456342bb8bde28649df924681e70aec38591d701e50ce63968341001a027435c850507da0a7c10295bb0c390a9610382a51a750aee079805709de1b2433481c50d7e027467286030682184c39386b9122a0ce42e5869b057638ec84e8b47196a1b2c25946c98cd213bc07987630d7f0f2c44c4669801a027410a82ff01e6015c277800d013a105c35c8505040a1cf430ec72d0c060d043f786550cd2171a277c0f300ae180c006809d0132192c35c860d09de1cf4afb460d8b66003404e8aa10d9116660b881c5016a03342cc85a51809166648b8919030103ce00680f30a7f08d41d340f39656183430e80f30b321e0c29f40f38c1a2cac30e870b0d7e282c09193c1070e470c0798a8317ee16fa30ecb2b0e16183430e8a0b070e489c55e459994160e1c2df8599150d1afe95a8a0a8c3b1cb42d28b2b0e1618341a0800d064602741c2871d0c3a048c30185b10fe60f84211873d0de51876595870b0fc51836006823b074e139c2b885a51572543c54045998a4216622b8c00d013a02643b18ac68adb1804afb453f97ee2a0a150c00d0646027421082a1029d0bce07e8e5c8543131ca8282a105e20bcc7f991b288e711cc9db44f18fea13fa0b1c88b101e058a273c00d013a08ec1918d10867355ac8c38338888f3cbc1a8835306863c7218ec703042d09ee2ff8d771dbe14fa131c60329f907d63918057135102de03a89c280e7098c397837c80bb16cc8949419291a57da006c073013a003405b805d0ece08e450e83f5063a09ec593842316321c2c39283e1252a10b4445405d801a01cc0fa83f700ba092c1dc827b088e2b141c7878f176d111e0fa800d0772092c1fb805d0e164254424842d903615aa1dcc9ab038a277a125ca0b038a293202ecbdf00ba2b1a10bd187268107d6039800d048902de006809d016e10b41fa831d09ce1d9c21183e1077213c40d4844703f24edc3dc88090496520438581f50d72085c5d8424b8352111c12593b70f721ebc0fc81a90176435cae586fd1d3513c64f0948113a50ee62ff899b2712290452791d30e920ee4969880b10b6292498a8a450a4a42a408986dc89cf1d545db4447958e4efc8e98ab8885b0034039827b8a0a116c3b3940c842f02ec28f930a816f083c00680730c2e0912006c0731b2608c42738b2509e2139c03982311b2618340fc83f513be25545ef89590e1602dc22d800c816f139c1fa8d9317be1c2c4ac895513be13c40fc860d00e608c420b827b001b342c5db821711564a5c8e9874907721c945eb9191111215c40d681af0f5a216c07180e5024602dc00685f7102e12842168bd128d21eec426442d97ae12d485c842d17961afc29286d684f7364c4ad8957063a07e404e8505053e4f4c22386b9040a048c5e8873d0f7e2f5c2b68b831a560cc44d392ad04f642722b6c59f0dea060c417427b84f60bf2278c4e71b262b12273c0730462027427883f5063a116c21183e10c3a17cc2738b2716ae2c62273c4f108b6187402b919119ca0ce404e831d08460f841fa81f90f5620ec42290e5264615b474d84e70b961ae40b8923126e62ec23d5c4f108b60fd46c988268c3b01cc1188a8109e2116c1fa887d157113c60398231082e187427880572322111c58c83cb161113c630e807304622a02223d1910e5a2dd414f84f12322180c223461d8c3a149c53e91aa8c3b01cc20b87631356015c8c886030be6278444f889b109e274c223c72d0a0a0a7c9e98c4b1f4a56ec374861d298a111c630472393ce26d22b5c5ad188d01ce1d3856b00e6027418e84290ece2c922ccc70b0b4a16649c5456b8ad601cc04e83f5063a29fc21083f308420f8459385270b4a1c2c54085f327ce2c622b5c073013a0c7421083f3137111761c2944480e701cc3b387aa80e7027453f882d07ea15ac04e831d08420f8453f8073176e2f7c92e94811156069c5268723063233ac22e8f8680e707e429385a500ae17cc41d9207110624b403991910b66211442381a703de1ebc0b89145041a043c7bf8f7d0686139c5c2456b957215ac562482d87ea027418e8a7f08521d9c413c9ab13a6277c91889e08fdf4e8464e47bb8a02146494989fa8f570274ac247a99df22cc408981191cd51e9e8068e2b051e3f1a3d2c38f070a28d23a3cd45228a32722e5cd5920c23ce22aac37d02d20dda065c0cb0b26119c43140cb905213fc2f380ca88b7)))) (q (q (ReplayFast.packedGroup 6 0x50cc74694530b87448c4ff869708c2136426a8c7487ef08ec00683f70c16170c83e4657801a33ba32acac5079a2eda1fbc23b084210a439e83ed07ee1d1c18d43f7847610841f684290e7e1cf439c800d01e6170c2c6855506ee0cdc9a082f325e2193c9d8912b2b4223247468ccf07ed1946006946501e505be00b81df02dd09f613e88c88c97164c2c1923a8c1b0d0464e8649009e18342c18fa9033d0a7e14f80f28c930d0464e8d4502d218340cd463386a20d547fd460d8c1a327230ecb35012e2a22306c1cd1849181e8d88c0b0a1a30622e5d0a51845148e2918f3713e116f66c28e53198d166681c8f290aae40c2111d3e1114e088c84d45178f4e22c414485168ae30034079854d9eb20ad47bd453f85da053a282cd211a4617aa263d01d057a3ac2219c25b04ba007a206d53701e5007e1018d3a803b007c4a28097004e0054011801d267d0d0e04b8900811f096c12b84c71d1a03ca00fc01f0866096c12b825d0a0a1054206808f06a20d0c7f54505801a03cc12d82571a32095c12e84110a09007e12d825d076e10cc00680f3003e0f54472401f803e10ca282c73d1a8910ce62e8933001a03cc1e688dc8863005c12d936a885f0de458643f789aa055a18dc31b0d4a096c11d800d01e60c8406082652866180c2d9943f0d76467c34b943d0bb6136480f84268637030400680f306420994a19854b0c0616cc68c87911d1a1ce439e93f51b6e13642b6426580ae2a9a060c0c11705036615f8fd2818317fc6c985b7047a2d8c81f862b242a140429983f7012e2adc5568ab1264a2aba047c00d29a203ca014d34104e653dc88b401f801a0f24079401791c6005c301842f003e16cc2b181710051007e00f81c5120e005c217802902e23284381801f11824dc449840298052007c0e28906805300a400f85a5001a03cc047842f180a02d405c80c1113e2fc44a6401f8052007c4ad40298b96238a012c4d50139007e488801791c6025c4a488e3002e015c4ad4017811e10bc00b8029004a1944324801f01b214ac297868f063623ec47988ef086e099218dc31b011e03642958b2f0a7e16f4454431b812e023c06c852f0a560c6c4b785bd13090c6e04b86490ca2023c06c852f0d1e14ac4c9842f04ca316400680f30ece02e476b42659f62189c84240d9965e03645be8d1705ea0ba42a68265121a025c46a42658c0e2cbc5be8d1705d2023c2198431272e099404b831b120509965978d1701b22df417a82e90a9a005c01489770a0a167c0ce82648a9b005c012800d01e61d9c06b8c8484cb2df407188eb0a7e090c2b8928103f205f40d482651e2514165978b7d1a2e0ba421786510c92364c686853f0d1e25bc29290532102141462c851d8d7203ca18dc403012e0f9c29f831b110a411c45a85251a1a23ba06cc4330a9a036400680f30c1a238c0e285991a9e1472306c0d9001a023c32b86490bfe1d9c11c862f0a561aea06cc607011e183447f85ff09d6449429f80d9120623ac47383e51b0622443fd951a81b3183447f8633011e13ac29f85ff224a025c4bb896101b218742b84633811e005c21980290cba129c857461d82fa07ec04b896f175225cc35c863281b3025c04784eb0a7e10bc00b80250b6e08cca92873101b225cc98e896e8c1b0714471460791c60fd42e5c097129116fe1f78c408b7b12d42ccc6570c92003435d431f863e03ca2b8c8c7012e22d229fc895012e229228ec3cd12d51416189831111490c6e475831b112913be165926087e3135479d43c3884a085412240f381e60f0c5ae40f3952a03cc5a583f107962d421f8c097153217cc1f8817f16bd03ce1e18b5d152a13bc41d88491036025c54c8057145e03cc5af870b0ad513be1e18a95012e2a645ae919100ad139e29290bc896f401c1448e3e896717c4a114489854e417a23bc47d0912165a22ecc13012e2bc222dc09715d90fde5c98b9d071a2e5a1f4d0131ffe0a0c73043d387aa0f241e78ac8823b047408781171d8d047677d811d1ccd0e9e0a68f0086730ac473785571d590c8e15e82b71e4e155c80c42078c06152c7468791019e1cf439c84cd0eb227e20e4c8d91c9505fe385845c82c70adc80b40ed9cf60ae473a409dabd2516a04ccfff057e3b5a006c099040e072407683f5001a2f7c5928a4d29022eda006c53f001902660068323013a08ec21083e102fe464409180990ec6192c10381c901da1ae48c895ff18522f7c34b8bb717962f4494b84370a32058a17fc73d06ed081e0bf82070c061c0c35c809d21fe06440cc83370e5a360400682ff082e181c9e982f306620ce2103c4e702fe0274671800d0646141422d83ed053e4f4c103820506621cf469582f306731a9c90842a1a3de1bd48da417f82fe0a840e480ed074d05fe15080ed03920f4c1f8817f0bea0ce45c1417fa70e2e0c2fb817f14990f4e07681c90542139c1d3c8a1176d0a860e480ed15890726006809d04821d9c65140f38ec60fa2076c4b301e6072415083a700ae0f4c38585f3248e071430b80ed246228721e9c1c5164e16f45dc43a785420724259800d013a0f4c5638a8117ee16fc50542a1839203cc25987270ec6468c02b812300060f841fb9097108a43945058a811b822ae20e4c00d04760e9c0799191024617bc02b800d013a02643b193bf064608ec21083e10c96) (ReplayFast.packedGroup 6 0x2c8a06ec2ad01b923361569114918f0ab45bf44ad855a12b2460c2ad228d1fc615687f0917f0ab49574325855a0c92421c2ad108522f615690ac8f5f1ebc079474f8e9e03ca45dcbf901e51eae3d580f2916b0ab46db48b1855a4a22137c2ad04dd22be1568cbc91570ab466a434f855a0d3a454c2ad1aa11e161568784914b0ab4acc47db855a1f6a450c2ad2895227e156936c913b0ab463f4771855a1dc244dc2ad2b4122661568c10912b0ab4a614891855a247a444c2ad1d1d001e156800682b70ab40ad4887855a4b8a442c2ad1b39220e15695f490fb0ab4929487b855a43aa43cc2ad16a521ae156949e8d5b0ab43564863aa0a03ca429c2ad132d21361568aa290834f4c0794833855a534a32cc2ad0cb11b2e36580f2905f0ab44ff482d96ce03ca413c2ad1b4d205e1568dca8ff70ab498b47f9855a50ca3f9c2ad1b151c26156915c853b0ab414e40b1855a02c2371d0b701e51ace35980f285a70b4c07942cf859e03ca134c26901e509de1568276858f0b1c07942d185a203ca165c2cb01e50b2616480f285830b0407942c5858a03ca161c2c301e51ade1568b6484e30ab4138460b855a445a06fc2ad01bd0aae15682aa8b331adc07942d585aa03ca066c0cd01e5034606880f28ad3182c07944458ce21bfc68440d581aa03ca21cc5e30bba17a4051944b039607aa1edd16906ca108a1e1d57f01e5035e59180d70d8e02941de4323ab3600aa15dc1a105620ad46894273827a072a12ad1af031100b600680f3005202d4a1e9137001a03cc15f8029057a344c05a8e8d0d4a023c66e8fc3005a1cf439f8739224636cc89589ff0d2e358422295a10a520a9c1f68305024609cc0b780f50ad212ec3f78fdb0aae3c6ca5c8d031fae010412a4273801a03cc15f82bd005233747a48d131dea0a2470e849320d208749ce425585123872016c00d01e602d4a32802980521cf4016421585760af41588de8805b0854139800d005219dc88b802d28ba0d0488a8d9d0e06438c6c5832301e60f0c1ed82b71ef63ca46d590250826082c8168185073e09543cb43db9d963b5c14491371d450f0e71a82b71be50856139800d005219dc88a8d9d1b16085480282db06723b5c7308f3f1e06082c08689aa842b0034014945d0e06438c21c872d27c6362c1ce86771b3a09cc16b9117005a0d0488a832305b60fb410a83c3037a0f6c6f98ecb05123a8a1edc00d01e6100c2cc80b907b61c243f48e430dc6380a384c10d1dfe0a247774439805219dc00691170022530a15dc2bb1bd509ce139800d005219dc88b8011222a03cca618c8486731a5c85589fe85770adc716427386464d42014c323001a43bc07987f50ce628f488b82730022013465080290576108c09183390752530a15dc029064600343399117002203cc877804d147a3284091833929861fd413983a908421d9c3b1843902de08d4091870900ae17bc15d8da514151c265629387149a1c245924439801a19cc88b90ef009a32843b384390b3326ac02b89de88730034339911701e643bc0268a3d005232840918767061633cc05c87f880531fd421c8323001a19cc2cc872900511666339800d087203cc8778a3d222e013400894c31942048c3f9841f0e8618142cc800d147a2a6a2ccc41f1942048c00680f3056e166221cc00d21de19cc88b804d194228f4079872d024610e43f9841f08262dc221cc00d21de19cc88b804d194228f409183230fea09cc18480f306420ecc16c950b0c0a45a43b3841f0872215c3fd8f1100ae02e41c789a08ff726ac3fccac5212e212c4308c488feb0034a1947ef8e5a0034ac593d086470034a19800d20fa003448f90ef2bce32843f7812306c203cc024832307da46e48b4841b083a17b442b84b5057a3e2c7c1886b1e190c8e3f78361001a579c1918d648fdf003448f90ef2bce328407987ef00220124a618123067210643f9c857056e3dcc78585571ef10ce619c8cc48647003448f90ef2bce3284079841b083a3314091832310ad1fbe006907c8d7742ac35d433986460ce467945bfa0e60a2480744898e5a16fa00bc0170911098e00b82628fc7005c95640cb802e032a048c0170121097e00b825e893f005c24f47bb802e263a06ec01701b9170600b85c08c8f005c32347af802e1fe23d6c01721251eae00b8b468ad3005c2b447a7802e249a3c7c0171b451e0e00b89a68d27005c3494181802e06023acc0171a7d1d5600b92728e8f005c6fa4735802e3252398c01726691c8e00b95628dfb005ca8046f3802e1cd2365c01727fd1b2600b89228d8f005c63046bf802e1b1a35cc01724791a9e00b91b28d37005c8e6468f802e46b2334c01721a1197e00b90a28c17005c84e45cd802e197a015c0170055170e20d946287ef003418680f2866b0034580424184821d9c214416f864205ba18dc57b0b1207ca11dc4a9196d05be11d800d02de1a5c04585c313fe14dc0ac416f87ee0e44006943302de07a6006943d01e505be00b860b07ee0e4400e823b001a1f74052868f00fe02148d98c610aa205bc1da833503d2322c3b841e9811624140f481df072200340798669199e173432185630e0e0c6c1308d2d06ba32fa347c00d106e0bb40ab84d50f0a3552334c01707220074006807f165a333c2a88da30f0919761588e1a8c17003407983f70722)) (q (ReplayFast.packedGroup 6 0x9862e1841f0836003415f8261108639fc1408e769087003420d841f0b8606ac01483210ece1d8c42188570e7a3144417869722aa532c20a84af04b61404052957512b628045d28c33168a232c2aa8c3b008e1cc453b495b8a4e015c24348578a2a14443628a0290870b7420f80290b86106c7d18f6705023d522ecc91d09310416233810509f1134e269850d0a422e92269cba10a222e7a243c74b136906ae0d5841f08360034243884312b6199c34b848313461a9401489f709a6132439e873910a6048c42b819f123617641bb8895076617ac66f82bf18e5215e6eb82bf10ad256e243841f001a00a42a24843890e107c0068029122d12be16d93e11085121e20d841f0b8628f44a88f631ea20a047cf43259eea0ad47a841ab8b860c8420a841f083600344e381ab12b6121c55287fb248a254418384af09b21cf42b6897718d607aca4283250b7212542c981ee92ef1cf446e85d9132e153c2f080d7268106ae4e682db0d4a0b74006841b083e271c2e183210612245c2a28767000e06ac39f873d0e72214c264849129163094091831b0dba25dc2f58865076645341bb9097170515167a982bf1d0d06ae2a189e30a8a4be42bf8593035651f40f749cd883e003420d809d138f247441481ea9387017c04649bf8d5a17aa493c5890b0a154449349b98afe160c03749b79e8a0a2470249b39bde49124d3c321248a00324d2c7390311170e00682d7083e44dc2e149a3883e0034014809c93330ad466f4997a48a2a9426d8739014d264e2678784905319cc026860a8b87578c7bb8e87056a28f47a9427ba04e0adc15a8ec9147a3fba120c7671326003413d89990b86090206cc0d9056e265a120c27b048220a400649a19f9a0afc7544829a85e40a213dc00d1b2617fc4cc824105b627dca6d8671088a45a4802812305ba225448d827b083241c213dd19904f615fc4144999801a264c4cc499d8cde221a4c9c00d200a4912120c00d06fe264c4ce8241248926764c9800d13331d9ca3249938ece0c84006882f1325265e15a8e98932700349228098931f1a8c74f866f2ac926360148794931717fc72b8da0930b0ac475f497f9d520ad47494979a85e3ad24bbc89b013925ce4a78aaa92df1a5c2ff86990b6a466445140d981b23ac2435c6a510d525ae4b582bd05720ac47a393951cf125ae7b582b7056a39ec9ca8f4892c303b4006495d89aa49124adc03f008e07aa4acc0a50395255e352956492ab146c29385210a222abc4d48aad231a2ac24a7c097154d005e12d8016837f0fec0df469fa9660b52256c4ad00190d161a2869e929b05bcaef4949807a54d2050c049014124f6671801c90d721ac00642d59d1a0b5219bc33700391d3e006874e830300740c047bb8b321eea36cc00d0db124ee1c591208ee315443b845d38ba6358a498cd4d1c391dbe3b78c088a1f2bd42878ae6924f01bc015483386ce20ca1b9cc9d1a8a067c0b4940e823b047475b8ef10222410208bc37302ba24c408b8df692230de4502463f86e6001408b89271bed0dce1b9891086570ae47fb40ed86560af4076432b81da0afc7a443299c0e382c13f8e0485372254164400ba20e057c194832b001618fc14d49338d8e0efa498c92718aa0572496cc37187217aa495c57b16e524a618883131231249e62a8ba2924b16946b7941e87a70f4c1ee83cd078a2aaa491c381123f2f0c0e28aba923327c40e289ac922f3a1415f8f50922b11ac0494913851638f208cc1190185045e08b81111bd50dce08a8372922339a408f8b909213133c2a248ff89a6438223fc8f308fe148a479c51b0a3e27c223fc8f3109a14a423f48f3982614a4426488d8d1e32aa38dc51b0a22116c38d484d909a306428a89f0909b149c28889ee9043181c04b89028e37146c2888c0e8d6f025c56345ef812e2ae20c7c18f0055142e04b8a1887bb2aa404b8b8687b30f7404b83d886e73154734810d1d790cd63aa8821005509be35b88fe803f142c95b851d0ff2142c13786730c0a223400f8311066a025c1e28ad506e61d0c38d8acb1ae617bc568941b0c151c6e29b88f30c150dce04b86ef06e61c0c568870b0bde55c456592390e36283219ac01f04de18142858335111a1adc28e4335803e213428e401f866a007c56f8909173624361ea851c9213007c19a850b0c0a09bc4468be70a3a0f3456f488d8e5a080c69d83690e851c861018c231a75007e00f87f90a39007e19a81c515c209bc302850b003e223428e401f8e421c943a18ac906d2007a446c335038a57cc4468907947a2fc2446cae10e1a2b6c9528511288e2232137c51d04de1cb444a801111f509be285860501f2147413786b50e860da42e588950022182a2e5c20307f24f42137c26f00222254396820307f21d0c2e583ba8a170cd4285804900861da411b853917a9240e4818af70a1a2ba2481c5210a222b9221fc6dd125210fa480c755044923fe52f8ade91f719cc30548ef84ae00ac3c788ee91e717942e9804911df014426e48eb86da0d849334439860a0c1c44d82c4855b0ab421c40d7855a035a139c2ad04e51aee15686ba86730ab419c48e7855a579a472c2ad1a010a96156945681e70a9407948e3855a268a131c26301e5003600680f28db70ab436d41cb855a072a3ddc7bb01e5237e1568cae91bb0ab480448d5855a) (q (ReplayFast.packedGroup 6 0x1342c2857b0d0a126c24a80b3018e076467e43559a8e0e9425c8be0852f0b3c02ac82900770a5c33b8055119a0154135803b12fe0d162f681a08077015414b803b0af6161424b867704d600a4451814d030b1b7c63940558546003414b836f0b1200ec865805506d20d042f185e1030a0d54a5581a1077e35fc6638d7b189a398c1d28a51012e0e0c1a241858592178c151829706de162401d90cb00aa0da42f081a1077e0b3c6bf8cc71af6320c73183a50416283201dc05505460a5c1b783690682178c2f0891d1afe331c6c28d7b00760f7416482d303420efc64183a5041606121eec2970cee22120c2c00d15920e240c2838380161e5a02ac3dd03420e0c151829700aa0dbc4bc43dd80aa0a5c33b8885059101561518055052e0dbc2f185e10bbe173c1ee83550b790f762f085e305460a5c1b780550bbe173c1ee85bd99120a4449643dd83420e0e15882d2852f28f414b435584d6115214bc2a304d611ac12b854f0aa216142bd83dd09360d541c185bd0ea631c46468c83055e27cc2f687ff192e0684883869d111e25fc14b879b190d1d4e02a8753198d16f664c80551b210e0e2bd858507ba126c135882f059d0d562bd858507ba126c33682a304d6268c1aa826b054615ec2c283dd093619b41c186df0b79268e1c185bd19321b7e4fb82cf056e06821c1c30907050f76151891d07ba1b7c2de83838706015464c497980aa32241428c93292231ea1eec2a3123a0d4c1c1854b0be90e0e2de805506ab31c42ab8c8c8167178c2ef8551010204cc059802a85472824151435399b2082c64c42a386a6003415143538af616144bc42a38af6161424d866d0a9e152c3838f4107260a8c4b9835519b20d4c6da435586aa0d7466642a387263d042c490cb0592068415185e30bc2153c2a88a928547025c2a7854b0aa20cf4151895b17320f740be83a519950a8e04b854b07960a8c528838319992666152800c92f321e424d426b8a3a25e429a8537133209ac01488a29343068415b8c9a84d719cc4bf81a104d600a430588990022225436687691b29266626a8978930b06844bfc2b70562320a4bcc5df0b0a173c2bd84dd092e125441382d292ef048c5328097142925ae2a5944892b7253c51c484398e60af44518cea8f131e2457981a10ce60ac4a548cea8f13337c4cc81a1057233ac05282d7039630f43c48cde8c1325fc15b89a0898f0ad463b4415856e131a13ec415001a09f442186089107146c29389b0882b00b44414163882a058a458c9851d61220e0148882915f105475c4883908609f4006888304fa210c16a488380b625e243dcd2f1a6217aa42bcc83057231da421c6a504fa00342f695650cce07a4352800d2aca199c2f6827d00b60262400c801057e0af47eb48019d6e0ae474947db857e3f72380c05b12c1182602d802928c515c60d082b718e509f651e800d248a09f409d88ab007e237c2b88091040d15c6006827d248a237c09e8a3d1a3109f651e827c8aab2fcc50c427d801a1e1430492451152155435283212aca199c13e4555801a49140b788af0ae21e4415d87010e7e1ce439e82070aaa1f6c4fc823500960eb2380c00d1a3215c602d800d248a05042b84609934e003451e92450c12050c32d882f0019182600687852246269c0068a3d248a1c043048801084e263c68c812909f60bbc41b4801883a4a0a304c6090e03269c51e800d081e176c68d4609934e003451e92450e02182420e81571162012c24c84a91a660bb441b4609801a000c3c28a3d1152491421381291a321a9436986088f9b388c15a8e328cbb24c415c865c8e9734bc15c8d948cbb197470e470983420ac46c4467b83420ad4697441ba08e0af47664415857a0ac475542078e7a016c00682bb05aa1e4410384150836265c02d800d05aa491426a84d9007e011c97d867b18de1a5a33dc05b28a6003220dc05b001a105416a873f040e0aec3c8867b08361ce4450467b840e1d9c122441f8e7e1a844d2956488370df44b54415883a003402d82d50e7e081c15d8791248a227426c841507221ce445089f9075b0b5400681232a9e0eb220ac00d00b61052103c05b05aa003420d820706fa107439f89f902461dac1d6cd251bad081e20d841f08220ddc02d82d5008e003415d87910aaa081c1d685c387560622103c16f00b60b54023841f08221f8400687910576081a20fc05b05aa011c20d800d05761e4420f842106c60edc2aa80cf1c76269220fc16f00b60b54023841d0fc2003415d8791083e081e10385558e7e1ce445a441f801a016c16a873f02de011c20e87e1083615541bb8337025204ec15d879106621ce43ed84d90f1e197c8a789b90d0a514a20dc16f00b60b54006896b082e106c8a495c7083d106e02d82d508361cfc802848793f209961328b82883f0b543848207033d106e0b7805b05aa00341a08307082b10744b54307868235148a58c9c84f311bc7674261890e1d2c28a8af6835733dc65d85571a09016e20d841f0052003402d873d184a1ce439f809d035614042e18321082a31446298697224636cc333912b2aea1a0c1838883092e15ec450837d1f4a21ec1a68b7880b7003420f80290b86106c16d8c510e7a1a5c891882f0cf612d4612884304c211ac6288f4d1e8a26dc76d8f5700b6122c73a82791e9e00dc3e686611001) (ReplayFast.packedGroup 6 0x1a540f4409184fa00b4300854b0462016c0068091040e06ac8a781230afa108415683a90dd6226a0d5c4d901d9048e300856702d20d8c8a480ec812309f4300800d01220ecc1f98229044e1d1c2c1844b229d024613e860104ba0b544fc8047012100b6118876700b600b41a5812308420c1c2ed820707de09941998834824709f41a584d9099a136c01681230462016c00683ad040e1f741da83b318ae1dc42f5954f03550eb6208827d0696136426684db005a08c402d800d27b60eb41d987dd076a229a1a5c701005b08c43b3827d04ba016c006841d069618cc3ab837d1236225419881e90cbe1a14016830d16091d5e0cf8c9d04c918ce00683b304fa136c26684d909aa0c1c3ee83b51cae163c12280d302761f841be95030312471c2c58b03092e134a2c7c27d001a0ecc3ee83b5014a133426d8615046a17ac3b888bf0a9e0df419d434b883a08c413e805b001a081c16a823509b6133444e954f06fa0d2a1f7c3ef13890ab621083a9138908c639f873904fa08c4156805b05aa003463c80c70ece097447f84bb1136471c3a9856d12c210742c7887506fa064c398869703d1163e02d800d083a20040b7812300b600346b0858f00ae2a9c4d585270c65163e02d800d0b1e1bd455a8ba5062602e428a8ebc8b1f1bd44e742ad846209f426682ad0fba02941da8e570ede06242c787568edf16243abc16f001a072c45f81ed083a07c2156c27d0462016c006879105762692118c16f00b600342ea85e702da0ecc10382d504620ab41c8834a876717a42ee85e30baa0ecc44d4753814a4a4236fc1c515b914fe16b853e83fb07f40fd8b2883fb07f4542418f832a063a357c7a1260d1ab679882a88bc32a3c28d861c878f1b4c30883c70bd50cd62bf83348a1305bc0cf43f980b60e6a00bc20307f2343c00b83bc83ff14240ff426184c2025c42645d782de452229ec94f16f512a605790dc854f19bc39e86930d1e57ba14ec2f105ea2d22013c25d002a009c49f426da292283a11dc313062227520dfc3fb16ea06fc5d38f9c83cf298c2838a60837f0fec5ba87a7195654242eb83fb16ea191c37e823b054e0a742c185e12a12175c1fd8b750e66343c2dc81dd03ce079429e837d04da06fc17988a902a50a9e124824d189e570214ec67307f6175ca848cab16ea191c37e823b101a1b3430986ad054e1cfc4608671053a031cab0951107660ddca49837a853b1abc3998143053a237c1bd8499076612a4a88850505723622356c2bb05aa01ac81b423b91460b740a3814d028223043398671093208ea33ec7db1d7917865e082468baf0fec5ba884106621eba2e7c9d50a2a2efa2dec097135515c63f19483005515be1ea89ca8a8f266c4f889ad123226f49b889cb0ade212440785f31f8205f44ee860302e2151c31c87728adf26b441d89f08a1f0aac18f41ff8bf202ec87c871502e220640ff44dd80863c1205ec56f0179126e3f18d78884b1cb43564409981e03a459a43dd873220e430441119dd6044474540bd935a02f456c43839ffa0afc76a436d83660894172925a8553096c154888c86ab1a3c3ab4353849215321a2c46923fd0a8e15f8e8a852f0afc64d426b89aa51920e0c6b504f906160a29244818f215c15e82bf1a250286212805b084101562a580c702460b3c414826b059e19cc02a854b001644042ef85cf0546028414b8c890dbe332445140a1923a095c2ef85510b0a061402480a103820d143f184f8868b031c2a5826b1e3e2774005876f012e143a0e0ccd1038205720c2c26b059e19cc2a5800b2202177c2e788a3030a053426e87850dbe204464941858ce615ec8bb818484d70d1413580b2868b015400586971b5909ae1a0826a8547015448e892b018e152c4bb426b923a002c135869718c909ae02a891d04d624ac15180c70612152c005910106a6371c39e834486a7015448e892b059e031c2a5800b2202177c2e782cd1022228c3c2897709ba07040a68cba868b152c6698dd90bea07044028a790a362492151c2cf1052015448e892b0612031c2a5800b22024e7c66d8c6d1b920a8c53c8a6d08de10fa063ca3d018d0a8e6dc81c118d9028616786730016177c2c284d5028a02844439496818f015448e826b12560b3c2a5800b2202177c2e782a300520d4c26e8355018e0d121aac73d0bc6175c2c285870b12173c2bd8629049a091c3bf822d05b226821a9c02905460b3c0a688a28547015416782a300b6109416c857085470b3c421857b0b0a161c2c485d70efe24742f1822504d601544958c73197630f4678820b0382244214bc6732951031e15b8c8d018e31c2135c829059d031e2ab8c9880ab28f402a80b38ff20b3a02ac54b001644042f185e106da0d841b782cf016606841df805506a6025c2a582b7079a3234638855702462f92059c673059e182c00885e30bc2225416c83ba80ab178c2a5800b2202178414983bf0a960adc6468c711932321c2ab83a515a1002e005803babe6152c28e92f680170154151803b06ce0db41a082c905a606840058d9919120e9404d83d90cfa1f9a005c055054600ec16481a1052e0d9c1a080b31af60e941ec800b0fcd02ce2f085e3054600ec1b3805505920efc0d082d3001a09ac0598291050a311463d8d391a863524248840906a902ce01d805505920b4c12b854f0ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x148e4b9894f038a2e6a284c1b705ca4f6a23fc8750d4d112e15c8ffe81230ecc0484433938241621f5d06d04aa2bba158d051056240c20c5d059056240d20bcc2f9037105ce04b8ae28243235498440e7a76a267489740e58e661d84897866f0e6902f607380e5012e1ccc30980bd248a237430280e904921e2445288a1113e072c9838cab2a12191c42681730626048416e895d06490486124895d1f0903a692288dd113a292c3eb8c4f0c8e41aa05ec0e701ca025c05e89d5038a292cad6843301720bd4494847f104a0b6c75e854107aa191c5cd40bd81ce025c12480e9017a22644518e7a81d3039c12481210c8e039c04b817301720f545cd8b0d0a4e0c4c2f98e9501c603a46e18b9682e7025c2b7412184ae096c04e40e78e661d84897866f07f62dd439a40e581ca039c107824315fd039e07280970ec257ec58d40e5849a112c5a780e501ce2a3a072c44b0172025c0728a670a4e560c04b844b01ca299c293817102e625dc529859b012e039453385f3118a112c30d884710a220243c9864714c204843df924f01c615645314173812e299c2f980b90c060c4c2938e9507aa03a451c8a630e064fdca8440e5889602e4126809701ca16b40bc817102fa05ec60e8b9b0c061c0c0b9417981ca05e43d8916d1ace48320bcc0e511fa07e4225809707aa47245cd8647182503960d481f9089602e42f985a701ca08343e288550f6204549ad40e5889602e404b839d0e8a05ec0bc8937127203920bcc44b017205f40b8824d012e26440c5860302e718e42b389f90a46242474240e78be6025c43b8a2081cb169c04b8c051712481c0b9817901ca039c3b687ed07d5112e4d580970a8d09563f9825508531cf4a3244218cfa107615c82bd1d2d104612480ec84ab1fcc33780470e761d0412a87852aca104435287911169095639d87f304aa028c45f44158f220aec45040a3814a028c3c882bb0311095635887410e761cf402387f31a32239412a816f0cae105468785c684ab346412d80cf09aa136420e855102ce095220ec047016a105401582f327261cc4353834f02ae20844e09416882b45248d1954e8823153c15d825b0d4a173211ac207046a00221fbc12b027a26e21facffd056a40d21f9c2491a350e5e36792d484db0034038830d147a0ce438984a484d71074004411988d649b2017c09b005e04620d1c19b0ada068a120c509117d08e6123801f049907062c093108377353c121419f838206ec00483f50bfe35dc76f827d0a5608e4184819f15622adc27a8aac833f06ec11f8009285a364c0cf8896838306ec00487f5038246dc12041c1872e1fd40dd8009285a07040cf837326ba111a11fc00904fa13542fe862e847306ec004842904fa46dc1cb41bb801a09ac45e876704da5194006826b003a1d9c19c841904fa16bc6d0854b0c1e0fdc39d88ff0bf6133c2b18167047e07041f9864d0d76401495f83d7117a08e40dd94f3110109b6135823f200a003444e826d24890fde3b3826b001a342400e90bf13260fca135c1c1001a09c43b3800d04fa42ac1358697013109ae3b3826b04fa42ac00685ff22d21f7434b8f2084d709ac20c84130ece08fc11c81c1200a0034208924521561b6c39d8951099a262c38393a7118e1b9c1fb83b688231d9c20890ab04f910461358419047e401400693a7012a03641fbc2d7110109ae13e8767215609ac00693a7061a416a135c767001a09f4135827d215617f40068d1904fa00348b487dd034a22520f9c5b703e50fce3b38ce50cbe09f21dac14d039a074c0ea85930b0605bc18f83b5092e57cc64e837d0a790ed634b831f03aa05340e9859321fa04d411e816f07e60ed41fb83ef0c0e41ca1f9c16f03aa05340e9859321fa04d4184823d0b520fdc1f980970716240c83943f38c0e0fca1fbc4f9095637843b4898e87e710fc65943ef812e2af20aec5bf02b90ed61c58bba875b07549ce434b951a22dc04b891e86670ec44df43078df21bfc2e642ad9d4202c2133d01b056e3af2116c415116107a61bd801c82bf185426d84d90a9627e48a788a10afe254a03ec049132d002602d800d03d208b412d80a507ee01f402382ad0842037c45f816f024613643ee84d5147a3df47c18f49007a19941a3872d073a12d402385c706e2343caa782f30aa645540ab826724361ffc7ae87cb02be0022156c22d0bb607a203ec1e9045a0294435822d0d4a01f402d81e907ee2664016822d001a23948dc873d04fa13647c18f0d1f1627e44be407d805200b403e42318c8a2332116c05b001a07a4113ca3d1a35040e08182bd056e3daa0f4c05b001a00a407641aba5ee37bc88041639dee3bcc2ab8ed8824700a401641039cf20ac473d409382c622ba016c73d005902463ee83b5031100b613e805b001a00b42a586010122105c0498615046a040c16a84d913f2011c450914f0ff617a494641038122024c20e841704fa00b48aa860104ba016c00683b30b1e06ac2b3914f02d2160c11680ab02061a6c091833a812700b41038093035700341d9827d0c02152c02d84d9099631e439c85ea81271ce4016827d0c02453c2be8567001a081c1d982310ece0244122841d082e45542a5805b11fe062444d81ab044e054c3c391e301260184182911303d1089e0b4825d05e6066484841ab84fa00b48aa805b0247) (ReplayFast.packedGroup 6 0x37620c854c804f050419240258d6a011c28e802501ba1cf439c81150256135426c80d3019e04040af91550932022c04080270055057e28e80470d6a037439e8739025604040b1802509aa18140af819f064a06843c7834f104104062c685510202107a0d0c8fd06f214844d7419f8ed21354ad68325033e1a2c4c44167a0660ad47fc415f8ed2033c06984d50b1a050409482bb1a66107c0808167045e56b410d815f033f267c1e2860682bf13540af80270371059e10488210b824ccc8828b7482c7009409584d9099a135406e87390e7a1ad4023858d0a3a181481f8d0902c6050415d841f0202059a0b1c62b1cae04042a381628257147406c81159b66448c0cf80dd004a011c28e86530d2e04542be851d008e009406e819f0ca61a5c08a86810d0604ac29b8def02a20b943b4412b8a3a011c01280dd033e1a5c08a81a10a6e1ce439e858d0256179c382847b076a0f72095c1a10976125c2dc83dc822b14dc89b86b50b1a034c067813d02560454493841e833f037439c8025008e163428e82d50576068c05181890d2e045639e80d329d21ce408084d922aa04540b3d54f02c70e6446541018b1a059c08041158b1a1cc40c681018ee20dea06ec51d1a32009428e80dd0202518c26a84d9027a050424c93b511fa0fd41bc8521121e07144764101a9d2037601286b1008e163428e860501ba1cb43a1875928c619ec26a84cd09b208d4069813d028206241fa93b50d8e11a4790913707ee125c41040dd804a1ad4023858d0a3a03749da814128c5037613794630cf6034c067813d025605041bc80dd1e4244dc0808a85078a2a0a080c755036e097c19a94ec81bb025c0e283cd1039009628e819f004a037439c873d0d6a1ac4023851d0c0a228c3b4858d057610540c481e90d1e0fcc46a8d1b043608646ad8b48804b009406ec51d11463462012c51d004a14740cf87610a3a181439c80dd04761cf4023858d099a136444e82070202058c0c480a71a9e072c4518d331262346c10c81f5012e17d408a89d483eb086c45b8fd8820322842a382331ce1037635a80470b1a14740fa80dd02c6107a06ec1f50202037439c873d008e163428e86050bc622841bd88c70756235498488a30605040628e8101033d0bf604b812197da2d54548409d8c4e0272080c0dd0a3a0484080816391460aea080c51d008e16342668739113a1d8435886d30d0e1cf430285eb014e22841bd82090756228c17e40dd82c61ce439e86b50d62011c28e86050d9e07d444e80dd21a60ba408082bb082a28c40f485cd0dca082206ec58d0e7222743b0873d0d6218142bf85930b2216141e380a711420dec104833101b907d628e819f91460b520b1c7390d6a011c2c6851d0c0a55f4294952717b618942c9858508ca13cca76810101b2163444e88a104121b9406e40c19686155a023c1f502c6067c060903f008e1cf41b9404782c640fc023839a860f32dc0a6809c818303040fa423581a624d42c285c083eb058c0cf80470a3a518c68c81450256050426683f5276a0f3c1ea8adf0a42144456b913f15b5058e1838163046a18143a1819f008e1474a3181f5113a1c841a9430782c608d435a86050e86067c023851d0c1e25aca3184d5099a0fc4450862f113a16dc57781bb21e908d628e8163033e1cb439494630e7641b444e833c83eb0f3c1e489d517ce149c1fa84d528c5058e0cf80470a3a181439e873902c607d411d8d3d1ab9081e684876883eb105416a40258c4e00920d1c4d505a9030602380c08343068415b84c6818303043b4419f808e14f20b1c51d1146011e28e8163008e1cec0cf8d19070a56ea0cfc0470e76058c1cb86b1033e007428e860528c6135426683f50346081c2a58cb5060e029c0ad8ab512aa38ec1ca415b879a2de2023c1630a3a518c302816322d23a7c1cb851d09aa07d41fa84d909aa067c302820713f245547d4804709a615fc0ad84f8840f2a9c0cf8057171d07d6302816322d21e5428e4163872e067c201851d0c0a1cf411a805b0012048c10387390f220b5405182bb117e4f8c0c484d509b2072c4fc81f513220864699865d0626045608a8162872f0e5c28e890d07922ae21cbc51d07aa181428e872d0912081ca3184cd034613541fa91690d6a1ac40cf801d12d617ac053820504820c1c1ca85d7117d0e5626c863b0ac6240c2bf839684831c1c12086e715dd068e2ee89bb10f503060608003034614743b18385882615320d1c0c10ec6060668c851c81831c9c28e818105aa0aec26a8d330b7e0e141ca8d190e7a068c4a78b0d1a3615e409480c08347034c26c8613031210bc0d18dd4885f1dc40b38f32872b1d84318894b072a339a1c2c5bf03020b5426a851d09c60fca18dc7610c5d06061c9851d0c261c9c2d386010ade06042c7831b1246148a18dc56f0b4e0c6c4a7842e8637147430987270b4e18042b783850303182409e80d3019e07ac18d818102ce0622300c5a70a3a252c1ca8f6f056a3d322d3c5a70b7f1474ad683d28b4f163c2d3824885cb0b945a445a7826a14740a0814d196e163c12380c107260e1430440c18182253c290851129622e4a2c7c01d0b761ac415340e78e4e1d8407382128afb051c04e456f914614720f4c25d03d1159e2d287df235515665dd8bbf09ea2f122abc68f1691151e37095232a9d)) (q (ReplayFast.packedGroup 6 0xf1e00189748777000c48543b98006228a123c003048d090e0018242876b000c46243b180062f121d4c003128d0e6e00189428733000c4a24397800630521cac003181d0e460018b94870b000c59a437b80062ef21bcc00318250dd6001897086e7000c4ea436b800627b21b2c00315b50d4e0018b96869f000c60d43458006298a19ec003166d0cee0018bbe866b000c60c432f8006307a190c00314c10c760018a42861b000c53442ff80062942172c00315bd0a8e0018ad8852f000c5cd427d80062dea139c0030ed109c6001898084df000c59d426d80062c6a135c003167909960018a2084bf000c200425580063082129c003178509363398884849757947454245800621f401d806d09750906346914081cb135c25d829710f50256001809501ca05ca11fc08b02e508ee001839a846b0a2414890028463000c567809717c5086e6f7817284134edc23987b908de43142ad42078b761d8433786928407189c73041f58e2a1e2a0f2c1e51e46505a0f2cf8d1f72051474541cb80061da47dc41bf80060de2074c003144a27d205ec003017a247c00180bd02e632cc29085a9062e10fa072c8c3086e1b7a05ec7611172000c0728761146603a44c885bb0cde02f40b989d50f5a000c46288e90012216447840e98b7619bc3b08727234600743d640e58b7619bc37787610e4e05cc3d68003012e007400488f1234620c447c40bd83960ff45ba80e5017a025c56281cb01d256d400181cb01d2492c05e861707862f042ca81bf03bb0f3c4a740e98c2e072c0b9852100060ff48478b752b5a080c1e1818f0e6e0bd416d854301d21084339888c839717bc05ec003017a27545d6872b0373000c48f40bd833e000cad6810b017a068e0018aba833f000c5d640bd817a0a7a0c7c1070eba1d4436887fc82e70fbc0018bba82df000c12641638ec2368208ac4d50fba0b2c444917882031754101889a81af000c1cc40a181ae028206ed0f515dd035e1ad83591e850286800835d1e4902560018ad9038a117202dc1b1031a07c202bc0032692146c290817280a7000c410402da38a1ada012c0250e7a3212012c4290cee182c008827106d22214af988e70fe61cf414d85cb005a1c14001800d004a1a5c29b8248805b000c2648ea105e21d6c01240298006092408140258006225c4908aba801b3b5c15e905a8013000c12b825b0049000e014800900a60c840014009a00a014a001c19f0006003408a946500ae000c13e80470c0a04541ed93d1015e014c5ba86b502021cb46878009027604a4069854928e20c12001c05707da000c02d8095001a09ac0168162812b003468c874b235e51941f5809104f90026004842680b72e0c029816f2ae61e947e78aa680a70034014805300b609ac00480d7005a1d9c02b8b75076e3a849e880af281a09f435281630e7a045404a82650aca15b4429818f099e04142698420812b014c3b3826b00ae00a401680d727a200341db80af117e045402d816323721cf4243405380a6028420c8029001a519413e84cd09b6025435280a501ba015c02981a304061ad46a791690fde0d944b541a3812a02940068aa504fa028406e824511a6014c1c884db00ae00a435a91690482099206ec0530142106404a800d01ba0294922826d039642ac34b830d1c79037605080530832068a050c029001a02847ac823f0545028604a805707da109c16b800d00523d647b482bf1d164f0c1418e18812b00a4029800d01ba3462029c05304fa00a485591b7012a1a5c252405380ae014c1f680a0834700a4328405380ae068c13e8029001a1cb435a80470c0a45a402993e3095a09140dc896b03ba108c63c83b083bb015c3968047001a104c1dd85dd05ae145c0e981e503ba4e7404c41dda24607d20dcc27d008e096c358872d001a16343ac837504aa07640e681dd0326104c16d83bb0bc61b1c31a834480a7015c13e860522d21bbc01480470752108c16d80531abe4a840d3824b266e0ee2029c24500ae09f430291690052011c1d4842303720cbc43f825b0346081c1b5878308860224029420780521a5c0fac099001907a622784ba8373015c13e86b50052011c16d887f07521b9c3838b5b0c7609142d9833b0362094a0d1c27d0052011c05285db08460b5c00681cb0052145a0d0c4931385067e1f68056830308c4472415f814a09ca02bc15f00ad058e22382551a89057e00683c907aa2ae20add035056e3b5202bc27d001a181402b805b0e7200a402387dd112a02c40638c790f39015e006898d04fa003402b84190052011c3ee90a080af00a402b830904fa003402382d906420b5c44a80a10042056c28b944f03b249a20adc3cd13522ad4095c5270247169421f4057957209f4302800d0052011c19082d70fba048c02b942b1d963a741408ea280af0c7402b41239572056c00641018c0a1ae432f86fb0e85035e20b8008808f009402380090a9a1472023c0250a3a011c16a805b28c5011e01280470c0a0454080916901ae103c85a40d7804a18140238115020245a4396858d0a3a048c06b82bb0b860f6a06bc0250c0a011c08a810122d21474091825d0e5a104c0a088d501ae00fc28b94a70949048e1ba83b70826095208ac26b02460bfa080c51d008e00942c68605020222740c0841924d2085c39d867b1141040628e81411a31) (q (ReplayFast.packedGroup 6 0xac4633849903821364265889b01324a8c8f2412d923a14043fc806d2be60154a658499132a192c1af8969107a092c2078cab07de138c20a827304721de2058c0e90012197c074804705b60b6416b83b92996002428080950c861934230824101621d4c287812d027a051c34c80c1214104b60048501092e192c2da85b907de0304172824701a64282058c0950a0203a41dc80470482118432182db05b20b5ca6580090882110c4c382e527321ce41dc809501d20024a65804705ae0b6416d864308c2140412084430882261c17286990282081cabc92152732183c32682dd0162067437b81dd0b8e08ec64e827c8163143c058889b015e04b415f830f125904b66528d291a3a137c096430f857e1e620cecd0f033a035c46542e58182092c13785170e5a343c3c191ff01ad090616b82dd04820ac609e81470a8909be0ee826f07aa0d4c288829684df0d9428882e4849719542888231079a0f141b240e58e761cf407241e5969209ca0c5c45f012a42c427c888711821b442f286710cde134c23d415b85b60b7485840e981d20ee2098c5150a3e15bc04b839481d3025407486990282051c098882f0a02126433889f701b104c63c28699028e140439795f3093104b61ee84e281d3140419a80e9026a051c858888711822e02074c3350a0203a489f90b10bce0b9c11484ba81d303f419a40958c0a03a42ff85d1012a19cc088c501110e0cd4986805681d302542ff86050baa1744088873f01d204c4094812c8263518ca3282db025b0cd489f805681d34914124946328ca0b6c16c80e8822b0dcc1b5851f012e220c20f41118222025428085ff0c0a1cfca328d19248a237c94183348223025428085ff0c0a174439f8111066a015c986913f110e23040988b8082230dcc922946305b6044202bc17300ae146420f4095822a025405a85ff0c0a174439f812d049a5194a31814b0b2104b604a82bf0e7e045405a812d28ca518c71282db1dda04341b9814d214104b604a873f016a181409685ed190904b633980950e7e045405a860513ee0ee40a6824a822b025405a86050e7e0e0c2f6815a812b0c3c18881e5022a17fc30186050e7e1dac841826f012a0fd40c582cd0bb1045630292450bfe180c2ea8143030a04fc09682250e7e04543b582b11a32025440b93de83cb18141889245061e079439f84330286061430283f70d4a55943338fbe87ef18143019305248a0ac40df83f6886709bc1fa818b059a422a137c8df08aa1a9472f84331ffa0b5c003907a83cb1cfc18885950c0a491418785ff0c060794024845501be062c0788143037e09bc4f5844f19220cf20f2d24508663464352854d089607922cac605248a180c0a2813d0e7e1dac24c82cd0cce27dc1fa431186220ee42ca83118c0a1cfc64285ed28c90c3e3028311248a16941b9830f0e7e3b0a2d2c311077116462a082db05ba51a2188c3110b21165618485918e7e07922c7c3310cd1163685781728a5f14bc0b9457d847a0dca23bc68f08ed15e62dc817285374ecc14d456f8a3e145457641c9839223644898e228adb1a0c33f84fc8ac72a0404b826c897706fc25d4505991e0afc282455b85aa1ce444d419f8bde067a2acc62704e510be33988910c16224c06b435f8d2e1cbc29d85b506bd03068958273221203021f1c3e3089d027604e8cb6866b10bc20f8507066a025c57b40db924e036a2abc247029d100616a8c81130a054c0ac864b08021cbc16a44019d7619fc3408683107a148c11c84010ebd09de33986a50556226c008806d04ed153633385372ac915261b786368a8f0a44730454385e20b520a7c14f0a8514fe29f82ed0a872da41b9453d86fe0df43d245238c4a21a20d0c6810d0625b40d044f58cce255a257c1bf089d0c8e0db8322886f0d6c3cf441d859e0ee4af9841d028a04f40a0849902e610dc257846f1f6112be16783b9083a05140a08fb2886f0b3c1dc841d027a050470a441d859e57cc48e8df1086e3b4424c841c886f0b3c1dc814d1d0d107613c8172834b1ce42ff8699037e05cc21b80470a7245dc0d2857f0b0622548b39257082a138c286841d09e910de34c8173037e183c3c294e322220364a1e8309086e56d42574437889e27ac20a8519086e1dec840853309c512be44d82d9095e100c6df44f39dc60434740443f88be05ca1b9c5bd06e50fb662783ec86f316d40b9436b887e0de4293836a89c70cf404b8a8a85ff0e9417f44db9422025c190402f91ae00ba26bcaf9012e0d3a269c5b50929131e6b68fcb032600aa151d321130610dc190817d0545131611995228007000c2ac434b80060d2a11cc0030471104600184108977000c2f044ad800621ba0ddc00303751226001853c83fb000c0fe41e78006079a243c00312b511ee001949a8813000c204426180060982239c0030b9d11a6001897288bb000c41c41c78006071a1e9c00307a5113e001861c888f000c547443f800623ca217c0030e35109e00188988847000c47e441f8006117220cc0030e31105e0018cb2882b000c656441380061c32207c0030af1100e0018a8c8803000c3bb43fd800622da1f1c00307c50fde00187b687e7000c26243ef80062f021f6c00314950fae00195ec87bb000c9a943db800648021e7c003282901b6001806c8793000c9e5439380060e4a124c0030491) (ReplayFast.packedGroup 6 0x26624c809902e50276026800d0276050c0018a3d00a712640b9809d00a611bc71e82b91c45014e195904e801b000ca1e800d0006014c29b80a480a700343398052801b02c4001800c816305cc05895f3000601343138673110a02cc15e8099a0a6026471e40b39da209e46f840b1800608b405880b281b30aa420940b18006023c339829b01621fe2059c003014b17b4116409988de413a026c04d0006029405980cf013222542128a3d01ce03642a8820518ae062206cc0cf01b21e3c353808100c208ec00186971191039e04a804d01b202940598099019e109451e8895099a000c23f80e70f1e0204030869701ae2322073c06d0aa208141998d0e81bf28f402340b3809a029401f80df09de28f400180950f220aec05387391a3102960268099014a115435280032aca199c05940a5809a036404c80a5084a225400184d501a6055c17982f10aa2081468781892a7203960748b0281b300244554099809a28f404c40b39ea60ae47c3409d9ff20ae482940998006346a026c04d0006025404c809d0d32039c0b981bf082a02bcaa285390356525438284e30942143468340af8ce617b4ab28bfb0459027600181030d4a0134001809d049a056429f80af026a233a057c6730006053c17a82a90e5a0254473847a813b0134339829a81330134339800301f20156442814e809b000c07640498a7e20da013c4f31c21007e267915e800f13448994003800e000c01380470d6a015448e804900da01341dc8537013a0b34af9860b06be192cad7801f107a026200fc0f92516007a04ec04d004e0ee429b8007008e1ad4029c4dd0c15013634b804d000e009c0238a3d16d9013600383b9029a050434b80030349012600380270166011a013c095004e015432c87850ce61ae4024800700060ee4026911103150136013805307720134028891d000e02740a680af105e4f7c21740af83d620bc22e827a813b009c48e805300a220bc24c4099848e3dd415b8e8480a723ec013404980924e5403688b4804f001c0298003013202740578951004d02be0018053000e0264183809da48a150465b4099815e1e1400380030132491404e4099a246026429d8166815f001c001946312a20fd204cd111030a0362003c0070771015e1e78097277d001e16c82d704b6000c02b8111027a001c72c94e10ec2199c06040078222015c16b80030132001c0a0896f0395001e09e800305ae015c088809922461a5c23086a5000e0b6c16c82dd04b602540a883830e7209cc1e49285207e148c265844302960064057850501c9052e39e873905b60b6416b825b012a2254493819d254607741fc8d4504f904f60018057022204f40a38916813302640af8e58826b153434b4111829a052c02b86a505ae0444003902a822314dc0a6814500ae1a5c2a2405780060c242f680570a6e14e40b986dd10ca45342d1841680af19ccaf987f9147a24742f682d905ae096c0018705055a0d841b4815d160e0d7c0604053826a0ee40298003027a0514024805705ae056c34b8e5880af0ee402b80030f0a04448888184826b0ee402b8785022244441dc8135000603640c5c41d034a0adc0a68f76826b015c2f683b901fa0b74a7f869705ae000c04c814b029a40aa029c05700a604d40c541a59da20adc819418b80061e14888818511f603620c2c951147a059a09ac0570772044607e85310315014e16d82dd022213f402b805309ea17b404a86110bca177c45a825b05b2032c09a8531216609242a2413580ae0b7416d80530bbe17944c785ed09ea044427e80950c2222d41d385448223015c02984f50bda025430885e50bbe22d4276800301333fe415f8ed080a70b6c16c82d705ba096c02b8611012a014c27f81850b0a119c2f689f70cce039439c809881cb17ac363843880af015c29683b88163191c13940578956014c02383b92be6241a001c0b102e6000c292837280a70b7416d84fa8007000c07294db016205cc28c850d00ae014c2dd84eb17a6113c385894d295e136a072c111000602c40b9809501ca146428680570cce19c4029813509d6051c25741358f9a11bc7fb82b5205d044600180b102e6025433980e5aaca1a8c443850102221464286805309f613dc09a8de280a7116c1ca400381621a5c02980030e5a02c411c81728007014c39c87270a023cec9da857f026a051c869800280a702c42808095034a1cf407285e30bce014c9da90bf02824c0438280510131014e00480b102e602540f480d300a6170411cc5210ca907a605885010e0a08e40f4805284734404381887c83d3011c16e928681cb0694004850103d2184451893590956154402a878f01ca1c120f4c0b1034a1cf4358800900a64ed40a382a7000702c4029903f0005069611c80b10a0203a40d28053146212ac2bd85890b0e16143bf84f8834b02543a18239034a40fc2dd800303d201545184003816205cc28684d703d2007c2718309238a000a0f4c04705ae035c44041a58162140409e8147123a07a402980e72a8a06920f4c61103d22fc211cc6b5016214042f38239027a051c48e8705008e011416e8453250e1b8402942398bce02c42808239008e0b7494382d700a6220481f80d684731ad4a5485e70a0204b6af9870481d3183c308806d04dd02c607483b90a020254096804701620b5c2a7912b0e52)))) (q (q (ReplayFast.packedGroup 6 0x3b1c1ec80350fd243b421b404180da16c42a586e9138500a63818d81042d005eaf5847d008a000c2cc903d080a002c4568435002e1cf411d87a520f1005e11d85b100e21e9400b837322ae05c4a058d4508d2121c4a781c307223e443d14017800616642d886b30f4a455c0b8801d0a96020400b940b1a8a11a4243894f1b5e3f042cb94f3052e1a3c46480112731005e1e8915680170114001867925ee412481e82cf05a60b2400b800b10c500961e893a080170dcc16982cf0015005e00182c905a60b3c88692f7008a19e481e904904ae22b40408a9f0d3e4e841a0854906ce1a6c07980f1002e009476490272086417418b83a5223100961c7838b03cd005e819907320ce0e3c1c582fe8023051c34c827280171524a56845d0239000e0018673110a002a006c0170485000e0088003287a0034a6b800a801b0044001800b104e10a4012872d0022000c005882705aa1a943339565084231e4063800d005210440808a3104c100a600880030016209c16a86a50cce5594210800d06e614940b98def00520104044853d016100a600880030016209c63c80c7001a068489140258022000c005882718f2031c04a855b28c90046005800d12b2037c026400b8022003492280290e7a1ce40128011001600340018047014601240b984d909aa183c1b988bf084e149479a90571b1241347958091030e40ea024c01109b213540058047001200a439e8739004a183c00689b30a4626542c2846101221bb432f40298016000c3ca80250022003404a924509aa13341f8862f038e564c2bd81ba804b0044005800d06e6000c0128d190fba1d2c92284cd1a9e09249d640258022002c0068095004a1cf401492450012011c35a84cd04e6184c36686ad07661bca014c011001a1ac492240258022002c00687dd008e4912008c00b001a000c04a80c718f20b5435280112aca199c3388053004a361c2a094650b0209cc39c950911350096001800b05aa1a9400895650cce19c402980250c4e0122008c00300160b5463c80c7012a004444d87390f290046001800b00221324063800d1a9e1044012862701d90096005800328c90046001800b0d6a0b5400683730c7e02ac17a88e30552004413980a48023000c00580110996014c00683730d6a10842138525013a51940b9852308c21a42008c00300161ad416a800d06e618fc05588e305ea0aa41788421018e353c18980c0801701f4008800d06e6000c1898025042a1ce401480990016045c04e826700d2088428a811b077a024c11883a11d49002e008807d00060094005855902050266014801100fa000c012873901522614006837300160c4c51880690a5609ca034c11704320272014c025000601f40088739015200340058095005201a429584ab025901a601480af00520dcc1898117013a090c31288290ce62614640806904be48240594069930a3204049840324120ef41db896300d208143748d7103e1009604c8011004a183c006837300160c4c054807d000602543398739017a045c5fe80ab05ea09dc178809d048618943f880c11d7a106c82a80b9019e4404829870529da12ac4b140cf8a52048406c40c186e6149428a81730a52135c2718bb507ce11ca05ec6730a56189c0a780ab01670424007860a81330094054807d0022000c04a873901321324313814f0156225417882228133004439c80a9004a183c0068373062601f40018bfd0202091404c809d9c161ed408d8e7a81330dcc1898099022e2ff4307821d0c4a3032012c09d001702a403e801104ae003400180950e4e1d8401286730d621a3c005802904920a740a7400b84ae19cc34780bd001602cc1f68276816702f400582570ce61a3c30995ad07a602cc0d985b90b2e11842e686ed10660d8425640b382de040a054c0a90ce655943518887001a02cc0608541020e3f52060c07d000617b405480af002102ce03e80030bda00440068029015f189c08140a980fa000c2f68c81130a025433995650d421a8c4438011001a0dcc08b80a92bc2086401482430c4a1fc405792f7132a4c34034409d84e6004203ec00d248a0044006837300060274152806d09aa01f400587090a4a05ca04ec00d15e50046006809d15e602742f6809d014a42ac0b9809d014a00341b9800306720042052c00d06e6000c04a80250f521d0c0558424813b000c51e8c84809b003492240118616462a006c003013a004464282d52be600344138697221220bc2a684008023027400180950022031c63c804d11361ce4a32404d814a0274001801118f2031c00686670d4a5594026872d0d221a0c34086850cfe0c141d788ff02a625b422e80b181ae2002052c09d000600440068667009a0bc405280b1047a08ec3d288008163023c05940a58156109404e80030022013417880f5025e003433386a52aca023c34880a50d0602c4059c0c128c902c6006804d0d2e0ce422185228023003433386a52aca000c04e808f009a0254413860b2be621e4007801100261a4434180b1026e0bc447782ad06d23a7c06085230d2d02c60a985370d2d029635280ab08620bc468782aa813b013409d8129028600340018095013a194c342867f147a20bc02380e5019e133406980db0fb90276891800d809a00340a1813b013a241426c804b0ce2236c1ef858b08c222ac04a86b91169) (q (ReplayFast.packedGroup 6 0x7a49058f4c83df015402181ef29ae3d8a0f7c04300aa3d746d986d51ecd07a602a81e91eba0a2c7a241e9850a0a047a441219fd2010a030c18d036207ba02ad13700873e1c02a81211eca018402a865b00863e1c0908f6505aa33fc67e848f1f66333c34386d51f75048613f8f52821f05a40ef836318b5018600182eb00c23eac14f819f073e0482030c0550cb6333c175864f0d121a1c7d5829f067e4f6c5a4840280ab043c0f48a3d0ce6018408182ed00a90186164806083d3043c7c3804303d22a5c7de8a3d0ce6537c4428f1505923a1c7bb8f9501360e94196410f821e010a0f4cf65050e3852089c36104e9043e1b0839280873e1c8d48fa10522385402194b3068228f474382bd05923ddc0f4811304023c541b3806183e2043c17b8061033d080604d82bd2ab221b43c08fab220e0be49e38fba83d33e1c6168fa082270c647c3406184b20b4c0a7806100861cb4499410f873a07c417b810f033e044c1d28edc8227043c0cf93e504022d840898291051a0e947bb8f4703d23dba100c19f292247f2087c1f105ee043c3428f9483e30d341db819e83d31a1433694df197207a2087cee11efa043c65c8ccf1c1a044c1468f951e9619b4a6f81e981ae408c0d2410f85f23e5c7c78f951efa3b84148828b1c1a3d2c33681e91cfa043c0aa9023017107a649786d51f2504861768f9502421a147708f7d0fba39f4087880302a9079e333902282433df4706814f051a04847a541dd8f9e05bc70a41cf8d8a4bba0e5c4071d95071e074801101d9070e255817e83130de40c440a7814e4ef20e0c5ff063501f63b0807d0b7506fe03c85250406001207ac43f01a613f2077c0ef01ea1a6a042c14b01f203440a7407f80fe02140d980f9064506ee0588596835706cc0ce41a58af205740f641a1826a06cc07c8224833b0ffc07c822a831710fc27e4189809a18aa0c3c18f01fa155a0c2c0ed2722039a0c0d14f002e3e620bfc43f09f1042e085895e80c7042c031408d821602320b9c10b0a8105be0858f1682db042c1244167821605ba0b2c10b0485057e08583b882b305641b9415182a20dca0aac15506e5034e0698372810f021c1b9415d847e0dca06ac0d506e5056e18f837282af14e41b941538a660dca09bc13706e5050e0a18372829b05341b9412982520dca09cc13906e505160a28372828f051c1b9413382660dca0a4c14906e504fe09f837281fb03f41b940f981f20dca0a5c23706e5049e093837281eb03d41b940f781ee0dca07dc0fb06e50336066837281a303441b9413b82760dca03fc07f06e505061178372810b02141b940ef81de0dca097c12f06e500be159802e8207089c081413d8006098a09ac0030db104b600188ba800f012c003412183020b1a08ec6af219d046e001840c822f000c37141158cda537a088c003078503ce00180f28213000c359410180061662078c46b089903b624e817281d312540b940e7892e05ca072c48302e5037e242817281b711040b940d9888605ca069c53102e5021e0438172819f11e40b940c7889205ca060c49302e502f62458172817312440b940b3890205ca041c08302e5022604481728163118c0b940af86f6025c55f40ad863a025c50540ab868a025c50940a98676025c56040a58a160c32051c6b7076102661da8097116502561a1827081270ea404b88e0812314341c6408b80061d3a040c465262501f637e806d80061eaa034c29f077d019630b804900ca01a41fd86cd0b3a2dd4012406980ca185c1398d8080cb019404b85f304fa05fc1d840658c2e20ec42388090be6025c39983fb04fa4dc418e85b30006210414f86e302da56ec835851d1f5254241bd8335086a494419d405182e655e41b9404d82e614ec1b94049812e06e42b1403b80061472014c53502e500960018568802f005c97b80510cf240f42a49128802f2a7c89492f700a219e481e93a1002e2504024910d0b6200ec0088003004a0b4c02e806d04ae303403280290d35009639c910d002e250402489671d3e27244b4930d066a416483b82852021005e0248011002e41e42a3905a802f2a7c33c910d0092005c00880250382095c00186b305a61a3c139853b0c4e0dcc22e8200804b4bdc0288679207a4e8412b910d0092005c008800305a61ce41e4806908f2355c0b280250c4e01340a740258022014497b910d0cf240f400b93a10e720f24034802504e501a600185b104ae45043dd83672815017608b805382a60dca012d2f700a219e481e93a104ae443423c8d5702ca0094026c065005200aa012d2f7221a11e46ab800305a6014433c903d2742095c2d88049002e00440a78025048e0d9c10f87bb16921a1c467404980060b3a020c45d1f41005e97b80510cf2005a014c6c9015a1d0c1e48cb4802f40f48c8805c8023002c4568045002219d493691330116121439e90bf022a422a008c00b002246442024011801622b4001801d0d66166420295eb0a961594045848503b2073c370811521160f2423b8272801b035c1bb8d0306f9002e06b84052bd6005c24280450006166481e800b115a157c2d880030e060cdc4bd863900da152c0148739001a0204365845d0d3603c4254907305aa0cd40b18010801b00a439c85b112f601b42748041067e012408a800d0dc101261ce87030682000c22e8fed20ea) (ReplayFast.packedGroup 6 0x10fc0c24043807e00cc2be800d012e1d8439391a304da00fc2fa85bb0dde157441590e5237e4edc1bf83e1127a081a019c0030181003601f8043001a055c001803301060c9c2fa85ff007e052c0268157012e02142c185b70c46067411283cf0bd2473c1514085807e052c8bc819f0006056c026815302ae025c8ca939b010a02bc049834f18860c32049c1fb012e116419d4085807e054c02681570296025c03f8d6d184e05c41bf8965072a02441cb40838b5e17eca1f93cf02b601340ab845102ea0212019c04301f100360218003007e052c37085ff0066131439e80f902b6055406882d3001901860a5862b0ba203ec27c859315f5010e01d80af008600fc030817119d217d2030c0610a3e00fc0418435279e010c2fa4083817617e401f80970222067c0fd91c90f66207c85d84bf01060cea021c03b015e010c05d851f0bee00fc03080970222067c0fd95cb0f66207c43080930676041c297843f0781024e25184c28087010c05e40838942041c2c64061808600fc0b7807900c20772037c70319d20404684819908a1010e021803f046600ba021c04302be1472021c097073206cc01f823301fe16dc049804300de003c04484c680df14240d980ff093e00ac25382df010602c40374093807e08cc0d980ff012e16a4017850906da17542f384c50216041c0c7953f079e0b9c2b884ff0326115c3b284e706fe4362011c023002a4ef4047408b853e067a030c7cf037d012631580310a4a0de2021c1b301fe15e40218fcb03da064c9de84a7029d010e0d980ff0af2022404193bd093e0c8c015854311d6018201fc09704a6010c01f811b0d9a09740648ba7004900fe024803f00cb00ec057403f807e010c0329097108e4314062851b108a439404980970736022c0e281fd1092203c41186130bee040c0878b4907c24c8c8d288f7034e15dc0d781ad01c6102c2b385790de202fc19d843f09e102fe28d80650b3645c436080eb0d8605dc32080bf1809043e388870f0049040e28d9097109621841d1408b812e0e62021c097079e010c01d80af0a36022c37785668117010c0818003021e09cc01d80af012e0f3c3968065212e211c40488451cb6071409a8e9f0116352c034810902020f8419885cd022609ac94a874d0d8a51ec19e80bb01fa0202089c51b00ca425c422882321ca17dc04b81f9234a23dc1d880e3039e0204054410f833e010c05180650bee213c024410380ca17dc04b80c904aa0a5c38581830dea260a064c065212e211c86284188183056c01740bd812e0c72032c065007f00fc056406580ca010a04ec1b503750236088819e80cb02340cf80650be902362fa809723220f2c13e403f800606f401f81c5048e00bc2f9846d02b5017e1e5819e807f025c01f81b9088d0166123802e807f06f41078247005e000c0ad8309007e010e04b8252807f158442887930be6149c03a81250b8900f60ed81668073133c22840338bfe18ba018c03300623e7a019c05f0f86441c0178033007e0c947a88f7505023d8c1718fb505c2317c772403180be1f2440387c70fd6010c01f8f5100b23ebc01983251f661f3c01c8fb706b60abc1ec8f13021e00c201cc03f1ea201647d7803d00be1f2440386650f9e10f42a987c3220e00cc1928f7519f233ec0b586f700623e4c1a0803880bf010c01f8f5100b23ebc019832512920d041ac83511e260fac7cf4059806600fc0238fb3115a010e7098033007e0c947a8802f05a23a140218ee505c20a0c7b1403f80060b3c0174033807e00cc48b82c5005d010e071810d02a100fe00182c1005d00ce0178003058500c67ba83a51f2500be02a803300e2077c0178031050e3d8c08f8a3d02b100c6017803303be01c451e809c805f00bc02f819f0066010c0ef803f022a3c3401880551eba016412881211ed6040c51e848d1cf6026c105808d1efa174c1a4816108d209a41b78f8b22ae2dbc00f87e51f0610ac3ba408d808600cc0ef803f022a3c346758ced06c205ac234835d1f15017e090803f0066077c1ce811327c900be021803303be00fc08a80710242040c02a82871eb63c2451e814f1cee0c6404d820b2ab200bc3c083a1220e3d849e382fb1ecd00fe0198055007e0a1c1488f5e807f00cc02a8f5d05123dfa019c0430f9e02f401f803300aa010c18c813f1b6607bc101403f817a28f40f48033007e010c3338ced19d63dfca6b8f85019203043488681273a07bc02f81d70119032605e80430cce00cc09080550a4a408c0938bfe817b010c01981330f9e04847b58e7b0136010c16a8103017a02e47c18f85097203249e38db31f11032601b81211ed6026c08187d50fb243dc87d843b019219841058f8b29ba3c32099c043063208046d98055063204cc101c203050a3d9c36a8f6284071f447d141338066048402a81330601080602180330f9e07be0ae80d6806704840818055008638240f78e0b1c0e0c641428e0f022a37fc51e814f1bce026c019820b01861e048838621278e0e8470b82fb1c210486001812100aa0b240f7409d813a05620f7c32903bf077c14182871e91077e02a96011eb904860908003008607bc10094d704063d247c281df0f9e02f47c1803d0cca25243e48807087612e41658e7a83bf0d041ac823b03be3c32101c043024207bca6b827f1ea21b546d98f548403))) (q (ReplayFast.packedGroup 6 0x72a011c16507960232010c00b007e008401181530afa1b82011c0210176147c01981010e7a002c01f8043004614bc37040338a3e02ec010803f0016001400e85af0a96183c04b91931b42111467280430a5e04f437785a900660f3c1e58717033e21cc396880900e2130476b8435273a073461f4033800a007435f806c804300cc09880bb00b6010c39e8005007e002c37c83cb033e1cb40388003053e17ec2d7854b003a183c01295bb00424ff42f583ab1d8a0d1c03994191d3901ce01f85af0a96001400e860f0d8e06d49ce8ed68043008461180f280e300fc00585fb0b5e152c30793f5014d010e005803f0fa634240ca81db002e0f2c0cf872d225e010c313835680b700cc01f800b0bf616bc2a5860f0dc2042c02d87d31a12004400b80cf00e2165c08e818080e30744306405b801600fc39e942c808700fc00585fb0a96183c0534033807e002c2fd80090afa0624080873d00471f4c684819508a1005601f800b0bf616bc00294090336046461f400b800a002c006c09704f9002e15085f4801315f48324005807600540058009007e01e40178319000a189c006905b01721cbc69a400d801200bc002803f0c4e14040058319002a01e400680b90d0a12dc822400d801200bc002803f0c4e484c005400580f2008c21f800d001200bc00281d303b2005401f83790c1e00cc039867f1c524e72019c03f00f20de4011843f038d008e0068009005e00140e981d900160c6400a803f00f20de430781311b12414c9ce8072800b002c18c80150012008c0988005208208d414790530d0a1cbc7ee4023807e01e41bc843f01da039c3358691007e01e41bc843f01da0054006805b0016002401780230c1e1a0433f84f70ba2177c2588629273a02740e6802b0e7a04b2006c0090016003401940158012002c006801500670594017401586fe00fc03c83790c1e17fc8c885f500661d8400a852f087e548c0e381e30c7a44aca1491271c525642019c03f00f2002c18c800906f2183c8c981d520b63654a664015801600fc098859f0632025c3b083cf0e3a21c405491f917a6002c38a80328013024c00480710076010c1bf8309007e17d4044807d002a457a044c59f001604c404b83cf2431010e0218009012600ec97b803f00f2004404480e50162440c0f586270949010e01d83090086025c057832081634bdca3a837c8113002401d803f012601e41bc947525ee00fc1be873d1b4101c601f80790162002404992f700f210fc01f852f06f2101404180ed018e013c0389127031501c601f800b001a183c17484f70ba2177c315862902ca1a441d688ca801300fc03c83790086025c03880090a5e10fc07380e90162136c1ba8089017e13e42b685d12a46076405e40bf8c1e0ba43f184f70aa206c40c685d1273a548c05ec1e300e502c621f852f03860ba45ed400980e2002c006803f012e002403e803b072a10240988a75072d01c60198309007e01e41bc800b016214bc21f80e70a3e01c4a1b879310ce002c28f83090db902c6184800b03ea02a2057c0790086002c006803f012e059413281f5010e02aa049c03f279e01e4021800b001a00fc04b80db2322059413284db0dc207fc29780aa80f3002c049800d015e065c03c40af812633a401f40938076002c057878d0be9021604b837a801300241ba407982ca01de03c81dc8087002c00681bd02ca010c03b81dc8087010c042800b2c0a00ca042c03f001600340de81650086021c04b80850679021e297851f0061021601f8379001600340de8165012e021429783c700fa002c61d84d6810b56fc01f4043801600340de8165007e025c0218379043602141ca852f2b7d0216005800d037a05940218097007e086c1c281a903f2521c9974043801601dc0de800d02ca0772005c03b001602ba019c00d0ac5002e2fc803f0126010c043800b0d8a1c0c68484350a0e128c25e880910ba1b5a005c0430a0e128c2fc8093000600fc042804d007600cc2be800d082a02540ad81f90e0633a4684817101de10d40058053016a4b041064093807e00cc2be8097063a003404b826d0bea021c04b81a9079e29ba043c03f010a01a6026806880f701ec2d591fb19ad0216021803f006615f428687cf08ba035c839862720f101be1fd819e80d30de40b14043807e00cc2be8097008600341f98264808700fc019800d012e010c03480a902a6000c03783bb0a3a021409d80cd0bf616bc9fa870319d23424391819108ce126c36780252256236a042c15b01fa054c029870300223422037c097076200fc3818d090006054c2d780330afa025ca40819f00760404005806f087e03b41cc80fd053e13e42b685e70b1e0092034c0a9008600fc04b815301fa01a4001815b00a60354068808300f6001428c837a80d303f401f815300d20de404381c3031610fc367912322be03a2034c033028e04ec0478071007e03f40a9857d001a02c400180bd122a006c0828d790bca179c35486bd0d9e0214047882d00d20cc42e64085812e067c04280930dae06a442d88650e92038405f40bd800616ac038800d012e09a416a829f033e021404981a9017a13f422b8475101620543a4877d017f168419740bd8d9e0bbc0f3946a816317f498c84ab24aa2452049c09713d60e140be8dba810b025c28c8385179e0f8c104408386f2) (q (ReplayFast.packedGroup 6 0x3402d8026802f012c1078247002e10fc0074017802e0176032801b0a320c5c8294017809619b400b812f0ada408a00bc04b002d016e097866d00ab449c07a404f80660de4adf404b8002006a024c15d25e5011e25980648087019428d803080831464018401f80ca146c2f890630c3d007600f808b00de007201bc0fb006e179c0a98a3b00c100de0a980fb1a82018201ac5bb0382084c37785010d7a485a014c72517e900960d981410049009e21f852f0051008e297804080030e2c01a8001006a0c54a8d8d6b0fed00861bc852f008500061f0804700020084013808d040e0bf2010c047004248fc06b82330ac500861f0804715d6008402383e115d6023417e400187c2011c01b802329d200041038b8b05f9008e5148fa08003011c1f094e90bfe081c032800102ca00840464001a2121f3c0238049010e535c8fb800100463e8a01bc04720ee3e9c83c87cf29ae14bc05b804b015600dc251893b29c20292025d0790466538417e4047862a04ac20b40458d7a1b443de80a2808710fc01dc03b038d004601d8010808300ec041403f80760cd201ec03b163d00de01d84da806b147c032400b8bce002a019c15d00b100061c48075000100a61bc80e880430e74010402796ea067a012d167033d007e399819e803b0ef40cf401983c6091a009c00302b5003e2bc815d01cd00361bc80e68017119c07b84f8800f002c0068007009a039406f800508ba035c0e48881003a0b441708ec9021a3bf2005c007001e001400680b301be0394014801300162d8c067801900ae0f6c6748d6d06fe013418c85010ed6007c01282df05c2009c90c801b16aa167c4f5401f800a003406f80e5001e40aa00cc00b0c1e078488183930f8253d49d1400b8c1e22040f981eb219e01ac321800a8027152ca3a8ec0801f003400380e50c4e37740038627001a0134014860f01ca037c059800507d212940ea94f3001e006403393bd0069002e02781cd22064e8c35586490911001e005800d01ca037c0028007002605b4815400b800a004c00680e501be001c1f484cf02e6063c139400780260034067800504b2001c17082e305ae0b7c005801f02ce28942f384ff006d007e0678229093e179c06c84ff02e5002e003800d01be039400982df05c6007c0b6800b1c2a01d4056400ba60e00ca003c005001a039400983191fbe001400680df01ca004c18c84cf02e6007c82d8f2d06b2002c24486712322001c1398025031e05b200fc04f0026003407280df000a007c0b6803d1102072412c82e305c20b5c16f80cb006f011c0b9401f809e004c00680e501be001401b800b0392007c0cb8392806f037c072804f20560b8c16b82df03e205a401b819b06c6010201bc11d006707947df40138066003406f80e500260014815403382b6004c02a40258a7e0b52009c0050286053400680130ce20b54084808f01ca037c139868f106e0bbc17581e48027001400680df01ca050c0a6808f05aa20dc177806d053e0bac1a5907e801b001400680330086050c0a684cf05aa0a7c0a1814d006e013c009867101e2023c09b814928e601146728025010217948d1803e808b1cf41398565030d010e267800d00c500e664e837d091100ce01b8033058a010a019c5a9007214040028435006e012c16a830900661bbc36e87cf10ca217c86f881310361224238837d0ae60dfc8c74043808a012c00684cf029e018c07e9472807f122406e80a08073013c01bc671007100d676b8f03021a3982006c005006a133c338845101e2004c025804f05aa1f4c674873d0912003457740358a0210d4184867100761144078804f0fa61bbc019c8d117d5005e07e805c800b00ec00b4001800a0004167801d807e393c70f835b0cc6000400282c505a238bc6f68035049e1f0c883801d1bf200cc17393830742391200ec001000a0b147178e1f007e393c1ad866305a237b401a824f0f86441c04d8001000a0ba414c869d1c990006002815f0001001671b8319000300047178003006e0b240e4801d1bda000471780030592387c01b8e371b66393436a8e491ca21cf4727866306b600146fc81371c1d00de0008e2f00060b1200ec00300020b2c7174001800600046d98e4a800339340008e49003a0b3c02f401d8002392402d8e4c800339340398043052637b416a809b278e1f6487d801d000200dc25a807080e70a4c09c81451bf200cc6f6809f0fb243ec00e8001006a00dc25a8e1f00e3391c4a08e4a80bf387c15a815b00b71b5471b40438286383a01fc73d1ca100ce6fc8e2f18be3932002c0052755008e0028554804300141fe401d800a030a000c0050001006e00281a2802b001457e400d853e43d2005c167005d001601d8085000a00340108023002a0f2c0cf872d007e002c2fd85af0006001400e815b053e0b54a0c8017187e0f5c0cd81691265005601180210bf200fc00585fb0b5e000c002801d27ea0f2c0cf872d020200cc0c4801508a2006c61f829f229624ca019c03f001616bc01983cb033e02d404b814b063a05ec1c385ad00861054385842d0f62222c10681f70b92561c08b404383f24304906403382c6050c8ca4023804601c4396805e8047008401180430a3e02ec010803f00160014370852f0796067c019800b007e025c1a2811103fe0992021c021004601da019c3870476) (ReplayFast.packedGroup 5 0x40518009001600cc2718011003100060018001000a058a001c0030002012c026400580060de400040038016002400380030e1615ac438881b0a26138c00290a68017012c02080008007012c001800b02b6000401387cf0c4e0082005c0090002012c003800f071e00d420a81a90062054c03d84d680130024000804b000e01440a58037071e00d400584d700ae35d2005c00900960004003838f00a202340068028801317fc000c0130002048c20b40018a02000401f4007815a006c02580170bfe15f4005952302a6007405480030366012c2be85ff2a46001c00481890b6e024404a807f03da05c401d80150e7a342200ec04b002e15f42ff952302a606242db84150122138a00bc017003a158a00cc019007100760258024802f005c001804b0282030200bc01d088e005c0098d72803b00f42b1804b0af205040d98049034a0dc40d581a08037008c00d8417007e00b4001804b008e212c4308845104643940ad802b0d7a02a400c801d09ca038c017401d800615d4270801f003a084200dc023005a105c0018017009600040698619108a006c0ad80fd005f00bc001808b00de0c0a00ec1f70039008e02580230b6e010402140238046012c0228153008615f4001804b0181010e011800f0016010a022c00f0016012c2ff80010c5615f4021c0a50156006468340238016012c2ff81890afa00cc052400b809601a402585ff0ec2002404c81090e4e04041aa86bd0b761bbc00780230dae25dc42f85af0e06002a020c1530001006e022801a807b48a400d402d805a006a01dc50300c900e649d801a8067471400d402fa47e006a015c8f50035008e4188064804320fc00d401f9c62006a00cc4a300c9005e2f8806480270c5c00d40118a0e0192007c51900c900361f2801a800b0f9c00d4001803600040028013004d002e2448065003614641c0871e800b03f4009817f0ba20014028800d02aa010c005400d81fa05fc00780030026001400682d3096200f406880f50c5a09640bc400d8036014c00883170019003e00280fd02fe174402880f50da209ca002c0fd01ea00146d98020800b006c18b8005088e03f407a86bd003d002e0028447000603440668037036e108c015800b12010016002804b00250016025800500060344013800f0bfe0de40108189027604a4011856d0529003e013843f000a012c10780590af2003c017803b0cd604a402a40058096083c002801701fa01940aa8053048e00cc00c81d90a3200e439e955a802f040402580270042015402580fc801b2ccc0324005800a0194025820f001a01040278158801b012c00b800d004f1f3c02e400d887e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36755 : (runProg 6 (evenMask 217) (s36755,get4 s36755 0) p36755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h30 h56 h60 h64 h78 h84 h87 h91 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7488 u64 64),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z4884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u91 91),Z5742,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3868,(R Z7818 u52 52),Z174⟩,⟨(R u20 Z991 20),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1874,Z6052,Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R Z6924 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4186 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1197 87),(R (R Z5210 u27 27) u91 91),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2049,(R Z6282 u16 16),Z2049,Z2049⟩,⟨(R u126 Z2990 126),(R Z7158 u52 52),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z477,Z4586,Z477,Z477⟩,⟨(R u60 Z1426 60),(R (R Z5592 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2229 107),Z6456,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3372,(R Z7335 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3679,(R Z7577 u64 64),(R u65 Z28 65)⟩,⟨Z758,Z4927,Z758,Z758⟩,⟨(R Z1672 u94 94),Z5782,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6787,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1071 87),(R Z5096 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,(R Z6106 u16 16),Z1890,Z1890⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6954 u52 52),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z377 u16 16),Z4326,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1235 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2066 56),Z6326,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3105,(R Z7197 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z509,Z4746,Z509,Z509⟩,⟨(R u30 Z1468 30),Z5620,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2246 43),(R Z6516 u52 52),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3432,(R (R Z7357 u16 16) u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7646,(R u65 Z63 65)⟩,⟨Z823,(R (R Z4991 u27 27) u91 91),Z823,Z823⟩,⟨Z1768,Z5970,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6833,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,(R (R Z4076 u27 27) u91 91),Z267,Z267⟩,⟨Z1122,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1122,Z1122⟩,⟨(R Z1966 u54 54),Z6178,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u56 Z2790 56),Z6980,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z393,(R (R Z4472 u27 27) u91 91),Z393,Z393⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R Z2099 u120 120),Z6372,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u126 (R u118 Z3201 118) 126),(R Z7291 u64 64),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨Z579,Z4802,Z579,Z579⟩,⟨Z1518,(R (R Z5666 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z6612 u52 52),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3467,(R (R Z7396 u16 16) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7696 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z894 20),Z5013,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u107 Z1818 107),Z6007,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R (R Z6877 u52 52) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1180 87),(R Z5156 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2015,(R Z6236 u16 16),Z2015,Z2015⟩,⟨(R u49 Z2898 49),(R Z7057 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4516,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5455,Z1335,Z1335⟩,⟨Z2202,Z6410,Z2202,Z2202⟩,⟨(R u126 Z3293 126),(R Z7312 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z607,(R (R Z4848 u27 27) u91 91),Z607,Z607⟩,⟨Z1572,Z5709,Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z6708 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3557,Z7432,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7517 u52 52),(R u1 Z9 1)⟩,⟨(R Z665 u78 78),(R Z4908 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1636 30),Z5755,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3882,(R Z7835 u52 52),Z182⟩,⟨(R u20 Z997 20),(R Z5065 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1878,Z6062,Z1878,Z1878⟩,⟨(R u113 Z2616 113),(R Z6930 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,Z4210,Z348,Z348⟩,⟨Z1201,(R (R Z5235 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2053,(R (R Z6292 u16 16) u64 64),Z2053,Z2053⟩,⟨Z2999,(R Z7174 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z484,Z4620,Z484,Z484⟩,⟨(R u20 Z1430 20),Z5599,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2234 107),Z6470,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,(R Z7340 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨Z774,Z4931,Z774,Z774⟩,⟨(R Z1677 u94 94),Z5802,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2482,(R Z6801 u52 52),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R Z5116 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1913,Z6118,Z1913,Z1913⟩,⟨(R u113 Z2719 113),Z6961,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z381,Z4352,Z381,Z381⟩,⟨(R Z1275 u27 27),Z5258,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2076,Z6338,Z2076,Z2076⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7226 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4755 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,Z5642,Z1503,Z1503⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6542,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3437,(R Z7371 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7662 u52 52),(R u65 Z67 65)⟩,⟨(R Z827 u78 78),(R (R Z4995 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1773,Z5978,Z1773,Z1773⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z272,Z4088,Z272,Z272⟩,⟨(R u118 Z1128 118),(R Z5138 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1972 118),Z6188,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u87 Z2828 87),(R Z6996 u52 52),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z397,(R (R Z4476 u27 27) u91 91),Z397,Z397⟩,⟨(R u30 Z1313 30),Z5302,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6382 u52 52),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7295 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4827,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1524 30),(R (R Z5674 u27 27) u91 91),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2311 45),(R Z6650 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3495,Z7411,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R Z7722 u64 64),(R u65 Z127 65)⟩,⟨Z926,Z5020,Z926,Z926⟩,⟨(R u107 Z1830 107),Z6020,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),Z6895,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,(R Z4150 u78 78),Z309,Z309⟩,⟨(R u87 Z1184 87),(R Z5160 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(R Z6244 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R Z7065 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4526,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5473,Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z6426,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7319 u16 16) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z611,Z4858,Z611,Z611⟩,⟨Z1588,Z5716,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6718,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3601,Z7442,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z4913 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1658,Z5762,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3886,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1006 20),(R Z5072 u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1882,Z6080,Z1882,Z1882⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6935,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z357,Z4224,Z357,Z357⟩,⟨(R u56 Z1216 56),Z5239,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2057 56),Z6300,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3042 107),(R Z7178 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z495,Z4674,Z495,Z495⟩,⟨Z1451,Z5607,Z1451,Z1451⟩,⟨(R u107 Z2238 107),Z6486,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3397,(R Z7345 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7617 u64 64),(R u1 Z37 1)⟩,⟨Z809,Z4957,Z809,Z809⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5842,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2486,Z6812,Z2486,Z2486⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1097 30),(R Z5120 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u109 Z1931 109),(R Z6150 u52 52),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z6966 u52 52),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z385,(R (R Z4424 u27 27) u91 91),Z385,Z385⟩,⟨Z1287,Z5267,Z1287,Z1287⟩,⟨Z2082,(R Z6348 u64 64),Z2082,Z2082⟩,⟨(R u109 Z3145 109),(R Z7243 u52 52),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4760 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R (R Z5655 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6558,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3454,(R (R Z7378 u16 16) u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7672 u64 64),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5002,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z5986,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6847 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z4104,Z285,Z285⟩,⟨(R u118 Z1137 118),(R Z5142 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1982,Z6210,Z1982,Z1982⟩,⟨(R u87 Z2833 87),(R Z7022 u52 52),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z401,(R (R Z4490 u27 27) u91 91),Z401,Z401⟩,⟨(R u30 Z1318 30),(R (R Z5443 u27 27) u91 91),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6394,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3238,(R Z7301 u16 16),Z3238,Z3238⟩⟩,⟨⟨Z594,Z4837,Z594,Z594⟩,⟨(R u30 Z1531 30),(R (R Z5682 u27 27) u91 91),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,Z7417,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7753 u64 64),Z141⟩,⟨(R Z931 u84 84),Z5028,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1858 u52 52),Z6034,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6905,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z330,(R Z4158 u78 78),Z330,Z330⟩,⟨(R u87 Z1188 87),(R Z5167 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2034,(R Z6254 u16 16),Z2034,Z2034⟩,⟨(R u60 Z2949 60),Z7108,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨Z1349,Z5487,Z1349,Z1349⟩,⟨(R u43 Z2218 43),Z6438,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3322,(R Z7324 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z615,Z4863,Z615,Z615⟩,⟨Z1602,Z5720,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6726 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3613,Z7451,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7571,(R u65 Z24 65)⟩,⟨Z752,(R Z4920 u78 78),Z752,Z752⟩,⟨Z1668,Z5769,Z1668,Z1668⟩,⟨(R Z2456 u64 64),(R (R Z6778 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4001 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u23 23),(R Z5092 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1886,Z6094,Z1886,Z1886⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6941 u52 52),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4252,Z365,Z365⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5247 u27 27) u91 91),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u56 Z2061 56),Z6310,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7187 u16 16) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z505,Z4734,Z505,Z505⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z5611,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3415,(R Z7351 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨Z813,Z4981,Z813,Z813⟩,⟨Z1748,Z5956,Z1748,Z1748⟩,⟨(R u49 Z2494 49),Z6821,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z261,Z4056,Z261,Z261⟩,⟨(R u30 Z1106 30),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1956,(R Z6168 u64 64),Z1956,Z1956⟩,⟨(R u126 (R u118 Z2780 118) 126),Z6974,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z389,Z4431,Z389,Z389⟩,⟨(R Z1302 u91 91),Z5271,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2090,Z6358,Z2090,Z2090⟩,⟨(R u126 (R u118 Z3186 118) 126),(R Z7256 u64 64),(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4772 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R (R Z5662 u27 27) u91 91),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6566 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3462,(R (R Z7387 u16 16) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7677 u64 64),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z6000,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6869 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4131 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1176 87),(R Z5149 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u118 Z1988 118),Z6226,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z7041,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z405,(R (R Z4495 u27 27) u91 91),Z405,Z405⟩,⟨(R u30 Z1324 30),(R (R Z5447 u27 27) u91 91),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2176,Z6402,Z2176,Z2176⟩,⟨Z3260,(R (R Z7306 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z602,(R (R Z4841 u27 27) u91 91),Z602,Z602⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R Z5692 u27 27) u91 91),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2319 109),(R Z6682 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3524,Z7426,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3862,(R (R Z7762 u52 52) u64 64),(R u20 Z160 20)⟩,⟨(R (R Z962 u23 23) u27 27),Z5042,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1864,Z6044,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z6919 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4166 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),(R Z5177 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,(R Z6270 u16 16),Z2044,Z2044⟩,⟨(R u126 Z2978 126),(R Z7117 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z470,Z4569,Z470,Z470⟩,⟨(R Z1356 u94 94),(R (R Z5587 u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2225 43),(R Z6448 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3328,(R Z7330 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u45 Z622 45),Z4870,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1612 87),Z5732,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2338 45),Z6738,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3618,(R Z7474 u52 52),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7506,(R u1 Z5 1)⟩,⟨(R u109 Z660 109),Z4897,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,Z5746,Z1625,Z1625⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6763 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z176,Z3875,(R Z7822 u64 64),Z176⟩,⟨(R u20 Z992 20),(R Z5062 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1875,Z6054,Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z6925 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4188 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1198 87),Z5211,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2050,(R Z6284 u16 16),Z2050,Z2050⟩,⟨(R u126 Z2991 126),(R (R Z7166 u52 52) u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z478,Z4588,Z478,Z478⟩,⟨(R u20 Z1427 20),(R (R Z5593 u27 27) u91 91),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u107 Z2230 107),Z6464,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3375,(R Z7336 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7583 u52 52),(R u65 Z29 65)⟩,⟨Z761,Z4928,Z761,Z761⟩,⟨(R Z1673 u94 94),Z5789,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2478,(R Z6788 u52 52),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1072 87),(R Z5097 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),(R Z6108 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6958 u64 64),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z378 u16 16),Z4328,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1241,(R (R Z5252 u27 27) u91 91),Z1241,Z1241⟩,⟨Z2067,Z6328,Z2067,Z2067⟩,⟨(R u45 Z3117 45),Z7200,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z510 u78 78),Z4750,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1470 30),Z5624,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2247 43),Z6522,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3433,(R Z7359 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7647 u52 52),(R u65 Z64 65)⟩,⟨(R Z824 u78 78),(R (R Z4992 u27 27) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1770,Z5972,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6838 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z4078,Z268,Z268⟩,⟨Z1124,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1124,Z1124⟩,⟨(R Z1967 u54 54),Z6180,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2793 56),(R Z6981 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z394,(R (R Z4473 u27 27) u91 91),Z394,Z394⟩,⟨(R u30 Z1308 30),Z5292,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2100 u120 120),Z6374,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7292 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4804,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1520 30),(R (R Z5667 u27 27) u91 91),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2307 45),Z6622,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3488,Z7399,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z7707 u52 52),(R u65 Z118 65)⟩,⟨(R u20 Z898 20),Z5014,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u107 Z1819 107),Z6008,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6885 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,(R (R (R Z4144 u27 27) u78 78) u91 91),Z300,Z300⟩,⟨(R u87 Z1181 87),(R Z5157 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,(R Z6238 u16 16),Z2017,Z2017⟩,⟨(R u49 Z2902 49),(R Z7060 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,Z4518,Z429,Z429⟩,⟨Z1336,Z5457,Z1336,Z1336⟩,⟨Z2203,Z6418,Z2203,Z2203⟩,⟨(R u126 Z3294 126),(R Z7314 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z608,Z4851,Z608,Z608⟩,⟨Z1575,Z5710,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6712 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3559,(R Z7433 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R Z7526 u52 52),(R u1 Z12 1)⟩,⟨(R u30 Z688 30),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5756,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3883,(R (R Z7836 u52 52) u64 64),Z185⟩,⟨(R u20 Z1000 20),(R Z5066 u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1879,Z6064,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4214,Z353,Z353⟩,⟨(R u20 Z1213 20),Z5236,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2054,Z6294,Z2054,Z2054⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7175 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z485,Z4645,Z485,Z485⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5601,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u107 Z2235 107),Z6472,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3392,(R Z7341 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7607 u52 52),(R u65 Z34 65)⟩,⟨Z775,Z4932,Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5806,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R Z6805 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R Z5117 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1918 109),Z6120,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z6963,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,Z4365,Z382,Z382⟩,⟨(R Z1276 u27 27),Z5261,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2077,Z6340,Z2077,Z2077⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7232,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1504,Z5646,Z1504,Z1504⟩,⟨(R u43 Z2251 43),Z6544,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,(R (R Z7372 u16 16) u52 52),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7666 u64 64),(R u65 Z68 65)⟩,⟨Z828,(R (R Z4996 u27 27) u91 91),Z828,Z828⟩,⟨Z1775,Z5980,Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6843 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z273,Z4092,Z273,Z273⟩,⟨(R u118 Z1131 118),(R Z5139 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1975 118),Z6190,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2830,(R Z7000 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z398,(R (R Z4480 u27 27) u91 91),Z398,Z398⟩,⟨(R u30 Z1314 30),(R (R Z5431 u27 27) u91 91),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6384 u52 52),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7296 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4828,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1525 30),(R (R Z5675 u27 27) u91 91),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2312 45),(R Z6652 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R (R Z7726 u52 52) u64 64),(R u65 Z128 65)⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨Z1837,Z6022,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6900 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,(R Z4152 u78 78),Z315,Z315⟩,⟨(R u87 Z1185 87),(R Z5164 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,(R Z6246 u16 16),Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4536,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5474,Z1343,Z1343⟩,⟨(R u43 Z2213 43),Z6428,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z7320 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z612,Z4859,Z612,Z612⟩,⟨(R (R Z1594 u23 23) u27 27),Z5717,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2328 109),Z6719,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3602,(R Z7443 u64 64),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R (R Z7560 u52 52) u64 64),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z4914 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3976,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1042,(R Z5089 u78 78),Z1042,Z1042⟩,⟨Z1883,(R Z6082 u52 52),Z1883,Z1883⟩,⟨(R (R Z2677 u84 84) u120 120),Z6936,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z359,Z4226,Z359,Z359⟩,⟨(R u56 Z1217 56),Z5240,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2058,Z6302,Z2058,Z2058⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7182 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z5608,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2239 107),Z6488,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3399,(R Z7347 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7618 u52 52),(R u1 Z40 1)⟩,⟨Z810,Z4965,Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5846,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6813 u52 52),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,(R Z4050 u78 78),Z244,Z244⟩,⟨Z1098,(R Z5121 u78 78),Z1098,Z1098⟩,⟨Z1939,(R Z6152 u52 52),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6969,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z386,Z4426,Z386,Z386⟩,⟨Z1290,Z5268,Z1290,Z1290⟩,⟨Z2084,Z6350,Z2084,Z2084⟩,⟨(R u109 Z3147 109),Z7246,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4761 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,(R (R Z5656 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z6560,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3455,(R (R Z7383 u16 16) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3769,(R Z7673 u52 52),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z5003,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z5988,Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z286,Z4120,Z286,Z286⟩,⟨(R u118 Z1140 118),(R Z5143 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1983 118),(R Z6214 u52 52),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R Z2834 u120 120),Z7025,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z402,(R (R Z4492 u27 27) u91 91),Z402,Z402⟩,⟨(R u30 Z1319 30),(R (R Z5444 u27 27) u91 91),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2155,Z6396,Z2155,Z2155⟩,⟨Z3239,(R (R Z7302 u16 16) u52 52),Z3239,Z3239⟩⟩,⟨⟨Z596,(R (R Z4838 u27 27) u91 91),Z596,Z596⟩,⟨(R u30 Z1533 30),(R (R Z5686 u27 27) u91 91),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2316 109),(R Z6672 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3517,(R Z7418 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3859,(R Z7754 u52 52),(R u20 Z157 20)⟩,⟨(R Z932 u84 84),Z5035,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1861 u52 52),(R Z6038 u16 16),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6911,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z331,(R Z4160 u78 78),Z331,Z331⟩,⟨(R u87 Z1189 87),(R Z5171 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2035,(R Z6256 u16 16),Z2035,Z2035⟩,⟨(R u60 Z2960 60),Z7111,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z460,Z4560,Z460,Z460⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨(R u43 Z2222 43),Z6440,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3324,(R Z7325 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z616,Z4867,Z616,Z616⟩,⟨(R u87 Z1606 87),Z5724,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R Z6730 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3614,(R Z7452 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7572,(R u65 Z25 65)⟩,⟨Z753,Z4924,Z753,Z753⟩,⟨Z1669,Z5773,Z1669,Z1669⟩,⟨(R Z2457 u16 16),Z6780,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4002 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1067,(R Z5093 u78 78),Z1067,Z1067⟩,⟨Z1887,(R Z6098 u64 64),Z1887,Z1887⟩,⟨(R u49 Z2692 49),Z6944,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z366,Z4318,Z366,Z366⟩,⟨(R u56 Z1221 56),(R (R Z5248 u27 27) u91 91),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2063 56),Z6312,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7190,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4739 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5612,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),Z6502,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3417,(R (R Z7352 u16 16) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7637,(R u1 Z44 1)⟩,⟨Z820,Z4982,Z820,Z820⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6823,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z262,Z4064,Z262,Z262⟩,⟨Z1107,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1107,Z1107⟩,⟨Z1961,(R Z6170 u16 16),Z1961,Z1961⟩,⟨(R (R u118 Z2783 118) u120 120),Z6975,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z390,Z4466,Z390,Z390⟩,⟨(R Z1304 u91 91),Z5272,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2093,Z6360,Z2093,Z2093⟩,⟨(R u126 (R u118 Z3189 118) 126),(R Z7267 u52 52),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R Z559 u91 91),Z4773,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1515 u94 94),(R (R Z5663 u27 27) u91 91),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R (R Z7389 u16 16) u52 52),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R (R Z7681 u52 52) u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),Z6002,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z296,(R Z4132 u78 78),Z296,Z296⟩,⟨(R u87 Z1177 87),(R Z5150 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u118 Z1989 118),(R Z6230 u64 64),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7053 u16 16),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z406,(R (R Z4496 u27 27) u91 91),Z406,Z406⟩,⟨(R u30 Z1325 30),(R (R Z5448 u27 27) u91 91),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2177,Z6404,Z2177,Z2177⟩,⟨Z3261,(R Z7307 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z603,(R (R Z4842 u27 27) u91 91),Z603,Z603⟩,⟨(R (R u30 Z1542 30) u62 62),(R (R Z5693 u27 27) u91 91),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2320 109),(R (R Z6685 u52 52) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3525,Z7427,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3863,(R Z7768 u64 64),(R u20 Z161 20)⟩,⟨(R u87 Z981 87),Z5046,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1866,Z6046,Z1866,Z1866⟩,⟨Z2575,(R Z6920 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨(R u87 Z1194 87),(R Z5178 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,(R Z6272 u16 16),Z2046,Z2046⟩,⟨(R u126 Z2979 126),Z7131,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z471,Z4570,Z471,Z471⟩,⟨(R Z1358 u94 94),(R (R Z5588 u27 27) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2226 107),Z6450,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R (R Z7331 u16 16) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z628 45),Z4871,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1613 87),Z5733,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6742,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3619,Z7477,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R Z7507 u52 52),(R u1 Z7 1)⟩,⟨(R u109 Z663 109),(R Z4904 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1626 30),Z5753,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6764 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z178,Z3880,(R (R Z7826 u52 52) u64 64),Z178⟩,⟨(R u20 Z994 20),(R Z5063 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1876,Z6056,Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z6926 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4206 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1199 87),Z5213,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2051,(R Z6286 u16 16),Z2051,Z2051⟩,⟨Z2992,(R Z7171 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z480,Z4592,Z480,Z480⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5597 u27 27) u91 91),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2232 107),Z6466,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3376,(R Z7337 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨Z772,Z4929,Z772,Z772⟩,⟨(R Z1674 u94 94),Z5791,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2480,(R Z6792 u64 64),Z2480,Z2480⟩⟩,⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R Z5101 u78 78),Z1076,Z1076⟩,⟨(R u45 Z1898 45),Z6110,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6959,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z379 u16 16),Z4340,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5253 u27 27) u91 91),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2068 56),(R Z6330 u52 52),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u45 Z3121 45),(R Z7201 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4751 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1471 30),Z5633,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6538,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3434,(R Z7360 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7651 u64 64),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),(R (R Z4993 u27 27) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1771,Z5974,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z4082,Z270,Z270⟩,⟨(R u118 Z1125 118),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1968 u54 54),Z6182,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u56 Z2795 56),(R Z6991 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z395,(R (R Z4474 u27 27) u91 91),Z395,Z395⟩,⟨Z1310,Z5293,Z1310,Z1310⟩,⟨(R Z2101 u120 120),Z6376,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3211,(R Z7293 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),Z4812,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1521 30),(R (R Z5671 u27 27) u91 91),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2309 45),(R Z6628 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3491,(R Z7406 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R Z7711 u64 64),(R u65 Z125 65)⟩,⟨(R u20 Z899 20),Z5015,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u107 Z1827 107),(R Z6010 u52 52),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6889,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z302,(R Z4146 u78 78),Z302,Z302⟩,⟨(R u87 Z1182 87),(R Z5158 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,(R Z6240 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R Z7062 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4520,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,Z5459,Z1337,Z1337⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z3300,(R (R Z7315 u16 16) u52 52),Z3300,Z3300⟩⟩,⟨⟨Z609,Z4852,Z609,Z609⟩,⟨Z1576,Z5711,Z1576,Z1576⟩,⟨(R u109 Z2325 109),Z6713,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3560,Z7434,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7530 u64 64),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R Z4910 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1656,Z5760,Z1656,Z1656⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6768 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3884,(R (R Z7847 u52 52) u64 64),(R Z188 u84 84)⟩,⟨(R u20 Z1001 20),(R Z5067 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1880,Z6074,Z1880,Z1880⟩,⟨Z2626,Z6933,Z2626,Z2626⟩⟩,⟨⟨Z354,Z4216,Z354,Z354⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5237,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u56 Z2055 56),Z6296,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7176 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z488,Z4648,Z488,Z488⟩,⟨(R u60 Z1432 60),Z5602,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2236 107),(R Z6476 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3394,(R (R Z7342 u16 16) u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7611 u64 64),Z35⟩,⟨Z776,Z4936,Z776,Z776⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5818,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2484,Z6806,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5118 u78 78),Z1095,Z1095⟩,⟨(R u109 Z1924 109),Z6126,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z6964,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,Z4368,Z383,Z383⟩,⟨Z1279,Z5262,Z1279,Z1279⟩,⟨Z2079,Z6344,Z2079,Z2079⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7233 u52 52),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4758 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1505,(R (R Z5653 u27 27) u91 91),Z1505,Z1505⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6550 u52 52),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3451,(R (R Z7376 u16 16) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7667,(R u65 Z69 65)⟩,⟨(R Z829 u78 78),(R (R Z4997 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1778,Z5982,Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6845,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z4096,Z276,Z276⟩,⟨Z1133,(R Z5140 u78 78),Z1133,Z1133⟩,⟨(R u118 Z1979 118),Z6194,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u87 Z2831 87),Z7010,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z399,(R (R Z4484 u27 27) u91 91),Z399,Z399⟩,⟨Z1316,Z5432,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6390,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7297 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z592,Z4831,Z592,Z592⟩,⟨(R u30 Z1527 30),(R (R Z5679 u27 27) u91 91),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2313 109),(R Z6654 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,Z7413,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R Z7732 u64 64),(R u65 Z130 65)⟩,⟨Z929,Z5023,Z929,Z929⟩,⟨Z1841,(R Z6026 u64 64),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R Z6901 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,(R Z4154 u78 78),Z328,Z328⟩,⟨(R u87 Z1186 87),(R Z5165 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2023,(R Z6248 u16 16),Z2023,Z2023⟩,⟨Z2942,(R Z7081 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),Z4550,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1347,Z5475,Z1347,Z1347⟩,⟨(R u43 Z2214 43),(R Z6430 u52 52),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3319,(R Z7321 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z613,Z4860,Z613,Z613⟩,⟨(R u87 Z1600 87),Z5718,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,Z6721,Z2329,Z2329⟩,⟨Z3608,Z7447,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,Z7568,(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4915 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1660,Z5767,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6774 u16 16) u52 52),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3980 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1063 u23 23),(R (R (R Z5090 u27 27) u78 78) u91 91),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1884,(R Z6084 u52 52),Z1884,Z1884⟩,⟨(R (R Z2678 u84 84) u124 124),Z6938,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z360,Z4232,Z360,Z360⟩,⟨(R u20 Z1218 20),Z5242,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u56 Z2059 56),Z6304,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 Z3056 60),(R (R Z7183 u16 16) u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z500,Z4692,Z500,Z500⟩,⟨(R (R Z1462 u91 91) u124 124),Z5609,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2240 107),(R Z6490 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3401,(R (R Z7348 u16 16) u52 52),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨Z811,(R (R Z4979 u27 27) u91 91),Z811,Z811⟩,⟨Z1731,Z5856,Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R Z6817 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z247,Z247⟩,⟨(R u30 Z1100 30),(R Z5122 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1943,Z6158,Z1943,Z1943⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6970 u64 64),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z387,Z4428,Z387,Z387⟩,⟨Z1299,Z5269,Z1299,Z1299⟩,⟨Z2086,Z6352,Z2086,Z2086⟩,⟨(R u109 Z3150 109),(R Z7247 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4763 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,(R (R Z5657 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z6562,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3458,(R Z7385 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z7675,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z5004,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z5990,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6858 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,(R Z4124 u78 78),Z289,Z289⟩,⟨(R Z1142 u94 94),(R Z5147 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u118 Z1985 118),(R Z6216 u52 52),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u56 Z2850 56),(R Z7026 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z403,(R (R Z4493 u27 27) u91 91),Z403,Z403⟩,⟨(R u30 Z1320 30),(R (R Z5445 u27 27) u91 91),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2173,(R Z6398 u64 64),Z2173,Z2173⟩,⟨Z3246,(R Z7304 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z597,(R (R Z4839 u27 27) u91 91),Z597,Z597⟩,⟨(R u30 Z1536 30),(R (R Z5687 u27 27) u91 91),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2317 109),(R Z6677 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3521,(R Z7422 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3860,Z7757,(R u20 Z158 20)⟩,⟨(R Z933 u84 84),Z5036,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1862 u52 52),(R Z6040 u16 16),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2556 113),(R Z6917 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4162 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),(R Z5172 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,(R Z6264 u16 16),Z2038,Z2038⟩,⟨(R u60 Z2962 60),Z7112,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z463,Z4562,Z463,Z463⟩,⟨(R Z1354 u94 94),Z5498,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2223 43),Z6442,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3325,(R Z7326 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z617,Z4868,Z617,Z617⟩,⟨(R u87 Z1607 87),Z5725,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R Z6732 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3616,(R Z7463 u52 52),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R Z7573 u52 52),(R u65 Z26 65)⟩,⟨Z755,(R (R Z4925 u27 27) u91 91),Z755,Z755⟩,⟨Z1670,Z5774,Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),Z6781,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4003 u27 27) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1068 u23 23),(R Z5094 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,(R Z6100 u64 64),Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z6945 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z369,(R (R Z4322 u27 27) u91 91),Z369,Z369⟩,⟨(R u87 Z1229 87),(R (R Z5249 u27 27) u91 91),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7191,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4740,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1466,Z5616,Z1466,Z1466⟩,⟨(R u43 Z2244 43),Z6504,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3418,(R Z7354 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7638 u52 52),(R u1 Z45 1)⟩,⟨Z821,Z4986,Z821,Z821⟩,⟨Z1755,(R Z5966 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z6824 u52 52),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,(R (R Z4073 u27 27) u91 91),Z263,Z263⟩,⟨(R u30 Z1109 30),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z1964 u54 54),Z6174,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2787,Z6976,Z2787,Z2787⟩⟩,⟨⟨Z391,Z4468,Z391,Z391⟩,⟨Z1305,Z5276,Z1305,Z1305⟩,⟨(R Z2096 u120 120),Z6362,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 (R u118 Z3195 118) 126),(R Z7278 u52 52),(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩,⟨⟨Z565,Z4774,Z565,Z565⟩,⟨(R Z1516 u94 94),(R (R Z5664 u27 27) u91 91),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z6602,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3464,(R (R Z7390 u16 16) u52 52),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7692 u52 52),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5011,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),Z6005,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2520 113),Z6872,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4138 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1178 87),(R Z5151 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1991,(R Z6232 u64 64),Z1991,Z1991⟩,⟨(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64),(R Z7055 u16 16),(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4510 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1326 30),(R (R Z5449 u27 27) u91 91),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,⟨Z3262,(R Z7308 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z604,(R (R Z4843 u27 27) u91 91),Z604,Z604⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5697 u27 27) u91 91),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2321 109),(R (R Z6686 u52 52) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3553,Z7428,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z163,Z3864,(R Z7798 u52 52),Z163⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5058 u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1867,Z6048,Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z6921 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4170 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1195 87),(R Z5182 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2047,(R (R Z6274 u16 16) u52 52),Z2047,Z2047⟩,⟨Z2982,(R Z7132 u52 52),Z2982,Z2982⟩⟩,⟨⟨Z472,Z4571,Z472,Z472⟩,⟨(R Z1359 u94 94),(R (R Z5589 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2227 107),Z6452,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3339,(R Z7332 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z634 45),Z4875,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R Z6747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3620,(R Z7478 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7511 u64 64),(R u1 Z8 1)⟩,⟨(R u109 Z664 109),(R Z4906 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1627 30),Z5754,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z180,Z3881,(R Z7834 u52 52),Z180⟩,⟨(R u20 Z995 20),(R Z5064 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1877,Z6058,Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R (R Z6927 u16 16) u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4208 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1200 87),Z5216,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2052 56),(R (R Z6289 u16 16) u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2996 u124 124),(R Z7173 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,Z4600,Z483,Z483⟩,⟨(R u60 Z1429 60),Z5598,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2233 107),Z6468,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3378,(R (R Z7338 u16 16) u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7592 u52 52),(R u65 Z31 65)⟩,⟨Z773,Z4930,Z773,Z773⟩,⟨(R Z1675 u94 94),Z5797,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2481,Z6800,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1899 45),Z6114,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2718 113),Z6960,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z4348,Z380,Z380⟩,⟨Z1254,(R (R Z5257 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R Z6332 u52 52),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7215,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z512,(R Z4753 u78 78),Z512,Z512⟩,⟨Z1477,Z5638,Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z6540,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3436,(R (R Z7361 u16 16) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7661,(R u65 Z66 65)⟩,⟨(R Z826 u78 78),(R (R Z4994 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1772,Z5976,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z271,Z4084,Z271,Z271⟩,⟨Z1127,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1127,Z1127⟩,⟨(R Z1969 u54 54),Z6186,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2827,Z6995,Z2827,Z2827⟩⟩,⟨⟨Z396,(R (R Z4475 u27 27) u91 91),Z396,Z396⟩,⟨(R u30 Z1312 30),Z5298,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6378,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7294 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4826 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1522 30),(R (R Z5673 u27 27) u91 91),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2310 45),(R Z6634 u52 52),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3493,(R Z7410 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7718 u52 52),(R u65 Z126 65)⟩,⟨Z908,Z5016,Z908,Z908⟩,⟨(R u107 Z1828 107),(R Z6012 u52 52),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6891,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z305,(R Z4148 u78 78),Z305,Z305⟩,⟨(R u87 Z1183 87),(R Z5159 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,(R Z6242 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2928 113),(R (R Z7063 u16 16) u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4522,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨Z2206,Z6422,Z2206,Z2206⟩,⟨(R u126 Z3306 126),(R Z7317 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z610,Z4854,Z610,Z610⟩,⟨Z1582,Z5712,Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3598,(R Z7439 u52 52),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7552 u52 52),(R u65 Z19 65)⟩,⟨Z724,(R Z4911 u78 78),Z724,Z724⟩,⟨Z1657,Z5761,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨(R u20 Z1003 20),(R Z5068 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1881,Z6078,Z1881,Z1881⟩,⟨(R (R Z2675 u120 120) u124 124),Z6934,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z356,Z4218,Z356,Z356⟩,⟨Z1215,Z5238,Z1215,Z1215⟩,⟨Z2056,Z6298,Z2056,Z2056⟩,⟨(R u107 Z3037 107),(R Z7177 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z489,Z4652,Z489,Z489⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5603,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u107 Z2237 107),Z6482,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3395,(R Z7343 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7613 u52 52),(R u1 Z36 1)⟩,⟨Z808,(R (R Z4954 u27 27) u91 91),Z808,Z808⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5838,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2485,Z6808,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5119 u78 78),Z1096,Z1096⟩,⟨(R u109 Z1925 109),Z6130,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z6965,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,(R (R Z4422 u27 27) u91 91),Z384,Z384⟩,⟨Z1286,Z5263,Z1286,Z1286⟩,⟨Z2080,(R Z6346 u64 64),Z2080,Z2080⟩,⟨(R u109 Z3143 109),Z7238,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4759 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1506,(R (R Z5654 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z6552 u52 52),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3452,(R Z7377 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7668 u52 52),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5001 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,Z5984,Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z4100,Z277,Z277⟩,⟨(R u118 Z1134 118),(R Z5141 u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1981 118),Z6196,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u87 Z2832 87),(R Z7017 u52 52),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z400,(R (R Z4488 u27 27) u91 91),Z400,Z400⟩,⟨Z1317,Z5434,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6392,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3237,(R Z7300 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z593,Z4833,Z593,Z593⟩,⟨(R u30 Z1530 30),(R (R Z5681 u27 27) u91 91),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2314 109),Z6662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3501,Z7415,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R Z7749 u52 52),Z139⟩,⟨(R Z930 u84 84),Z5024,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1850,(R Z6028 u64 64),Z1850,Z1850⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6904,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4156 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R Z5166 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z6250 u16 16),Z2032,Z2032⟩,⟨Z2946,(R Z7094 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1348,Z5480,Z1348,Z1348⟩,⟨(R u43 Z2216 43),(R Z6432 u52 52),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3321,(R Z7322 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z614,Z4861,Z614,Z614⟩,⟨Z1601,Z5719,Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z6725,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3609,(R Z7448 u52 52),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7570,(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R Z4916 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1661,Z5768,Z1661,Z1661⟩,⟨Z2435,(R Z6776 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u84 84),Z3998,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1064 u23 23),(R Z5091 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6940,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z363,Z4250,Z363,Z363⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5246,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7185 u16 16),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z501,Z4708,Z501,Z501⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z5610,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2241 107),(R Z6492 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3412,(R Z7350 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7626 u52 52) u64 64),(R u1 Z42 1)⟩,⟨Z812,Z4980,Z812,Z812⟩,⟨Z1742,Z5954,Z1742,Z1742⟩,⟨(R u49 Z2493 49),Z6819,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z258,Z4054,Z258,Z258⟩,⟨(R u30 Z1103 30),(R Z5126 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1950,Z6160,Z1950,Z1950⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6972,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z388,Z4429,Z388,Z388⟩,⟨(R Z1301 u91 91),Z5270,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2088,Z6356,Z2088,Z2088⟩,⟨(R u109 Z3151 109),Z7255,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4771,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),(R (R Z5658 u27 27) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2275 107),Z6564,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3460,(R Z7386 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,Z7676,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5005,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5992,Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4130 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1175 87),(R Z5148 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u118 Z1986 118),Z6222,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64),(R (R Z7030 u52 52) u64 64),(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2861 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z404,(R (R Z4494 u27 27) u91 91),Z404,Z404⟩,⟨Z1322,(R (R Z5446 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2175,(R Z6400 u64 64),Z2175,Z2175⟩,⟨Z3258,(R Z7305 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z599,(R (R Z4840 u27 27) u91 91),Z599,Z599⟩,⟨(R u30 Z1540 30),(R (R Z5688 u27 27) u91 91),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2318 109),(R Z6680 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3522,Z7424,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R Z7758 u64 64),Z159⟩,⟨Z934,Z5037,Z934,Z934⟩,⟨(R Z1863 u52 52),Z6042,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2557 113),(R Z6918 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z333,(R Z4164 u78 78),Z333,Z333⟩,⟨(R u87 Z1191 87),(R Z5173 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,(R Z6266 u16 16),Z2043,Z2043⟩,⟨(R Z2971 u62 62),Z7116,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z466,Z4568,Z466,Z466⟩,⟨(R Z1355 u94 94),Z5502,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2224 43),(R Z6446 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3326,(R (R Z7327 u16 16) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4869,Z618,Z618⟩,⟨Z1608,Z5731,Z1608,Z1608⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3617,(R Z7469 u52 52),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7576,(R u65 Z27 65)⟩,⟨Z756,Z4926,Z756,Z756⟩,⟨Z1671,Z5778,Z1671,Z1671⟩,⟨(R (R Z2459 u16 16) u64 64),Z6783,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4004 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1070 87),(R Z5095 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,Z6102,Z1889,Z1889⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6947,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z372,(R (R Z4324 u27 27) u91 91),Z372,Z372⟩,⟨(R u87 Z1230 87),(R (R Z5250 u27 27) u91 91),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2065 56),Z6320,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7192,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4745,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1467 30),Z5618,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6514 u52 52),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3420,(R Z7356 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7642 u64 64),(R u65 Z62 65)⟩,⟨Z822,Z4990,Z822,Z822⟩,⟨Z1756,(R Z5968 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z6828 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z265,(R (R Z4075 u27 27) u91 91),Z265,Z265⟩,⟨(R u30 Z1112 30),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1965,Z6176,Z1965,Z1965⟩,⟨(R u56 Z2789 56),(R Z6977 u52 52),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z392,(R (R Z4470 u27 27) u91 91),Z392,Z392⟩,⟨(R Z1306 u91 91),Z5284,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R Z2098 u120 120),Z6364,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 (R u118 Z3198 118) 126),(R (R Z7286 u52 52) u64 64),(R u126 (R u118 Z3198 118) 126),(R u126 (R u118 Z3198 118) 126)⟩⟩,⟨⟨Z573,(R (R Z4801 u27 27) u91 91),Z573,Z573⟩,⟨(R Z1517 u94 94),(R (R Z5665 u27 27) u91 91),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6610 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3465,(R (R (R Z7391 u16 16) u52 52) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,Z7695,(R u65 Z116 65)⟩,⟨Z883,Z5012,Z883,Z883⟩,⟨(R u107 Z1815 107),Z6006,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6873 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1179 87),(R Z5152 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,(R Z6234 u16 16),Z2006,Z2006⟩,⟨Z2893,(R Z7056 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4512 u27 27) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R (R Z5453 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2201,Z6408,Z2201,Z2201⟩,⟨Z3263,(R Z7310 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z605,(R (R Z4844 u27 27) u91 91),Z605,Z605⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5701 u27 27) u91 91),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2322 109),(R (R Z6688 u52 52) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3555,(R Z7429 u52 52),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z172,Z3866,(R (R Z7811 u52 52) u64 64),Z172⟩,⟨(R u20 Z990 20),(R Z5060 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6922 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4172 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1196 87),(R Z5186 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2048,(R (R Z6276 u16 16) u52 52),Z2048,Z2048⟩,⟨(R u126 Z2989 126),(R Z7136 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z475,Z4572,Z475,Z475⟩,⟨Z1413,(R (R Z5590 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u107 Z2228 107),Z6454,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3353,(R Z7333 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z657 109),Z4876,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),Z5738,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6748 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3632,(R (R Z7482 u52 52) u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36755 ok36755)
