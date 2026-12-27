import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 83570937004056) (lf 88521357615247) (lf 88521357615247)) (node (lf 40136939708425) (lf 1044957718626762766) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 140753058922600) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277830) (lf 3457357) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880997) (lf 13690830876) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929432590) (lf 1044957720505810986) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15638241481)) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 11216124835161333661712) (lf 900822192269885498) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1745107) (lf 882780298319101960) (lf 1745107) (lf 1745107)) (lf 62129856946225)) (node (node (lf 10182981046450943836164) (lf 14228676692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504222362) (lf 139651399532616) (lf 137451504222362) (lf 137451504222362)) (node (lf 1007691) (lf 8560226075896518934540) (lf 1007691) (lf 1007691)) (lf 17114816699))) (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 102264782405656) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 116009886548010) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 801734195516145706) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490135177) (lf 3359067) (lf 13490135177) (lf 13490135177)) (node (lf 12550758539) (lf 927841589400289310) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 130856849883184) (lf 53331750412361) (lf 53331750412361)) (lf 16040943787)) (node (node (lf 13892837519) (lf 13087473688) (lf 13892837519) (lf 13892837519)) (node (lf 12416606357) (lf 13825917006) (lf 12416606357) (lf 12416606357)) (node (lf 729159) (lf 639588116121894924) (lf 729159) (lf 729159)) (lf 141303419363537)) (node (node (lf 10268893331) (lf 837748699420655632) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 139652204838996) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 87970862727188) (lf 1663131) (lf 1663131)) (lf 1153061708850118878))) (node (node (node (lf 4630814725) (lf 3277107) (lf 4630814725) (lf 4630814725)) (node (lf 1315075282931302404) (lf 1008889887468552216) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13893197963) (lf 1004393987374891044) (lf 13893197963) (lf 13893197963)) (node (lf 15906676901) (lf 1062950674377408560) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 7315267629) (lf 9371900839435329765406) (lf 7315267629) (lf 7315267629)) (node (lf 101553901350691461298454544) (lf 1099000917779185732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 130307497500845)) (node (node (lf 10035389090457605734408) (lf 10940039198) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107986675685277862) (lf 113262180548666) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728711) (lf 738667307924226060) (lf 1728711) (lf 1728711)) (lf 9224480056519836713138)) (node (node (lf 10330573028832560988168) (lf 8264916043329066860560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 1004417075240370184) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 828752502127525924) (lf 778319) (lf 778319)) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368157466630) (lf 11543085084) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306960662733) (lf 1004417077253636134) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911015) (lf 936849882932035640) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040419495) (lf 105564659515436) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556881) (lf 6051171642093026263048) (lf 123709085556881) (lf 123709085556881)) (lf 132507192090831)) (node (node (lf 3422724115) (lf 12482723875) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 116561118134336) (lf 1581241) (lf 1581241)) (node (lf 6510288921) (lf 801717702841729036) (lf 6510288921) (lf 6510288921)) (lf 17114783927)) (node (node (lf 2080595979) (lf 109960827043856) (lf 2080595979) (lf 2080595979)) (node (lf 125907840311429) (lf 1004410478438940684) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441489) (lf 17181179952) (lf 141302345441489) (lf 141302345441489)) (lf 3260685)))) (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 999887088878043278) (lf 7822131139562495524888) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729259970569) (lf 116009215361044) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 8707628904894762926116) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3408207) (lf 110510650499207) (lf 110510650499207)) (node (lf 127555698213028) (lf 14227767324) (lf 127555698213028) (lf 127555698213028)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199)) (lf 7449976939)) (node (node (lf 113809185431691) (lf 107212047613968) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357025861650) (lf 12483739706) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 7674647250169005228040) (lf 1744981) (lf 1744981)) (lf 62129722695729)) (node (node (lf 14295408787) (lf 16107724912) (lf 14295408787) (lf 14295408787)) (node (lf 4362559517) (lf 8855446073854818779212) (lf 4362559517) (lf 4362559517)) (node (lf 1827037) (lf 8781713105571002810380) (lf 1827037) (lf 1827037)) (lf 2089087))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079184) (lf 864774699392434200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 14966587454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 936842186350526506) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 1144014371514466334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 17181696048) (lf 53331750412305) (lf 53331750412305)) (lf 1941613)) (node (node (lf 26939175854093) (lf 109955994902556) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443138197) (lf 14228570196) (lf 16443138197) (lf 16443138197)) (node (lf 974931) (lf 6272559594774731063308) (lf 974931) (lf 974931)) (lf 141303419314385)) (node (node (lf 10671546515) (lf 1008885487810871312) (lf 10671546515) (lf 10671546515)) (node (lf 4362543153) (lf 139654083887216) (lf 4362543153) (lf 4362543153)) (node (lf 6510321749) (lf 1071944682177413140) (lf 6510321749) (lf 6510321749)) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 10201530392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 122606552743972) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 936856480001851440) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 3342701) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595533) (lf 1071984269629177960) (lf 132505178595533) (lf 132505178595533)) (lf 1080994218401956012)) (node (node (lf 88520417992841) (lf 11543085091) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107986125593821334) (lf 131953878499386) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023647) (lf 9002749775282748817420) (lf 2023647) (lf 2023647)) (lf 1675405039932162148)) (node (node (lf 101715631349897) (lf 918834389206007824) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 1099000913752653832) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1098968479770247204) (lf 1827023) (lf 1827023)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 12282290311) (lf 123157516910620) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629901) (lf 116009885630506) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908841) (lf 1044942872669356094) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 15973302438) (lf 112161729380396) (lf 15973302438) (lf 15973302438)) (node (lf 132505178546321) (lf 87970057535496) (lf 132505178546321) (lf 132505178546321)) (lf 16175194343)) (node (node (lf 12013707411) (lf 1144016568389681187) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 139650862661696) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 936825693676109836) (lf 15101272277) (lf 15101272277)) (lf 66528440295481)) (node (node (lf 12550660251) (lf 113259361976336) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 1071979316256817164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 1044936279357980728) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 7822194189957278826520) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877768) (lf 1004396185324437524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 936838887815643172) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3293521) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994520700901422022666) (lf 16107044892) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125297806) (lf 14965784624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8255266859)) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 12550824083) (lf 954868686333313088) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 1044909887320473608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13577312605488510795824)) (node (node (lf 14295408773) (lf 17046986878) (lf 14295408773) (lf 14295408773)) (node (lf 173727132631084) (lf 131955220676686) (lf 173727132631084) (lf 173727132631084)) (node (lf 1810587) (lf 738668407435853838) (lf 1810587) (lf 1810587)) (lf 14093884494345342271550))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 7822347312344609701912) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 127558315409512) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 1098971775351783466) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 7379562407478526738462) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 140752455139384) (lf 44535388905489) (lf 44535388905489)) (lf 13429720636300764741676)) (node (node (lf 44533509398543) (lf 1335324) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443023509) (lf 1491064) (lf 16443023509) (lf 16443023509)) (node (lf 581655) (lf 765699906978791436) (lf 581655) (lf 581655)) (lf 1153054011731804368)) (node (node (lf 12282159239) (lf 6346391609265000529936) (lf 12282159239) (lf 12282159239)) (node (lf 17181450424) (lf 1004380791356112904) (lf 17181450424) (lf 17181450424)) (node (lf 6241820701) (lf 1062930883168043028) (lf 6241820701) (lf 6241820701)) (lf 141304291655872))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 1351813) (lf 10603446300) (lf 1351813) (lf 1351813)) (node (lf 100344237589254090412032012) (lf 1062965521542905892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274535) (lf 140751447654448) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 1080963977670688812) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858284177) (lf 140753327874156) (lf 114912858284177) (lf 114912858284177)) (lf 69826572574823)) (node (node (lf 114908697043081) (lf 102266795671587) (lf 114908697043081) (lf 114908697043081)) (node (lf 171531867521081) (lf 7527172407557188288576) (lf 171531867521081) (lf 171531867521081)) (node (lf 2023575) (lf 6567806579146423091212) (lf 2023575) (lf 2023575)) (lf 16443547861)) (node (node (lf 7969822190145161576596) (lf 102264245534736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943859833552900) (lf 950349690724188172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 93469226287146) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 12482723868) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 1004403883382341674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282160193960349040712) (lf 1153052360450097232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891648401546) (lf 3187075) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855378520966094717072) (lf 6272631650169745866760) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114718443)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 3959840811) (lf 8265069196502723313736) (lf 3959840811) (lf 3959840811)) (node (lf 15101272217) (lf 1098955282677366796) (lf 15101272217) (lf 15101272217)) (lf 13872496543862660726840)) (node (node (lf 1946329101) (lf 131951059927056) (lf 1946329101) (lf 1946329101)) (node (lf 13893181639) (lf 1004392886386851854) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397715736690848) (lf 114359947362366) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 837769596450062360) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035269) (lf 1004410478975811604) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1098968476816900132) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3473749) (lf 13490004101) (lf 13490004101)) (node (lf 11611234443) (lf 94568603549726) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 122609505796144) (lf 44535523156041) (lf 44535523156041)) (lf 15906726091)) (node (node (lf 113810124955787) (lf 900827138058944536) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213631667) (lf 954873084379824200) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 8781587002582412951560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419363565)) (node (node (lf 2080579607) (lf 9371630615761105649680) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 1080980466855444564) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 1153019370671587342) (lf 1728715) (lf 1728715)) (lf 141304358953199))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 8855392002071987912728) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 134155385176180) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 8707908131370195288106) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 3288703013) (lf 112160789856286) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192777) (lf 129757338239038) (lf 62128917192777) (lf 62128917192777)) (lf 130307900154029)) (node (node (lf 44533509398537) (lf 107214598815774) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152365310100) (lf 109963645616186) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827033) (lf 1062937482385784844) (lf 1827033) (lf 1827033)) (lf 16577896691)) (node (node (lf 31337759285257) (lf 819749699845455888) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441873568) (lf 1004396184519131144) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832804045) (lf 8560226080294565445652) (lf 14832804045) (lf 14832804045)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 927836086473162780) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 140752454975524) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 1099008059235991600) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 3178869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 7600896322462261133356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 6272523563778688778248) (lf 123709085556937) (lf 123709085556937)) (lf 13503584177088541573222)) (node (node (lf 936828446616682632) (lf 1491107) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639129) (lf 112163071557696) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 8560054939110678544396) (lf 8120901717) (lf 8120901717)) (lf 8523800679)) (node (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 1004396184787566604) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 10737926192) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 954873077803057180) (lf 12416508041) (lf 12416508041)) (node (lf 61028331806735) (lf 1004410480452206634) (lf 61028331806735) (lf 61028331806735)) (lf 16175145191)) (node (node (lf 17043571204107) (lf 3383707) (lf 17043571204107) (lf 17043571204107)) (node (lf 1369129474381414416) (lf 131952938975276) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728595) (lf 8707601867903835865096) (lf 1728595) (lf 1728595)) (lf 9372026984762366017742)) (node (node (lf 15944596496389) (lf 13691805772) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109995) (lf 8855446071655795523656) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 1062926485121646604) (lf 761883) (lf 761883)) (lf 8523833403)) (node (node (lf 10551960965571011592206) (lf 711652306021744664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 1004403881503293454) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 936856485370658884) (lf 876647) (lf 876647)) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 90117) (lf 90117)) (node (lf 88521357582479) (lf 10200776728) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259986953) (lf 1062972117136277518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 765702099828031524) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143287027277828) (lf 3490125) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 1144026463994478620) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644899552838074382) (lf 1062965521945559082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175145161)) (node (node (lf 9961593089371192508422) (lf 3539327) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 927843790034157626) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 936823494652854280) (lf 1728707) (lf 1728707)) (lf 62129856913489)) (node (node (lf 10182981046451145187332) (lf 15033720928) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1126002723126591642) (lf 8265069198701746569292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 8707800028486463782924) (lf 614427) (lf 614427)) (lf 16846315707))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 9371783742546483036184) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107668906121) (lf 122606956314666) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 828755793683021866) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 954863187164561438) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 134154579509296) (lf 62127843434569) (lf 62127843434569)) (lf 16846250155)) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187379) (lf 1144027567264612430) (lf 16443187379) (lf 16443187379)) (node (lf 974937) (lf 7674485122781442850828) (lf 974937) (lf 974937)) (lf 141303419347177)) (node (node (lf 10671562903) (lf 864770297587531792) (lf 10671562903) (lf 10671562903)) (node (lf 4362592313) (lf 131956428636256) (lf 4362592313) (lf 4362592313)) (node (lf 2056347) (lf 87970862841876) (lf 2056347) (lf 2056347)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726666786) (lf 123155503644696) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547845) (lf 114354578505776) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3195245) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 123155906297886) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901350691461164236816) (lf 1062972121565462608) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1080994218402152652)) (node (node (lf 79724190736521) (lf 13087522846) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986675685277846) (lf 116560715481146) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023635) (lf 6789140486433576091660) (lf 2023635) (lf 2023635)) (lf 2007157)) (node (node (lf 10330573028832560971784) (lf 94567664025616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 90170691403812) (lf 1040479) (lf 1040479)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 1499303) (lf 1144008871808172060) (lf 1499303) (lf 1499303)) (node (lf 130306155323533) (lf 1044957720237375526) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 140749836894264) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419471) (lf 7600959372857044434988) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579089) (lf 639585917098639368) (lf 132505178579089) (lf 132505178579089)) (lf 16175194347)) (node (node (lf 3422740499) (lf 12483584058) (lf 3422740499) (lf 3422740499)) (node (lf 12953526425) (lf 123158187999296) (lf 12953526425) (lf 12953526425)) (node (lf 8120901705) (lf 828739301008605196) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 3959676955) (lf 8265060158517142978576) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 936825693877698572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 101165807681592) (lf 123709622460577) (lf 123709622460577)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3440925) (lf 155655) (lf 155655)) (node (lf 999887088878010510) (lf 86871619387416) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 57729796874249) (lf 122606285127700) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 8781415881189735350308) (lf 1925351) (lf 1925351))) (node (node (lf 10268778631) (lf 3440975) (lf 10268778631) (lf 10268778631)) (node (lf 127554490237064) (lf 1144030862041055260) (lf 127554490237064) (lf 127554490237064)) (node (lf 131405532684431) (lf 1099000916034355242) (lf 131405532684431) (lf 131405532684431)) (lf 7315742763)) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550856883) (lf 1144016572148334650) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 7674674271766769500168) (lf 64327135043605) (lf 64327135043605)) (lf 62129722499121)) (node (node (lf 10268876933) (lf 983075) (lf 10268876933) (lf 10268876933)) (node (lf 3959791645) (lf 123158993305676) (lf 3959791645) (lf 3959791645)) (node (lf 1810643) (lf 9003074034455920082956) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 105563317338136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560262138234951729288) (lf 116011631378500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1044928579018031146) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3440993) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 1004410480989077554) (lf 62127843434513) (lf 62127843434513)) (lf 62129722466349)) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416491669) (lf 1144030865799495764) (lf 12416491669) (lf 12416491669)) (node (lf 679959) (lf 666609713886167052) (lf 679959) (lf 679959)) (lf 1153054011731837160)) (node (node (lf 12282159251) (lf 79172890492944) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669808) (lf 17046683768) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 765693303735009300) (lf 6510321741) (lf 6510321741)) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3178813) (lf 10000375941) (lf 10000375941)) (node (lf 1417381) (lf 139648178307096) (lf 1417381) (lf 1417381)) (node (lf 44535388872717) (lf 122606552858660) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 1062957271447273520) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559941) (lf 3162479) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315234829) (lf 837769597792239660) (lf 7315234829) (lf 7315234829)) (node (lf 114912858316945) (lf 1099005867393450088) (lf 114912858316945) (lf 114912858316945)) (lf 1067481769849749676)) (node (node (lf 114908697059465) (lf 11544059948) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 1153011673955860492) (lf 1826967) (lf 1826967)) (lf 1675403390463279188)) (node (node (lf 119307817394313) (lf 1008906381753581584) (lf 119307817394313) (lf 119307817394313)) (node (lf 46734143692805) (lf 1004380791624548364) (lf 46734143692805) (lf 46734143692805)) (node (lf 2089183) (lf 140748495519780) (lf 2089183) (lf 2089183)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 12214796316) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132676) (lf 122606955397162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642343) (lf 1044949469739221054) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130853293572238) (lf 8265069181109560524844) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353681) (lf 882793497022201864) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735759)) (node (node (lf 12013723795) (lf 1144016568389754938) (lf 12013723795) (lf 12013723795)) (node (lf 4228341811) (lf 7600977402648716738632) (lf 4228341811) (lf 4228341811)) (node (lf 14564368585) (lf 1044912086343614476) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 12550627475) (lf 116557896908816) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 1099000914021089292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 1071957877122252856) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 8264916047727113371672) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485861384) (lf 116008409235476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 1044925280483147812) (lf 1990891) (lf 1990891))) (node (node (lf 9731907717) (lf 3375445) (lf 9731907717) (lf 9731907717)) (node (lf 10994736881380184383522) (lf 983068) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092566125265038) (lf 116011630624816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7181262891)) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308986035) (lf 1008911881861857344) (lf 16308986035) (lf 16308986035)) (node (lf 134705007206549) (lf 7674728314962298044424) (lf 134705007206549) (lf 134705007206549)) (lf 13577312605488242360368)) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 139651802185806) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 7674584203072756809742) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 129757338665068) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 140748897255466) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 3020251173) (lf 7527136360068471586846) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 122608700391486) (lf 62128917192781) (lf 62128917192781)) (lf 13429734148748914294828)) (node (node (lf 26939175837705) (lf 1597468) (lf 26939175837705) (lf 26939175837705)) (node (lf 101167016476820) (lf 17047142526) (lf 101167016476820) (lf 101167016476820)) (node (lf 974871) (lf 87970325856268) (lf 974871) (lf 974871)) (lf 1153054011597586640)) (node (node (lf 6715326495144419672198) (lf 819742003263946768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140750441873568) (lf 1004384089891045384) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241755165) (lf 140747420860436) (lf 6241755165) (lf 6241755165)) (lf 1157564758318907584))) (node (node (node (lf 13221666949) (lf 3162431) (lf 13221666949) (lf 13221666949)) (node (lf 1876133) (lf 100067101212700) (lf 1876133) (lf 1876133)) (node (lf 100344827939109294114947084) (lf 1062972118612672548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 1062977062656868400) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 100067101835308) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 140753462091886) (lf 132506252353743) (lf 132506252353743)) (lf 69826572574799)) (node (node (lf 114909770817677) (lf 102266795745338) (lf 114909770817677) (lf 114909770817677)) (node (lf 1405189058732695576) (lf 109964048269376) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9076798002143725928598) (lf 6789167508031340363788) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134706416615636)) (node (node (lf 7969822186296669536392) (lf 9371783738148436525072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 1004392886252634124) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1062942981286101034) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 900825483422728220) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 116009885745194) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860044872) (lf 1153052362329145452) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446957) (lf 116559775957036) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 738665108900970504) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17114718439)) (node (node (lf 15944596496403) (lf 918844288233209928) (lf 15944596496403) (lf 15944596496403)) (node (lf 8254873643) (lf 8855365006862502707272) (lf 8254873643) (lf 8254873643)) (node (lf 14564270233) (lf 140746883989516) (lf 14564270233) (lf 14564270233)) (lf 13872496542763149099064)) (node (node (lf 6241361941) (lf 9664659472) (lf 6241361941) (lf 6241361941)) (node (lf 15503794375) (lf 950352989393338382) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 127554087092286) (lf 843877) (lf 843877)) (lf 3424531)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 954863186761908248) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455598217) (lf 1044957719029415956) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 140748494602276) (lf 1597603) (lf 1597603))) (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 15772000427) (lf 9371720695450234617886) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 127558314950704) (lf 53331750412365) (lf 53331750412365)) (lf 15906726059)) (node (node (lf 13892706443) (lf 918841536568459288) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 13423263816) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 9002947931467330224136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107217)) (node (node (lf 1677910023) (lf 711647907975233552) (lf 1677910023) (lf 1677910023)) (node (lf 1432179870104240158) (lf 131955623329876) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056403) (lf 140747018321934) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334))) (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 954846691940007960) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 17181179987) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 9003074050948594499626) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 113260301500446) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 130856849883198) (lf 53331750363153) (lf 53331750363153)) (lf 132507057823949)) (node (node (lf 10035389073414974177288) (lf 900827138461597726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152767963284) (lf 9371846811632964010042) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777863) (lf 1098966279404814348) (lf 1777863) (lf 1777863)) (lf 16846332147)) (node (node (lf 10330428896601853558792) (lf 6862963493724590800912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 122604673695752) (lf 1597507) (lf 1597507)) (node (lf 123160135106764) (lf 8781587009179482718228) (lf 123160135106764) (lf 123160135106764)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 161630826807302) (lf 954857684640038940) (lf 161630826807302) (lf 161630826807302)) (node (lf 130305886871693) (lf 950352991003951142) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 140753326932016) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 3228021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129753983303820) (lf 8264979109117012951084) (lf 129753983303820) (lf 129753983303820)) (node (lf 132505178579145) (lf 630578717843881992) (lf 132505178579145) (lf 132505178579145)) (lf 13503521126143666995278)) (node (node (lf 936836693155233932) (lf 1491011) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526455) (lf 7822347334334842257472) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 8707628891700623392780) (lf 5973385241) (lf 5973385241)) (lf 17114783987)) (node (node (lf 2080612379) (lf 7527172381168909221904) (lf 2080612379) (lf 2080612379)) (node (lf 117111478853765) (lf 116007872364556) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890961569) (lf 107762877497392) (lf 123709890961569) (lf 123709890961569)) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3375437) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 13422362652) (lf 15637880999) (lf 15637880999)) (node (lf 100949364644900102929465414) (lf 950373881993625642) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15638257865)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (node (lf 1369155863667154988) (lf 11543707692) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 696403) (lf 7674593206973476683784) (lf 696403) (lf 696403)) (lf 1974385)) (node (node (lf 46731190542357) (lf 13826023502) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 123158724870216) (lf 102816283967642) (lf 102816283967642)) (node (lf 680011) (lf 7674728317161321299980) (lf 680011) (lf 680011)) (lf 8255266875)) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503777927) (lf 122605076463630) (lf 15503777927) (lf 15503777927)) (node (lf 942183) (lf 140750643003460) (lf 942183) (lf 942183)) (lf 3293461))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 1143997876691763224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874309) (lf 1071979316391034894) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 7674611236765148987428) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3539277) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880969) (lf 13825064988) (lf 15637880969) (lf 15637880969)) (node (lf 131405666967695) (lf 1071972721200316458) (lf 131405666967695) (lf 131405666967695)) (lf 1080992019110461640)) (node (node (lf 87420906365067) (lf 1597475) (lf 87420906365067) (lf 87420906365067)) (node (lf 1378133375235407890) (lf 1008908583326974010) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1990867) (lf 1062924286098276360) (lf 1990867) (lf 1990867)) (lf 62129856913457)) (node (node (lf 10268876947) (lf 15033983072) (lf 10268876947) (lf 10268876947)) (node (lf 1126002723126591642) (lf 8855365009061525962828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1153035863212032012) (lf 1007643) (lf 1007643)) (lf 16846250171))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 7527136356769936703512) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 14966587440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 93462649503786) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 1008906382693105694) (lf 15771984011) (lf 15771984011)) (node (lf 44535523123217) (lf 134155384815664) (lf 44535523123217) (lf 44535523123217)) (lf 15772246187)) (node (node (lf 1187857) (lf 107212987154460) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 1008922876978135124) (lf 12013838485) (lf 12013838485)) (node (lf 729111) (lf 720657313635139596) (lf 729111) (lf 729111)) (lf 132507057856721)) (node (node (lf 10268893319) (lf 900799095143366672) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 15033368672) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956932425629850) (lf 882793497827508244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358904033))) (node (node (node (lf 10000343173) (lf 3227961) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 9371954879332323426328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 129749620342832) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 131951999451166) (lf 3020201997) (lf 3020201997)) (node (lf 114912858317001) (lf 1071979320820219984) (lf 114912858317001) (lf 114912858317001)) (lf 1080994218402152620)) (node (node (lf 88520417992845) (lf 100067102187564) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076626847213796245654) (lf 1008908579166224442) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 8560027917512914272268) (lf 1728663) (lf 1728663)) (lf 66528306159701)) (node (node (lf 88520954929289) (lf 9371720687753653223440) (lf 88520954929289) (lf 88520954929289)) (node (lf 1663171) (lf 1062972116733624328) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 882795697656070180) (lf 778271) (lf 778271)) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 1368199) (lf 102266795671580) (lf 1368199) (lf 1368199)) (node (lf 130306960629957) (lf 1062972118746890278) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 1153035866164822072) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040386703) (lf 8265042159511796252716) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353737) (lf 7674485120582419595272) (lf 132506252353737) (lf 132506252353737)) (lf 140203907735783)) (node (node (lf 82814444134824463330082835) (lf 12482797626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515673) (lf 131954281152576) (lf 1515673) (lf 1515673)) (node (lf 5973286937) (lf 76969975087116) (lf 5973286937) (lf 5973286937)) (lf 1144050111280365750)) (node (node (lf 10671579283) (lf 8855355968876922372112) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 1044957718492545036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441441) (lf 882806692772347960) (lf 141302345441441) (lf 141302345441441)) (lf 3162383)))) (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 999886538786652302) (lf 819749700382326808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527527676485877828) (lf 1004392886789505044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 1153014974101405732) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3457359) (lf 110511187370119) (lf 110511187370119)) (node (lf 127555698213000) (lf 123153356161052) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125297862) (lf 140751649718314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449960523)) (node (node (lf 9731956871) (lf 900827137522073616) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 918839889314283584) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 882780298319216648) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129454063665)) (node (node (lf 117108257235077) (lf 1335416) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362444829) (lf 8855392031758801862734) (lf 4362444829) (lf 4362444829)) (node (lf 1810635) (lf 1153051256375050252) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 1008911880453030032) (lf 109961363914776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262142083443769480) (lf 122608701145156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 1062942977795948586) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 102265185058846) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 122607895035960) (lf 53331750395977) (lf 53331750395977)) (lf 13429734148749317144620)) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443187365) (lf 15033876576) (lf 16443187365) (lf 16443187365)) (node (lf 778263) (lf 8707529812508821061644) (lf 778263) (lf 778263)) (lf 1085498367919587536)) (node (node (lf 10671546503) (lf 9663905808) (lf 10671546503) (lf 10671546503)) (node (lf 141300197695649) (lf 116009886015530) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321693) (lf 828743699055116308) (lf 6510321693) (lf 6510321693)) (lf 141304291786976))) (node (node (node (lf 11074117765) (lf 3195197) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 100066161573916) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 1004417077119418404) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986815079) (lf 140750642249776) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 927841590339813420) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1071986468652433516) (lf 123709085573321) (lf 123709085573321)) (lf 1080994217999302828)) (node (node (lf 114909770817679) (lf 11543273516) (lf 114909770817679) (lf 114909770817679)) (node (lf 66524816023577) (lf 12483231802) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 8707610877302113878028) (lf 2023623) (lf 2023623)) (lf 1675405039932047444)) (node (node (lf 6789122479188201341064) (lf 12214992912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 1004384090159480844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 91270203031590) (lf 1826975) (lf 1826975)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 1490972) (lf 15503515783) (lf 15503515783)) (node (lf 8117504253868195217548) (lf 950357389318963242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 140751447654462) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15973302414) (lf 113261241024556) (lf 15973302414) (lf 15973302414)) (node (lf 8855446076609906966728) (lf 936836692550746120) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114734831)) (node (node (lf 12013756563) (lf 1144021520219095098) (lf 12013756563) (lf 12013756563)) (node (lf 4228341803) (lf 8265060189303468556360) (lf 4228341803) (lf 4228341803)) (node (lf 14564368537) (lf 1062926485121531916) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466164312)) (node (node (lf 12550627467) (lf 8855446040869469945872) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 140752454778892) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 140749837697080) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 94568200896536) (lf 106113677910161) (lf 106113677910161)) (node (lf 110514274869385) (lf 122605479002132) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 1062939679261065252) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 3391829) (lf 10268778629) (lf 10268778629)) (node (lf 10994736873683535806474) (lf 17046683676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 122608700391472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040960235)) (node (node (lf 13892722831) (lf 107212584484888) (lf 13892722831) (lf 13892722831)) (node (lf 16308920467) (lf 12886392896) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 684626310076760080) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1008922872817385556) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 882783596853985294) (lf 2056415) (lf 2056415)) (lf 141304358985975))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 9371873814539030609944) (lf 417827) (lf 417827)) (node (lf 5302214667) (lf 130856850292846) (lf 5302214667) (lf 5302214667)) (node (lf 15906709733) (lf 7674674290458467172394) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 3020251149) (lf 105563719991326) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395921) (lf 122609505796158) (lf 53331750395921) (lf 53331750395921)) (lf 132507057873101)) (node (node (lf 44531361882121) (lf 139651063988252) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152768077988) (lf 105565599039546) (lf 134152768077988) (lf 134152768077988)) (node (lf 103367511432038938879508502) (lf 882793497290637324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7852679219)) (node (node (lf 1253401) (lf 711647914015047696) (lf 1253401) (lf 1253401)) (node (lf 17181450400) (lf 1004392885984198664) (lf 17181450400) (lf 17181450400)) (node (lf 15101305045) (lf 140747420975124) (lf 15101305045) (lf 15101305045)) (lf 1157564758318907584))) (node (node (node (lf 13221798021) (lf 3211583) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 837764092583575580) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114897932) (lf 1071979317867429924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927719) (lf 140753058463792) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 12215222316) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573265) (lf 5239505895649074839560) (lf 123709085573265) (lf 123709085573265)) (lf 69826438324303)) (node (node (lf 114909770817673) (lf 107215270101056) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953526455) (lf 7600977398250670227520) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 765688906628022284) (lf 6510288981) (lf 6510288981)) (lf 2023543)) (node (node (lf 7969822190145161576584) (lf 7379562399781945344016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125907840344261) (lf 1004393985764278284) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 140748898172970) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 12885426204) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 122606955511850) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13282196226605860028488)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672337) (lf 123156845821996) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906933904) (lf 7231862342004387381256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16040911055)) (node (node (lf 46730922074131) (lf 954873085252239432) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124557991190806554) (lf 113263120072776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 8707664920497642422284) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 10478164980977407000588) (lf 1143993478646005776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 1004396184921784334) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 134151156957246) (lf 876645) (lf 876645)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 12215058456) (lf 123705863905425) (lf 123705863905425)) (node (lf 119310502109321) (lf 1062972117538930708) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 1153051257985663012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 837769596852715550) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 129756532932656) (lf 62127843434573) (lf 62127843434573)) (lf 16846282987)) (node (node (lf 10671480967) (lf 954870333587488792) (lf 10671480967) (lf 10671480967)) (node (lf 8929061901273685835922) (lf 13691699276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 1153035862943596552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419363561)) (node (node (lf 2080563219) (lf 774698303697944592) (lf 2080563219) (lf 2080563219)) (node (lf 1432213955031851066) (lf 9372026969911710318676) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1728667) (lf 8560226076996030562318) (lf 1728667) (lf 1728667)) (lf 1153061709118619870))) (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 17181597856) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 1062947375842476080) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 8855392005370522796062) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843385361) (lf 17181696062) (lf 62127843385361) (lf 62127843385361)) (lf 132507057823917)) (node (node (lf 10035389090457605750796) (lf 918841536971112478) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107957927) (lf 112162668904506) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 140748226920460) (lf 2023641) (lf 2023641)) (lf 16443662515)) (node (node (lf 10330573011789929414664) (lf 7379472327789397770256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 122604673810440) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1153052356423565332) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 161635054706722) (lf 1008900880973791260) (lf 161635054706722) (lf 161635054706722)) (node (lf 130306155323589) (lf 1004396186532397094) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257831) (lf 140753461166128) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983254668) (lf 102266124582956) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912724066449) (lf 7674476113383164837896) (lf 114912724066449) (lf 114912724066449)) (lf 13503584177088541573198)) (node (node (lf 936836693155233928) (lf 1597622) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115288719513) (lf 113262583201856) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 9002776796880513089548) (lf 6510288969) (lf 6510288969)) (lf 16577880247)) (node (node (lf 1946378251) (lf 8265042144118633463824) (lf 1946378251) (lf 1946378251)) (node (lf 125908377247941) (lf 122604942131212) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474257) (lf 129753110380592) (lf 141302345474257) (lf 141302345474257)) (lf 3195149))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 1144024264971190300) (lf 15637733513) (lf 15637733513)) (node (lf 100948774286038799349235726) (lf 1004417077522071594) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132506789388489)) (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369155862660481040) (lf 139649520484396) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 942163) (lf 765686706665242632) (lf 942163) (lf 942163)) (lf 62129856946281)) (node (node (lf 46731190509573) (lf 1080980469741125716) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451504287914) (lf 131954818023496) (lf 137451504287914) (lf 137451504287914)) (node (lf 1007699) (lf 8707745985290935238668) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 864774695634042904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 936826793389326350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 1044949473497514064) (lf 942187) (lf 942187)) (lf 3375385))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 286725) (lf 286725)) (node (lf 999887088878043286) (lf 6346391613663047041048) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535120437257) (lf 140752454795278) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 8560054952304818077732) (lf 1876163) (lf 1876163))) (node (node (lf 9731907719) (lf 3359055) (lf 9731907719) (lf 9731907719)) (node (lf 101166211170440) (lf 116556286296092) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813078204559) (lf 1071979318270083114) (lf 113813078204559) (lf 113813078204559)) (lf 1925227)) (node (node (lf 9731956875) (lf 878285499884830736) (lf 9731956875) (lf 9731956875)) (node (lf 1378164162030886946) (lf 102266796179514) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 1728659) (lf 140746615554056) (lf 1728659) (lf 1728659)) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 16107462768) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362559533) (lf 116561923440716) (lf 4362559533) (lf 4362559533)) (node (lf 104576584825608356753915930) (lf 8707908114877520871436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1144052310303654074))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079192) (lf 7822284261949826400280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 10738098238) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 882798990016774186) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 129205167022219) (lf 12215107614) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 17181597744) (lf 62128917192783) (lf 62128917192783)) (lf 9224444023324234301610)) (node (node (lf 9346855575561) (lf 13087719452) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443138213) (lf 116560447340628) (lf 16443138213) (lf 16443138213)) (node (lf 680007) (lf 6051198665889813790732) (lf 680007) (lf 680007)) (lf 141303419347153)) (node (node (lf 12282175639) (lf 918813493921284112) (lf 12282175639) (lf 12282175639)) (node (lf 35738356228145) (lf 139653010145376) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810525) (lf 936836693356052500) (lf 1810525) (lf 1810525)) (lf 141304358904001))) (node (node (node (lf 11074084997) (lf 3326265) (lf 11074084997) (lf 11074084997)) (node (lf 1315106069256880132) (lf 131951596797976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 116009482977316) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 17180377136) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 10604183582) (lf 7315234853) (lf 7315234853)) (node (lf 123709085573325) (lf 1062977070374420584) (lf 123709085573325) (lf 123709085573325)) (lf 8855504637150434525356)) (node (node (lf 114908697059469) (lf 107214598930476) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675685179542) (lf 123157785346106) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827015) (lf 8707601870102859120652) (lf 1827015) (lf 1827015)) (lf 66528306045013)) (node (node (lf 88520954912905) (lf 837769595913191440) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 1071979315988381704) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1062939682751217700) (lf 1843423) (lf 1843423)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 1892519) (lf 112162400469020) (lf 1892519) (lf 1892519)) (node (lf 130305886822541) (lf 1071979318001647654) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 936856480001851454) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 11409866894) (lf 109962706092076) (lf 11409866894) (lf 11409866894)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (lf 132507192058063)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 12885884992) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 882782497342357516) (lf 8120901657) (lf 8120901657)) (lf 66528440393785)) (node (node (lf 10671579275) (lf 112159850332176) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1062965519932293132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 936849888300892216) (lf 141302345375905) (lf 141302345375905)) (lf 3375377)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 6862963498122637312024) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135164195684672269221896) (lf 950352989795991572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 828752495148138532) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3539279) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 15033171996) (lf 127555698196616) (lf 127555698196616)) (node (lf 8191291231262545068174) (lf 122607894986800) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449960491)) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 113809185431687) (lf 113809185431687)) (node (lf 16308953267) (lf 927847088569040960) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 936823494652968968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312605488510992464)) (node (node (lf 14295441557) (lf 1597560) (lf 14295441557) (lf 14295441557)) (node (lf 1423172670513840156) (lf 8855446074954330406990) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 2056413) (lf 1153002877996924942) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102))) (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 122609506451536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 1071950177184907306) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3490145) (lf 2885902347) (lf 2885902347)) (node (lf 3288703019) (lf 9371783745845017919518) (lf 3288703019) (lf 3288703019)) (node (lf 62127843418185) (lf 1004417078461595704) (lf 62127843418185) (lf 62127843418185)) (lf 110016382146554406048989228)) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443187349) (lf 16107618416) (lf 16443187349) (lf 16443187349)) (node (lf 974919) (lf 738678309214519308) (lf 974919) (lf 974919)) (lf 1153054011731837136)) (node (node (lf 12282224791) (lf 1143993478645252112) (lf 12282224791) (lf 12282224791)) (node (lf 12953518240) (lf 1004379691844468744) (lf 12953518240) (lf 12953518240)) (node (lf 6241820749) (lf 936830091722620948) (lf 6241820749) (lf 6241820749)) (lf 141304291786944))) (node (node (node (lf 13221601413) (lf 3244349) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 954849988058529820) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 1044957720103157796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274567) (lf 1062963868517138480) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 1008906383632629804) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 1099008066416705644) (lf 132505178595529) (lf 132505178595529)) (lf 1957999)) (node (node (lf 88520417976457) (lf 13087637548) (lf 88520417976457) (lf 88520417976457)) (node (lf 171528109367320) (lf 139650460008506) (lf 171528109367320) (lf 171528109367320)) (node (lf 1630359) (lf 765688905688498188) (lf 1630359) (lf 1630359)) (lf 16443662549)) (node (node (lf 7969714099905612644488) (lf 1144014370574942224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115941660810297348) (lf 122606285062156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 93469226172458) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 139650191573020) (lf 12282290311) (lf 12282290311)) (node (lf 8707800064226900869260) (lf 950360687853895722) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282196226605860044900) (lf 1153051260938453072) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15973269646) (lf 9371873825534146887724) (lf 15973269646) (lf 15973269646)) (node (lf 8265082710607389065360) (lf 140748226887688) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16175194319)) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254906427) (lf 8855355999663247949896) (lf 8254906427) (lf 8254906427)) (node (lf 15101272265) (lf 1071933684510490636) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466033208)) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 122606285078542) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005126304) (lf 107762877497406) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 9371720692151699734552) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147913) (lf 122605479116820) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 1071946878650023972) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550774955) (lf 819749700784979998) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 114354779979824) (lf 1712209) (lf 1712209)) (lf 16846266603)) (node (node (lf 10671480971) (lf 878288798956634136) (lf 10671480971) (lf 10671480971)) (node (lf 102816619585683) (lf 1144019870683217984) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406084) (lf 8707800026287440527368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107241)) (node (node (lf 1677910035) (lf 83572547584016) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956063) (lf 123159530176596) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 936826793187737614) (lf 1826971) (lf 1826971)) (lf 141304358985967))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 8265096191712208519192) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 134154579869812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443580645) (lf 8707691958588081111082) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 7315234859) (lf 109961766567966) (lf 7315234859) (lf 7315234859)) (node (lf 62127843418129) (lf 127558314950718) (lf 62127843418129) (lf 62127843418129)) (lf 132507057873069)) (node (node (lf 44533509398541) (lf 100066498166814) (lf 44533509398541) (lf 44533509398541)) (node (lf 134152768077972) (lf 7822320309438543102010) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777875) (lf 936836692819181580) (lf 1777875) (lf 1777875)) (lf 7986896947)) (node (node (lf 31337759301641) (lf 86871082516496) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441873568) (lf 950352988990685192) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101305037) (lf 7674728321559367811092) (lf 15101305037) (lf 15101305037)) (lf 141303352131776))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 900814488306286620) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323595) (lf 140751649669156) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 1071986461069115440) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 1144014372453990444) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595473) (lf 720652915320127496) (lf 132505178595473) (lf 132505178595473)) (lf 69826438291535)) (node (node (lf 720655664502898824) (lf 1490979) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515703) (lf 918839885153534016) (lf 1515703) (lf 1515703)) (node (lf 5973385289) (lf 7231889365801174908940) (lf 5973385289) (lf 5973385289)) (lf 8523817079)) (node (node (lf 7969822190145161560200) (lf 7527136352371890192400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 112713432342661) (lf 950352989259120652) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 101165807632432) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681))) (node (node (node (lf 40133852209157) (lf 3457353) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637733541) (lf 918844280247222300) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 950367284923760682) (lf 1695823) (lf 1695823)) (lf 132506789404873)) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 9371954890327439704108) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 7674584199774221926408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114718415)) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816351084699) (lf 116561655005256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 8707691942095406694412) (lf 1007709) (lf 1007709)) (lf 8523833451)) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 122605076348942) (lf 15503843527) (lf 15503843527)) (node (lf 942181) (lf 17181179966) (lf 942181) (lf 942181)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 8264979098121896673304) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 122606553661476) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 140748628820006) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3424599) (lf 13490069641) (lf 13490069641)) (node (lf 129205167038635) (lf 864791194616987678) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523155985) (lf 129757338239024) (lf 44535523155985) (lf 44535523155985)) (lf 16040943819)) (node (node (lf 13892706439) (lf 10939990040) (lf 13892706439) (lf 13892706439)) (node (lf 12416606373) (lf 954876382914707534) (lf 12416606373) (lf 12416606373)) (node (lf 9003002017000365523092) (lf 720654015100207116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192074449)) (node (node (lf 2080563207) (lf 100065222033424) (lf 2080563207) (lf 2080563207)) (node (lf 1432213955031851038) (lf 14228062292) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 2056395) (lf 738678309751390228) (lf 2056395) (lf 2056395)) (lf 1153061709118554334))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 17181696160) (lf 15772278987) (lf 15772278987)) (node (lf 15906676933) (lf 936849882931986480) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 3288702989) (lf 116558836432926) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192721) (lf 1062972120760156228) (lf 62128917192721) (lf 62128917192721)) (lf 132507057627309)) (node (node (lf 10035389090457605750792) (lf 954870333990141982) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 828762948696850582) (lf 8265069188806141919290) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777815) (lf 6272631652368769122316) (lf 1777815) (lf 1777815)) (lf 16846315699)) (node (node (lf 10330573028832560988180) (lf 7600833256674315042832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 581699) (lf 950373879711924232) (lf 581699) (lf 581699)) (node (lf 794719) (lf 90170691289124) (lf 794719) (lf 794719)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 1324114368157466630) (lf 94566053412892) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724033677) (lf 122606686961702) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 140753863868464) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 11476983951) (lf 9371783753541599313964) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353741) (lf 1152998479547695112) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735787)) (node (node (lf 936836693155217544) (lf 139651064447102) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12416639129) (lf 954868682172563520) (lf 12416639129) (lf 12416639129)) (node (lf 8120967257) (lf 1153014972490792972) (lf 8120967257) (lf 8120967257)) (lf 17114783975)) (node (node (lf 3959660571) (lf 8855337954478412857360) (lf 3959660571) (lf 3959660571)) (node (lf 117111747289221) (lf 122604942245900) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474209) (lf 134151156957232) (lf 141302345474209) (lf 141302345474209)) (lf 3244301))) (node (node (node (lf 9740205143286557491204) (lf 3440973) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 1008918473160097820) (lf 12416491657) (lf 12416491657)) (node (lf 100949364644900102929465358) (lf 1044951123436044330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175145189)) (node (node (lf 43432789794827) (lf 3473791) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369155863667154960) (lf 864793395250855994) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 679955) (lf 7674611221371986198536) (lf 679955) (lf 679955)) (lf 62129856946257)) (node (node (lf 10182728842672787832836) (lf 1080980471888609364) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 137451504287898) (lf 13422755912) (lf 137451504287898) (lf 137451504287898)) (node (lf 679963) (lf 1153029266142167052) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 954846689523630104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 1004417075643023374) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 1098992669026058320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p28778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x902415c635051511d640f88e3109e11d23ddc2970d891a1e416882705260a442fc800904bd11d61b48d0f074a0e42139c22f055a0a4206cc00719ee00f415482d11a1e0aac66e81f1074a036417d84450df61b0a07dc22f048102a60298eb6800f340c00380fb19fe08cc23a827304ee342c68a86870752343c1b680a9105a1eec41982fb05f21c143848d191a2e0b4c66e81290d170b94672468781f633fc41e868b1a2e19043478d190d0e20ac36247cf8f9e2382425c70905f520f668780fb19fe0db41298d0308ea09cc68583a904ee345407d8cff0466001c149882d0f7620cc17d86fb0e0a1c2468c8d170f7f1a54362465f83da07ac01544758cbe0c7c67d865f0502345432880fb19fe08cc6848475105e1efc414825c88eb33ec32f82811a2a194407d8cff000e0dc41198293052217f4004800d04be11d4184465f81f633ec67f8233000e212c68e8d0904ba20a43df882f107a0dc432f85fd0525347642580fb19f633fc1198d0f04ba20a43df882f1a3a0db40544d1d81f633fc1198cfb1096342c687825d10521efc41788270f7622ec146863b000e0c9c1b68d1b05263c042fa86871a3a345a42ac00905291f7647987dc9097342c2fc80fb19fe3c1468183a901f633fc119800705261f1e41687bb10960e423dcc7b9001d03ee68180fb1a160ea442a87bb104e1f1c77acf1519f51f1e3e3824b000e3c4c13b8d151dea340a789c26315a13bd617087051a311f1e42a87bb104e092c0038d030f8e02dc05e8cdd02b233940948f1519f63b7e13189b88f8f21543dd88271dbe094c128824b000e08dc1548f1519f609941318267128e00ac30e83110f8d3b7e34d86a11a321cb413b8cfb0462195412e4855800e340c41988550df60bea42ac83310aa001c68180b7017a33746728bbf82520be242ac8411066094412580071a060bec17c8e7d024a0b8c0758ce502523372420c25304961a6c36247c78c321e0c01587c583d60dfa32fc231060d03ee07d831f0cbd1ef63de800e8cbf34241b58d0e81f703ec18f8d0881f703ec1398cfb04620c1c77d873519ce0cc468d40fb84e633ec1408d150ca220f43df88290ff5001e681865f0556340c11b82bf055e0b0466e8cff1a2e02dc34d82a906d23c446898007077a2efc68d8331065a0c9c6738d0b1a120ea411a81611dbe33ec13b82df05c234546878ce51a321c14182883b107a21043dd87bf0f8e20cc42a87c505fe0e6c07c80fb001d3b7e11a8305107a1efc4148f14977f0aac68182c11a2e0abc67f869b046e0afc66e80b705520da47888d130c5e2efc685827305020c7c1958cfb0852342467382311dea1cd40b0830910761eec46c874a977f2efc05b869b046e0aa41b4804d17823b7c3dd882710763c4c684837906ee0c4478a8cfb04ca00ac1e285a508d21b2a78ac23104ba096c32a80611a320b8c6724f13846a1cd41834edf9a060ea405b869b009a20cc075812505fe1bec3624007800a001c01f8ce706620c941958d1b1a12342c3178735061220ec3dd88bb1a3b1b1468e86fb0e321c8c68c8d150ed63b7a788c04d08ce03ca787c3c107d7119c1f54f0d88ca11642d248df91e220ea460c59f08e11f2e3a581810f96237a45ac6890c961ab42ff88c111e222d2038c0710aa53c2e1e083ea90d721ac46688dc9e131ab417d88c31e0f23cc41a4f0586da343a464c7cf11913c0e478882690571c6468e47c38f8620aa45cc5ff0f9e22e232fc6410582345a245c3c300e2122c32f83fc9e031a2c1494eff8d863bf634b86990b4902a615580a91a050ac641388f1106502a6054829319ba1a2c1698d16815302a415882909df705841824ef98782015432383e69def184c3624ef58a12142c6898ef38782015432383e88ff708c412e47cb8f961fea778c8f110593bbe34d86c688eb20a4479883c88df11d42c6846e9ddb10f42384eeb8ae610b23f1c8a50fc521a647188689dd307c406c4ee7918a3b96471881e9dc718b401e82489dc31a9406182a89dbf192c33746cd8b6a15a42f546c98d92180c3664edd91f2203a76dc6570d09399673283a31cd93b6602e865104bd3b5e06185a49dab1cf431b87529da702fc2d24ed18eae1dc442fc3ab11d223ac42f4ecf8b8e17942f1879b0b3e1232766c8ed1d97235443b4ec98b8e15bc27385ea9d8f171c28085690aa53b162e384c70872123a761c5c91d353b0664a8c930aa53afe34f86f89d7b0e0c75dc7850f06187275cce87041a10be0f3802a885310bc29d84289d6f0f0428a864307d51a7e34f869d0b493ad62b981d29d6715cc0ea4eb1915219d647a88948ce719d42f986729d5f16c428781f51d5b225c475880a9d5716b40fa85d31d53202447a88a89d4f10cc2284ea588821252751c365031e074a296c5330a5a1e32750c5c907e210e4262848e9d3f0a5c1c04e9d8b8e133474dc3f109253a661f885c7099a123a74bc7810f3d3a562e384d90b6e17a2749c43908d53a4617183809d1f0704746c80f11f21ff2745c5c503c61de40fe8e898f1a0df640b88b11201075e35285a4839b075c29f81cc86f70df42d1837a9d0f06a40f2820c849f093c34082889d0b18dc3424e8383d2081a740c36503a539fe2df85550b52175273ecd191a2e1c046814e7b816a02e42d24e7984660db41494e77845e091273ac04b01d9) (q (ReplayFast.packedGroup 6 0x33962d8817b033233927b9c7a707653a2674481fa9ee3069c2b681d09edf163c2c8837e9a171734685481f83f6207c1d54f078b2216247834f6d813a3aca048c5c70f563d52042c091010a00aa7b5c6f11ec93da6059802a9ecf0fbc44ec8f9113a14d27b2c75b0ebe18727b1c5c709ca15bc2f4486190c621827b0c8ff111b23544464f5f80f207027aec17b037d3d6e0678d3c9eb30d8c1dc4f578abe16b42ea4f5589d617ba748ce911e613d4e2e681e90222082228dc18f0a353d462b1866d0ee1345675d8d148ba3157425c85d09e9f14142d24d1586fe0e0418c8d149e9b135c2494f4b8a5e10427a4c5b709be17a27a3c07903793d162e68f15074e07940154f438aba12ec2e94d038b5a340a7a0c11104593c6e2808f1a9e7f340c0cc88b303f6206643188189e7b16dc27085ea9e7716b42b08d03037e22ac400c8eb10011b3636688f691b7238c46d4f398b9a3a0a79bc5cd0cc53c662e582070b461e72407cf19101d3cd63bf877d0c393cce282877d0e813cc62e587810f453cbe28085b90a353cb6280851a8a2f0f4c28b4f2b8c6a1b12794cde307523762793c5010a2d22be45888ae9e4b20243ff4e8d9d1a06fa791c5cb0dda1e82790c6f10de6187278fc2e106f53c76185837a8dcb0c2c1bf46df8dbe1b9430e483b8b8620ea78cc8f9114d3c562e68f07835e081a41dc5d5114e23e440788f710753bd60f38105040933962ad84fb19c93ac64538e7d91f223da68cc30b0685345e09381f49a2b0a8c30e4d0b835e3a0a684c2710691340e2b085d499ff0fc42164cfb8b8a0e4c0f181fa99af033c03c8cd6912b2254439c8f510e5225e475889699ef13ec2aa851119cf3ac473f4ce58a2206fc42ac89511ea1ffa41dc1fb0a661e32417c1a703a1205e4588816901323d4404482d915e22c4477481f901e1b3647c885a8ccb069c3b083428cc7068c74145fd8b8e1b321d3c1e7040d09160208244855b16e41e9851884e70d342b381c084bb1994331855284831e0406cc7610f39001e0038cf71a060ae406c4163809603ca06cc2ad1a06343c06c8d09000e33dc117825d19f6058c68a82411036207447888f3105a20ec41a83a7061200341398cff05c2346438283a505f50e9e681800719ee058c68a8241103e238c462881b11e220ec416825d19f60ab406c8d09045e17f41498cff05c234643828efb19ce097467d83a7024a0ab4681800719ee08bc1498cff05be33940948cdd009602dc07580ed05a2111468b87378c5a1aba0b1c25d19f6058c13d8d0a82c7343c68183a50cd20ab406c8d09000e33dc11782411036207447888f31076210c1838efb060a0d3c1a887370e6a058c2b3876d037a209e477880591622012343c0b701d50e9e6818d0f074a0e9c4178836874f0be468142ad9a1e03641b58d0881b3036467d82ad04bb090440d88f1105a209c0038cf7045e3c5412e825b19fe17e442a40d981b2343a156cd03000e0ae467b40d981b2342c68183a70d0e001c67b823d045e0ab467f82df05c2339477a8cdd11ba345c73e862d057a0bec3dd82429deb001c67b8ef51a05237634d80b705a20aa2156cd03000e33dc1568241103623c44168f0705ca2372783cd03000e33dc1568d1d1a313bd615d81290482346e17c87bb9e0e2072343c00719ee340c3438cff0572090440d88f1104e3bd43438cff05c2001c67b8d030d0e33fc15c8241103a23cc41a80d91a16343c1d382fb0df6346473e87050d36345431a87ba8d17195478c46879a060da40038cf7045e0ab468d8241103623c44168687052233ec056868a9a37340c0038cf7055a0da41178d190d1e0a4c418882f91c6207c12040f581821692078c0f1002603d21a9c193036a0d4a1f5c68f1e3909060038cf7045e090212fc061045e0fac12f85f30bf2090c78b8f1c87d708bc413882911e223cc40d882f048617d478e4241848611d4120862d1a360fac68b4ecf8a7614f47674851919a214278ec0ad05293c6e2da851a9e3308bc12e43d1877a11341e84f179de2206a436c8a510d93c4e0798f0588b611a42d24f0187e610b275bc6590c39213e37e884e916b1bf445a48e187ea00aa41ec3bd0a160f3a124c22f055a02b4148883111c6207c12440d99a06036441e8d0301b2001c67b82e11a32343c15c88e10e0a09ec68a4e79815a09ca46ecce5015a237241eccff000e33dc156883d103623c441688dd015a33941728d191a1e34763478e7891c320f41d2881d1e0e0bea46ec00719ee3c1413940d99a060364478881b107b001c67b82b908ea0c8c68d43eb8c7a001c67b802d008200f401c8d1319ce33741e0851507d511d611786310485036667d8d03047a001c67b822f104e0c841918ce71a360ae423a80d919fe3c1434340d9800e33dc1178d03057200f4120881f11c6231431880d90d421a6c47040d9800e33dc1178d03057200f4120881f11c61f7c40e88f3106a237466e81f1107a339405e82a905ba0b8c6878d19074a195417d825f0e0a002468a863501b123760038cf7045e340c15c803d0482208446688dd103e238c462881d11e620d431880b705520b4468b88e105c6343c67283a500c20be412f81250bf217ec358874b088a142c076804f1a25238668b8d191cfa213e34486ac907b029c09480d488eb001c67b822f1a060ae4673803d08ea) (ReplayFast.packedGroup 6 0x832816c045014540ae021846ca05318dc74290278c1a1d4a7f8c1ab1fe14096409888b11e5408e298876b0381408602180ef203f006c051501d8ac219b420984110a6214bc0de850b0ed9406e3bc90198eae1e32244c69f0912110a80bc43d08d940561f7847ca02701241f2501199ee028a807c53f0419403631e86c4a01710ec2d25009816603ca47ac1b111e9401e08a8490a00b06640ed81f8a0071bbc24850018b5a17540ed88a71dba07e27ffceb10ba93ff633a88a90ba9113e1e4850f089e3fee44088989ff3143c33a88a90ba522562d783c9112a143a7bfc3ef1efd3fde0d4802a9feb168424a4ff38d9e1202062c0c500553fc6186816e9fdf21643374fed8c860f9a7f5c43909193fa62c1847c9fcf06a40b74fe58a3e3be419d4eb98b6605ec7ae83c91d713f8e3e485fe9fc318e41f346fd8dfa11ea7d4c8011122159c7d48f5c9fbf21540de4fdd84c60bba7edc263068d3f6605b80f29f673df42134f579f661db27a6c8911e9a3d5c1e387430a3d3f5e131828c9f9719e41454fb38a5e10327abc66d0ee53d3643a88910cda103429787709e8b10cc23d4f43864a09dc1a24f3b84c63c46185833e9df7014c1f347bd8f7a035a771c1111f053ae642a850e9d5f098c19f445788ae1692755c63907c53a8e12982511e151ef63e087de82eb00c40ba807d0f7a1f4a745c3f1084933de02280490a3123e62da85e891eb06ac01548f38b823f2a478c1af1e8923ae2df8f3a91d30b4c78848e38b9a3ae246ac4fb1d5d23362df8eaa9197078c7d948c38b5233da45fc3991d1522de2e48f4c914b16fc7a142458c660912451c5bf1ead213e310884e87a318ac1e84235846a3bea450c22f1dc517662b68ea283fb17140fe425b8462096a184c5bf0bb10c1e11a8306860b08d41844295846a0c12119c23305290a461198290852708cc14943cd877a0f321e7c3bd079d090e117824288fb170423e451189f61442286c4fb0a19175e2df85d68f1b170c3c641f98b8a07e20ffc5c503fd1e3e2e1878e8f17170c3c547938b861e4a241c5c1090512062e0848088f7170423d447f8b8211fa123c22f048d1f0647187c08fef238c3fb47d591c61f52422c8e310891ef647987bc90cf23cc433484d91e6213240ec8f31039227e47988c29103235444047eb91aa1faa29ac8eb0a6905964758164912323ac47447f191ea1fc23e6c8f50f9921f647a887c8b0f23e42c347ef91f21fba424c8f91091216642c88be90df21644374879914a22423ecc8a50fb11fe646687f88f7323c43dc485391e2232a3f9c8f110a51f9647887e48bff22dc2ff45879142161a3f8c8a30b0d14d644f8534886f21e421b41658fe605923f7c7ef02c91f363f88164801f1f3400747c18f82003a7eac7571f171de40f18f8a9fa71944130c23104c117462df85d083f717140fd4fd18ac2174e2df85d28a2f15ac2dc85168f23170c3c84f3d8b8e3cf274dc4cf1d350e9e2e683a68123088404843eb84660faa74bc5cb1d2d3a962e48ea487c70f041f143e987820fa23a0c5050e8105be283816e8bdf171c2f745ed8b8e17b22f5c5c70bd517a62e385e88a3f140428f45198a02146228ec5010a39110e1e2844287cb0f041f24fcf816a39d21f3c3c107cd123e2e4848e8be3171c2f843fd87860ff2154c23b055112462e48490891b172424644938b92124a24ac5c909291e8e2e587a28f37172c3cd479f8b961e7a18ec23d0639082e2e6820a840b173410242078b9a081a104c5cd04111e862e587a0916315bc4584f338eb63cca46ec23b11b93b8611d8ee09d2b15bc74a4e878b9a3a1a7e6c1af041b173410643f387e6154a7e5c1f90b0611f27e4c43908e11e762e5879c9deb173477a4ca38a16328a458c5c70b6e13642f548839162220a7a4c5c71e9121ce1f78ea7081e21cc43e4fc78b961e043ce4895912a1032681c5bf1a0521de46a852f10ee1042082c105021600aa2eac5bf0ba9209e0e088270ee13f1610981d09f8716dc263846a9f8316843534f7186b2063c7b84fbf8b8a06640fd4adb89423e9a366c6cd075521d6475887490c70e2456d480d90c6203274dc6ef1d353ef63b888e511ef23e42e188f70f193eee2e586ed0f3d20fe471883e9f7316b43bc81df073220ee41d85250a463a227dbc0cf1a6d3ed60d185cd0b2204441024f558b8e085c7aa4fb38abe1de41cc883a81b3173406c4fb1818e114a74dc5cd1d353ebe072802a9d37048474d450f89f6143a7d6c5c70bda17a47d5c4eb0445207e2e2881e9f5314cc3b84fa787de10427d2c8870fcd3dee2d98f7a9f4708dc19a47c9801e22943e44fa18b5a076c79fc5c51e7d3e7e0cc81be9f3b1d541a142418b9609027cdc4fb02e214423f6c8630fd9221e47c88869f33195c37c4f97808603aa0e1c7e9027d06ee0e185250375198e2e382130cc5145e28085169f2b033c24f813c855b140415648d391aa234a7c9c30b0cc93e460d78e8383d217347418f4104193d762ad8f5c9f1f011c19d466586b2199228dc5010a353e363bc8f8b87323a262e18e889f133e1419b8f878e9e1d4430e4f85832206240154f838b9a06bc0f4820c9f0301e47bfc66d08213df62a7854d06853dee06781f49eef1d842e58f769ef310e42d24f7784821e043d18f758dda1eda1a0c18b00550cfe19f85510681))) (q (q (ReplayFast.packedGroup 6 0x4441054f19a0b617b429e853f1e3144362b784e70859416e2c8858f20b61e72885c871081d3d9e2e08f66a2131bb4395486f8b6e21ba883c56f09ce17c2882c4e10bdd440e2b784e50be13fee2d783c91ff5440615482e321ff1dfc3d150f38d0613a4214501d8eae2cca69fcd3f05720acc1628d4e9a7f34fc6a082b51c0534fe15782bf1a7d3f7e6b882b51c6128de2af8a369d1b06647468fbe9f1b014c7854a378ab2159c51b465b8cb619642a94b95947615845ca4d1785660ae47194437886e174a508c3c90a1d25362b3889110021dc429981be9293134c2f748c7852e0b5244dc29f0c3921be26f85ee90cb0fc4267842c909312fc2eb47f38abe23323e9c5ad03b60afc0fa47c981420d7c0d38eb2806b00d457946d1a1e6109202fc56f09ca1a0c212403580be00d43688af88ef71d5c0cc81db1f191b4656a8ae10bff1eac875443791ee229a0cbc4b5019e2332064c17b11d5017e02f8ae121d62b52055c34b0761017e5708a1114c200d456a8a150da2170c1d685b109f605ec57d87570ef62a6410a8af5129225344e18e7f114e22a44558e7d101219d4400850f0a2218bc3a290fd15ba077c3bc858703ea1e343c580ab0d1a111c1b580cb00be065c0cd87c10f9210dc36b85fe80bf032c44e81bd0f9a017c20080c88ef71d5c0ed81991f1a3cec56e46d195f21e9c57e4035806a2bca349c013014500d650a8ae114c200d456a821904421a4c54c8ad50442171c0ed819915f61d5c4a5894f13863e343bd8add0e860d5418590df0da20cfa3bdc19903b6156c0bd85b11fbe1444449889b1dba203468b81f88da30cd419b80510326141c0b381ab04ba0dfc358c2531d751a4e54c8ae10d2606640ed85c50ab605ec2d88afb13862bf43b0879d0f42163c3ba86cf0d622b9c25e80790cda06f43fe87ff10063b7440488d303f207d409487128d6316c427d856f1d2a17a457484cd019e2bb40fa84330b0e201a349c7a915f919ae2ab844e8193033c06483cd10de003a1cfc04d01d50c0e05e802a806b2844530803506062bca1bac12109290c0e56a8af50b6213ec57085bf1cfe229c45488ab115a39f433a889110ea20044698a151292253457d8a9902f608540d785110a1e270c3a2874706c212fc80e87d315ba077c46680cb019e03241e6886510da3bc43f9830315fa1d5c3bc878b0b0e1a3436885fe8607231c3c4876106860c0c1ba87750ef61e8c2ff86b10d9e19ac38743759092161c1cf83750d2608ca87ec3550fa73e0c185833f05be0dea01aca1114c207dc1128af3024a00d450a416585c21e8a01acaf5033205ec2d884fb03b617147d08d0311d6229c45488ab1dba202433a880103f207d4288850f037a029c1de803500b6252457d8767113a100403e87d10fa61ee4426816506d60e4287dc4d30dde1cc287cc58d0bd143de189861c8e671a0c39950f589921242879c0491e1543c61e285a4a1df1e9c87550ed854200aa322c6450ea543ae1ad83b0a1d31e9c74bc6ed1d2d439e2d485d2a1cb1bac24650e38aa2083280ec4bf20394386137802aa1bf14fc29e8d189077078c1cc8779107543763ab876ea1b7098c14450d9811e435e04c802aa1ab19ec340861ca1a7099414350d18c7a433e34a861ca19b1bdc17750cb8d020f5421250c98616431e3c0837ea18b1a8430e507381fa41cc23f50c385460e02860c0fd0275418e07e81f895e3078c8314a11a18228442b08af0a183156c2aa8a12a17f21bc41250bd9c9a142c6d950bb8c7e0f9a85cc02b03ce046410250a38cda158c3ab85c308660fbc369847b1116223485188ff216f15f43c550b58ac60fbc2e081db01fa1204445888f2146206429581f8a1673b343b650b187fa154a820c427208210b2857c0fd20293fee2868ffb08a942b62c3887aa147224443a85350ee210440ca834b214541de83b81f8a1570fe408f8ec4a1533e543808452a14f028427286830ae2429c21480a920f9429e34184e508593aa675485d4915f23bc45785d4a14b02cc07550a380ea0752850c3f10919427e2c08452a13b224443a8f56a13710cc2c35099809e0f9284bc55103a142562d08470a127190c1f4509187de3d127fcc5a90aaa12b41e48ff8821f043c0154ffd9ffa1442847c3e90c7e11c2846c20d2117045c08e802aa113132421c900291e70fbc4794e9389923a4a843c6ef116d421604d81cca107026c0ea508183b2083283fc481025a1c4a83ec53b0a9e074a83dc3331daa0cea83cc1a303a941de298847ca0eb1b4c240847f0a6241ce2c181f8a0e31b3c3d1506f80d20a22836c3c70e863c9a835c54d0929407603c901ca0d30f1c228506781fa22fa832c6cf0f15418e1cc8fbea0c3013c1f3505f8dde123282ec8012049416e2a88206a0b30fbc07e905920493f7e7ef8510a0b321d4208505790ea103a811c5650e86147c1e384132046103a82ac26b0ec6199a829c04901453fbe7f78846a0a31d843d1504f9126226c73e880d0f1616140fa504d80ca028a824c757209123ce07e88f2a097223440a4f9b8e863e6a824c6d30f15411e1ab8fdaa08b0124021846ea08711ac02783e89f1f01147c750418d023c2a81fc04b01d540f621d861ca0771d741878740a07316043c550378b0a1e3281ac2a1070123e62b488f8a06710fc370848ca0631d5c3c5502f83d2) (ReplayFast.packedGroup 6 0x1412140038c7e013c23383e701521a3c78785c70b9a206c4108ef10ff208cc0528003001a2ecc0c780ed024a0be417e83a10e0e089c618917d08322f021b8c3ff0bee02a4347803306e23c5c07d40a99902107c05445f78c4e1c14325912b04850dc61ff803301f6208c41287d910b20dc431385f58e0a192c338437186e2320420fc41918fa1c1c09c82fc86e30ffc0278233014a002403e812501d9060663c8d1d1965003602784671e1e0f9c284800d01532ee420f8c80801b0a4c11980a5001a0604076812507120be2002c6310c4e18cc2fb85f50c3e00b40018005006600f45d78233106220fc0548c1919820ca46558371060902a623383e7176602a4665917d17912ece5d9841f18352f3611782ab106e20cc7728ef1048a03ec1218003006600f430f85f50c4e18c43168b3f05a208cc5d7cc791822322c23385151f192cfe60e8cc69647195415882ab16461bec59f88371dca2a8607d8aa104852cfe2e585c705f62fb41d087b09647172c2e387ad17d92a863188beb0c4e2f943198be1006600f45d78f091799195664885970b2a3a7c32a46af80c2096a32acca505620aac5ee82d1193e18b4121881b1e061abc62f87fb04b619540308ca105c62fda37fc5c90b9a2a82357c2ab05a2327c3168243104a23242e485cd05c20b7c6508bf704c61abc37f8aa1954217242e5839916451bfe2e5847919321bfc1cc80fd184a054c4e746ff8556172c2e68aa90d121b4c35646af8c5a090c41288c910461f642e68a9d184a1abc37f80fd138d1bfe2e48b028d5f1a2431685c90b8e04940a7815317763264019805b00fa1bfc23c86af095a2cfa652c2b104960aac5ee82d718d60db4652881b1e063bc468e8ca1015b0a4c14885f9001202b41308bf705ca317a652c22f0a8e15242a58539048a03ec23a8ec1007a329423380a9182930765e28c1d199e32fc784c515230d227e03082608563092c5e982b1113e3c2462a82d72363195c2e485cb0d2a1c5c37c4f09988a0aac78483a11892312c36785c90b9a347417682e91de202cc03788330246049417c4f0985ae172c2e38c590e461ed2620c65504c1227e12582b117a6227c6298c410b2a165c74f85c70b9a0d844278289051e08e41338043183e053c11281c706760ccc31e873d063a008401480ed189f1ae430e4c418496172c2e387b118b1227e35482d6909f0d5c86d42b184962f4c15582d118a6312414d82b1109e0e94625484f85a2314c6278c490e120aac17d8837106a1f0c44f8c41109e3152620c2e305c22fc462086db80c23f4a158c2b118820b8416f8c5518962fc43448701074a0bec62c883310a63c2436d8479189a1ca48d7c5cb0b8e1eb2784c5f31e110ac62e485cb235e2fc41588c550cae1be438e8c5885631c0432a82b0a35f02dc2e485cd05c6312c62a83a50e02195417d88370f86098402c805d0246050c5da42b18b92171c03082b1024a04b40988bb5189a108427a872918b146b61aa8346a357076c2d681f4a353074c11350e78aaa439a8d3c5c70b9a08a28d2c0650245468e01c80faa34315c42f6519f866a145419951998c820b3c3654ee78c5a466477386aea33b192c8cdc6272256466601c8e7685630bf41588260a32f17cc2fc86aea32b15c410e8f3ca32715c410f81d0a32304847c1518f84360eba5c2c043028645525b9cb7316de12845c24b6b89662daa8c6c49d09462db25b5c4a709722daa5b9c49b095a2dca8c5c6950d851b9e37383f7091946262dc843909921aec1ee846aa30f107c31c804907d1430624f90c0a30b14447568f7a9ff7155c7fd51838aba12842e9518182ce02ec01548b58aba0c22310c6211169203e29085310ba6203c0fd517f8ac619b484e517d809218e420f83e68d8f1a6c32082cf0d8d45ee166804d01e545e600b802301d5352e6a58e1b058a35ca8bbce19058a35c26a5c2b9057e352a709c01501d9381e70982af0572381a709ce13056638aa6a2d1771ad60ae46a25177858a0afc7095175867645ce0b4831ca2e3004c0108192803b004400e8192a2df009400c80f2a2db1fb4459516b8422081a8b4c4c70bd1272606980cd1391459e1b083b0a2cb39ec81f51638b6a15a42f65161884a0a14213515f812605728aec55f0ba9456e23f85750ba521963418864a2b316ac2e95157809e455605980eca2a702dc0765151847208dc145514f80a2147a8a6c05100aa14628a5c3d321e5452633c86e90e6115ee40a888d1026171407e83ef0a6a15ec23e41bf8ace06fa2c0c58108f5451e2c785910701451614b82d6a287099c33351418dda1e843cf853d0ebe163c28c8f2d0c863cd289fc54f035a123c89ec441005544ee24984912273153c2d0820c855b15ac15651378096013c28c4105a236041289ac26505cd0416082842fa236082c10481ad085d44ce7b287a0a263041c086802aa25f024c043802a9ed71e747b5879ea25b15842ea512b8ce221644125129842a416a893c59f08d544960f4837ea24707a410451218a7e153c215511f813e109a88ec643085543ce04f90f2a23707940d482069ffb16a47fe50bfa17e0f327f3c1e51fcd446614b82daa22f08541da5115890a13ca889c04301d9444614b837a9fef167c3cf46fd835a3fda227c4af08661bf422751058b6e4412887c4d50bdd3c663d48f18a0b7)) (q (ReplayFast.packedGroup 6 0x2fc45df8837106a1f543fb87dd0306098c23c822483070dcc0c1828e88f32fc40538c490252031c2e485c708f20a3c5da81590e4600bc02d807d01ae0ffc22284ec88f317240aa8c4d08f21bfc5814183836a071c199833b181a18f439e8753006e07c42848182883f17242e682df050e05248d240a98556000c8d1881d106a01641b083af22ce092c06382dd053208ec2ca85971d3e0e842e585c7079e0b8420f828f0a8e2efc65087ad1936192c15586fb0d7e1af4393919b01520ffc02483e68b7b171c2e681250449151e5fb8c01180a1c1417d441fa346207441a88230fb21f8c01c827d0e460dcc1f5c3eb17ee2ec409982f887d7171c2e683eb04490dce13e863504ca152c29c85d903a606140c5837300560cd430c875287d7029c06385c90b8e04940ac82f901ae2eec222805b00fa0ffc27643cf851246c417740598006031c125805905aa0fac1e7829706ae02ba1f5c00d19790f3e1d283a3191d0dce11e826304ca45cc30c802a86e3171c2e6836d86ca089a158c26705110166001824b00b2469c09282ab001a32a462c825f9a36468a119c365210502be2e680af03030e5c1ca8a9c815f172c2e68b0b07262aa2054cc491932326c64a84052339018665883a91951016661f800d8b96171c3d8400580ba3102001c2b104960aac32a8003000a00cc07d881b103a3c0c778883500b2003416e8be9236201845f2400d84960ac432a8003000a0aac01980fb10363c0c778881d106a016416885cb0b8e02a417c82fd07421bec00687b519a502a6096813901520b8c65d83a505f61bec8d78cd28153172c2e38c0517fe003417d83a1180e1c843da405980ea08bc15582d705aa016405780a923620a2a054cc6700ba09842fc80a9052502be2e485cd015e02cc0378123024a0b9417c83a5197502be0c080af180906062e485cb0d2a198437c86fb0e360bf4096813917fd016664391b119023b6462e82e518ea2fd41d2812d05f1001600186550562092c02c82d705aa0aac0028c87178e0aac03f8c0504be319c13e8cc90c4e090c40d8ef1015f39e4054c36d197501fe2e485cd015100162e485cd236200146408bc300fe02a4600407fa362097c63180af196e20cc1b68ef11cf10016313824310362074778883500fe2ee40028bb11cf20db45de40058b8e001437d870d000e118c0a39114800b001417d407f8c4e090c40e88350b921734057823300fe02a605980a880ff189c121881d106a01fc0c082fa846717242e384630e360544279407f8c4e090c40e883500fe0bf40c0c70d18fa2ffc12f8c60815f1a542e485cb05ca198437c86fb0e360bec17e807f824a02ba02cc00305620aac02c82d117d246c45f286270486206c781806180c20b845ea40618ca2098403082e31795016600186550562092c15582dd0302207441a82ab00b2049417e818110363c0c0068bc7029e30d202cc2ab0b92171c03f82fb0df6060440d8f03001a2f1c66687090e163324662842109e9003637d85c90b961a8417086f905c6192432b800d0e12300c44f8c64801b318c44f8c00800b0e945de4003856219545918bcd0556000c1688005001a016417d807f87420e941d4807e80b31c0402c8bc4801b049400682fd0e022f1203fc5c70b9a30a45de807f19590606117824501f6090c23a803d0c4e18b459f40af8742171c2e683a9015e04c45f7807f17f102be2e385cd185e32bc03fc1c9045500360928151001a0bf202cc5c90b8e1bec3808705001a13d42108cc6800b0b445e682ab000a003417d82fd02720e9465a400d8e0e1c046614005855600cc07d88251192208c3ec886d016e0b445e6800507fe003402c8125028e0bf403e870100b6300a02cc5c90b8e13cc37d82fb0742172c2e383a50f6232f2006c033055617242e6844501ce117c00682fd00fa1c0402c805b015d003601985c90b8e1734096800d045208941d081b505f601fc3808059015f048c601400d986630b431683cc800b0aac2e485c70b9a001422280e709ea1bec17d83a1045230cc3448736800b17242e384ef06e213b2001c2b10caa2c8c5e6824b05560b5c002881b10463c0c778885310da1f6400181810c66010400680af0466101c1e7846306e50f3e63e8d1d196908ce2e485cd079a11141b98233024a04b409c8bff0166048c02c806f18823182119c2fd00fa1c1c0048c7d0d1e08ca1b9c5c90b8e13b41e783718df6049417e40af80ea17242a385c70a720ffc213842b08c61c94279812502a6051c03e805b17dd00361558181008218cc3548bcd015e0ffc2fb800c815f0aac1b883cd07d61c1c057846301ce0dca1f5c2ab06e217242e382fd024a0f3c1b984a509762e3c35f8b82879f17242e3846309dd0dce2e485cd06e50dc62e485c70b9a111405782fd024a13bc1b8837398fa2f0434783eb04662ffc05291a486e317242e384b5093e12c45b840af8b92171c2e686fb0e0e13b463e8bc10d1e0fac1198bff014a02a60a191a4801b06041ff83cf079a13ec2d785bd001a1a3c1f58293046602c405780a90e0e114c43d83730b0d02a62de85470a720bf41b88497015210921b8c45310f6221c2c387790dba1b64329847c815317242e384b5093e1a0c5c7400d977232042108c7d0e0e0bec1d4828518e1000e002804f08ce18fc1f383ff06e217dc001400581f6) (ReplayFast.packedGroup 6 0x297c2d488cb0466294a12fc0610b9201fc0018a5901fa171c52e84a90b96298c45a88a71dba221c479853314a622fc119c18314a902b62de806184be000c03f85cb0b9a02b454d858900c208cc5318a170b8e2bdc2b085ad033208ac2ea88ab10020be441b8ee510622f4c0f881bd00ea0a1c1318ad684bf000c03f85cb0b9a02b454d858900c208cc37f8a6303b6285c2e38af70ac216b40cc8225045600345ee8c49007207c48d183b1104620743f187d9106a175445388ab1dba20040fc81bd01ee01d436e83ea815b0184001807f04661bfc01a8589045600342e585c70f760e445ee8c492346206c4108f031de221441d887f707320e3c0f887ad182a06240c880ad04be34743458c6b18be08ec13182650db2251c87640ad815a1c7463582e105110e463dd858900c201fc3fb839905f220d442683909063468c550425f80c22fa462a825f19411fde0308c911896097c5ef47bb8006173403f8a988dff162403f8061179e307c12f8c248467000c03f800d0b8e1bfc4e0821b04651bfe001807f045600342a585390dfe0754143821b1dbd1bfe001807f0b9201d4050809b0c3e26f44df83ef0aba26742d685d3115621d420889b90ca719a4427461f8b92171c30f865315d612945724653895212ec571461f8b92171c4e089bf094226f22c9c5770b0a3cfa2c4c00300fe08ac00680610b26172c2e38589075e0ec430f86ff0096194c1478287047209943dd821b028a054c01a87ad0e3a0bb405b80f31f0a0f0423547bb800608ac00683af0dfe194c025828f0762172c2e380eb214a02dc176871b8e3a1eb237fc61f045600341d883af000601fc03085950b26172c2e385890a720ccc19d823d0e7a1bfc0a7821b051e0a1c01a86370cba14643d683c10df61c7430e86a70e3632446258cb9182e0bec3dd88a08e37000c03f85cb0b9a098c1518ad70db22a5a37fc22b06760ccc39e800d075e000c2cb85950b8e152c2e68539044a074c02180eb004202dc1c0831d06e7098c1b946d987322b2a30fc22b001a0ec41d785cb0b8e187c329828f0e461eb2329c1c70ca5187e115800d0762000c2e585c70b1214e419d863d0db214643d684670e461c64365828f0d36187a36cc22b0d1f0cec31e83cf86661cf43a9407f8b2e16542c485390caa02bc1b888dd06fe0c4c03f860707820f3c19485190ea50f3e03f83c1003202bc32a837111ba16542cb800d06fe0c4411580b70006162429c833b1e4e064c8c780ea80ff0dc432a80b7015e08ac00683af00b20f3c170826511ba16542cb837f06260c4434d823b00fe1a3a1b8c371055e0ae4622437198920acc635422b86c2003203fc0030b2e1654021807f05da02dc01582a906220dfa057c0af05720b1c64f40af98920b04629400d80c2000c570800d0caa08ac057436d809e18fc787422b80060184570800d0caa0db462482b3058e31ac1158c9e86db000c0308ae1001a19541b682af058231141158c5286db000c03082b915c108ae0c188dc815f000c0308ae1001a1f741b8800300c22b8400680af06da08ac36c854b0a72469c0ea422b8b8e173411587dc8d1f0a3c143865d04ca1874015863700960cea057c0af0dfd0db6030800315c200341b888330fee1c6c11e831106da2554015436d801a000c0308ae11062026c030800315c2003441880df06e2152c29c81d502a61a3c1b648318b8e173441848338b8e152c2e685390096024c0e98831844e1f723fbc371001a1f5604390d28e371fdc1b8c00d0006018457083710fb91bfe62582b919211a3e2e485c7161e2c4c24d8b0c86db1f54626400d8b8e1734419836d0019152637486e30c390036419800d0db21bfa006c2530006018457083250662152411b88530d1e0aa438d869b00191526001806115c2165c2ca85490a960e0c3fb8343015e20c463a47f78006018438d8ae08d1f15242ca87410a96009405b800d0d3618741338345015e1a3c5ef400d801a1fda429c5950b2e0dfa419c00300c22b846128833055e0b046118c33016e23a454e8853064a1c6a429cc250006018457082c1186620cc1578c23016e23a454e8c2d0b1214e428c8853064e1c6a429c0611816000c5708c25055e308c41982c11866237419b8c390616214a54ecc2d00c2162429c835706560cb460585191872214e2858b108e37165c2ca837f0a92152c1a180af0e363242419cc25057e2f3a418c2b517bd209e03a81408467152c29c82328fef2fb41658cd08fbb309415c8c1e846308c476c47d5857232623dacca9057231620a8c15101d51cde11d82a90c2a00aa392c01701e51c6e16082af1972237463a468f857e324232ac65517ba0ae45e94655858a0afc624406180c21a3c1d0837080c3195403046ff8b8e152c2e6853923511b668d385c70b9a1b6236ec1590e520a3a36cc09b044d1a3e61f865587420032329c5c70b9a053c112461f80fe0bb22fcc29921c102be05785cb0b9a151e54f8b1707322bfa23cc199104d107e18f837e86e715242a591ac8307165c2ca86e480b302f420f40038006031c02c80a984960b5202cc0590742000c15582990152092c64885c90b9a312c8d1881d106a2efc17c8bfb024a04cc0918065177902a614c823b0b2a165c02c8e9f0742000c06382ab0b8e173412582dd06c2459c1d7841f079e02a41708c4918aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc2664c4b1086642ba663c757117d33163d28e96998715a478d4cc18ade0fc42668426997f095c16b48e18786238265ec4030a6928462d7866d1422225433a852f11ce3d4265dc3571e7532e62b4913718b909063d282408da313341f8856f0da22f223b9c89110ea1dcc836840c996f0f245a14cb586ae379a633c34d0ace1d5c1cb8c6692730fc449c4cb384c60d5c1434cb18f4a3c8a657c4d310ef1bbc396447988f221dc40149498f4a1bac26989491d9e17a2656c263176532ae3348bee99531e947b14ca58d061cb2650d1630bfa13ac3d74c9f813e326e31a8684993310cc57f4c9584c62e52648c4e902b1323e3ce8f750f452eee76e8e7d1775149e21988870b0e149c7a2468b8c3218541e2868a9917181c30786848cb7196c3424c87892a1c842474c81834e0d1a63ec3610771115617a845498f30f941f18ef9009218e41474c7580f233ba638c7570ef20e647de4c678ede239476e8e7d206e3efa632c2510675318e125833a98c345d419a4c5f97ea023c1474c5d8ad23c6c7f680ac98b3106c67b83e698ab1aac17a80d11ad9314e34d82a8989b08dc11d82d498970a3c86a8c49851e0a1c32e8e84988b092c16e4c3f88323f8261cc26f069130d637b8f3098671a6c3614c318f560ee2617c53d0a7e0d0a616c73b0f0d30a630186130ea530960cc906293970bd44e54c238ec21e8260fc5390b4930762e58ee1016e16943bf82a89837098c1734c198c7a18fc28f4c178a7a1e8a1fac3f50859305624d9158821f02dc07741098212043a14ec29d0701304631e8752981b38cc15c8e0c8ca7194c3b64c0b8eae2f2a603c4d70dde401a602c4b107de2f0a601c29705d1300605e82ee927324e42498bff823e00aa5facbf5051d2fee58d807913992b662678ad897bf1a0c5ef448989123c8a5fcc6b70c392fde1c8824b17eb41bc0514b7396e638e22fcc2ef0bf20bb25f8c68317df092c4274af7899e2bda5f6c63d231643fc3614beb8b961e0476b838097d33cb42b58fe497cb098c8664be1846e0cca4efc4ad13bd2f7e1ad8fd697ab026412882868383159c0e0877100ea2f4e334828c979f094c19d4bcd8b5644b25e5c1991f152a5e1c98b0a8303060454b8aae979315bc2668cfe978f378c2f38e60978b0e5c40f85251da12f0e21980fd03f2412c23e4bbd9dba39f45de4bc19bba179c72748f78aee427a40fc757072e0eac40f885b0b0a23da5dec397177740642c28fbe8d9b0e5436689bc97733b7473e81fd0b0a406246bc6ab1691220e2b3834d0ee111e62b3847888ab12dc06886ab08aa1c5444188d68843098c1258b950842213a5dac6790cfe3cd25d9c6ed05dd2ec670a82b31c592ebe13188f505320b9a5cac35704960a1a5b9ce370ed638ea59fc3c30a06154a06ec0dd01c600aa591cea3051d2c4e1888b12962f35c42858d2a962706840b74b0f8a7a425a039c1a500e52a5e1c98a9696073f1c7ba8f308bdb17b42f584e50f5d2bfe27d85af0fe124b6496892f0055020e0c78ae481030204000808295ef1bbc8504aef834e026c1af81d495d71d840d3835f1fb52b961b2908495c70cec199873d063924e608d8ea4926f24dc49c802a95b31bbc7614ad78ade13342f5487187de10cc27d85af0792103443888870b0e11ec3ba907095a3082c104853f0b2217aa566c1af04152b2e26a8aa1155314ec2f54aa1822a1bdc2494a9f9e5a02b43a183c70ee63b342064a9d89aa17ac29d853f091e16841024a9b8b5e284254bc3951551298e05e9100912b155c44a439186c20e4252ecb6b16e5296e253918c94b31a6c8cc47cd946e2e5227fc4ff0f991fbe27f87ee80ff190c03f4a578b6e45a252ac1a322d5270605b917a848b0d5486f422f845e09121e8c03b07a11b7e0d186de815b15a405649bf84323c624dec779072a40624dcc3131e6526761ae81a723252556249849107f244f24a3c5d1097222b44698714871f0c2c1298251071d23ce3d383b08dbf084479c44898ebe1d6c79a86df0f3d02fe2d280bf091123a63b08d189143069c429c0a10bb12146035841507f90f3e1e7833a909b3ca41d183a51bad20ce1e083c30ad6447a418c94f12f21aac4c4482186c60eba3fbc3c1078a3f0a3ddc5690b6a3c9a37fc3c50786135408a848e8dbb0f041e285b709c211aa36cc3c1078615bc273911e8d3b0f04346c56d031e1462345c7870b49187e1cc878d0b7b14cc0fd45898b96140c1e183eb8ec20faa04ec3c107860274227c573084d0fae0d385528723092c147438f867e09a4135865f1d760dfa1b9c24b0669097e1f785b30aca0f240bd850f112a224c443844e8467133c745422b8d9e19a43954183852e0b5c193837a815b16d428c407f8a2a0fa2030c29704ae0b5202cc6570d3a1872006c361075d000e00680030b9a01fc02c8373152d0166115800d07620ebc03081250b12000c03f85970b2a172c11981db015a187c12f85ad0bae229c76e8887071e060c07e81f90a62120423e868d08660dcc56b86d920ea0e04568805917fe2fc45e587271dce300a0c1c23304be000c03f85c90b962bbc7dc8ad903062b321c7cc9117be04a40fe425f800601fc2e38af4815b171c115800d0762172c1d780ad01420a3c34187ac846708ac00683af015a000c03f85cb0b8e152c52e8a6304be295c05085d914b6) (ReplayFast.packedGroup 6 0x2b82401c1c1179a2d8c2fe84e716a613545ae83ef02be2d9433684970b6a15a45ac8a750b66076c2b381990ee62a7c405902502e207d407b8f9f018e200c765815700ea3e9a0afc1c1179a2d8c5ac8a7503b6159c0cc84eb0bfa2d840bd8c8f1eba06f41a580751646057c5a980c7184d323e2d981db0ffa1ffc76e880902b707e40fa80f7018e056a61ec63f0d8930761259144979b070458a85cf179a1edc61e81c112de25c464781db0332340c4538edd03f203dc45588010ace32ec59a8fb916d241bc2c785a306ae378c60d809318392f360e08b1503822f345ac8c8f03b6066468188a71dba07e407b8cbb166a3ee46568b68979b07045e68de5966a32ec58a4de39a7a03dc0ab807503e206f2656cf190b1e166c2d18de2991f070453a4bcd979a229c76e85ab0b9e06640e085c503c6232c58a81f916d21d8407b8c8f0eea32b43db8c3b0f42161c37b8ece9bc71bb427182ed02b6039c60e4baf81ba0b52049cfd7192a024c5d74dd7886641a26e0c60b0d89368e04d815e8c2f185c3624cc983323a3c0fc4c7189ba0f4c2364b23813e1a0c59190f294231d3c81d45a786aa0eba149c3571fad09262578a1083e7019401541c183e60e5c6ec83a90526368c12483a103e61e24638836503820e5c6f687af1bae169c1c68b1d139a2b54125829705ae370439387230e32379c6f48deb096217da2d3c1db0ae22b9404d84eb02e205740af85eb01ee031c2d38bb9100e07d22f6c24b052e0a2439182d684930a4c0e081f3072e1e241d08ed9105e375c0ed81fb1026205444682490bfa458c2b485b519423f0c3d785ed163a134c6f18997145a33245194de390022fec1394249943a159c1244dd7838229b26e8c3651099368e0e08a6d17670e24584482f83322872149c1f30f120e841cb906c838307cc3c483a103823dc43e482930ae220bc577817118e232ec5d94cb7819e309e1e488d497672ecc6138fd5137a149447d8675071229ec5448a9b150131c62b88fb0984f2ce45a18a71161e2cf42b181db1dc92ece4e8838913590a4e0f9878907421ec45d98de0838307041a6829303820d341c48a0297670ea40e0c1c1074207cc3c483571bda1ebc3d88f710ae211d43e48fe507ca3794589838919762c3a589ca8914f60f245404b0f967232dc59e41c1997607cc1ab8263038228847ea852518e107063ab8199177a23943fe81c08c6307ac58941f38c6242440f94691a11e11b2318c63103e60ea41c98dd88c63425c0f9cf1703e511d604a818b03990a4e65d8a2083e72c3c7848bb3166607cc14983651bad0bce22f909885270e9484f41f3961207cc50e838d15aa444476f8dd706420c8c6d0817b165215a4796424983b63a340bd8b2883e72c240ed85c5198a0e946138de305e60aac888829704960c841918dd11b86368c6fa803d03e611d4318881b04923bc40fe82910526204405886910fe10bce85782f315a92ece65d8bb2a15f0e3457c4bb3961e2d3c3b08cb116922ecc4b1896705e60bdc56e89d106ae098c64a8347012623d40838bae9e133c2453650758b1a3a62784ccbb14e12ece1ab8dd6961f2c3c5968b0f174e3c245a38389151e2c3e5d98b33212229b4584907507422c0c587838d15aa4444190884c961f0d945875035a06a00aa84fc3651bc541d683a9091871229b283aced90abe0e8453688a31156224450e8b09033203244758781165205c4647853d0eaa1dbc3a18f2d1dbe0e3456a4bb397662bac83a8389152941d61ac8f3b169d2ece83a8bb307122d3c1859111071a2bf25d9c3a10ec22ecc1a6909097671d841d08bb321230e245818a209767228c4538edd03b606640fc80f707420d5c1318ded17661eda83ad0751e122a5283ad07506ae4244538509786ae42461c98de2a10b168c8375075869a280a838c4bb028141be3b08c8ea0db1ec46fb50578ffa09ca1eec75107ba147a825c74f0e8140de3c08f18a00f05c44a64fe58b6e137c2f5482f86b220ba4fdc24b13f525263678e9687b744dc076405787b633dc89b914d00ad1bae4a486eb09a616342c7848d0a9a1e6a7f0c49921213f6e79090509faf098c3b083469f8f0c2c864837b0476197a11ac8df04693ca62af83970eae06645de8593114e3ca47444fb18b6e46847d885ea9f8717f48b18fb189be1eba044c3d30ad623840448426955316dc2638aa91fd53e3626385ea9eeb15c42f54f5787ba1eea7a2d05711553cfe30e86b50d4f10ec15186a69e5315e42ea4f198dda414261cc76118713c5e1a5884c8ee719b42b188910ee614bc7a84f0f8aa22c0a784c3a11eed3b9e27587a50be1346e2578d1a9dcb033c46a4edf852e451a76cc34d14393b5e38c8f309da31d8461a4ecf88662d7242fc39710bd346e2d783c90cda346a766c36518c52196050886490bf1d5c40f852510bd0fce3b183f2821f0b340874ec38ae602841b2824b20fa0f3c19d907b22393b0667b81d29d2f1d847984e798c7e0f8a68dc5631a3539860d3835f03a538ee3ab90669c7319a43a1876c9c6f133437b90510b3e428268ccd190b4938362b784cd0bd135c616b82d50d523ec2638cc71070e28743348bef142934763b08cb09a37143444c86751d96239c7ab485f90be1dba68cc78117d633fe1c08cd38d4a110a668c49f1d4d333e75d85a4999b0c2c1b94ccb8a56)) (q (ReplayFast.packedGroup 6 0x464e1bb8f0490d7142c41e886b0e99463635f846ea3130e2456e51858c4e091a8c1d157170a109a8bec5a3041945ee273856f0bd13d7e2b28f5ea2eb15cc470802b011a109a8b5c121045a2b328b4c21f2341456e4438edd03b63c62089c4d50225042e0d2820f021608120bfc16102fd03be012801901dd44fe0b381eea27b0d9c8c7512d8b5a46ac40488a90bad44ae2af9000a24345b409e482d8abe19b42e8882d0ed944760ea81d100ca01148c04e559caa1dac72f51018ed63602854c1a3225140ee02d802f024e01f2433c3cd10ce20a26a3cf85198535066a38d409a3307a43c085cb1a3140e629285310821300660082a89d2307a43c08e90836f159429881b70821146e2b6851a80af15ac02b42a7871e0c2c1bd833f06660cd413582691f0a1d443a782a70c393e9635182a886130c2475889bc9e2f3e4c11143098abe0c22745c8871cfa11fa3b7c567069a1dba6e4c7a922c5371634d86970701035601b81f101a9367e05380d69a8f0ae416382c51ad935066a382c1059635026a3ce15057e351a54ecdc91b3e142c6e2488f910e3b7478b44c5898a3a2a408c5ab096a175a3c9c5c10b56426a2c2cfa51f2915e626d83d708d611b43918043085111fe240847f0a5e40e219ec317067a00ac126828a8227044c54e82170b1a1644247854f040915d6377903a8a671eac88241ff89523bc445385790ae907f60ff81fd0a6214cc2c1858509063d843c947eb8866127c07e85b3019e076c0fc888f1022205443e87eb215143fe0d18213041543b60bd8e8c8c8b191419b50b58b5a1752811c1710372408a296c3970a593ef679a8fda8a5b39f476e852c9de3221c76e8fc68a432054778888d0a4212022bac5d7061215d48764a9781fa3b7444387a10d9e3ef20c0ca9703012a7610b8a9c8a1b15542864a9b8aae2a6a851c4a52169127624e90a2a0ff12ac83f438f846e0e3a87ac5b1230915ee252857aa1e306a489f4f4385023d0a84ec56321393ae62ad8eb890e71264439425f893a097a61ecc3d08d941ae83587a0a0cb0fb429790650929187e0f18e7d1dba1de430f50ed8a4a223a2bcc5790bad223e07e888f08fd43962548fe88a5b07f40ff85850a5922d625d88b4a1c31ca4391846ea16306cc85845bd9dba39f43c787910b0a16f286fc267051943361e283c108e5348e69181331b2d432637b903a979f0d845e74fbb8f4e3eea857d13102b13fa64438edd01fa07fc0fe85311fd1401e0cc81fe9087028485744d189a2210a33ec365200d19de33e8676821f013408750af8ae644840e9509f84960cca84bd07b051d19de33b861ca123140c878508f8d7e11c2843c755068d41de178813c8c8b19141995073897e0c22413c0c7104d1c3e336870ea0db022c7304be1847a2f82834c08d1d6940ee08a84cb08721242286c5a90a1940d62838505063901ce1328072a00f028475a4ff9887243d2329c2630ca60cfa667c5010b9210e426486e7199d3de62e48f7887bf0f7c28c4fed88722bda7a6c5c9087213243738e930d761ad478d46538e860c9c32948af8abe19b445784b91156401c7a64bff82362ffa7e3c0fd1f793f0e03a83909f7b41cc29884809f631bdc7b6c439098a4282531ca6305d13d3e2e486e71e35333e8c48cce9e8b132421c86e70b920fc48198f1b0d760f547494f1b8c3a3aec7a74f1988663c5e07e90769e1703dc8014ef1902a3b7444688a722b53b9621c84c921c93b3e2508f452305251e33689469d5316b475491aa9d1f09bc039447586ca11d26fac3f70aa537ae32f90348a2305ec2884cb581ee32d2572c09f06ae2b948284de99cf603ca6f3c0f71fb9378e13182869b4718fc7854cbd82860b5265ac6cf1fb932b603a828c80ff014c03f42c985923772457c4b90611204e28c8fed1e5915de3ab857d0ee215dc457457d8eae3ef2139c34d0332158c2e28757177a0e5c74488e50ffa3efc2be877104e632f44094631830a18c2650c29705cd323e2b9818d00ad2a5e1cb8a968bef0ae42fb4c3986164442591c30b1f8e2bbe0d88c3895cb098c378833f051a0c3c86a484387e22a82401cdf7074a37821e5c23d04760dea0a5c1c102962c52124c115210d052e0e0814b14562c8c0a581c11456069c1248b610ab22d8c2d48e7f115219d41ac8f6d16a6200c5b287b70cda37b47008ae515de0d3c0b8853d108614442878f43103a1d1c1e582471b95200e0e0814b145609245b08b6314ea39fc4548359034e3db45a98c8f16b2202440184e32356031c6d14c8f90063fe263ccecb1159309e2b6818f1e3509260e08b150382052c1248a2a979b1afc16e4b238ae22bba565c3ef0932103a401c17115c91ffe31f863d1e4d09262b68aee829707045e68b630296092488287a511623cf429f84e10b6e1ffc5a98b65162a2b2c65a84a316b91ffe1a58fd7162909260e08b690382057e0cc8fd51bc9052e0e08b151976052a0adc04b0325052e0e0815b162a0d2c5ac8a7510062d840af8b6503322cd47ea8b6902962a7c1248b5318f20f242578df88493027c64a415b83822f345b18b5914ea200c5b0817b02be2d942d981db0ace06647ae82490ffa1ffc5a98edd1012139c0ad480383822f345b185fd1942200c1a58b151976052a447c88f103207e20a5ca7512de25c459a8a9f192a052c0494a9f8716) (ReplayFast.packedGroup 6 0x2bf41d3c52d196a20620e8c1d115ba04241f283a715e6253c4a58ad5093a15fc114449d893a2bca0e8c10915ea0f944e183a715321f245748811114e221c76e84b50b562bcc0e88ae70ada14040f1883b1e322bf456a8aed07e20faa3e4caf303a22b9c0c782ac874f2bcc0d181d110a62b9a0e8c3e51386042457a88b515aa0d7c3e48a990346042457a83e5138612ec2b68afb20de025404583a703a2084457090ed061243021d3ca990346253c4a58187038e0e9c015506f834617626bfc18f0a391f2608483e503ee12741148ad5114e1f2456e861f21d91f2656a894f129615fe1ae82a6893b3dc456a43e5a40a2b8456a815d86ba463a084c15d043a04220aeca6102ba2b8490b918882bb270c57d8571129e252c10f87c91afe0d8c57c866d02ba2ba42db91690bd61ea42638afd15da1d5c3698a61214646d454c415d94c2087c3e483ff088a479457983c906c60f942bf89c282131f241ff919515d24814570836323ca0f9457983c91bf641bc3e4919515d248145708d7f15f22bec1b18571129e252c3d485dd15fa1274576908308ea026c0d0810902b941be9028ae11afe2be48ca8ae915f615c43e491690bd61ea48374d7f9afe48145704d7f8ae23f9457487c907fe0d8c3d591e50be22bcc1f284eb14c203c41e489c3019e35fa837c4d515fa12745764f2995d62b525deca9915ea2ef47948afd1f12089c78f8ad49f1300340a54f1f9d2e0c2c1aa8f1f1e213ca650a894f12963ca47c48ae0977b2ef490c4f5f844a00325dec9c3142a2a641d0906f177a088c3e44bbd869a066490d8f5f15fa2ef43fe506f95c22bd47948afd0f0241bc56a4f899f122b5290ccae124322b5290dc479198a2be290cc94f12963e261d0830b06aa169c1bd833f006a0a8c150826f04e23e22902d205242f32ec56a50ed95d62bf2860ccbb15b93ede2558fb69d93069c56a47c99d922b9c3e48ad48fd7127c860447d81fa0bdc3f5853108f93ede1cb81fc9eb721ec229447f822208120fec6d308fe03f40fe4ec995ce43b445892171eb63b240788ae115d229844e180cf05ee34ca7add0ed1162485c5308f5b0bba3edc57d814b15323c1c56a4fb795d203c44e184b71f6d3d6e4588ae9220e03c47ad89c2a1db298457c921715f62b8488184e50f4a17f490c921b069a2bf454c8af3072e43b290dc1c1140d48661c48add1a162b5290bc5a715a934d60cc87ea8aff033c0788d348af715ec29a857f20c548562bf8534a3bb076c8ee8f7a9e8f15947a3505d81fa12941f7819920ba3d7a1f2c3e52026073275cc1991d71347e0678d1ea427135490150598aca01e482c5211847208dc1444385869a43b20ebc1d70709483e1518384876f08541db520d816639d2792cf251eb9420e10d908283f307e445385250ba5482e26e8470a413122c1065207879221ca1f2c05307c943b60ed855b21d9333e2dc8ccea21f0884887520595ba0e245305203843a4662900c1db1d193eae8b18fab11f1374e31a87170d8930fe22f8c3e907b00fc41e48d99e062362698cdd31a620adc69c50bb809242ea6e9c2cb056a374a8ffc6130d9547f615580f08f97142c01f81610e6a1f2a23cc1990ace0d3433684bd00f211e47af51fb843a052a8fcc21723e942e681c8f5e9d67422c47141d5834611d41b28eb303aa0744278808b030a42e27fac2171a1520661cb85bc902b3df47fa837e88ff20644818815111a03f4369847ea14315bc26690f921411b361a686cc9127224c54d514f80aa453a8fbcf150b4641428fac111159947ce37e855289030fbc25284808baf16b406682f10bad143e0bd850ea3e3089c0a551ef872e3e828f6c05b033606f2449c893110e3f820abc111020a44dc67b8156817f3ce43c08551017e08228f3c215075d14462d88510a0d706448f34ff79fee41aa87ac17b0ab643d2860c0cf22b61f9c86040578322015a8f5c5b102f607d28f4c01d2059479e0c4908aa13316cc0678cd09bf3068c8174d3787fe0f242588d37213237e28f2c21f0ae20d8c0c791ad0399478e04a81d2a3c31eb48b351df82e23dea890c2971991175e89085d6a3bb456c40351db84ae4512838c07920e102268ed85a10b2213741568c7102ce037c0448f84a3b716842c884dd07ae039423640ab81563e7a8dac1a32369476611e8239067d33260f48781070116160ed80fd199111f6219858508f91e463ab8790a3af16e41e9846aa3ab04843d1859f0b4612542a7820c9d670d940508eb2a3a73b8434d80f505514746147828d04a209946f544f389e6145c27a51cf82e2330a8e6c0b501d9472e11e823b07090fae2e583ea9b8318046e04c29985240328e4c23904760baa8e3d18915c1471600a831c853b00ac32f829ca3871b848504f37841e3cda8e0c2132331425e04a818b04a2425a7c6c5b71f1946fe3d5886ea37b08942d351bb82423f728dcc211075d46de11481c0a017402c30e40bf817e1e8a8dac2130ae243fc88e82069fff157c7ff89bca1c7438c3d151b38a8a141c2cc820d08d611c4027908aa3631aec30e4ecf8aba0fbc76751af99ee204a8d6c5b519ee31728d4c0e101d200aa8d3c1af1e81456624d91590f26229a7a0c2071e82083254fc389153d306660c851f1e5a119c2b5906090d718bc435519b8c720fa2224c449080e0f328ccc5710be1))) (q (q (ReplayFast.packedGroup 6 0x129c2e988ab10ea322c4bb866d1f86252a24dc5b90b5a157c25385d3115621d424d89770cda252c0dc88ae87d716b42af84a70ba6229c73e85271325007e4bd825f09fa16b42af84a70ba6229c73e85271326140c1e1801f0ae60fac4ae401f92f6305402f825f09fa129c89e85cf191613d400f866d12ed007e60a897b004a007c6fe82110246250c65a89128a4f1de482444fd80be262212fc98500be262412f898109fa30542e383690782140c0148025015a1eec2da832f0d1614b40f744fd92f6305412f83c1004a007c4df87a91286260405687bb1b920ca41108913024603f46cd836b1b31097e00c8509005213f40c9805f182a25ec499892102f6149c36c8c8b12ee19b4251825f1b7213844bc452792f6009400f89130956149c4df87a91286048c07e8d8e8a4f25ec30a860f0df2264c3698dbd1b52179c6dd44fd89fa16c449944fd982a087c27d897b0b8224cc0ef84fd13262ba4369904911f623f447f87f110ea2234469843312f222c48ca89771022244a27ec5710b1225721ddc0e70d89017e02f8985121230544bd8933121624841dd8d02893705c40bd82ad13010eee27e897909360eea27ec3c1177a0f961c5894e877716b445488091156224443e88a703be157c37d85c1077610cc48283e51d4e114c1c5862b0a564564293852909fa1a2431086ad0eda231446d91eb0e950f9645381df07ca1e4c295c7751f762ba21f2c55f01a60f9445588010a5607c40de8075192a2572485c9330716242400c801f1216028c4ae8c9507c9242e1c5895d17e20f92484c9331216242460a890d121e05744af80190052009400f8fb9126d243e60a90a91211243610d83631ee5242e02f89849213017c4c28c1512f6244c484890d121643bc493490d8952157c2d685d3114e24343d38943152e1d844ae490d8b5a250c46589929217249471d893492133054483c2111041017e60a8019004a1eac02f821f233246fc27580ed12f230548b48591043e25ec60a8025003e2954091894312662bb4489405f982a1eac4bd8019005224bc02f8221220e13ac8b185f1032614fc4908c25120e44a449f490792ee0f0424c83c91b6e05ec499405f925e30543d5897b0b82017c57c8909122a245c48d8919120e077c2d989bf043210cc49191630ef2247427d83c915f5242602f8019003e028c57c802501da24bc60a87ab121e242410c8925121624ec4028e05127d242600c801f01460f04014802522c6064c486892b125a24241e4807919d5243648689eb19ae25d2486c3c102f6369469283c9019e2432487c93d12e6243c10c8c74925f30543d5897b18fa088402f8af91c0a24844bc819903c624bc7058c051255382e1d8897706963ae2497c92f13d625d403c87ea9c0b0f0405687bb065e0ec2602cc05121131f660a87ab18fa3052658c53d196136763d591a09aff38bc15c8e0a9a3f38a415c8e04995316d46544cfb841e068c82d4cb581fa3672612c9791286085c8824af9878200641e2802515f130564b8838912652fe608882ec977b138c073918c967f16e434e4afd815a0cc43dd48118956158c33683ef10212be62db84df08d62be42364afba15a426202fc3c10786017a57cc6bf01d52bd60f18c2495e7229c60a43b984360ee2576c0fd1a3d2ba63bc899295cf1de4369878e95bb089c0e04adb8b9a07a48484ad5843e169a54cc5b50d3929862b68d7e942b08548fa49c38b9a06bc59f45958b3616542a9494b8aba2b6a478c7c110ad23be2db85e89103066482c485382a603c240cc6bd17f1205677e8f2a902341fc7d3445191021142402c1df0aca0f24067817b11a91f262d6877920323ac48ae4737847608e408882e68dd7085c7a945a9885a10a41eb88e08b030fbc25186d30b0240c22bfc1212111127603c866d097a3d4447688ef1d96201485c427383b609ca037d20515c22b541aa806f142a127457e83e515ea2bec3ab921715ba2f2c54c852d84320eba24eca6115aa0f9457a8cbb15ba2a7c1ab84758f520ec21f2cad500de28544a7894b0ac229842d68d03115621d41f28a990332400407b8475093a2b7441d8afd21de0d5457c826317ca0cfc1778aed061e129c7908253109e0a1c334868100ea3e9c573449d80de0f942e78bbd15f511d6530806f142a0f9454c81991a06229c76e85cf15aa2b848f78cfb15fa3ddc56e43e580de173c56a83e515ba07a48d38ad507ca43f456e43e594c216b40378a151a062b544558891114e39f42b08afb07ca2bf43ab8fff0ef22b843c586cf06aa06bc894836904c6194c177833f05d2047408b830d0e6e09445ea8287205a0cea1f2cad5068306bc14941ff835e42147a041d183d23c3c7a041098f4a1baa037cad514c20d6479d91c702122a640d1894f129608441ae8f150416447429e834700de11d4478410982122bd40e885a907ca270c73f88a71d922b5424e8aed03fe4394367852d15c20d747948afd10762b741a083198eba0c641a1434182122bd40e885a907ca270c7948afd10762b7424e8aed03fe2b5473f88a721ca1b3c2968ae106ba14244a7894b0c623c44185826f06f6191415083408a5b0e4c1cb8add1d2e2bf224ecad502122bd40e8849d15ba16a441d90ec893b2b5424e835d1e220c2c1bd8f7d05c20b7c24a859f102912760e8810915ea39fc4538ae11da2) (ReplayFast.packedGroup 6 0x195c02d82fb0472005c62d805d00fa0ffc203919b18ed016e5db800518f604e401980fb103a20d441187d910da020412182ab047e14042a0853719060b64224870b18ee0c0431c804f10520e841f49041036a039c1168c20800b2edc01980fb10363c0c0a382f918fe00145f9805b04b6029462d4005976e051c17c8c7f000a1c7c1ff8081090a053427a4005976e051c17c800518fd051e5db803301f6208c3ec803918de11345f9814717ae04cc03e805d18b60f8c13d8c7e828f2edc01980fb10461f642268bf30102051c1188c7f045e112c38f9114889731fc5db8005806603ec40d8f03007231bc0028c84845f090c155822e846300cc07d88230fb211345f9882510b2206c78186270bea3214172823118b50f8e634824305562f5c1728c850e0a467217cc243047e0be42fb82d8829b0534610408181022eda117c44508be08bc63b419b8bce3232040cc6908960202002c0050335020601980fb104a216441188790fb21f8c40d8f030b9e090c1558bad0b3213e4280858b0a6e31ec2f48139010231fc24183ff080e31dc31c919b07c6013c222847117ae1c8c64d80d70c921974004826118b5120e01c8c6f027200cc07d88230fb201f402e819b84f6316a040c1390066189c386840b089a19c433984c100fa0204261864b0c9e19342b38433033614d444584828897112c64645f78a020ffc2048c7708ba39e207dc243055603ea225c5e718410be6280870884b30724610424398d20ae403740a5807209ec637403984b2316c63483a90572029401c881d106a090c17c42fb8a0a140c31a90ce8487308463482fb17e6090c64642fb825a09f45db42438cba31a41d482390b361414281854305f61bec12186350c3a1a5464287a30e0e31ec2f387ac848731a41d482fb19061c044af403998d20ae407d8243007218b464140a598d20ae41d48c7f0c4e090c40e8835014a212c64140a58072029461040398a02010401c8c7706da2f5a052c25918b625cc5db806918d20ae463f86270486209442c88c910461f8c11c85030a02141c22580490cde106c6d1836d005631ec2228bd7014a04dc06b444b84b2316c4b98bb700d231a415c8c7f0c4e090c41187e3075208e41a5823f0a0614042838c770bee2f5c16a8035191a02540e388430056303c22580a51dd117de12c8c5b047207cc021814f127e303c2fb83ff080a31ec231894f191917de63482b90c4e090c411886d04b2316c11c85050a0617dc41e8c85191219848684973869608fc03a828e8e130ffc204840b18ee0bcc63d444d80b604b403e444b888a112c2268c7b190605542f3872709ed19be02485012126404c1f48c89088a18fc3b58c830e12465c337495f85ca32124a7c5990a82179c2778c8709ed20a6280804f233630fc1ff8c7b027202023fdc045124d09662808259105220743fd86330c5a31dc641836d17ae0b148d147fb84b220a440e8247005a00cc01e8bb7181e17ce49f8c2084b3140412c88df10361fec7e9826118fe17cc1238041006631dc8c38bb68ff71404000805d048e46145db863318fe461c63b425998e6150c1a5854504b20d1c2ce859b0a0a141c1c0831d18da1fec1b585fb060d07ce02185030a0e02cc0f9493f8a02141c0e38192927b14dc60f493b927624f416082af1ab524f615f893b92760b2c15b8d4e927735b415a8e2c926f12ec25f8b6e926b24d425b84b313b924d64ed84bf16d924be2c6848c890f17242a084870b4924b65a983c916c124ae3ae8eb6924f05a40c94925962e359a491c1e9218d183e17a860e90d716e4793403f807e21aa48ec215020915de2af8576845f010411744fd8aaa13f23e5c62f0f9501ce04580728a1f156c287462b8ad246b2224c62b0891246e34a8dd28a23156c288443f887e470a41ec62f10791bfe37f801e9233030c66947f78fee007a329c3570ca5024e1ab809290e3126443845f9a39217e248bc01118bd245624f8bc2871f0d5c1c7490f83da2faa335c5af0cd524360738bcc921715847cf49098ec63422482c5b918e1236e2da8cb890671e2c7b0848090230a240e4828a8fe309c41a342c3808642920a8c043016e0542117c633217e08ba15ec2bd058634ba1efc5b907bd1ef685e8e5e8f2b17342d28545040d1e4e37b91d48e971bdc0908ff723aa1e5487146dd842e138456846d9814e04043de417d843a15c477340cb8b62032c0be81f48d5b092c1b28286803f007c65d895c8d17092c83d417382e61f0202fc6150c0e017a344cd2b0572349a310c5710445183e066813c8baf02b419787ba8ba7222c47e85808b133c9c19885188a570c94193851e8a53444476f83290a31148619183ae89fb05ec7fe401f803e259a24dc4a90bad0eee18583550c890d9e1b3908280bf1b741dd805e83fb12ac0fe43eb81a2360a1f2c55d1fc2221c579425f91661fb409d41f99f4206641d180c880bf0f041e284e10b6e11b2014c5ad03b612a407e85211de207e200fc98f1266007c60a80190052017c0c986190c0e1d4c4ae835518c60f9202fc97b04be305402f84fd003e0fac24d85ad0c0e18543618019004a0f94294895d06aa31141d780ed02a620ca253c0c71889126e2d6855f094e174c4538edd03be0f041e285b91242126c46680c707ca11b4294856b09ba2574489876115ea270c4a145298abe)) (q (ReplayFast.packedGroup 6 0x10be1e2842e8ce3359c15a8e2689e319c42788e328ce30abc15f8d5e8cdf17cc174464f9a3e0abc708464d85660ae46e74649981a345c1578e1a8c730f0c1e2848d003d18b63168639055e0b0470446399c2a0adc701462d85720b1c5d846298c52358c1608d768c530b2c15f8e408c470c443e242bd816e0af22fdc0b7055117de11d85f28beb19e430e442f878610bc00f45f38dde007c2a44027802e009c0c98be08b37076c0cc8f2523d5157601187248ab7170464c4543951a0e2c5a244f99fbe0afc1578d5c89e30ad46b944c389862f7415a8c6a89870abc15f8bd88983008400a80f2885f135c24742c9a11610ba15ec04301e50aee16482bd1b8e0aec69c42c99b7e0b24699448584c60a1c242814f00861a1a242c28705ce053c1614483802a05b4789444d80420054075444b86c20a3a224c139025a348a216c601204d10ae379875f1e610f8e0d08ae287b30084709411982323a921c1c1a520d10d9e185826f067d0d4e1b18336869f22ac44888a90cea157428684090ed9097e12f90e68693249c19a432d9cf6058a195c36523c50c163dd8efb19850c0618a874085fb1d4479642fb8f9a28dc2aa855b14810be63dd8f5707b213c2172c77d0efe3c8489942d98972408c45742a5847208ec174429582f636d212dc25d069109663d3910884870d6c86d423f86b63f5a118c7ff0e5608be31c86371e4d07ce59084a91399072648291d70a2e039c806419b965e12fc4e641618b5a22920a6c2132341051e16a80fb9a7e01ba06dc6411055035661e86c8818b026c14740a5898e10e48218fc880fb1414280875280b70a94015403f85ba01ba01ec695201900e616d806e80170a54183800b0bf60982004c5e70f6100160028c4300720c94636805b000a310c01c83250b3616741c185430a8a00247a18b08801331a40028c4300720cac63783a9066232241928c6d0e6a002402685010a0e31fc311876b0e921f3c4238352807331a401c8c830582001403d8c42807300f46078009000a310c2ce859b0a020b4c1b68c77007e0c7c196827f050231b41c18c89176e31fc01c87cb0a16102454f8b36807f0014621803d18d2150c2a28c6f075200fc193807d04ea0d1458a407d981e00f46348c6f0752151429b8bb703a606e4515403f98d231bc1d480090a020db463b803d181e151429b8c89007e142c3178a27014a074a01ecc0f000a310c28085450a6e0e841b08c6f007a0c9c644803f00fa31dc285862f014a074c51e40a580120014621823703e60a0c13a8bf318fe316c3b586db11b21d3203ec00518860c9c644800918d21404751836d088a117c6418c7b058218a438586b3118a21141a7403f991231bc0048c69000a310c11b850103722edc61081f3029e2fcc01f8c771de6461c20d8c7f18f61dac09889f2807f32240028c4318d200fc64182c100f7092c037403f98d200146218237001206e45db81f317e630840a785010a1627ac0988c7b036a0b4c2318283204231fc1ff876b007d00f61b085050a02191201bc17b1441002601b800918d22f5c15f80051886092c1b08275050631bc63f803d181e07c403d832719121dac52f407b8a8615141a28a52807b31fc63780051886150c2a28331064a32241a2876b15a500de0048c6917ae0afc0028c430b3a166c2a28537176e04cc125836104a200dc1928c6d070600f41b3805b137500f62808507032500de5db8c6918de2f5c15f80051886151429b8c0f03a607c40dc89fa8013001462182510a02141c004819318d22f5c15f8005188600f40028c4304fe14040028c43181e2f5c0f8831f18da0cb464487cb18ee3a8c222873502c200dc63482bf176e04cc06d87df107e0c1402dc36b18e500266348bd7057e001462181b500b6303c01b81f100fa0c7c636817f0ff21f843eb8259176e04cc06a800900f501f65eb8c69057e001401e8c4280b72f5c0028c4318d20afc195803d98de0ea41258ae0807314042a08537085610b422f8ea280670e2c0374005800a016c6074005807231bc002807d17e600f40198c7f01f6206c78186db04f2316a03ec03d006631fc3138005048600e4637823f0a8214dc65e807d1842072463480fb104a216416a804303e6413411c83ff22c2316c2fa822f0102321437d819b222901f6002807d191200f4280804921260ffc0198c7f0c4e31a407d8825028e216462d85f512bd01f6002807d014a052461040a580fa090c155803d006631fc3138e77104621b400280a518ee20f42028c7b02aa3082052c005048616742cc85030a0e01240a38c5b047201a406e80c480fb090c155803d006631fc3138e7700fa31dc0528c5b028f00cc63f8651000a0124412885910363c0c121823f0a0231a444f8bf3028e0fa41ff841b01021c3463d41478c1218fc0f982d8814b001401c827918dd020631386510ce101f612182ab007a00cc63f86271cee208c436881b1e06001401c8c6f047e20f41ff827918b6194444f8bf300fa413402182d480fb00e4637800504f200cc11f88111841016e00280450be500ce0028039050a31ba002cc69176e00cc12182ab01f6207441a800518f604e402d8c850e0e0bf202dcbb7000a31ec01980fb104a216441187d900b631fc313870d081619c4226865117e60b9462d405b976e001463d8139006603ec41187d90a02) (ReplayFast.packedGroup 6 0x2dbe086913101ba09544634a35a3de28721bac5f3078a0dd400f499981a6278a45cc4b117151b5e1c68a0e8dab1b5436b88b88937266451a849b142d2abe14b825505ad2a36888823d15190d1e1c48aae8687068c1a18347061a09bc7594b6d81362bd44824b4595ce11bc23883d5207902962db80a4968741d4706437384960dcc59bcf9b06652cae2638fea964f031c592c24b118d2c7e07080e90dfa423258cc775162f07a474f4afb824237e257cc389169d2bd611c8237050d2bce3758ac8951b0a5c0f481111e6e3a0c74382e707020bb40d68a8d0cc23aea576c7a51e912ba62ab8cb695cf1b04627489587de126444a432b83160caa55fcabf0bc22cc2569c5b71583131c7e44abf87122d3242ac5b11eba21542874abd87420742555caab2236007c1644aab8f2604842a8820a8f432aac798479f8f421e7c2a8917c95571544817497b893e25ea551c22d1bd92a8637b801f1e4108162c88204953f0e244e84a9796822ce44498b3c951b03740304a8787122d1a52fc389169123be27088ee943f0e2450f4a5398722cb2527c389155929061c48a20947f137c8474a3d84c60d5c5f78eaf0cf219fc187861d053619ba51dc72d0bce1caa51cc8190d7a28de133866e81b316dc06c85ea94631edc6114a1b80ea05c47304a1584c60d7c04d828c941336846d985e71b5d23661ab88d88c3f187c594497d871a21663fc8cc88f1f135437b8aa10a9a3cc236fc1f70446070230fc5950916178661c88428b2b00d45b0448b968600d442c43bb8ace01e47bf40d9835e1d842e584d907763c548fb820b0b3a168c24580d90bc2154a1ddc1af0ec213642f385e301b2308c2d192090b29057664a8149012500d654480350f1e1b7c30f4035806a2e1c3c7861f12fa2ca41ae81a702ba27ac06784b5225a05c418583bb13f71d741a149c38d1e0b5a4dfc5cf1f261d7a4bec36112f926ee622915305ad25f63c7897d075d2676355806e92ff3aec907861c92fb087c5cb497584363d6230fc78f120e2d0c55f8035170e25fc4be89eb1f7225d43c78b970c3e201c59491df133925fe3c78ba116520d740d38fd692fb44f43c7497b819e16cc219915b1eb525d60ed81df155525ce025892692bf1c9c16e494f84ce20623e2c29705da1ba43e2478f965232ec3c7493f8b3e16841bf490584961f545d7478f96862a24594835507161e3c03748d998363abc64a8299061a44ba414c8290e2923263d59166913f167c2d08e9e806b00d459448498f52459a01accbb006a2d0a3c7cc951d5e2fbc23ac7fb0d1505e62f982ec806b11d446481790b6e00d48ca8571043e27ac7f285eb12fa25fc5ce84c717322e343ab9067157a068c87f8a5506c6447201ac17908ea00d48df8b9a806b05e410c8849113e05e423a8219109223643d584df07420e2c01a86bf0e5e1b3c55f877907321e3c480881715e228f246cca39157a06647ea8b98909305e410c88c9147e2b040cc8848919311d40bc8b9b0f5232c47a446dd82221b72419c6d3106511d623a8179118b0d8c292c21f075d11d61b0852508ea05e62228179172d14965d08361088a05e42928b25075e086450d8aa303323f5459345258a4a169a44fc8c513fd14965d0889f043228f455f81990a4923165278c0b150d227e37d875e90932e84292cfd5173d05e60bc8a888a47187c45390730a4a148c7c54259a236422c10541ab8b5a21220bcc1ab10b205e20d5c25903562bac594484786ba46e217dc1a704c6421c42341ab82f20964483889e820f06ac083912e84b305e442c81790b9e2e1c12c82fb147a2ca44648355075e231411248c98716340c4538edd142a2e1c1aa91d92192007c55f806f200a03dc04948c5835e08fa3afc35510450bee17d875f10f30d54436c5cf10451d7e43c87cf13d62cac68188ab10ea229c73e85610ef22cbc59384bf206241243678b1f08723db409090651f022c62253c225075d0bee51c8a3f0ef23ee45048a3b1436228c4538e7d2062412436791bb146109665c382fb0dda1e9c7dd87a10efa15343af8ee5003e0a9441e8bb504b10bee0bc838b174205e45c38b29147a2314464886d06aa15fc00f8d03115622444548809114e39f42e782fb03be16b45cf806f0eae1afc3c586cf11b21d0c4828171094e07d2482d1d906760cdc12a830d211617e246cc75719561db2464c5cf2379231650a889f97423ee455f487995463ee4595486d8ef22e8242cc38916c102567578c95061a02540458eb2909712146a048478ca6092c64a81c7067521161b282511069210e1c6806e907b1ad48d84835812a0a1a36fc6df157d20ae1ae81a70b9e08fc4114495892a007a35cc42b183a444436086b921ed20a63348390904b136c65248238f5a0ec20bcc1791685206e35c829b05b505e665d8b2882e705e40b947f9852e01ba3f0c0df1f5d107e146841f05151f660738061189e44623ebc5cf23c11f3e10a800c88ff085c7aa84eb0b2217c429f847e8f9b0bd40668d6c8f971bbc85047c5903230723bfc2dd05aa1ffc619474d8e821d4462c8c488e93088400647419df2162239ac39915cd1c962b882130346073a38fc5b71ef11c264b18931071225ba382c6ef22751bce37982b922ed1bce70c82bf1a911b6e28091371bd1193e68f82b30c9d1ace1598cfc8ce734ac66d81b91ac5))))) (q (q (q (ReplayFast.packedGroup 6 0x36613483a1002a458c55f82bb0f5e15a44588481176603641c48a5f149e11e459c4481948209a64218269090230e415d80150bfa125c2da8abf143a2c74597847d08f22c8456b8b1a8903210c1d0801522c60aec3d7805f18722a9a134c3a1157e00548b182bb0f5e017c2b488b11f1a0f7c00f82690902159c3e28b23024a2fec2c28b208f8b2c8c5534481957e0e8400a916305761ebc2b48f8d003e09a4458805f0bfa125c2da8a2d1466282c3e280fd111612044a48a1c84d32b6c2b483df0f0216d42e38501069a287448f830b0ec2412c13447c5945a1dcc52342bb824a00548b185fd0b6a15a47f284e50e4e1d0415d874d8b6a15a416e82d70e9702dc1ed42bb80de03c415d4735a28a210a02fc5b50b8e140439a80be802b1d2c00a85b50a36063c056805f10860d9460f8b25214e236a1b3c6bf147508e61858367121208e41e5865e802b00543a5c05f0712259c4b18b09147a210a209c96312ce0bc451e806e802b2afc3a6834d002a104c3a5879f8bc22a9a00ac0150f1b1784599474d908630e450e474b80be085c24ec843184212722a4cebb0a923cfa38ad111052e0c445b782ec8d4f07ac32f913104ca0bba134c30b06ae0cfc13582690cbe2f3224ec1e9182a24643c1801f0b6a15a48888297047a0c443e2811721160f6c8a682d483af07a42da85690b8e140418581af0796075c20dc7831421104e55f856703b6319c1cb8743239e3a3212dc75716321e320ebc1d70ec6096a0e1c1ed087a3c6a00ac05f0b6a15a45768ca90e82070c28d818f0e9e46bc4098e61002a331418e83650665070e02f87a5021215a457683a11f5630943d28fab0212007c384879e80bf15a455f83a100be087410981c308261ebc5d489f1158a0e5c0c7841b1cc22cba20dc0ad078e23e424b856900ea106c3158b7d14ae158c5c883ef1fd2442a209c1c3093a2cba0e1c05f042608742da856907421a9c3d788f90386273428d818f015a2a9c5998fb71642383452b83650e99070e1d08abf0d4e1ebc47c849700be084c10e85b50ad2069c38a82f70e96146c0c783590e8602b40e983c700ea106c3158a5703863edc1c48b7516820c2c20941c39702070c5c9474b834e23e424b8abf0b6a15a4564851b031e0d643a180ad03a60f1c20d862b156e295c8bf85d315751c560d388f9092e2afc2da856913ee146c0c788a106561d0c3a880ad13c20f9c1e3917f14ae174c4f441c381fa45fc0e144138cda158c2098ecb1f3a23b43b646a780be087424e89cd176610860c78abf1532256421089590f020bdc0c780ad078e16d428d874f0ea21d0c54c8569163619b425e909d11a21c4c38a86cf0d522fac1398f650d4e18aa210c2ad08411276575805e884316d4647818f015a146c3a787510c621e042b482731542106c04689390cbe2462139c42b17d618742a882a303a60c8c1bd405f80be297c02f8a4107421d2c3d7805f07122c2455f834d11f216d45a7875704e6274424e884308422ce2139cabf042e45ec556827316711d2e1c4805f16121d2c1d081250682088a3a5c05f0e96017c1d08223071205764b38963071a01bc0ae8b088e97085c54f405f87421d2c092822300be171c2b485b503d225fc5e18c1d108525fe1d087af0ad2295c00f8c23130e25fc5974c238ad20e8455f87af14ae007c74a8c23123e25fc50e4c23869a308c80e849d1635308e00f8c22984b07a43c089188e970e8402f874b04462444489897f1399308e1e5897e8e970e843d788f90b6a15a4477917b02a61d043a586c915df3504037474b8b6a15a43bf405f8742017c11187350e95017e2da856900be25644ae838d00de444414b831106262dbc1768aa10ffe476a02fc05f07961e04185876120961e3c5778beb003e24643a881ed1a8d017e1e5878106161d84825805f15b63f6a3cfc6ed228241ac3cf49198b6a14042e3891897af1bf45eb474b83d216d4280874b1a312b6e3a88f568e6b07a42da878115b6472c39a4c218d7e0a5c888818305ae0c94661473583d216d42b485010b8e1e042d283df087a1bf484681890e69307e14b80a908ce307205fc1e9017d1cd61888fe6845f08bc34243df83220f7a1bec37d0e6924662d28919070125fe7c1811d022e07a40d785b50a02171c1858d470e9e1d444bf4c1582421bbc269913a981f138c77645c98b921d8c6fa43758c0e18641ba4bf98dda2fe22facf350f45107e8e5841f0cfe17d2606c3c3078a1252172c2e51ed5055e08882090b22055a4bfc90903ad0d160d882690689075e75d81d70c391c7e855865f0e3d08e61858f11047225fa26bc01f09ae18e2602d1ef16652fce4dc8beb95423cc25eec4d3024243e48014b199632210a4a2c23d222225125ebc1e917ad2f667998aa097af472c8464bcd9d76402a5e1c5010ffe3bfa5dbc48f003d2ed611c823b05cd2ec677e86c4975f13ac9014205840a17aa5c6c571175d042e0858b8c947f16dc51f47fb86ae325475787fb1b592ebe2758bad9f6a17aa5d0c2970c620d945b64b9f803e44c25c6c21d03463bd4089801f17192e761b2809b20f12e6e1ac91b492570d5c66643fd8d7e16dc26f81a70ae2171c5f78c9517e219fc33c9187011602941fe846b0b3210ec495855297331bbc5954b978b82426a5c6c0850056062c3924b37966e0cd2432c57310c9) (q (ReplayFast.packedGroup 6 0x2541ba8c8a87570e340048a870012294c56743a7830a0c347f3436d871a0db21c9d06d1d6509661ac81a3031606141a1825921163acc2a681c71d1d0db605f836d15d60e4c1b6835923b20e2456f896d01290e4e2f0836d86da2eca1c2c7431d990db642c8b3286cf062c632433da2220c4c14b866f0d7a2aba04ac3590346025218bc0cd1331082e12588108413071c147415d9e5e3be205fc209157e0e84004815d044e02fa0aec38d041608240ae83171dc6283218bc15d00122afc5098a0f0b5a3ffa105c38d02ba00241c48a0f157a285a104c209067a082c18b838d093a229c0ae83a7140d0cf6105833d062f2afc0ae820b0b5a3ffc36b8009074208b4685815d071a2832104c3170412282a18bc317148200241d0822d1d06448c2a880f702423a440ae849a862f00241d08a4503a2287a0aeca41062e057400483a1044e1e243d88df7072e282a19eca3514150c5e00483a103d2469c50e420b8012290a0aec15d04132afc00483a103ee2b720aeca411496448450540f98b6216cc5c340b98cda160200ac0a11929002600a8abf074205741048397001247ec30f820b01f22902004c00901f22a7a004c15d04120e5c467820b0172076c00a884301f2002417b83891442258c4b38b4906b22fbc1fe8bf1167a2ce457481710d15002607c815d04120e5c4678843041602e43c4801507420e24510896312ce2fbc64a9187014200242db83fd0f5e40a48d081c70f79002659c8b3d161e12c46ed8e4d0012392207cc843187202e60ae8209072e2afc00a83a1017247ec18b40b9976605741048397157e076c00a8b290b622734421855912ae25744ad8959067a1e241d08297017203e41a58b25183a092c063868f02e207d4403880b0b7a2ee444b86cf01ee03f41b982eb16420c4c19482671d3a206464d87af1ca902e64e68b2903b60bdc5978365164a307412582690d521afc34780ed163a05c405c897b15d22c8457b8b1a81f30e5c0ed8abf103e217c5e283ab033a067c3a2874710b6217473e85bd1772202480c864b01f2032c3bb8fe2867b0e5c18bc61f04162872104c209149e08243cf42bb86ce3f92104c2090ae205743c483a104260aec5668f07024205342f5801f0f5e1c841528b9a857708243318bb2852b084c2b88914841308241c4879f1559082610491f90dd62eca104cabf04120a541a68cbb14810a5610480150c3e0a541c4884314822a7c0bd87fb08260bdc5a44295841206bc0f48f832322047408b801f108622841e582970f060dec18b908d04c60934601873505aa010c143833d01b60162104cabf1db22ecc00a861f02ba1e241d081e9108622841e58297164a3074888824b0eea1e0c1b6831102b61a3c1918209074a28744e6895d0f7a05ec58f87af14122c7460a849f1641082655f87890742406448188610756082437d82f70f5e0a544cb420992ba28e4597415d957e0e840ae820923f61e32104c15d08f21e3467d8a4e82bb11e41c98abf0742082454f83890296057457c420b870a2afa104c479149e1e3435c84790726233c55f8113042e044436e820904162b440ec85a30aa2220427387a30d9e0aec0bd8389152d0aee5238a33145a28bc2e0866d05751e3623c8393153d1ae657c8479957e0e843c6847923f61ae23c6c5e10d7211e44678abf16663314215878f003e256450e834d0b36339406387431372210c88c87d9118e1c54320918a8d730e4c2f089cc88f3178423c86eb154d11e623c8781072622844db447987262bcc4fb439387260bdc3c6897d05e201bc17b8cc518722cba1c9c91903ee049446783a10d721e345d98d1d15d6088c6ec839316920e8c1c481f7024a2afc1d082231482166c23c80cf167222c459e478d95f21ae648c88cf0f1a32ec55f86b9143a210c1a68b270b351ae64ac895d024a00541b288430f020a5c35c8c1d164a092c4aa83809233246449c897f149d25f61c4897d169125fe1c48341161125f668e8b0892ab3f3c34749498bce109a49cc97d0f3d16a686a84d921b216a248cc78d15f124562db8fe50f5e0532392c17100ea1c92467c0150c3d09660d182588b031b4c38988cf110e39f42c048ed9bae02b2468ccbb165d226e44d838091432c5c421488189d62a7a438c49f23b9204e0ed89148fd318e44aa47c581be303a3b9c20f17191c160908704876f1e9c1db458b828a42922c2c49f22b50dd61e183748a67087c6ce42c382860b0a03ec63d00f900f638c803c8a1f16c428744cf844214ca21fc4cf087d12764518abe89032bd48e8433da2a20cf20eacb9d03a911f62c591b288432bd462542bb8aae21c2153c5091a6d09a61b2909682af0f2c6f540d986ae0a9a02fc36117ed015e2528880802b017c00a8abf0742036402b814b149d036602b80150bfa135400f805f0ad20e244b1815680af017c02b8a9e817f052c505405f8bc2017c00a8abf074202fc0a58aa6817f015c4e6405f802a458c2fe85b50b8e14041d0805f017e1ebc275849c80bf458c2fe84df00be1eba02bc01500ae3dc45d983a1002a458c15d87af00ae3e4c1d0801522c60aec3d7805708422cba02bcabf04d2015c1a68a4080af09a41d0801522c62afc15d87af0bfa125c2da856901b212041c48a5f0e122cf417b80cf0b0a2ce456b8057168211f45558a4e8b0b01e43b987e90281) (ReplayFast.packedGroup 6 0x1a8a353c64b21e1104620886b88b0304942c0461b84261ef223cc46708f10dd630d837485f70d7c17d42a5854a1a9a281c0fd0db1070e01181c286870d641a144838042120a23ec50308f917e660685f8839313740e442a7888a0a9a1ddc4bd077513ce1d086de86a7063c1a942f985f213ca481cd031156200443a8891115219d445385610b7e12e43368f51036e1002475c38b169d238e090801f21151e163c290c2919f0e2c4e848279a7e314c6a041058c96457c082471193a60e2c4e245738e261c4433486a9051e209c16e43b58f5a0ed2228c57308a1100627d817b0a1e227420081bc918f422454047c99f722c223cfca210f3e280c3e48a48806f00dc53848c1870a1692330c6610e6122f6250894b18f23f4245dcb6900122a52149ca0318162942083c38b1405024e0498c95020e0a4a45bcdb11c96142c72c48a184760c0c47143dd831e0f7244cc1f723e11bb67dd82e50b1e1a72172c6ed054a08c63d386ed1f763c8c172858f0461216e3b0826314c63f721eec5b907b90b6616c81b90f3b3d2c41647778b1e1e722c1cb5313b2216c515445186b2069c0c5809703a5017644c858308a100c6018805c8aaf155c3bb489b81fa3fa43f380d120ed225e3bc8a709103071c8d74867972e21ec84c4863952600245b34861950a00245ae485f96ca0024548485d956a151e0048a50830306042a3485b96ce2d742bd8ab490b306bc823485194ae14ec5cc484383323d1a419cb931682302c55d476982f6159c43a8801112e3e9c0dd876b0a2115ee1f784a50b82159c0cc80fd20ba015c81287690af5207e829902a80d701ac762406780ce028a40ecac10e322caa407c6f5228501a603482ee80cf019c0358ec68473106c11c47fb89c211ba123d0bf048d071642881c48fe3275400489a48fb32c245538c0b16651ef62b8907887472da41d18ab48f3f28841cc8a0a8593446c164437d86fa2bc23b7c00907421dbc500478f997629b21f5c4b70d560faa3c6c66917e9038621e80e1147d1dde2d792068ee304c409b8cd4826b04d4690476f80121b7c4fc4735896229f2390c493092214ec2c685ea8dd706642b090008daf180436b46dd8c820b4c36542318a7a08c236bc60b0d951ae652e8b79171212645c746a3889a07ba349c289050e195c64f441196d61042328c31306fd192e1e183c5176d189e00d86928023004400d80ea8c33053c88942cd816e0b341cf45e1855603aa2e9c58f118116f62c8909482ff18641e28aa102fd160625e89348a5f16dc74941cb940a01e453e41c5839607142a944d78b9a47ca257c6fd041912561bc873f063907960f2828e84c32cac29d8a5680e3048c038806d024505fe1e18494810308ec75d8fa480bb06e40bf40418c66010402e840710ce3102000c6270ca2020445d88bd1e06207413080011ced126e24d849d896a24da24dc49b0966277a24dc9e50972276a23cc63f20c1104e13386bd1d75104652d8b71095e2e0a1fec4af13c50fc660381150dde22dc2c6853b1f590eae54183c914f90e8e1cc839716690e4e5d1899d17150e3606680d313cd0e263028ef6870b1a8c3c34347801216cc5ac432396ce052c55a425b8ae2068c7e241fb927e3b820fcc043203e03aa0f2c04317e9070615581c083a318148ff41c19a8234fc3ff8eee83531eac7a440bf9d76226a05cc4cd07e22d0c8c18d84813b1eac7b140958cda158c25e87571066174c1f780b910ea04b420840158ec61fc2004c843002a06d400483a1017e1edc04a82271005025604e849d1156224455f8095002a06d400483a103fe3e4457c87571956220a062c967147902fe04a8c390712259c4b18a3c813b02540048c39150d02561c48094813706a40f28f40812b026c00a8abf036a002404a8b09093a22ac4488015036a002455f83a103a22c0c29e87550ede1d0c76f809d0c3e07e4553409d893a22ac4008015157e0d34796817112162a9a04ac3a1160a074404a409b96120eac00483a10f62005404d8c05154d026e00a8abf069a06d400483a11d0614fc0ca91111dbe0324475861f02e2146479683c106462a3455140958742089c12d4015871202fc00a8aeb01890056421834703b602fc04e81c1093a22ac43a88a71dba2afc2d6809500120e841c28fff072e2ee40fd838d192a2fbc00a8075013619a411487b113a22ce46f0813120710e360e08abf070a16b47ff80c4870b070424e834703b602fc04e88ab10ea224455f85ad0712157c5858c9517de005403a809b0cd22cec4e984bb082214bc40783a30ee10d1e55f809d038216b404a83471ffe2ab21a3c09d012a0d1a062cb09013b210c05f8631012a00241d08297070a0d9442680a904960d94114815316da031404e8c8a870b0a5c05f8631070a0d941258c1d16da031438b84d6870b025405f8009074208a46e8436d977a2ae20e0c0bf03820024543884313de26145d041c1812a00241d0812504522afc0e08009012a2b0a12dc1c11549025605f836d071a096c55f85ad1ffe0e84421870912ce0254584425b908618c412d8afb003e07a424e88ab11222afc2af81a3055630e44a2908d03160e8c1c290dc84b72afc24e88a71cfa096a1c6c38d017d09660d190470a7a0cac1ac91d9074e09621c6c38d07f9096612c839287fb0eac0048cbb10c60d648ec8bef002a))) (q (q (ReplayFast.packedGroup 6 0x7cc013803b132d009e0f980350076009c50e403b9cfe22ac40088a90cea20244538edd03be155427d85ad0b7e05ec27e8fa1033240148f5850f06de0dac3f7838b014e47b401d83bd0c5e161c2238d9f0fbe21a43e083cd0592262a013c355004e06ac49081e683e706ac03089b700c22a9c030835523b2250c0f3c093006506ae0f381ab006a07cc0ff896912d6274c18383ff05f608ae73f88ab100222a433a8809114e3b740ed855504550c1e5a580351cfe22ac59d82c905f744f451142c98cda13f448187671f5107fe0d581ff16910a460cc840083ff06ac0ff8259a27a27420ffc0350356079c0f981ff07fe21e42aa8e7f1156200445486751012229c76e81db12a6254450c822b82f613f40cc900523d6143c3a281bd23da029c81d803b0fa2237c3dc830709fd07fe01a81ab03e61d5c43c8a1912062c020f9c5cf0ebe2c1a0f3c1ab03bb018455641ab806a06ac0ee913d1042079c7dc8e7f139e27d445588910aaa0bea0f3c1ab03ba44f47dc871083bb06ac030913d136601844da8363006a15541c589b1075e39fc455889105f506ae0d580351cfe22ac4008fb90aaa173c3d68a4b02f602aa0d5c061159201840bc8aa7006a01841aa80271cfe229c73e8ac70f3e2b140d58527106506ae0308fb912862a9c019811511b105e60308997136e27dc1cc8fa082c31fbc281407387f201ca078c89304562252046c451074e068c1a188e31d6615340468e8e80c3018407841418012276209fc00912dd03c6078814080c303c4030800912e2096208cc23d1f4503c6483806081c70eb414740b180122d4a04dc00916b1018608c81612242058408c80f10b9e0184116809b06ea2c5c1e582c90f060cf44a78aae8137173c0788061045a04fc68188a702c20da408c82ab0b5a16fc00487b318762c5c14b87751baa1f1c14881dd0162161a030c161023203c42e780e31d0604441ba809b162e0a5c1e581ad0f060bb406e80610be5038e0b081e9023203c42e685cf1d063d4c08882971dbe0f2c2a28ca105da099c5928ebf01c6054c353416181e205040788009166a04fc08c80f1001205841ba896f1479058607885cf234e079c04d81ff1a06229c73e811900122d94431896f12e22da42938b5d192a44bc8b5411981e2046465d814180122c5209fc0f102530024515411981e20024570810780120e2c59a40f182520d8447980f1020e046409e813f166504f68b3837506c20f2c09e413f86c21f3c08c89cd1a0622cc3f688ab1122229c73e856104962cc4584875703be1de43c586cf02822c7425a80cf032e04fc0b880f71d0e2b8a0a0c3610f9e04644e68d0311661fb44558801049615fc35f81f3188a20940638bfb0e2504661ba91d91479041e1ba891f147a2872078c361025223cc0838b33020e0d84094806f22ce1f3c1ba85ad0b9e0e6c2b08d030716273445388a91166033443e87ed161207a41e58b310eae05040788b1d096a046474d868303562c8208ccbfb163604ec07b902f023206540bc8b20828304a41e581e91a0622cc3f688ab0f9e27341ba85ad0afe07cc590816117f62c6c09d8769117a03dc01a8669205e16e40a0853f035a40421cdc107143906ae21984530d52350449d8251054212bc07b82df195a04ea0bcc4ef17c63d9a08cd02f0a9e07a41ba86ef0e0a046439384af04a235020b0c1e906ea1a0c26d814100ea0264047813b01ee3a1c81784af02ae14fc2a782a10f06432c0bc414186c2112c146825304ce152475d8650820f0d8409488f307760d8442c87550a9a14f40d7824f002a476487e812900de459c3e785ad020e158468188a9115622cc43e88910fda06ac32988cf019a0e2c0b080f1167a12d40a0841307360b0447b8436882701d403c8412873707dc1c580090736215c3e180cd04c604ec07b86af05823f7438c8d4c82c30dd42bf883d1682058459c84db104a432c2f94161895216b403c8ecf0ed20f1c4358034828305040b0807508272f7c59c43bb80de43f447541058e6e0412127c30f13f504161ba8215020a445a083c107144106ae1c58b4c82c305848b69070827b2c5c60e84130bd904ce38c8cbf0be50416164811101c609544af810482531f5c0948341165d04a63eb860f06c24484307881d097e1f5c0d588a7115622cc456888710021fb4469824b068217d42b0824f1d0e2ed457181710f422c244ae81df027a1fcc0cb80c7026604a458e8c45015206f440d86c10a623d943c9857316423fcc177424f8fae207430785f50682092c0d588b30fda22ac43a88911152202425f80f70242045c00f88291612256459081df07762c6c440829b05be0a1c1448bd5049e105c21190d51eca141426b48818ac2092c05482d7018e23348f5813f02e2187c3aa833b055a2fb2414c7d70f430d0459845f5868228722b9c26705c217d209fc55f049604ec466807502e20e4471c833a827b0d0412585730d9e04f474382ed05de2b8c14c82651f0a056c0158c45008a1aa4414413d849603dc09e813f018e01d405482df050d1c4e2b0813b01ee3a1c5718171037a23340ca90808c1f1f5c40e84bf035622cc45687ed11a600cc03780cd05ea183c0a080f700ea0d841a08b0919921e8436782e117a61c4a40ec7d70f9e0d044e647bd9d2e216a36fc56d11011b6624f889a8d7316dc40e46a3816a) (ReplayFast.packedGroup 6 0x25e4518037897e19b484e88aa805f00bc12c800f005e00dc7dc913d13ee24444e68077834e0d7459f83dd023500de007802f00c2020c4db402f806e003c030802f014e228c45388ab1dba200403b89d1155a259c80280f7012e02ae3e482e5169d025e0cc8e7d0abe43bc1aa8b4f012e1d5c59c857516823f747b386cf216d029e017800f00c201dc68188a71dba029c7dc900501ee02ac065cb3312ba256411840ab8b72173c7af835523b210bc1d88a3d1fba306c38c86e30f8a0aa202dc9770462016a053c02f00c22a9c0308941128600ce51e803280ef00bc00780610f3e24841728a4a805f00dc017807713a22d245108b090332228c4538edd200a03dc455880110ea22a4404855f001e16e42d68355012e2ce433684b9015646ac0de80c700ea05642658b4107de10347578de3078e14aa03bc061155a00be3eb80370abe003c06590b5114e22a4455880910ea20040bb8fa1014e3b74802819903be157c2228b2f12b6255c4e690c9164201dc58d82ad02e246ac0de838b06d600bc0b040779dba40140cc81df0b7211142d6866d015622f48d5807707160dac0b040a7819605dc3eb80610b9e0d542538355033200dc2af90b51156200400780a7012f15ac15683d30a2e13740b88096814f0d548ec80370abe42d44538edd200a03dc2e5800f0b72140405389890762024c60d8fdd1dc21a84154879701e9029e2af90b5114e3b7480281991156200443a88a91012003c2dc84450a1216b400481790cda12e405591ab037a47b41c580a700ee035c3ef87db0fc621a43f2883902062efc1f7894707a210320bcc35523b225dc0f341778fae265c50e838b00de247c49080928237093c00a8fbc819700dc0308a0b136e2a9c00785b906aa032c2b582ad07a6145c26e83291efa447a065c8a31156200443a8061158a077c2af800f0b5a2adc457866d097206dc05587f3037a031c1c5807500de2e54622839104d6326a055c4b90cda22bc2af82d8806f00dc5a64097837a0ca403a8fb2806f00dc598835513e6263c8ec81e68107086c041407380c23ee45634037975602ac7dc8b4c804f092c1f1867c801f00dc00790e9004e00d414881db0aaa16b42ea88a91012032c45380370356003c7c987810f1218c41b18369024a00244ad8b2f12ae25740cd8b31033a2c8437b8f310aa21d540398b1b1f622c740cb81711d6a0e0c04b815680e7257431883630b5a20b43a1836700e6055a007c027006a15542d681ab06c600dc3eb85d5115220240bc81db019632ec1e5863112b62ccc4ab895d1662407413481f303fe2c6c7548177001e2c843778073023600aa007c4bb114e221c76e8fc7111e03f4831843504be067c1a7800f0e8e1d1436a417982f200da08dc2a102360bb20ffc0c7019a07fa0f9c63101421a0c146828f0902099c358419d9dba43944479063086a0e740cf819d11e105967dc8b32818b3ee45c0405b96fe232c5c0403783560d8c164816503e600dc3e488f3169d00de2d680350aaa1754454867506c600dc02d80c500dd016e8778b4f169a1d5c1b181a7049e00544b385ad006a155401385d5115219d401b88ab1122033475481710c8a0c343298263208e09a45e7866f0a7a1874836805a83e705941158b0882cb0b240d583631f720e2c037816503e623cc59941f38b5a00d42aa85d5115219d41b1803721de07ca0b2c027006a15542d685d511520e2c03781ab05923ee433a836304562ccc410830702e2071c75480c70d5a0dcc8b983250e7e1d6c0b282d4860f04940cd85ad0baa22ac43a8b31165e092c7668ec30e86312458d80750cda1e7212bc81904ae09542f9861d0bf20a6c33782db04de3da217dcaeb0f590b260d58061155a0a445538061006a15542d685d511520e2c037867506c600dc4a18a3c85230184553822b905606aa0eecaeb104506ae01380c98b9e01840928f5e810f2b142e88ab6804f009c0438cbb1399021e043802721d244f406481ab19762cca0d5c03502f239fc4558801115219d445385550b7e1d5c65d8a1d0a1e0a441e390f3163505e665d817882ff181c0bf4087804e021c4e689bf00c2173c7af4073823e01ca043d13d004e32ec59780271976021c0ee81aa83ff2c9403741dd806a39fc4558369143a0b244ab895b045506ae01380c999762cc2043c08702f102ae0308ac6810f173c1aa8f1f104500ee19b8bcf06760c4c188825102ae44c4043826509020bbc1738657218900de11e8237166d009e01b8027007607744e887a712ea1e9c05540378076009c01a81dd13a239fc5a787c906aa463c5a687571156200445486751012229c76e81db0aaa01842df879f006e066480291eb037a0a4407b80c700ea324459c403b8192009c01d83630f4e0ee487789cc8077032401d913d0355032601d802703fe1e9c01a90ef07620d2c41780c9143907fe7dc8033166626440f9c993147900ee013803b21de05e60308aa68077009c01a8061007605e40ef84fb00c216b42df8e7f114e22a440486751592282c3bc803323d6143c2c383c7088e0db20d5cfb913ed009e0138259035600d40138b491cfe22ac4b08965169a2884164822a815700d473f88ab1002155401b80ab144106ae0ee80278356009c597835523b200cc4c4809313e1009e013913d139a06ac5758026807744f44db4027806a)) (q (ReplayFast.packedGroup 6 0x28f417d401ba2ce029c02d801b012e04f400d83610105025e1b0813b075d006e8b380a70036016e0138b2c8037006c59680a7012e003a00dc631014e092c1b087ad0036016c1e58269001e261406c40a7814e29c41b08a9301ea29b42968a5115aa280c8b387a901ad03d653690eb14da24cc4988a3d01ea29b40aec5a70f5a0d0411240f594da03d417d90ea81eb29b454780a714e243bc42380be814f03d402f80f506c22a3c8b38a6d075e029c09dc22522421eb207ac3610a4a2a3c53691671f26029c3d640d981b200aa06bcc0b152902fe54a8a930eae26b452880f5135a035c52840ab95b61eac12585b50ad214042e38361075e087c2f380ab017e2fd4117865b04d606c40518b94817f145c1e98329067e3df4213827d084902ae280833b055a31245fa80a30362196a04cc24b06c23abc1d7884f1966087c23a40678b6a15a40558013017d017e464824b06c2026409d85690b6a031402f822f0cb2197403382868277092c1b0813b0722245c0f2902d0d1e311209dc24b0d1640a4081815b16490266125856f01320314055851707a614a2055c5b50b8e1d34055877e8133092c1b0813b0722026414b9111124e270a09dc3610d1644444b98b2482673bcc23582d30d21023e04783f480b70d84479805a81b3022c86940a78046092c1b09167061624ac122909f0e8605c44618035031e036420d919f0ea2064400f80a70466017a08dc13d0449040e19d8169066903264d089af019226aa06bc83b117e16ac07b80fd01ad03d62918a9081af231c542401b8f02006a065c215020a0ed2064c9951816266a062c255002615a42da83df017d008e0118017046e08ec62680ed0d7e0b5a03bc3991499006e012801b0026008403b40bf87b61dfa055d1cd1785029e1e587290e3a1c8c33c86390c3a02fc75d829f1f81025e1b1818f17c215b41d8829722223b7c89e83130a3614640998183064e0bb435f915705a9016e1b1818f17c215b4280911107623b7c89e83130a361a7417e87ad03060c9c139842b121e2b9c889805a810f0c4c2f9408387960ec41d7889f052e44441128c070626007c099871480ef0f2c14e407387961e04017862302ad016e16a82dd053e1b0a01bc32502ba1472019c74f137100be00f811502fd009e030802f154e00bc03089431282009c01980c4805f00bc01380c5001e3ee4065402f806e003c5758027018a00bc7dc8993071602ac0374037806e016c01380c5012e273201bc05b105e03142d680371196009c007912b01ee10bc043405b80c2173c8de80c50b5a00dc465802721de292c0cc85ad1196264c4c8912b01ee0e2c46c806e806f2cc401380c521de01cc5d5402780c2009c02d8aa6804f00bc01b807701060d8c007818f0ada016c06285010b9e2c740b28b2f139a066c1c585cb019e01bc01384f7163619b41258ecd15c61d4462480210342196c8898d80804f0e2c037818f004d020e041800e80ef016c59840378b9e01847af805b105e0314598912b01ee059450e8361005e016c58e80c5114622a41c5806f165e12cc43e895d12b2003c2d68077163619b401b80a7164100de125843307ca22f46b886cf00ea0a641778c49006d01de125895d12b2134404f8b21050e0e4421986811ae20a6c7b2857280b7173c1aa81dd00c2173c8de85cf00b60d54062838b00de208c03089431282024a02dc82b00c2173c1aa84a706aa03141c5806f10da01dc490805a80ef01dc45188a71dba401407b835523b203141c5806f02fe024a03bc0c51f722eac57580c51f722eac4c6898f00c2173c1aa838b00ee01ba062cb090192003c062818f0ada01845568b4d005e2cf47b88e61043601d44e888a3096a033c3f588b316821fb409d86ef1bcd0326584882b018b2c240628061155a28840cc8b4d225603dc1aa83b11d5e306c7ee830f0e3a17dc1298242818b2c240308aad169a28840cc912b01ee2d240178b3d0b9e0d54062822513a20ecc69a87ad17ca2d02062c061155a2d3445188ad11a600bc59e8b490966066489585cf018a2ce48b387ad019201bc46b870f0d9e1ef2064c0f712c6259c46c40c580c22ab45a68199225603dc2e7896312ce459c3d68ae50f2e3f72055c1a706c6093c00a8f710436063c5f080ab10321d442f9861d05360b5c16d82ed04aa4552055c363034e00540c78be1049e0d4c19d830d04ad029e37b82ed05de0a6c14c803704ce3e1a03bc3af0126089202dd1d9012500de12582651f0a0cea017c00f006e029c59f80c5005e2d3445188ab112202ac5a6855f06c6063c5f085b90a3601dc5a787570ca500be062800f014e063c2dc856d0a320f1c1b18be1055a146c3a1802f006e2cfc2d68fb90192228c455838b00b601bc25d909d0cd22fbc3768b328193003c1728baa818b003c053818f0b7215b428c83c7055a146c3a7874307ba01840178037158e2ab455b88a3097622ac1c5909d00de19a412586bf05ba0b5c22f85f70e59025e2e78061024a08940078fb90b4e032a043c2e5166500de017800f0b72029c2b6851b031e14643a182ad078e00dc5a48b4d012e2ce201bc02f001e029c2dc851b0e86063c156856d0a320f1c1b18be1024a00dc03b8b31114622ac597819b22fe2c6a01bc5ad00c2021c7dc80c517522eac01b88a4810f2b1c5628ab7006e021a053c0c9005d) (ReplayFast.packedGroup 6 0x1ba06ec0dd00dd0f1615590a482c70aac0b143c385563b82169c2d300dd0936126806e85a30b4403740e981d201ba167c2cf00dd0a6e14d806e85330a6403743c18d6e01ba1dec6bf00dd0eee15586c887730aac36540f3855603ca154c2ab05510ede35e806e876b0aac36243b3995601ba1d3c1af07e507060e0877f00dd039e073806e873716144bd80fd0fce0b047ca41ab9522234400d81ab00dd07362ce85970b4602d48b28f9703990ba660082e8873330e40374373803601bc28e837281d700440758231016e0e0211ac185005507c600282af0566311a018c01b00de0afc1658e3d1a0a36c40f88e45046a00c21c8c3911ac20abc6a84391857e0ad471041b983720dd61ba82bf055e33620dcc1b9057e0ad41c841b98ce60abc6a981b91a5108d61b582350fe90e4671181b91b550dd61ba8cda871f006c037899f0716271a1bac2b519f90dce01a813b82760afc1608d7d1b16142c69640cb819613e209dc8b705962492065c0cb027624920cfc19f056e38c4711876b1c55092e12583570665079e0b6837715c50586350810081ff03fc3e7874903ce44f45218ac318162d1c65d8b2c803300640b040678032019a1b7c01916890db600c8bfe86cf00648d4403b803200ea046c01901190b9600c82e481030064040435d803212ba0e1c01903850a9600c82a486b700642d443538032107a0ebc01903ad08e600c8238869f00642a4434380321c7a19ec0191d650c1e00c8b9a8607006451e42ff8032236217dc0190fc10b7600c883c85b7006484642d98032122216bc01910310b5600c912e83ab00640ea408980320222164c01909010ab600c86fc82af00640ab429f8032247214ec01922e90a5e00c8676852700647a64291803242ba13ec0191e8909ce00c8f1a84d700647a7425f8032333a12cc01915c9095e00c842081bb006406e4255803223d202cc01900b1090e00c838e846700648c042318032197a042c019010908be00c8f848457006468a421b80323d920ffc0191e6907ce00c8eba82e7006475e410180321872015c019005503fe3e7913d01fe02fc50e40ff83ba02fc2af81e70eae1d2400d806f0742049453688a3001e229c4548809154e255c4ad916703321bac3d686fb09c6452c2ba8b1b1642128407f8f670202325c17f87d302e620da0f3c749174e02fc59941dd8e922e2c05f8b1c837b0abc5b9419f9ca6067c72041b78c12185a0d8c2af19e106ae1c58b48834329a41c58b04833b006c6a5806e80db00642a5854500da197c769802a8337324c6518c1283072cbc3558b1c82f338ac15f8d5881f708ec11b8c4d01f503be16b862d00dd00962c79126803f006411d8302803306ac00c81790036185430386cb22de261407783c115fa2bba00cc17900360064012801f01d61d244c24179817e257200fc0ef003e0f041e286150c0e16e40c140ef8342066c00f83c10c2a181c4b88981003601bc0bc86cb12f206743d5898910621bfc48980ef01a20fac6be84cd079225da0bcc19b0c2a181c3fb81790d8906764b8801b00de066c00f80190c2a181c0ce84d5221e088432586390b6e402417186cb1a6106760cd801f078a0f0c0ce84d320bd06764b8801b0336185430386c50fee20c4077819c835725c40d0c0091265066e499819b001225c20cfc76b1cb1067600d806f1b1a0afc72d419b9266003c4c24179803e134c0bc4197880a34420c6c2c71c35060e866846d09921b1201cc93b007105fe0c08dd882f31bbc31c417785a23f620b2c43b1dfa11aa04bc357012d05861508bd682bb105420e8552827b182c2e4844282770abc694850b1aad032e15f82b51b56142c71340bf86b602fc0d7823f003602fc03780cb10f102fe05f8cbb004e29c4498801b00de173c5498293152a23cc25383af1d5e0c3c131885b014e094c349884a817f211c5758cbb004e29c48c780be82370eb408d82b9058e377208dcdbf0582371a082c2b51c4903d669982b91a5d020e2b6808281af1c6405582ec81970d54065825304a206bc12791d906ea098c75785f30cde0bbc186811d1141032e87583af0036212c39190da818b3504343862c814f2a843de4037864e00da04cc62d1a8202dc1548fa50de24142049c63b1db5020e0c68ec08037026400d80a701ea0d845d281050126020c5618ba7168e463c6058a428107035c041409981ea006c053836101320edc06540998036029c041802714e229440f18a9306c202648778a950eae0e64062918f14050266041802714d9020e1b080a701ea026404140f5814e006c1b082211861035e3e7801a818b06642c98e8880ef01dc53740ab822a2e7a053c01b06c2029c8f080939092031400d83610156476406b8985012503663be8a1081af3c7c01340ab90922cb406280ab004d031600d89311266024c536402f805e024a055c7810c460f2c00d8361052e00bc48240a784420eba04cd13d0035017e02f849b13ba0ff44f64097861a0cfa033d0d5051e245c86b405f893a16045bc84b11711006e02f90eb0036017c04c801b0f56017c1258067018a02aa02fc01b06c214b48b3805f012e006c3d48b310fb2287202fc09700be006a04bc8c50037006c87580a7012e009c4c28983003628f406b815d0035025e06b836122ce0ebc08d809681af006c87580a7003632ec01389851306)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8438c8e9308e203bc24286471de6142408040fd81fa015c7f685b7030e14cc516418780ae3fb41954133877a008c07785b70872111c07484df026615c45cc90890dde0db415d818705060a0483e40fd80ae04940da809d90a21eac3778223155101ae21c85b700d5015e02b88610bfe2c8202bc057013a217402b80fd013a09ac43188bb198e379466380091e110cae0588a7a813b16dc04e85ff1635015e02b885d0bfe2a9a02bc4a504d6137c02b85711e920cac0048a9514da0e5c1af8e4307522f1a195c0fd00ae16dc299886304d62da458a8cc7058f32ec59a405789be09ac02b83ff024a28742ff876f0b05015e07e83ef094a0ffc2e081250df606642bd856500ae01e482e90251756001c43a8627234a103c5fe8d970c4a14d41d487591fde0d42135ccb115d909862db809110c5093632e8660846b0de41c2420b8416311c1608c5084170ae41638c9c82c32d642588b52826f34ec6ff81371bbd05062f486210bdd04d60cc8567242a3efa042c24d007d000600086ef02c2134c377800109fe1eac53a86ef09a6000424885a10926153c10686ef09a6000427f87ab10ba042437780011ff2134c24884310e4213fc3d58863068e110409a86190b42124c1fc8ad9047617140ed8b5316d2158c04287f907462cd480d8fd50ef20502042cb5901a60214117862a810b2d645a981db125a404c5b088d51af605c40bd84b1162a3fc4515808513b1050666588fa826b134c377800109fe1eac39084910b3e1634249853b1ff22b64084813502b2087410b814102c300247ee8a6c828327040a0886310ba29d451580c70b8e159c2cd861f08ea236c3fc8171074648020a0c34b1bc62c5209cc30b127d04d626986ef000213fc3d58721092211042d0849307f2153c11d81390a9e14ec1b2832b046a41f2095c135000e04ac0b08ce282730834111412f85723382096c1390572364a00fc12f025a007c727413588c204d2028c05105820b1c67940519a0a0ae467c401f858e3842000c4d30dde0004028812105be045408f80bd0476050434d8417003e16dc554843904c21aec13587ab04622114111417f857233d200fc001022a014409082df023e007c0bf88c9044505fe8fe80f582fe0afc07a401f817a050420b8631108a007a0bfc0f5058a36fa0a0cd41018a47f4027852e814b05044d140018536014409082df022a1bbc269823b00020cdc1fb86790dce199c2c6853d0a0a17aa000c7f90242134402882df022a047c3778605014a006c084818109a61bec10585fd094205fc6f88dcd1b86143428d8caf05161b446f990bb000210146f7451b8d060a147558ce91bde04e420387f08a1b0a1c144907b0d0640b2250c365108a46641448723094d082e00d82230942082c4328365108a071c62e907a814b181400d83bd15523db405282230a131d3c61345058036204411144d184760c0a19bc2d7020219fc396405180f6134c37780bd00a2043c39787ab0991097e0b68336821f105c167405189a61bbc13e8115023e02f43fc82a3021e097c1dc82a309a61bbc13e823b00a216347b786e706260402028c7f90dde134c39682830e5e1eac05e811f022a043c12f82a304fa08ec268859f127e0c9c0288623003d01460288055229e04ec66089eb170e034428184b116ed140e6c182c11ad113460908115023e1bbc269848d04d614ec2a78231050217ac02881d3044509f632084d084bf08ec7f585b715a610e42a083f70c8211b404080550685043e11d804d021e08c42db825f04fa3bcc14944ff8926124429d90f8889319e486f416188921dc2051c65702c101ae035881f014501ae032806a85b30b64383870b1ce50b6673787011ce1086e10d8ed705b1135e39f8786826317341d3412b826204ac66d4461825e135a09acd23027204d222bc46108ad13f610d8f3089ef002450144dd9dfa18fc1dc40f1886619ac35480f089b704a44fe44d78892348c0938d6889ab19041da435d855207a41ae44af8c8212ba264c1070991134631d872c899700240308b62899312e453a44c18b3e163c026805508d912fe1c58b4689730e1c53844b399ce1432155c1ab10bd073615581cc85d30aac17440eb855603aa125c2ab0bf501be125806e895f0aac3df41d1855607420dbc2ab036d0266155809889530aac41340a78556029a1b7c36f00dd031615580c4826704cc0374023804601ba1b3c36700dd129e4dd806e89431ab4037401b803601ba24ec2ab0dad07e615581f889370aac6e0448985563e5a070c0e100dd0af615582bc890b0aac8bc401185560042241c2ab0d4507ee15581fa87270aac1c9438985560e22240c2ab207d0206155808088eb0aac36d420b841601ba22fcecd00dd11463a6806e85770aec03740a9815201ba226c2ab1761111e51f806e86070c0c03742ff85fe01ba221c2ab201110de15584c0886b0aac2ae432d85560cb2217c2ab22c90e7e155839e85870aac161442785561132211c2ab0905108615591d2883f0aac795441d8556121220dc2ab0b1500f6155803c81ab0aac06a44178556314a0a8c2ab02a11056155881485af0b5c03744138556214a206c2ab123510066b8806e87fb0aac61443f585563e921f5c2ab18010f96486806e87c70aac806402f805e01ba1eecec300dd0f4664a806e879b2fbc03743cb972a) (ReplayFast.packedGroup 6 0x2ebc27b404f836a13cc3ab8397177623944418669069a06643fe81bf009e01d41d0801f03ee06d47d585c3001213ac39886cf0f2223f44808817026a401c7df83ed077e018c20181e1221a24a40ba8a7880af0e84431404f83320e5c5dd9056807f350401f401f810a001c027801f184e01442fe8057214e02760c785090b6a15c43a086df18ba0ccc73091c481230e84264408586ca013a041c6a91475015e027801f031e15c42da82fd001229b40d38359010608e200fc04f0ae200241d088631262015c318801f09d647ec10e85eb10ba1644085401f809e015c1d0801f0cc6217200fc009135a015c00f8a890b5e0e5c0428a850866127c36c8fe910f61fe403d8400810b015c00080091e3a29b202bc3a110c600245448559009e007c2e18a71112e26f447d88fd11fe21f443a888d00ae26b4048808510ba078c57f855b198e10c47858a848123002454485af0742001c24b84d309ca2a141958b1308664054565812719a1021602781a3042600244988571040a0d9430d825b008a0614471405790c615c427591fb043a2eb442e40518ad216d400384eb0e4e13943a080ef08a21d2c6a0404f8012280c02780090742218c1a6856700a2225c2be8a6d09920eca028c0090f1d013e0048a6d072a0e5c00f80090742001c42e8a711a163fd460a83990bce26b454291fd05e2127c0688d68803f00240038a80802f1bbc27f4007800e01444f98051009e007c00b8007135a27640d4809d136e1dec4e6824513a10146027801f002e16dc048826102be16dc048801f156a47e458a404f800e09ac2db89f7012222ea024c7190e460b7482a854f0029007e00f800907421e3c264401f800e007c012c0091359007e03d83e4802f007c00b8009000e00948ca89ac804b007c27b8016803f001c2db84cf0a66265a00bc007145646544ec400784d6015c04e8295002e28ac26f80070bfa09ac02b809d052a005c2ca88b116a601e40928863117629d43ab817b003e0ef401280fd19da47a46d340258b6205ec4378fe50a7616dc55486b91d261b3c06383c7209e143a00fc057013a001c7f2853f1e72132200bc0071fca14fc02b8f39002e00240038fe50a7e137c02b809d09721c241de8207223616f408e8366802f001c26f8ad100ad001e02b809d024a001c011830302fd001e00b800700ae027409284df099207a41068e87176a14fc0d682ad1e92055c099878305da1c642f980c50c8e009200bc017003d00b63598cf2803f0ef40424017800e015c04e85b709be1324817853f1e92005c0959045008e011467b86bb0e320bbc13c83ce802f137c1358057013a0a540038049005a005c092844503f20134027801f00a204b46cb8d951b22101c319824680a304bc671401f80ae09ac04e8295024a01240fc8007099240bc29f8f4903d21e142db85c7003e0384028401f80ae027426f8007099240bc29f8f4903d21e142db85c7003e038635d871908b60bbc13382728093001c02b85b709be15bc74a868300920f5c2bc9139084901260248e95000e015c04e80e10e32472407482ed02670a8426440e9855a40bc26440e18d0601240038057013a049426f8a3b018a1ba4371823701c20d740c340e18b6e171c21e846b07aa070c26440b1800a0abc15b8c9c809303841de80070ade015c09284df0d06023c01180851d0e00aa003c049077a001c41282e300f603ba003c04900ae09ac04e8295024a0ef4042904d000d02160748084800f015c2bf84df013a02c407e8006816309ac02b809d052a02c40048a7b00f2280a058c26b00ae027414a84db00f202c453940fd90c212941954049824a015c02483c50406080407e826b013a0a542db85c701f604cc0628d3f0d761ad416f80bd05c6105c08e833d0a0e04e42f2872305164134188893f04e60e9c0bfcb15001229b209cc0fb0b6e137c74a87310d2219e449f831b05b904ce0bf81330012090c536413382fe015c04e82431629012602b8201013a137c024813900ae08040248133002e049400981870d6a1aec04e85b70b8e34fc22d82730991061e01c839f01dd05fe02b809d099104e62608381099104ce00b80cd8c1a180451b404980ae08040098017040616dc26f8187009204cc23886bb0272105a024c18700ae080400982df002e080c07e85b70b8e03341eb8ef300920f846a084a90d6a11640bf40cd830e015c10082df040603f42db84df08da11bc2cf843b078624fc35d83130ea603347c78352819b015c101820101fa061c26f85b708da0f0c49f826b013a0a54190831f14da0024066861f0d1208ae0bd8a2a830f015c100812500260b7c00b85b709be171c161839f009e061c23e846b004a05941e1893f06260d4a0c3c6bb0d6a116c46e817f9f9609ca09cc22b06162422099c139078503f62b483df0a02015c09285b70b8e0f1407e81331a7e2bf47868038826714042e385a507860474311815681fb04941e284df0ad2015c04e85b70b3e174c23686b507a603ec07e80bd05520de408e833d045e3f9a07ecd3f006e0dec264409d843246fa02bc0fd00ae3fb4092809d000204cc26f80011fda10e437385b702fe3f242368d3f1de6142407d82dc82ff10e426f8fed0002061c7fc85711e9216dc1e282c3009e0134235864f0e46381c205840502fe34020c3c5711e92137c21c86e70b6e)) (q (ReplayFast.packedGroup 6 0x29d45b1806110ba22ec7dc82c6803307a43118019070105ae24f816a84c30ab416d425f8c7a2374168803d09f909763a1845e80bb033c2d98ae915360f2402e42458a223ab48f5423999fe1692110c463077507e643084a3065505ae2d980cf10e216140b8887b11d904f609e816a83bb15c473041d186da1fa20dcc23b054613f20d8c00723f9068e1e188c08343049c8c9419d84be0afc1628c46827f04fc498418580ca00aa0bcc381063905de0bb8be705822f6a0bbc2bf059632720afc005056a0abc5ed415d806a289c00489fe820b140400d842105ca0e12069c2b502f10116069800d008a04141108a8f017e29b2069c0450036041406981dc827b0afc338410582be006a068c31714fe03444d440f386d60e42034c0f3020901160d1804502ee006c034872309e101a600d8177008a04e40ae806906c204f427881b1017e006c12185430ed613e41988327067e30bc13a8e61037105ae33882af1aad057600d804502ee00340c2806906c2068c1d8818711e606c43938723093a07441dc87650d321a5c0ce815d00360e441b581a1004e29920aec01b0272067409e84c3064a0c9c81a831d04a213e40b6816b0b4a16ec0fc83e702ba3ad412280270ed62a4a09cc1391ab107e600d832709f20c944798187046e298428e856b0cde09d4122802714ca01dc5358215047207e2122c01b037306e4521419d80360dec8a38327064a2fa401a8ea30195061e0798d64830b1904034c04502ee051a022c17700361a6c02280690771011634d801b008a18f41dc4045803605dc0068a59008a08641dd8723048a2e940308a9282bf06141c68a80808b01140c388c90d8d0116022869b02be006a022c00d02ee006c0ce81770036068c022869b04ba352a12fcbdb05722f4212ec01b001a089439183b90c7a091e104833a833b0eb46a540458d3600340bb819d0c8218d431e8045048b006c3798d450ed6352c1d68245058a0afc70742459ac60ae46a1419d8772006a022c00d02ee006c1dd804500d319040ce40458c7a1904302801b075a1c9c19d804500d2318405f8542808b18d43208045048a0562034c6410c7a0eb408187270e320a8431a8641047600ac1228069052109160a4828e8473009c119c23314ee12ec4d34233896a12b44d241f9a20204f20d9c231017608cc12f81ee82ef05dc36e86950036013422189c105d905de00d843506c212740e881b30d3605dc080804b0c7a0cea0d9c01b23fa0d840d991e701ad06c600d87ab077500b601682b90361078662b82b9194d06c60d88cf28367192400d41a984ea0baa079c2bf055e355206bc01b01de051c06b81a90e4607840798611093a11a4233868d0366037c0fc822f065e081e136828883f306a40f080ef01ae03cc0a3801b093a11a42338723007a078e28c853b0a7a450a0d9c1e101e606a4077814700361c8c3d381f106e2078c78e801b0022109c0d981e586c20a240f2856b04b9078e0a3849d0c1a182c0f883710f0e120c78241e181de06a43d387ab01ae18f400d81f1028e0dc43a9817f0e761cf478281ad06f6120a0d6c44501fe2e9405f800f14d503ce07781a90f4e035c0a3874f035a03cc22282dd01fe2632079c0ef028e035c0d487ab035a44f43d380f3174e2e945218ac30eae2f2c5a38f1d165903ce07780d700360dc40f880f30c7a0ee477e80bf14da451c01341ad803647f43a7801b090a0b72079c01b01de06a406b81f1028e0dc42c885a301e610bc0d6863d0d6a03f41b08332835b06b40a340f383c203bc0d4801b028e02d439180f30086112a0f0c1a90f4e03bc06b844501fe26343a782dc835303bc06b863d003607c40a38371036e0eec24d823503c206a4742808907f906a60a380ef01ae006c1dd84630c9e00f470381a90555078600d814701de035c1dd846707c61a5c0f0803d03e20dc421783fd015a146460b87ac83531c34381820681af006c0f8814706e203bc06b81f906c208e40068245035218d40f1833a848b006c0a391fd08c6119c021804b20fa038c2278c9b0cba20d211cc361075e035c0918224846b0784226412386c2006c077814703f2078406b81f106e20eec24d82351c0e326c20a840d016a3db4008812305d908d600d814703c20eec231820508ce193c24d81ab0f5207c41b886690e1a1c0c14781e50ade131424480b51d7e081e6bf82b31c2d081610f8f748233051c00d803502b604620fcc36101de035c39187ab06760ebc11281e3838e038a08cc64d1539035e06b83610675035e0068147009603bc1d681190206035c0a3913d00960eb41a4814f003603bc1dd849b0a2e326c22541e188d20eea0dfc50702ce3c320dacc2b1812142c61b411f87f2047c24741ada3fa006a0d4d1fd0bc211a405a844c83470eec00d41879192006c0c3801b0e9247f20c3c3bb007d06161c680d1135905fe0e88c1082eb1a6c0afc641077104f66a982af1ac504e61578d6a826b03d400d41338b3204f200cc23b003104be78f8f16819b1844066410d821a44d2096c1fb0035049e39f82348217051490640a38476028a07ec23d0e7a0402074c623059103862b7835a810b16cc43340638a0e108a00bc4d30242005a02bc01f09ca013c00480071502015c542849f1cda0e947284057803e1f2a027c01f009e009423f8546809f009402b804f003e) (ReplayFast.packedGroup 6 0x1d3c0d640038476092c05b804b090202ac025833100060cbc13987d5046102ae11d860d0dd209343a9818901560bba071c7b70c91009e00d8027097d035670e82b91cb5034e45c8b7a819b0eb400640cb808602cc0c2409999760d5c75791d9061e00bc1dd80a704a60262064c63d0d360ed205ec28d04ce0a3c12981f301d102ee71f82af1c6902d61d48e6280e301c46878e67081239aa038c0711a1a102c7344071880e065a031c6790f5901260cf82c1037900460698138800b00140b6803d0026013411e80b50056006c2d18327064a0d84008829f007607ba002c013003600f40228327064a11a460c84670c8200d4031800500e208d43d387ab009101c62e385cb0091001600282af0335012601e801b002601341b08049078a05141d74049807a0c9c009804900c70d84192823d11ba0de401d82cc80931eb438c82ec802700f418f8045047a018c1878049008a004c232801b007a210426184d502be3bf40318071095e0c34185831f075e1eb410c80bb03dd02be46780c880e3006c3d384d5095e1a5c8284063807a0c7c1d7801b002601540228465064a0c9c11e806309aa12bc1c4849b10821a5c261815f04f205b418e81ed046207a403888491e6214f47978ef30706043411240718036057c26183af047a1eb43b287490686179403882ec80c700f400d801300aa011422e84650f4e1c8c3d587190d6a02bc06584d7206a018c2618279017702ec17640638042011435a823d00360fac05e8062819700f400987a70e461eac38c80af008a08f418982dd05420332057c0450d6a0c7c1d78055047a02bc189831105ba00ac1fd826d0cce0a342a8808b05aa01948178224815f011400d84d7021e40d42618f0d02da040c0f7406980d2061a009c03d008a01f4192831f00360c9c320823d006a032c135869b0342210400981010f4e1c9c38c8127020a02bc06a83110526048c07141058d36006c185827105d1035601e832500360114193807d006a032c00980af062208f4320869b02022104393858d0dce1e9c0938719034209ac18f80d501c7038c01d810504a20982082d1a501d1038e13382ee81ab006c01a82a1019502be18e8021021d01f62dc852a802700f4189810f00360e243938013017a1c64309830f062a08f4174806384ea0a44095838e807b006c031807d028e00fc34d8045007a18f41f180fd0e4610b406a85b90652078a03ec0630a42018c00d83ad00fa01148fe8437029e038c077873d047a006c14786790cfe02bc08040e3803601f402280ef23fa053c21b83ad00c61cf412b80af8546107418e407d875a018c39e801b00fa03bc057820b02320de41bb810501c618dc05180fd0cba0bbc161828681c7006c07780b702361224071411b829e038a082c43b0209046603e80ef016e006c10580af075a018c39e83c304960ca41fa8105083a079a082c6030b4a16e43a9407d80c6006c31e846908ce118c03e88dd06e207c40828f05089a05943d38c2c820b237406b801b007a040e10082ec80fb006c03e81a103d2035a03ec46708d2018c31e801b1b8a0f8c07e8723085a01f43468003065203d428c80d70a7e08540f240f591ba0de478240638236011400d80630a0216e407a81030b9a0854082814708ce3064025842f1e4e0f142d1900e820b03d40818215075a046c02280630a2e16e40ab801b0342035428f8f270a7e083416f811d205a0a1a081c0630236035c08180d58036068434d80450b721404233845908ba19542d283790e7e041406a41038236035c02280630b72147c79381690a7e040c093823f0929040e031811b008a16e479385390a3e05a400d80d70342055c08180f5044a140411e84571e0a048c08c82d502b104660b4823d032202aa07ac11b008a018c00d80f502320eba07ac46701e904662dc83210a3d018e08d8045026a119c22d8469039a00d40ab801b0232035c46e837903421f7403185a502b606d208cc11b008a04d4233845b08d207340ab801b223604640d088dd06f21e5209ac135039b055c081811b008a006c1d681cd0d36074c19d83491f1e014c0c5828e83a701140e9822501ca0d2419d41d3803602dc10a8481067507361d681570036035c0a38215084e056c19d41578236011400d815708d211940a3869b031604d41d682468317438420f4157803607340a3815706f20fd4093802115d612520abc11b039a051c00d8655033a108409a83ad0c620cec0e3818b21a6055a0e6c11b039a011422d820511ba02dc1bc893d04223c142a581d2842315140e9d13d0036122424081cf075a074a102c1cd14aa035a0e6d13d003616440d080d7028e08441b181cc8343168c2cb859d0b220682081c11b008a006c2e388490b6e040c1028463028e0674093845703430ddc2104123816e405a081c01b02361eac24d8389008a16dc42485c703420cec08182950432179c2f281230d360ed420f87ff0c7e45c41a4801d02b6105c7c7819d08da0c2c21484390eca42c214ac3af03430eb41aa81350236006c3d58389008a16dc3a488490b8e118c21385eb063a14dc29f8f390342048a08dc01b023603bc01f80b7003608f419d8169009612043ea802a85131de459a42799e1a1372135c723108100a658a826b10c2217c53a8b6300c2217401486d311761b3c518426b962a09ac37b8a3084d7))) (q (q (ReplayFast.packedGroup 6 0x11411b801b04ea055416a8149013e0bbc05f86230f0602042f986f50821003e1b08005001e000c0098027001a053c11b80bc801f004c0018027001a0514002801b04ee0bbc17386a10cae003c38e89c101263a8437c863b014600cc01a823706262f643a18f6f02a624fc064846b078e12cc1218b2c800b0014009c7490005001600680270006006c00280ef007e02dc0a9801921d2004c066803d06663dbc49f816308d6467c0d64013800a004a00cc00d0006001401f8153003603bc06a80b7004e000c89e801b019a00f47b7893f0666012c0b1846b233e007403987ac800b03a48b34003a2ce001401e801b019a000a009c0d50035000e1998335000600fc02580c4800b00148b3400f85020ec2002c01b019a0034002804d001e009c3d582190bbe106c166839f0906009c42485c70036306c17382ed04ee12bc0588b311cf61a7c6168048801f094c002804d001a08dc00d841b059a03ac0f9826705cd001600680cd046e006c00288490f4e0064013837b1ede24fc491878104a22104112837f0c4607b41188055034a1764009800f08e63bcc20c80bc801f06942ec802704862cbc00d8065001e26b462a8a80802708dc23880bf1d460a7402f4005801a033400d80130056171c3d581ab043e179c2ef8059000a0f0c03f847102ee016c0348eaf061e0c340d180c103dd01a600d807703061f34057400580b2033400d803900d2001475780f31611016602c8039000a0dea02cc02b048600342ef85e50bce1eac0d5801b00fe016403e8471010e01b203ec2370036167c35281fb0186188c189832706e63cb477980e11d4501b600d807f001a177c2f387ab035611c403e82f500d901f600d807f001a177c2f384710f5606ac151807d1ada1aac4f3407d803600342f3807f00fa1eac0d587070e161c340868d8705c6195c0498e990df1016600d800d0056179c03f807d0486094412985df0bca087c3d581ab046e0cc4192893f08e2021c02c837f0c4608c40c98305011e19ec0368707021a0a8c08f86f880b3006c3c1806d0e0e1c2c386810d00b2361a043c9c9133e3154533407d81ea360c15f8bc08057094c0138237007607cc01b837b04a2004c00680cd0f5a089431882a1089201540154013801a08640138243002501b60c18d6c80cb0e4c06889cb1ad9016e02d801a8077006c013823706c200dc1bd837f03da0ebc892862304a208c402a8065007624fc7b78265054a0bbc05e822500da09ac2ec87ad001e1ca434180bf08e2034c4f740658e3602f202ac2d50116089201dc251046e009c01b837f04620d8449f8f6f06f6090c00d8265054a0bbc03280bd04d61eb44cf87290d0602fc238823301a500de8b38019804e001401c8379006e094400c403780fa015401b831f004e001401c8379001a0c9c1928237007500de18f8027046e15b401b8683014202f201dc03b0449015603e8005064a040c323805507d2009c7518825046e021a03ec7ad021e1e64002801b064e0c9411b802717e61bdc3238373020601f42b584ed0209043e3d68027000a00e41bc8327064a08dc3d1853d054613f43238372821b006c0868d6f05823622086c2cb057e395a082c411017d040e00d8035064e04ea05fc0bf01eb0b2c28140bf9c9e0afc6c1405b80b60b2c15f8e4480b735941608d78804f016c05f802680b7016c5364027804e2a3a06ac0d505820632074c005019a006c19a8003066501de03b8a7081c70fdc40740db8ae2073a020cd4b0c921a6c02080db05c20ee431f86350e62237402291fd082605442748f5310c6052c6778dfb100638042048ab081b7036c34d83b881b70af406d4041877a1ad435d8d4b0c921ed40f0845b08c611a411d88dd01d2452413981eb008208ec05b82e104ca1cc4015827b00960cca020c3bd1a96192446e845b0f6a11a400391670d761ad411d8463229209cc0f480e308ce1114143828b06ca1c5c11380410572372a071c3bd1a9619243da88dd047602dc234846308b61aec35a80e281d3068407a40e3a29209cc0f582d5091101067268d071c36394470f80411cb9029601288c90149035e5aa89d716ae2acc5a8857b144902ae31b80fc80ff05d40038840802729b40308b2c800718f4198800301f6051c32a819d0d360f8c1dc80ab01c603a4009832f07620ebc21687530e4e1c8c38c80d703e6070c39c807f00a606fc7b688e10326071477540138662000c05580e91a96004c7b740e981c602ac1988003028e1a6c1f184a922e20cbc6a5872304120032071c3310006051c34d83e30c7a0ee405585150a26352c06bc727002604b423640ab8662000c0a3869b07c6352c38c863d0772001c26481b90f61000e055833100060eec0db83e304420dc40f8846708d21a5c0b2842f01d2192406b80e281d3059c198919502b60cbc04485fd029e3122055c00306621924198800306e207c408180ab01d1040e31e86130d2e1ad419685130ea503a639180e9065e4842074c63d077211a4198800303e20dc4080873b085e03a406bc7cf01ad03a600183310c7a0ee422d81f108d20dc4080873b0b4a10bc73d8739000e1ec45818bf9227d02ae3918331065e0ac2001c3310c7a08ec34d80c9016e0ee4231845b08d2000c12f80ab0c1a1c8c00387b118220334103822e815702dc2408003000e092c11d834f0f62) (ReplayFast.packedGroup 6 0x15a43a080a302e206447bd880b10ea20047a381bb20720d2c3c640a38042033c46d862b19bd009601f8c33028d0086012802081430aac68e801d00b201c657580708017031425340018002002a04ec595002300f4020800f0089002e008800b01dd00e61098f7480531cb417180388007000c014409b80060a22049c00303f1023e001813e8117000c45d408780060502040c0030b0501fe001809a80fb000c09440778006041a039c00310c101c6001889880df000c42e406d800624b2035c003074501a60018322809b000c1a3404780061c22021c003045100c600182268047000c11140218006276200dc00316b900660018b62802f000c3d840118022134c005887680230004377801104ee0baa008c0070016000401c86ef09a608dc02681d100420454076400b80060064269800b0e461c5c00880170bb616345ee8c070445006600d80170032002c38b84d30b1a12342a787230022176c740401b800e134c00587230e2e13fc008810b002e16442c7800100060e040a384c900f50066005871709a6163424683f90e46004485084ff11f2052400c81c720590066141828506760a141418ed50665005e00184d300161c8c2f4853b002e09240a0400b801643ea008c5f10bde14ec497400f896200c2005c00f00f6002c035400f800e134c0078bc9001600441dc86410c7e000400c401180261a6c1e0814700223be41ba84090279002e38c800f1792134c00384790016000400c804d0dba1a6422184908017000c38c84d3001612342c6800f05a6454402180b305a2001c00d82d7004617ac0a2810b07b20f6c608833b0672011c1b28222808f16842cf8203026605e2011c00f22a2006c16b853d01c5006e38c84d3001612342d08109001e0b4c8a8804305a20edc5e4801308f20a3c3068357004605cc001801a8047000c189830f003704840c080708017000c00782d322a2010c5e4847909a6001c29d83f705ae002c2c885eb028a042c10080230445002e5e481150a9e14ec05980c7002604242698007014a39d4056801b090e177c0e780470012007c0058a8b0756072c68940478b2a0a9c020404389a6003c5e487190212124c24883f907ee16342cf85a10882454416b854d0a9e0b4c1db83c10026010c06e828f06020cbc07e816e80870b5c29d82d1076e001c05283db1cea008c023817300de000c003804314ea007c53740478006001c1898043008e29d2021c0030012187c04d8129100a2cd2011c53b0a9e3a02007c4d3000e003c02190fb0e3201a40368b8507b2008c3f4406d89a606c4034c143029e1c82007c06b001e01ea023c01f117501060018b58801f003c87d87190bca177c02080011a7d010607d84d3000e171c320804704fe01fc1dc815f0d3210fc8198efd09221d041fc820102fe06ca007c4d3000e003c2f8853b20660ee43208040801f003c320806a801f134c38c8069014a001c2fe817f026e0ee434d8147002209fc02a800f0ed602ea034c00309a6001c08980690e3201ac320806d07721a64248814900aa052c42e406d80d601a438c82cf022a06a2035c001028d01a60018113175e0fc2032c07b06ae0cea00cc0190852004a031c003098e004c024806b00f212f41118cec80bf039c03d83cb02b20b7c0a3405b83d21b9201bc003006d015600188628097000c0248ab5000601243d2804b1f5605f40529163000e00f402d816b161a09041ac809c8097000c084803d0092004c02a805f0446016443080030ae2029400380f900962e1c3f5887114362c42025c003014a001c025809a80bf00f4009861f0006001c02d8b5900061e945d7822b093203c202dc0030212218202ac003021200f4024801300aa187c02c88610006001c02d814b16ad016e0018ee70a7a1e9427585ef0b1e1e6c3678baf1f12224c0bd8a2880b3000c55a40558006012455a8003014a042400387a5007a004c02a8b5516b6033c1e482a71bf60bcc69e40558006029401e800701f2004c02a8b5f00962d5a02ac01307de00f4052800701f201242bd80550fd6204c438804b00ea06540b880db02b901560018109000e1e9406b8b0d23421d843bb404b819e16141e4887b19a10126001804906822c52024c009068229b2022c003145500f60018a748077000c59a4037803e1eba01ac003045900ce0018b14806305ec02e402d8b6a458c0288f748057000c3d740278086011c01f401d8006132c53a401b8e7e1cec19c40198c9e381c205802c8027000c195400b8f4a002a007c497014a1e9400380391a7e09f41dc843f001a002e004800b003e1cd2006c00302c1002e00480070f4a007c54140058016000c45d8005000607dc8db400b80122a3a002c00311320e5c0048e47075215dc3348a1514d9000e0078013000a00dc013837b001a21047b7893f001611cc323800322ce482c77982370f5a00cc55081b8801b004c013800b088a0014007803706f624fc7b782370006138c23886410d36086c12180ff1661002e022800f0006004c002916700b6006c1b0862904a2009c121803706f608dc89e82a3001a02f413b80190f0600ec311878921d200cc0c98045002600140078037004e0da400d83a103060e7442b8031107e1f0c6ba800b1a990066009800504a608dc01381010856018a006c013004e0014007803706f60a841298003001a)) (q (ReplayFast.packedGroup 6 0x3422986a90e6500768fe80be801b00140048595002a006400582ab000e01040678885101a47ac01981df001900460028009002a006400582ab000e01040008073093e033c2ab80110e4a0172007c0050012005400c800b0556001c0208021029a3d8c0228013001e16548b18017800a002400a80190006002c15580070082004c0108045001e165402680cf000201cc02a856700f221cc1e387bb0e8602b42b4849f01161d5c00b8669003a43741a5874103222fd200ec49f08662394473888710fa3f8422986cf0105005e8598fa68017001400480150032000c37d802b002e009c039801d02422d0c01981af2322411c01d853d14ae002a00ec0050012005400c8003004e01cc00b86fb005600742db84c7010d00760028009002e005400c80030df600ac00f91630046001400480150032000c37d802b003e005c01380730042010425b80cf003a063c05688db19863be4012401f80aa001400480150032000c37d802b002e009c0398021008212dc067801d002619b4026859500da027402e8d1b08aa05c412e401d8ade02e200bc0030df600ac0028009002a006404580550eae005c03981132426006e03780451796007a00ac0050012000c045806100de16b4019883b001b32ec01d4003800a00240198003000a0024047903700760e2c1814003801a00140048003004200cc00e806f00e20152006c0050012003401080150096006c04c8032803700d400d83c7002a01240378005001200340109195008a066427085b703b601540098563005e1654779817b10aa00dc46a834b018e1a4423880530d1d00be0068021006a023c56d80d9014e00ba00dc005001200cc3b08005001200340109195008a012403784e10b6e023c00d8595006e11b406380df01ce03942cd8255069623a403b4037800a00240068021232a01140bd84fb002a012403781990026015402582ab0cda17142b184310b3e10e4039809307de4144367847b1112222c33a894d0a6a1d9c288401b89c216dc2eb80ad0f760624194834505f6405c1174015801a008400285cb011e15bc27380150df600dc2db80350036187c28083d315b602241ef80d902ca04040e483f3087a095200dc0050012023c0068021006e005437d8055232a15bc79e88ef006a012403780450036031c04f803d07aa00fc12c403d813e15bc47785b709ce1fec236842900be1a640c54037800a002401980150df6003404c8020803706642b381db0b8a13ec2cd91eb02f6091440388d50ece22741e3809f07da006a00ac00d004201540028009014200ca006c005001200cc3b08005009200240928d1d0556003400a8073186a00ec575804500c6002a00ac0050012049423b8aeb010100363b08005001201240378125011e38dc039800d0b6e22c426c8023025e069c1ac8665190200ec00a824f061a09bc1c5836706dd0036002800900820e6c00683990075009e0138035800a00c60048032804f005c0108cbb004e022c002800900de01ac0fe4027800a32ec03b8027011e098c1e880a91836025c0654027800a00240478307002e00840458cbb01361bec23b807705360a64018885904c60d5c1e8807b079a1d8c3ae80971d5e019c64d868501563e6401582d9004e019417c8348806312ac36986fb08ee015401580951bc239747288ca700261be42f18130802f022c0028009002e087410b804500de0df400fc03b197600ca00bc005001200cc8fa8068800b29b4002803d06ae2132002ca6d006a004c00f81a70062022c01e8055000a008401b806f04262a3c00b84bb061229c47c180f706be005418c8e650086464403940438042004c54784bb116a229c018808b011e11dc74584f509de1b3c16e834f0cfe1caa01bc0050062022c01e801f03ee0e5c02180371c8e0d7c05a400580aa00c401e801f043a083c00b800500dd00d600f8031007a00d40378055009e008410e8046809f00f4018803500de022c092804300ae00dc1558e951f6e0bdc5408073096e13347284035803e023c0464031803e2bac536401f94da32ec01e808f003e00c401a811101220bfa00fca71007a023c00f804f070e00ba027c01f0682008a00fc03d14e2022c00f82ab1406013c0378c0b00a9013e10b802105ee1b3402a401f94e200f40478d1d0116013c00f83951c8e0bc41814047802e001201fc03f0cf607fc015403f8bca179c0158f0103fd009601f863d0049006e2f28948801b0494438816b02e200841b4848b00ee077c00483dd00fa43d43a180650065002e010836900fe033c03b800900260034023805900a2006c245801100f6117c3a18ffb0d5209a4005401b804201fc0098009008e016402885690b6a05ac3a088db003600040e0405183be00240b88f7b15d2202c2ca8801031e210c03e404780420024006801306d201fc067807703be0124051804700fa004403c859500a205c47bd880b10ea20047a38033076640e2028c8db0c5600ac0288cdc808f0da405180af004200e4023836504b5011e2b882130092022c3bc836900fe011c0ef8009031e122c03684fb010a0292057c021002601fc06785dd0b6a177c153848a81470124045877900260da403f804703be002401080a30b6a122c03684fb0022021410991c10ae2029600d800103a9028e0108009001a004c03f81df029a01f400880790b2a) (ReplayFast.packedGroup 4 0x1000a002400a8019000647e40194003800a0024001808b00aa1d5c00a801900160aac000801b043a1dcc0344001800a002400a801900160aac010801f001a0004109802c80030034010801f000a002400a80190006002c15580070082000403980cf009a022c02a8757008a159c018800f00220f1c668887f110a224440681f502e2330c3a186430eda075c33480770799004600280550006022c3ab8009002a006400582ab000e0104010800d0062003c02285670b6a15a405687bb02e21d0c7bd880b11221db486e86690696162486d400f800a002400a801900160aac00380010042007c00781df007607643c2800d0b6a15a428085c7011e3f3468581170bce005c1ed823902621e0c0f982970ffe00a2006c021003e001400480150032000c00582ab000e01040008073093e033c219804d0116165427d801100261394011804502f6003422986a9004a077c01d8033003a0e62012c0091ef6201c5cb87750136016c01940238012084c01c85911e2a00ca00fc0050012005400c800b0556001c02080cf000201cc03781db0b0a21c43f5816b100e05c403a859523d601140ee8032801f001400480150032002c1558007008200040398021093e033c219804d001e16d42ca80110026440c2728213008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28778 : (runProg 6 (evenMask 217) (s28778,get4 s28778 0) p28778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h62 h64 h78 h84 h87 h88 h90 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,(R (R Z4918 u78 78) u124 124),Z752,Z752⟩,⟨Z1841,Z6152,Z1841,Z1841⟩,⟨(R u113 Z2506 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3675,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1030 84),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2021,Z6432,Z2021,Z2021⟩,(R u84 Z2670 84)⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨(R Z1227 u20 20),(R Z5654 u27 27),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6822 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2844⟩,⟨⟨(R Z484 u26 26),(R (R Z4688 u62 62) u126 126),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5816 u62 62) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2309 45),Z7022,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z823,(R (R Z5010 u62 62) u126 126),Z823,Z823⟩,⟨Z1882,(R Z6242 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2523 49),(R Z7567 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1082 87),(R Z5251 u27 27),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2054,(R Z6484 u88 88),Z2054,Z2054⟩,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z346 87),(R (R Z4116 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1336 90),(R (R (R Z5691 u27 27) u62 62) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2212 43),(R Z6889 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2874⟩,⟨⟨(R u107 Z542 107),(R Z4757 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,(R (R Z5862 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2326 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3262 u95 95)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z5048 u124 124),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u109 Z1931 109),Z6296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2555 113),(R Z7648 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1110 30),Z5302,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2074,Z6648,Z2074,Z2074⟩,Z2779⟩,⟨⟨(R Z379 u16 16),(R (R Z4246 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1408 u95 95),(R (R Z5736 u62 62) u126 126),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2232 107),(R Z6934 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2942⟩,⟨⟨(R Z590 u16 16),Z4808,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6008,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R (R Z5100 u62 62) u78 78) u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1983,Z6380,Z1983,Z1983⟩,⟨(R u113 Z2614 113),(R Z7742 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R u87 Z1187 87),(R (R Z5471 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2090,Z6733,Z2090,Z2090⟩,Z2816⟩,⟨⟨(R u1 Z414 1),(R (R Z4545 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5777 u62 62) u126 126),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2249 43),(R Z6971 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u45 Z633 45),(R (R Z4874 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1776,Z6076,Z1776,Z1776⟩,⟨Z2478,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2478,Z2478⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z774 u95 95),Z4931,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1853,(R Z6170 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2510 113),Z7419,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3682,Z174,Z174⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,(R u49 Z2682 49)⟩,⟨⟨Z330,(R Z3980 u78 78),Z330,Z330⟩,⟨(R Z1279 u26 26),(R (R (R Z5661 u27 27) u62 62) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2155,Z6833,Z2155,Z2155⟩,Z2853⟩,⟨⟨(R u90 Z495 90),(R (R Z4716 u62 62) u126 126),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u30 Z1522 30),Z5828,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2313 109),Z7031,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z827 u78 78),(R Z5018 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,(R (R Z6264 u16 16) u95 95),Z1886,Z1886⟩,⟨(R u49 Z2527 49),(R Z7572 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,(R Z5257 u27 27),Z1093,Z1093⟩,⟨Z2058,(R (R Z6492 u64 64) u88 88),Z2058,Z2058⟩,Z2734⟩,⟨⟨Z356,(R Z4153 u78 78),Z356,Z356⟩,⟨(R u90 Z1343 90),(R (R (R Z5696 u27 27) u62 62) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2217 43),Z6904,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2883⟩,⟨⟨(R u107 Z551 107),(R Z4763 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1636 30),(R (R Z5871 u62 62) u126 126),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2330 45),(R Z7185 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u26 26),(R (R (R Z5054 u62 62) u124 124) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1955,(R Z6304 u88 88),Z1955,Z1955⟩,⟨Z2575,(R Z7667 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z249,Z3817,Z249,Z249⟩,⟨Z1114,(R (R Z5312 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2078,Z6680,Z2078,Z2078⟩,(R Z2784 u126 126)⟩,⟨⟨Z384,(R (R Z4361 u62 62) u126 126),Z384,Z384⟩,⟨(R Z1412 u95 95),(R (R Z5748 u62 62) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2236 107),Z6944,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨Z608,(R Z4841 u27 27),Z608,Z608⟩,⟨Z1742,Z6024,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z970 84),(R (R Z5133 u27 27) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1989,(R Z6402 u88 88),Z1989,Z1989⟩,⟨Z2628,(R Z7798 u95 95),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z5486 u62 62) u126 126),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2094,(R (R Z6771 u16 16) u95 95),Z2094,Z2094⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z440 65),Z4549,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,(R (R Z5788 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z6976 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3061⟩,⟨⟨(R u109 Z660 109),(R (R Z4887 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1781,Z6092,Z1781,Z1781⟩,⟨Z2482,(R Z7357 u16 16),Z2482,Z2482⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z4960,Z809,Z809⟩,⟨Z1862,Z6184,Z1862,Z1862⟩,⟨(R u113 Z2514 113),(R Z7428 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3694,Z178,Z178⟩,⟨(R Z1063 u23 23),(R (R (R Z5188 u62 62) u78 78) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2046,(R (R Z6464 u88 88) u95 95),Z2046,Z2046⟩,(R u49 Z2699 49)⟩,⟨⟨(R u87 Z334 87),(R (R Z4042 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1286 90),(R Z5666 u27 27),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2178,(R Z6858 u95 95),Z2178,Z2178⟩,(R Z2864 u64 64)⟩,⟨⟨(R u90 Z505 90),(R (R Z4730 u62 62) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R Z5848 u62 62) u126 126),(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨(R u109 Z2317 109),(R Z7070 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5036,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R Z6276 u16 16),Z1890,Z1890⟩,⟨(R u49 Z2531 49),(R Z7576 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,Z5268,Z1098,Z1098⟩,⟨Z2062,(R Z6568 u64 64),Z2062,Z2062⟩,(R Z2759 u62 62)⟩,⟨⟨Z363,(R (R (R Z4182 u62 62) u78 78) u126 126),Z363,Z363⟩,⟨(R u90 Z1353 90),(R (R (R (R Z5705 u27 27) u62 62) u124 124) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2223 43),(R Z6919 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 Z558 107),Z4769,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),Z5960,(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R u45 Z2336 45),(R Z7234 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1965,Z6334,Z1965,Z1965⟩,⟨(R u49 Z2579 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3828,Z263,Z263⟩,⟨Z1131,(R Z5450 u27 27),Z1131,Z1131⟩,⟨Z2082,(R Z6700 u64 64),Z2082,Z2082⟩,Z2792⟩,⟨⟨Z392,(R Z4469 u27 27),Z392,Z392⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),Z5753,(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨(R u107 Z2240 107),Z6960,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z614,(R (R Z4857 u62 62) u126 126),Z614,Z614⟩,⟨Z1756,Z6042,Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R (R Z7324 u16 16) u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z980 87),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1993,Z6412,Z1993,Z1993⟩,⟨(R Z2651 u20 20),(R Z7841 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z297 u78 78),Z3866,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1215,Z5494,Z1215,Z1215⟩,⟨Z2098,Z6780,Z2098,Z2098⟩,(R u87 Z2828 87)⟩,⟨⟨Z459,(R (R Z4584 u62 62) u126 126),Z459,Z459⟩,⟨(R u30 Z1471 30),Z5797,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2275 107),(R Z6980 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u30 Z688 30),(R (R Z4899 u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u107 Z1815 107),Z6112,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2486,(R (R Z7371 u16 16) u95 95),Z2486,Z2486⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,(R Z4991 u27 27),Z813,Z813⟩,⟨Z1875,Z6208,Z1875,Z1875⟩,⟨(R u113 Z2518 113),(R Z7432 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3712,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1071 87),(R (R Z5220 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2050,(R Z6472 u88 88),Z2050,Z2050⟩,(R u113 Z2713 113)⟩,⟨⟨Z341,Z4088,Z341,Z341⟩,⟨Z1293,(R Z5674 u27 27),Z1293,Z1293⟩,⟨Z2203,Z6871,Z2203,Z2203⟩,Z2868⟩,⟨⟨(R u43 Z519 43),Z4750,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,(R Z5857 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z7127 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5043,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),(R Z6288 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),Z7623,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1106 30),(R (R Z5290 u62 62) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2066,(R Z6616 u95 95),Z2066,Z2066⟩,Z2770⟩,⟨⟨Z372,(R Z4208 u27 27),Z372,Z372⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5723 u62 62) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2227 107),(R Z6928 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z579,(R Z4801 u27 27),Z579,Z579⟩,⟨(R (R Z1677 u88 88) u94 94),Z5980,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2360 109),Z7278,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z936,(R Z5095 u78 78),Z936,Z936⟩,⟨Z1975,(R Z6348 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2603 113),(R Z7683 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,Z3842,Z272,Z272⟩,⟨(R Z1144 u88 88),Z5457,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2086,Z6718,Z2086,Z2086⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4506 u27 27) u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1442 90),(R (R Z5766 u62 62) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2245 43),Z6966,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z618,(R (R Z4866 u62 62) u126 126),Z618,Z618⟩,⟨Z1771,Z6052,Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7335 u16 16) u88 88) u95 95),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3665,Z159,Z159⟩,⟨(R u84 Z1023 84),(R Z5159 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2006,Z6424,Z2006,Z2006⟩,(R u84 Z2661 84)⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R Z5504 u62 62) u126 126),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2102,Z6789,Z2102,Z2102⟩,Z2834⟩,⟨⟨Z470,(R (R Z4644 u62 62) u126 126),Z470,Z470⟩,⟨Z1510,Z5807,Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z7012 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z746 u16 16),(R Z4904 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z6132,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),(R Z7377 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z755,(R (R (R Z4919 u62 62) u78 78) u126 126),Z755,Z755⟩,⟨Z1847,Z6156,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R Z7411 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3677,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),(R Z5171 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2022,Z6434,Z2022,Z2022⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z323 u23 23),Z3886,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,(R Z5656 u27 27),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6823 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2846⟩,⟨⟨(R Z485 u26 26),(R (R Z4702 u62 62) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1517 u94 94),Z5818,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),Z7023,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z5011,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1883,(R Z6244 u16 16),Z1883,Z1883⟩,⟨(R u49 Z2524 49),(R Z7568 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R u87 Z1083 87),(R Z5252 u27 27),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2055,(R Z6486 u88 88),Z2055,Z2055⟩,(R u113 Z2725 113)⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,⟨(R u90 Z1337 90),(R Z5692 u27 27),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2213 43),Z6895,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2877⟩,⟨⟨(R u107 Z545 107),(R Z4758 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1626 30),(R (R Z5864 u62 62) u126 126),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2327 109),(R (R Z7180 u16 16) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R (R Z5049 u62 62) u126 126),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨(R u113 Z2556 113),(R (R Z7661 u88 88) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R (R Z5305 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2075,Z6660,Z2075,Z2075⟩,(R Z2781 u126 126)⟩,⟨⟨Z380,(R (R Z4248 u62 62) u126 126),Z380,Z380⟩,⟨(R Z1409 u95 95),(R (R Z5741 u62 62) u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2233 107),Z6936,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2946⟩,⟨⟨(R Z591 u16 16),(R (R Z4811 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7299 u16 16) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z5101 u78 78),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1985,Z6384,Z1985,Z1985⟩,⟨(R u113 Z2616 113),(R (R Z7747 u64 64) u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u87 Z1190 87),Z5474,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2091,(R Z6736 u88 88),Z2091,Z2091⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z420 1),(R (R Z4546 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1451 90),(R (R Z5781 u62 62) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2250 43),(R Z6972 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u45 Z634 45),Z4878,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1778,Z6077,Z1778,Z1778⟩,⟨Z2479,(R (R Z7354 u16 16) u95 95),Z2479,Z2479⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z775 u95 95),(R (R Z4935 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1856,(R Z6172 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z7420,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3683,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5182 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2041,Z6444,Z2041,Z2041⟩,(R u49 Z2688 49)⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,⟨(R u90 Z1281 90),(R Z5662 u27 27),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2175,Z6842,Z2175,Z2175⟩,Z2856⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u30 Z1527 30),(R (R Z5830 u62 62) u126 126),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2314 109),Z7032,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z828,(R (R Z5019 u62 62) u126 126),Z828,Z828⟩,⟨Z1887,(R Z6266 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2528 49),(R Z7573 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z2059,Z6508,Z2059,Z2059⟩,Z2750⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨(R u90 Z1347 90),(R Z5697 u27 27),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2218 43),(R Z6905 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z554 107),(R (R Z4765 u78 78) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5872 u62 62) u124 124) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z7215 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3598,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z5056 u62 62) u126 126),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1956,(R Z6320 u95 95),Z1956,Z1956⟩,⟨(R u49 Z2576 49),(R Z7669 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z258,Z3818,Z258,Z258⟩,⟨(R u30 Z1115 30),(R Z5443 u27 27),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2079,Z6684,Z2079,Z2079⟩,(R Z2785 u126 126)⟩,⟨⟨Z386,(R (R Z4362 u62 62) u126 126),Z386,Z386⟩,⟨Z1413,Z5749,Z1413,Z1413⟩,⟨(R u107 Z2237 107),(R Z6945 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z609,(R Z4844 u27 27),Z609,Z609⟩,⟨Z1746,Z6032,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z971 84),(R (R (R Z5135 u27 27) u78 78) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1990,(R Z6404 u88 88),Z1990,Z1990⟩,⟨Z2633,(R Z7803 u95 95),Z2633,Z2633⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5489,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2095,(R Z6772 u16 16),Z2095,Z2095⟩,Z2821⟩,⟨⟨(R u65 Z446 65),Z4551,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1467 30),Z5789,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2270 107),(R Z6977 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R u109 Z663 109),(R (R Z4892 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1782,Z6096,Z1782,Z1782⟩,⟨Z2483,(R Z7359 u16 16),Z2483,Z2483⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,Z4961,Z810,Z810⟩,⟨Z1863,(R Z6186 u88 88),Z1863,Z1863⟩,⟨(R u113 Z2515 113),(R Z7429 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3707,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1064 u23 23),(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2047,(R Z6466 u88 88),Z2047,Z2047⟩,(R u49 Z2700 49)⟩,⟨⟨Z335,(R (R Z4044 u62 62) u126 126),Z335,Z335⟩,⟨(R u90 Z1287 90),(R Z5667 u27 27),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2200,Z6863,Z2200,Z2200⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z4732 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,(R (R Z5852 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z7076,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5040 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6280 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1100 30),Z5269,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2063,(R Z6604 u95 95),Z2063,Z2063⟩,(R Z2760 u62 62)⟩,⟨⟨Z365,(R (R (R Z4184 u62 62) u78 78) u126 126),Z365,Z365⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z5707 u27 27) u62 62) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2892 u88 88)⟩,⟨⟨Z559,(R Z4772 u27 27),Z559,Z559⟩,⟨(R (R Z1674 u94 94) u95 95),Z5964,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u45 Z2338 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z5090 u27 27) u78 78),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1967,Z6336,Z1967,Z1967⟩,⟨(R u49 Z2587 49),(R Z7678 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3829,Z267,Z267⟩,⟨Z1140,(R (R Z5451 u27 27) u124 124),Z1140,Z1140⟩,⟨Z2083,(R Z6708 u64 64),Z2083,Z2083⟩,Z2795⟩,⟨⟨Z394,(R Z4471 u27 27),Z394,Z394⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5759 u62 62) u126 126),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2241 107),Z6961,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z615,Z4858,Z615,Z615⟩,⟨Z1768,Z6044,Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R Z7328 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨(R u84 Z1017 84),(R Z5148 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1994,(R Z6418 u95 95),Z1994,Z1994⟩,⟨(R Z2653 u20 20),(R Z7850 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1216,(R (R Z5497 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2099,(R Z6781 u88 88),Z2099,Z2099⟩,(R u87 Z2831 87)⟩,⟨⟨Z460,Z4592,Z460,Z460⟩,⟨(R u30 Z1475 30),Z5798,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2277 107),(R (R Z6981 u64 64) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u30 Z690 30),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u107 Z1818 107),Z6118,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),(R (R Z7372 u16 16) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,(R Z4996 u27 27),Z820,Z820⟩,⟨Z1876,Z6216,Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3715,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1072 87),Z5221,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2051,(R Z6476 u88 88),Z2051,Z2051⟩,(R u113 Z2714 113)⟩,⟨⟨(R u87 Z342 87),Z4092,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1299,(R (R (R Z5678 u27 27) u62 62) u126 126),Z1299,Z1299⟩,⟨Z2204,Z6872,Z2204,Z2204⟩,Z2869⟩,⟨⟨(R u43 Z521 43),(R Z4751 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5858 u62 62) u126 126),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R (R Z7151 u64 64) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5044 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z6289 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),Z7628,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R (R Z5296 u62 62) u126 126),Z1107,Z1107⟩,⟨Z2067,(R Z6620 u95 95),Z2067,Z2067⟩,Z2772⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5724,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2228 107),(R Z6930 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z586 u16 16),Z4802,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1678,(R Z5984 u88 88),Z1678,Z1678⟩,⟨(R (R Z2381 u78 78) u126 126),Z7280,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5096 u78 78),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1979,Z6350,Z1979,Z1979⟩,⟨(R u113 Z2604 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z273,Z3845,Z273,Z273⟩,⟨(R (R Z1145 u88 88) u94 94),Z5459,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2087,(R Z6719 u88 88),Z2087,Z2087⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4507 u27 27) u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u84 Z1444 84),Z5768,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2246 43),Z6967,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z622 45),Z4868,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1772,(R Z6054 u88 88),Z1772,Z1772⟩,⟨Z2474,(R (R Z7336 u16 16) u88 88),Z2474,Z2474⟩,Z3372⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3671,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1024 84),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2017,Z6426,Z2017,Z2017⟩,(R u84 Z2664 84)⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R (R Z5506 u62 62) u124 124) u126 126),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6800,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2840⟩,⟨⟨Z472,(R (R Z4668 u62 62) u126 126),Z472,Z472⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5809 u62 62) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2306 45),Z7016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6140 u95 95),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2496 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,(R Z4920 u78 78),Z772,Z772⟩,⟨Z1849,Z6160,Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z7417,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3679,Z172,Z172⟩,⟨(R u84 Z1035 84),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,(R Z2675 u124 124)⟩,⟨⟨Z328,(R (R Z3966 u62 62) u126 126),Z328,Z328⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5658 u27 27),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2847⟩,⟨⟨(R u90 Z488 90),(R (R Z4704 u62 62) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1518 u95 95),Z5819,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2311 45),(R Z7026 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),Z5013,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1884,(R (R Z6248 u16 16) u88 88),Z1884,Z1884⟩,⟨(R u49 Z2525 49),(R (R Z7570 u88 88) u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R u87 Z1084 87),(R Z5253 u27 27),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2056,(R Z6488 u88 88),Z2056,Z2056⟩,(R u113 Z2726 113)⟩,⟨⟨Z353,(R Z4124 u78 78),Z353,Z353⟩,⟨(R u90 Z1341 90),(R Z5693 u27 27),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2214 43),(R Z6901 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2878⟩,⟨⟨(R u107 Z547 107),(R Z4759 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1627 30),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2328 109),(R Z7181 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3583,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u20 20),Z5050,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨(R u113 Z2557 113),(R (R Z7663 u88 88) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨(R u30 Z1112 30),(R (R Z5308 u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2076,Z6664,Z2076,Z2076⟩,(R Z2782 u126 126)⟩,⟨⟨Z381,(R Z4322 u27 27),Z381,Z381⟩,⟨Z1410,(R Z5744 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z6941,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2949⟩,⟨⟨Z596,Z4812,Z596,Z596⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6016,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7300 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z5127 u27 27) u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1986,Z6388,Z1986,Z1986⟩,⟨(R u113 Z2617 113),(R Z7758 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3858,Z286,Z286⟩,⟨(R u87 Z1193 87),Z5476,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2092,Z6742,Z2092,Z2092⟩,Z2818⟩,⟨⟨Z429,(R (R Z4547 u62 62) u126 126),Z429,Z429⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5784 u62 62) u126 126),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2251 43),(R (R Z6974 u88 88) u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 Z657 109),Z4879,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,Z6084,Z1779,Z1779⟩,⟨Z2480,(R Z7355 u16 16),Z2480,Z2480⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z776 u95 95),(R Z4954 u27 27),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1858,Z6176,Z1858,Z1858⟩,⟨(R u113 Z2512 113),(R Z7422 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3684,Z176,Z176⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5184 u78 78) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2043,(R Z6446 u64 64),Z2043,Z2043⟩,(R u49 Z2693 49)⟩,⟨⟨(R u87 Z332 87),Z4016,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1283 90),(R Z5664 u27 27),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2176,(R Z6856 u95 95),Z2176,Z2176⟩,Z2859⟩,⟨⟨Z500,(R (R (R Z4722 u62 62) u124 124) u126 126),Z500,Z500⟩,⟨(R u30 Z1533 30),Z5839,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2315 109),(R Z7033 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z829 u78 78),(R (R Z5027 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1888,(R Z6268 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2529 49),(R Z7574 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,(R (R Z5266 u62 62) u126 126),Z1096,Z1096⟩,⟨Z2060,(R Z6540 u95 95),Z2060,Z2060⟩,(R Z2756 u62 62)⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨(R u90 Z1348 90),(R (R (R Z5700 u27 27) u62 62) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2221 43),Z6913,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1670,Z5903,Z1670,Z1670⟩,⟨(R u45 Z2333 45),(R Z7228 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3599,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),(R (R Z5061 u27 27) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1962,Z6328,Z1962,Z1962⟩,⟨(R u49 Z2577 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1127,(R Z5447 u27 27),Z1127,Z1127⟩,⟨Z2080,Z6692,Z2080,Z2080⟩,(R Z2786 u126 126)⟩,⟨⟨Z388,(R (R Z4363 u62 62) u126 126),Z388,Z388⟩,⟨Z1432,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2238 107),Z6955,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨Z612,(R (R (R Z4847 u27 27) u62 62) u126 126),Z612,Z612⟩,⟨Z1754,Z6036,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7312 u16 16) u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z972 84),(R (R (R (R Z5136 u27 27) u62 62) u78 78) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1991,Z6406,Z1991,Z1991⟩,⟨Z2645,(R (R Z7807 u64 64) u95 95),Z2645,Z2645⟩⟩,⟨⟨(R Z295 u78 78),Z3862,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R Z5492 u62 62) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2096,(R Z6773 u16 16),Z2096,Z2096⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z449 65),Z4552,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1468 30),Z5791,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2272 107),(R Z6978 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z664 109),Z4894,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,(R Z6100 u64 64),Z1784,Z1784⟩,⟨Z2484,(R (R Z7361 u16 16) u64 64),Z2484,Z2484⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z4964 u62 62) u126 126),Z811,Z811⟩,⟨Z1867,(R Z6188 u88 88),Z1867,Z1867⟩,⟨(R u113 Z2516 113),(R Z7430 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3708,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1065 u23 23),(R (R (R Z5192 u62 62) u78 78) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R Z6468 u88 88),Z2048,Z2048⟩,(R u113 Z2708 113)⟩,⟨⟨(R u87 Z336 87),(R Z4052 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1290 90),(R (R (R Z5670 u27 27) u62 62) u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2201,Z6869,Z2201,Z2201⟩,(R Z2866 u64 64)⟩,⟨⟨Z512,(R Z4733 u78 78),Z512,Z512⟩,⟨Z1576,(R Z5854 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R Z7111 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5041,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1905 45),(R Z6284 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2549 113),Z7591,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1103 30),(R (R Z5275 u62 62) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2064,(R Z6608 u95 95),Z2064,Z2064⟩,Z2763⟩,⟨⟨Z366,(R Z4188 u78 78),Z366,Z366⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5715 u62 62) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2225 43),(R Z6925 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z565,(R Z4781 u124 124),Z565,Z565⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),Z5972,(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2356 109),(R (R Z7271 u64 64) u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z926 90),(R Z5091 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1969,Z6340,Z1969,Z1969⟩,⟨(R u49 Z2588 49),(R (R Z7681 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z5452 u27 27) u62 62) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2084,Z6713,Z2084,Z2084⟩,Z2801⟩,⟨⟨Z397,(R Z4476 u27 27),Z397,Z397⟩,⟨(R u90 Z1440 90),Z5761,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2243 43),(R Z6963 u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2999⟩,⟨⟨Z616,Z4859,Z616,Z616⟩,⟨Z1769,Z6048,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7331 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨(R u84 Z1018 84),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1995,(R Z6420 u95 95),Z1995,Z1995⟩,(R Z2654 u20 20)⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1217,(R (R Z5501 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2100,Z6786,Z2100,Z2100⟩,(R u87 Z2832 87)⟩,⟨⟨Z463,Z4600,Z463,Z463⟩,⟨Z1492,(R (R Z5800 u62 62) u126 126),Z1492,Z1492⟩,⟨(R u45 Z2299 45),Z6988,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨(R Z693 u16 16),(R Z4902 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),Z6120,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),(R (R Z7375 u16 16) u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,(R (R (R Z5000 u27 27) u62 62) u126 126),Z821,Z821⟩,⟨Z1878,Z6220,Z1878,Z1878⟩,⟨(R u113 Z2521 113),(R Z7485 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨Z1076,(R Z5247 u27 27),Z1076,Z1076⟩,⟨Z2052,(R Z6478 u88 88),Z2052,Z2052⟩,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z343 87),Z4100,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1306,(R (R (R Z5685 u27 27) u62 62) u126 126),Z1306,Z1306⟩,⟨Z2205,(R Z6873 u64 64),Z2205,Z2205⟩,Z2871⟩,⟨⟨(R u43 Z525 43),(R Z4753 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5859,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),Z7158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5045 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z6290 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),(R Z7639 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z2068,(R (R Z6628 u64 64) u95 95),Z2068,Z2068⟩,Z2773⟩,⟨⟨(R Z377 u16 16),Z4224,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1388,(R (R Z5730 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z587 u16 16),Z4804,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6000 u95 95),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2382,(R Z7291 u64 64),Z2382,Z2382⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5097 u78 78),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1981,Z6352,Z1981,Z1981⟩,⟨(R u113 Z2605 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5462 u62 62) u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2088,Z6725,Z2088,Z2088⟩,(R Z2811 u23 23)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4508 u27 27) u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1445,(R (R Z5772 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2247 43),Z6969,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z627 45),Z4871,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1774,(R Z6056 u88 88),Z1774,Z1774⟩,⟨Z2475,(R (R Z7339 u16 16) u88 88),Z2475,Z2475⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3672,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R Z5164 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2018,Z6428,Z2018,Z2018⟩,Z2666⟩,⟨⟨Z309,Z3883,Z309,Z309⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z5508 u62 62) u126 126),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2841⟩,⟨⟨Z477,Z4678,Z477,Z477⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5812 u62 62) u126 126),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2307 45),Z7018,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),(R Z4911 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,Z6145,Z1833,Z1833⟩,⟨(R u49 Z2499 49),(R Z7383 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z773 u95 95),Z4922,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1850,(R Z6168 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z7418,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3680,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5180 u78 78) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2035,Z6440,Z2035,Z2035⟩,Z2681⟩,⟨⟨(R u87 Z329 87),Z3976,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z5660 u27 27) u124 124),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2850⟩,⟨⟨Z489,(R (R Z4714 u62 62) u126 126),Z489,Z489⟩,⟨(R u30 Z1521 30),(R (R Z5826 u62 62) u126 126),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2312 45),Z7027,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z826 u78 78),Z5015,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,(R (R Z6261 u16 16) u95 95),Z1885,Z1885⟩,⟨(R u49 Z2526 49),(R Z7571 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1088,(R (R (R Z5256 u27 27) u62 62) u126 126),Z1088,Z1088⟩,⟨Z2057,(R (R Z6490 u64 64) u88 88),Z2057,Z2057⟩,Z2731⟩,⟨⟨Z354,(R (R Z4144 u27 27) u78 78),Z354,Z354⟩,⟨(R u90 Z1342 90),(R (R Z5695 u27 27) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2216 43),Z6902,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2880⟩,⟨⟨(R u107 Z548 107),(R Z4760 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1630,(R (R Z5868 u62 62) u126 126),Z1630,Z1630⟩,⟨Z2329,(R Z7182 u16 16),Z2329,Z2329⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z907 u20 20) u26 26),(R (R Z5052 u62 62) u126 126),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1950,(R Z6302 u88 88),Z1950,Z1950⟩,⟨(R u113 Z2558 113),(R (R (R Z7666 u64 64) u88 88) u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R u30 Z1113 30),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2077,Z6676,Z2077,Z2077⟩,Z2783⟩,⟨⟨Z383,(R Z4324 u27 27),Z383,Z383⟩,⟨(R Z1411 u95 95),(R (R Z5745 u62 62) u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2235 107),Z6942,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2960⟩,⟨⟨Z602,(R Z4838 u27 27),Z602,Z602⟩,⟨Z1731,Z6020,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z5130 u27 27) u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1988,Z6392,Z1988,Z1988⟩,⟨Z2626,(R Z7797 u95 95),Z2626,Z2626⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R Z5479 u62 62) u126 126),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2093,Z6758,Z2093,Z2093⟩,Z2819⟩,⟨⟨(R u65 Z437 65),(R (R Z4548 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1456 84),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2252 43),(R Z6975 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3056⟩,⟨⟨(R u109 Z659 109),(R (R Z4881 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,Z6086,Z1780,Z1780⟩,⟨Z2481,(R Z7356 u16 16),Z2481,Z2481⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,Z4955,Z808,Z808⟩,⟨Z1859,Z6182,Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z7424 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3688,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5185 u62 62) u78 78) u126 126),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2044,(R Z6456 u88 88),Z2044,Z2044⟩,(R u49 Z2694 49)⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,⟨(R u90 Z1284 90),(R Z5665 u27 27),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2177,(R Z6857 u95 95),Z2177,Z2177⟩,(R Z2861 u64 64)⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u30 (R Z1540 u26 26) 30),Z5843,(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u109 Z2316 109),(R Z7052 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5034 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R Z6272 u16 16),Z1889,Z1889⟩,⟨(R u49 Z2530 49),(R Z7575 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3762,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u30 Z1097 30),Z5267,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2061,Z6548,Z2061,Z2061⟩,Z2757⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨(R u90 Z1349 90),(R (R (R Z5703 u27 27) u62 62) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2222 43),(R Z6917 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u107 Z557 107),(R Z4767 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),Z5956,(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R u45 Z2334 45),(R Z7232 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3601,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z922 84),(R Z5067 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1964,Z6332,Z1964,Z1964⟩,⟨(R u49 Z2578 49),(R Z7674 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3826,Z262,Z262⟩,⟨Z1128,(R Z5449 u27 27),Z1128,Z1128⟩,⟨Z2081,Z6696,Z2081,Z2081⟩,Z2787⟩,⟨⟨Z390,(R (R Z4364 u62 62) u126 126),Z390,Z390⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R Z5752 u62 62) u126 126),(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u107 Z2239 107),(R Z6959 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z613,(R Z4848 u27 27),Z613,Z613⟩,⟨Z1755,(R Z6040 u16 16),Z1755,Z1755⟩,⟨Z2435,(R (R Z7320 u16 16) u88 88),Z2435,Z2435⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z979 87),(R (R Z5137 u27 27) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1992,Z6410,Z1992,Z1992⟩,⟨(R Z2650 u20 20),(R Z7839 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5493,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2097,(R (R Z6778 u16 16) u64 64),Z2097,Z2097⟩,(R u87 Z2823 87)⟩,⟨⟨Z455,(R (R Z4582 u62 62) u126 126),Z455,Z455⟩,⟨(R u30 Z1470 30),Z5792,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2273 107),(R Z6979 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z4896 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6108 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2485,(R (R Z7370 u16 16) u95 95),Z2485,Z2485⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z4965,Z812,Z812⟩,⟨Z1873,(R Z6204 u95 95),Z1873,Z1873⟩,⟨(R u113 Z2517 113),(R Z7431 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨(R u87 Z1070 87),(R Z5210 u27 27),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2049,(R Z6469 u88 88),Z2049,Z2049⟩,(R u113 Z2712 113)⟩,⟨⟨(R u87 Z340 87),Z4056,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1292,(R Z5671 u27 27),Z1292,Z1292⟩,⟨Z2202,Z6870,Z2202,Z2202⟩,Z2867⟩,⟨⟨(R u43 Z516 43),(R (R Z4749 u62 62) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1582,(R (R Z5855 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R Z7112 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5042,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1913,(R Z6286 u16 16),Z1913,Z1913⟩,⟨(R u113 Z2550 113),Z7593,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1104 30),(R (R Z5283 u62 62) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2065,(R Z6612 u95 95),Z2065,Z2065⟩,Z2764⟩,⟨⟨Z369,(R Z4206 u27 27),Z369,Z369⟩,⟨(R (R u90 Z1356 90) u94 94),Z5719,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2226 107),(R Z6926 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u49 Z2908 49)⟩,⟨⟨Z573,(R (R Z4782 u62 62) u126 126),Z573,Z573⟩,⟨(R (R Z1676 u88 88) u95 95),Z5978,(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,⟨(R u109 Z2357 109),Z7272,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z87,Z3609,Z87,Z87⟩,⟨(R u90 Z927 90),(R Z5093 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1972,(R Z6346 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2602 113),(R Z7682 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5453 u27 27),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2085,(R Z6715 u16 16),Z2085,Z2085⟩,Z2804⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4505 u27 27) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5765 u124 124),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2244 43),Z6964,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z617,Z4860,Z617,Z617⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7333 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨Z156,Z3656,Z156,Z156⟩,⟨(R u84 Z1019 84),(R Z5157 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1996,Z6422,Z1996,Z1996⟩,Z2660⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1221,Z5502,Z1221,Z1221⟩,⟨Z2101,Z6787,Z2101,Z2101⟩,(R u87 Z2833 87)⟩,⟨⟨Z466,(R (R Z4616 u62 62) u126 126),Z466,Z466⟩,⟨Z1509,(R (R Z5805 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z6997,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z724,(R (R Z4903 u62 62) u126 126),Z724,Z724⟩,⟨(R u107 Z1827 107),(R Z6124 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2492 49),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,Z5007,Z822,Z822⟩,⟨Z1879,(R Z6236 u16 16),Z1879,Z1879⟩,⟨Z2522,(R (R Z7511 u64 64) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z186 84),Z3719,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,(R Z5248 u27 27),Z1077,Z1077⟩,⟨Z2053,(R Z6480 u88 88),Z2053,Z2053⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z345 87),(R (R Z4114 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1335 90),(R Z5687 u27 27),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2206,(R Z6885 u16 16),Z2206,Z2206⟩,Z2872⟩,⟨⟨(R u43 Z530 43),(R (R Z4756 u27 27) u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R (R Z5860 u62 62) u124 124) u126 126),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7173 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3261 u95 95)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5046,Z883,Z883⟩,⟨(R u109 Z1930 109),(R (R Z6292 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2554 113),(R Z7646 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1109 30),(R (R Z5301 u62 62) u126 126),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2069,Z6640,Z2069,Z2069⟩,Z2776⟩,⟨⟨(R Z378 u16 16),Z4232,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1407 u95 95),Z5733,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2230 107),Z6933,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z588 u16 16),Z4806,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6006,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5099 u78 78) u124 124),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1982,(R Z6356 u88 88),Z1982,Z1982⟩,⟨(R u113 Z2613 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨(R u87 Z1186 87),Z5463,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2089,(R Z6730 u64 64),Z2089,Z2089⟩,Z2815⟩,⟨⟨(R Z405 u88 88),(R Z4512 u27 27),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u84 Z1447 84),(R Z5776 u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2248 43),(R Z6970 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z628 45),Z4872,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1775,(R Z6072 u95 95),Z1775,Z1775⟩,⟨Z2477,(R (R Z7341 u16 16) u88 88),Z2477,Z2477⟩,Z3375⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3674,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),(R Z5167 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,(R u84 Z2667 84)⟩,⟨⟨Z315,Z3884,Z315,Z315⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z5653 u27 27),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6812,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2843⟩,⟨⟨(R Z480 u26 26),Z4680,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2308 45),(R Z7021 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),(R Z4915 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,⟨(R u49 Z2505 49),(R Z7386 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28778 ok28778)
