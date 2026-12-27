import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s30329 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529116033048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 113254932480028) (lf 15771984011) (lf 15771984011)) (node (lf 1080987069898621072) (lf 1004392886252634124) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111830139851395719213236274) (lf 130851414065166) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1006739467) (lf 954870335466537012) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 8264952079822667284510) (lf 33538930286629) (lf 33538930286629)) (node (lf 9150593986187708924056) (lf 1004407181917274154) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9187586568371679461560) (lf 1044928582776586282) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15944596496403) (lf 900799095143464976) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004373065187498) (lf 1135043453861691432) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 1071944681372106760) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8560136017098110894116) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 900803493189976088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 113263120072776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 7674584201973245181964) (lf 16040960235) (lf 16040960235)) (node (lf 3309923) (lf 134152364916786) (lf 3309923) (lf 3309923)))) (node (node (node (lf 872488965) (lf 131954482479132) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 1116991671687872540) (lf 15906218155) (lf 15906218155)) (node (lf 9003002018649834406036) (lf 122606285078542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187076642734132) (lf 6789140490831622602772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94567664820362) (lf 16644595832) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702322573461) (lf 139648580960286) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 1071979319209607224) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1044936279357980728) (lf 2056427) (lf 2056427))) (node (node (lf 7822230218758660702340) (lf 8264952072126085890064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980091053) (lf 123156845821996) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 6789167505832317108232) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 93469628776486) (lf 3457321) (lf 3457321))) (node (node (lf 123705863954585) (lf 7379508360984463310872) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769540) (lf 123159530176596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 7674674273965792755724) (lf 139104127639725) (lf 139104127639725)) (node (lf 3252619) (lf 107764756545596) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1080950779503992862) (lf 13221798021) (lf 13221798021)) (node (lf 4228210703) (lf 1117015860944044060) (lf 4228210703) (lf 4228210703)) (node (lf 1777815) (lf 122606687879206) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618513076) (lf 101165002326036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 927820697673220230) (lf 684626310076760080) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437260579666500304918) (lf 11543085096) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 15101305045) (lf 14161674320) (lf 15101305045) (lf 15101305045)) (node (lf 1139544861982818492) (lf 13154648132) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10330573011789929414664) (lf 9150539902853831098384) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819341473) (lf 9372026947921477763116) (lf 12819341473) (lf 12819341473)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 114360350015526) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 131405532717199) (lf 9298239990318203011150) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 8707908114877520871436) (lf 8523735119) (lf 8523735119)) (node (lf 3383707) (lf 130855843250256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 123158389325864) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920812058490978322) (lf 1134993975837786142) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510288969) (lf 1004406082002976804) (lf 6510288969) (lf 6510288969)) (node (lf 66528440295481) (lf 882795697656070180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14026940559) (lf 927820693310242832) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 15033172008) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457348688) (lf 6789032397843495747592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 1008889885857382424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115941660810297348) (lf 139650057355316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 738678309214519308) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490133) (lf 8707718980185845383210) (lf 3490133) (lf 3490133))) (node (node (lf 126455045701766) (lf 9372026936926361485336) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192721) (lf 1004380791356112904) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 90169483231246) (lf 62129722695761) (lf 62129722695761)) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 138546786926620) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 950360685840629772) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 765699907515662356) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 1144013272338382900) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 680011) (lf 14161362986) (lf 680011) (lf 680011)) (node (lf 8389615731) (lf 11409817642) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190509573) (lf 1080943082922639376) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372394033306) (lf 7822230229749414133804) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8781505953182282924068) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613777399830) (lf 1116976278524985368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 136352864600136) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 6789149493632830849036) (lf 16846282987) (lf 16846282987)) (node (lf 3244397) (lf 104465953177656) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483200005) (lf 86864103235614) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 1080973869248479260) (lf 130303739125901) (lf 130303739125901)) (node (lf 974937) (lf 1004403881503293454) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 6789149498030877360148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080514063) (lf 1080980471888609364) (lf 2080514063) (lf 2080514063)) (node (lf 103915996881045) (lf 9150539910550412492830) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 1044951124644003900) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 882808891795603516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080579607) (lf 109960827043856) (lf 2080579607) (lf 2080579607)) (node (lf 139100905971885) (lf 139649520484396) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 7010591501604692099110) (lf 3359031) (lf 3359031))) (node (node (lf 10805780625) (lf 8855247886883911794712) (lf 10805780625) (lf 10805780625)) (node (lf 8560262142083443769480) (lf 139652204838996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135039063399416036) (lf 7010609501709550452748) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3449251) (lf 127555966140476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 1134993975837745182) (lf 9597689991) (lf 9597689991)) (node (lf 7449600039) (lf 1135039055815114780) (lf 7449600039) (lf 7449600039)) (node (lf 1827015) (lf 116011094507580) (lf 1827015) (lf 1827015)) (node (lf 9298276040562678857908) (lf 103364025614356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1187857) (lf 6641512492847125954576) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570589206) (lf 927840484519739432) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 794719) (lf 15571083368) (lf 794719) (lf 794719)) (node (lf 14093884496544365527102) (lf 1099005863165591656) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84122774184073) (lf 9371954874934276915216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548473) (lf 109963242962996) (lf 1548473) (lf 1548473)) (node (lf 16040911047) (lf 6272532573176966791180) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 130853024677926) (lf 3375433) (lf 3375433))) (node (node (lf 99517413499013) (lf 139648178307096) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092566125265038) (lf 9298239993616737894484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 134149814779916) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506559) (lf 130857722298476) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869319544422404) (lf 138551552344104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089970077883973778) (lf 94568603549726) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973286937) (lf 1071979317867429924) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466033208) (lf 1098968479770247204) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940557) (lf 1134986279256293392) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 17046683688) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714764496) (lf 9002650693891923230728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244301) (lf 8707628904894762926116) (lf 3244301) (lf 3244301))) (node (node (lf 1946378259) (lf 1143997876691763224) (lf 1946378259) (lf 1946378259)) (node (lf 1026937276696404162) (lf 8265096207105371308084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915977) (lf 828750301762093068) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490135) (lf 127554758180906) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174537) (lf 86864103194652) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858284177) (lf 950357387037261832) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792527921232) (lf 7674593210272011567118) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1080943082922598416)))) (node (node (node (node (lf 1335431) (lf 13086556188) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 11543085084) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 950367282910494732) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 855771900063236116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 1080973874818842696) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 9298059819944828796958) (lf 64325524299797) (lf 64325524299797)) (node (lf 614427) (lf 1044951123972915250) (lf 614427) (lf 614427)) (node (lf 17114833147) (lf 1044932980823097394) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108257235091) (lf 94567664025616) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570810909) (lf 9371756731943835041836) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 114360215797796) (lf 3473695) (lf 3473695))) (node (node (lf 88521357615247) (lf 7379472332187444281368) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 6936741460621285212172) (lf 15772246187) (lf 15772246187)) (node (lf 3408241) (lf 127555697705016) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 774708756708950046) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 14227767324) (lf 12684992653) (lf 12684992653)) (node (lf 974919) (lf 14966439950) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 6936741465019331723284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87420906365067) (lf 1080987068958376032) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 1098994320172548156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088509751603462204) (lf 1098981673909780540) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10671562903) (lf 116557896908816) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 9150539918246993887276) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 103363220307976) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 101166210285606) (lf 3522871) (lf 3522871))) (node (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1053955576127045770) (lf 139653010145376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135037413930598572) (lf 8707709956493916209164) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3187075) (lf 107764890763326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 1144001175226703902) (lf 11208351879) (lf 11208351879)) (node (lf 1360147563424301070) (lf 1144052852273938460) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1630359) (lf 129756533358700) (lf 1630359) (lf 1630359)) (node (lf 1040503) (lf 130851816718356) (lf 1040503) (lf 1040503))) (node (node (lf 1224988445433233416) (lf 9150269686876188377104) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639449) (lf 1135006070465789992) (lf 3825639449) (lf 3825639449)) (node (lf 1843423) (lf 15839518828) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 15973220462) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101715094446217) (lf 9298275985030361579536) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222612640) (lf 9298059832039456702516) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870068535266164902) (lf 8707502790911056789516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440975) (lf 8707691958588081111082) (lf 3440975) (lf 3440975))) (node (node (lf 1026915284114751620) (lf 9150539907251877609496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843434569) (lf 9298276029010826690656) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 846764700405825550) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 734173610343907344))) (node (node (node (lf 84122371432581) (lf 954857689941966892) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638579221) (lf 8855211861385427648542) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885013) (lf 1004403883113906214) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554793) (lf 936839992696242214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 6641539514444890226704) (lf 3422724115) (lf 3422724115)) (node (lf 12684976283) (lf 1080980466318344232) (lf 12684976283) (lf 12684976283)) (node (lf 1013431976446263456) (lf 81372987424776) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522833) (lf 9002812838871671652388) (lf 3522833) (lf 3522833))) (node (node (lf 1302683) (lf 7379409281792660979736) (lf 1302683) (lf 1302683)) (node (lf 1026937276495052932) (lf 9150593965840568942644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579048063176) (lf 936836692819181580) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408225) (lf 134151828045866) (lf 3408225) (lf 3408225))) (node (node (lf 57728185999397) (lf 1008893184392282140) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353737) (lf 1044957718224109576) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 101164599672846) (lf 16175194345) (lf 16175194345)) (lf 1144021517400522768)))) (node (node (node (node (lf 1597579) (lf 1597468) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 1144008871808172060) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 1071979316256817164) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 1071944682177413140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887652990688889487364) (lf 14228414548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025331) (lf 123155906297886) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 1044951124375568440) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 846777895753318456) (lf 17114816755) (lf 17114816755))) (node (node (lf 117110136283269) (lf 9150359758868735950864) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548461) (lf 9150485875051465343020) (lf 1548461) (lf 1548461)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 129753378816036) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627843072142) (lf 8855211858086892765208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 131955220676686) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506545) (lf 7231979464182001549372) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 16912449564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777875) (lf 1062965520469164052) (lf 1777875) (lf 1777875)) (node (lf 139104664461493) (lf 97866467393556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113810124955787) (lf 1117024662070427760) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228325427) (lf 9372026940224896368670) (lf 4228325427) (lf 4228325427)) (node (lf 6510321693) (lf 14161526846) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 1044942876427747396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 711652314142883974) (lf 138548129792016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 9298167914032467279916) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 114358336749576) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 7674701309857208188966) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 9298059816646293913624) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 138555109113976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523751535) (lf 104463000387596) (lf 8523751535) (lf 8523751535)) (node (lf 3416479) (lf 130854635290686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 98966985670696) (lf 1122313) (lf 1122313)) (node (lf 1974445) (lf 927828389891735582) (lf 1974445) (lf 1974445)) (node (lf 6510288981) (lf 1004393987374891044) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 801730904363253796) (lf 17114783987) (lf 17114783987))) (node (node (lf 9731956877) (lf 79167521783824) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 1117002666804314152) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7010510435711887654948) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 83565568294936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244369) (lf 7674692304856976687146) (lf 3244369) (lf 3244369))) (node (node (lf 335911) (lf 9298167903037351002136) (lf 335911) (lf 335911)) (node (lf 62127843434513) (lf 9372063014101892137072) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144045712696983758) (lf 6125057700878335901710) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878296495001272336))) (node (node (node (lf 7379382255801213173892) (lf 1144008874291871788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64325524299827) (lf 7379508364282998194206) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101272217) (lf 1062965521677123622) (lf 15101272217) (lf 15101272217)) (node (lf 136905641107641) (lf 801734202898137130) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 9150296708473952649232) (lf 12013707411) (lf 12013707411)) (node (lf 16845889707) (lf 1144037459110920232) (lf 16845889707) (lf 16845889707)) (node (lf 1990885) (lf 846764700003172360) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 9002839860469435924516) (lf 3408153) (lf 3408153))) (node (node (lf 10478020865789331144716) (lf 9150296712871999160344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503794375) (lf 9298239976024551850036) (lf 15503794375) (lf 15503794375)) (node (lf 1117024664621465800) (lf 1098966279404814348) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3514795) (lf 9002857882564526833714) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786378440712) (lf 1144001175226662940) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1080987069898670280) (lf 1004380791624548364) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177937) (lf 104463134605326) (lf 16175177937) (lf 16175177937)) (lf 774708756306296856))))) (node (node (node (node (node (lf 1106053) (lf 1080947480969109528) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 123151745089564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 696403) (lf 950350790235832332) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 134149948997646) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 1008913530995081268) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 8855247890182446678046) (lf 33538930286613) (lf 33538930286613)) (node (lf 761931) (lf 1044957720505810986) (lf 761931) (lf 761931)) (node (lf 1121531562716496056) (lf 1062942981286101034) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 29139004497941) (lf 9664004112) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004373065187482) (lf 1144050653250650152) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1892547) (lf 1098966279136378888) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8707709969688055742500) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038557708) (lf 10200875032) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 8560027917512914272268) (lf 16846266603) (lf 16846266603)) (node (lf 3342691) (lf 8560136028093227171896) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 136352529055772) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 1135006070465789980) (lf 103915460059301) (lf 103915460059301)) (node (lf 9002984002601856041108) (lf 1004392886386851854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 6936714443421567451156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 94567463469188) (lf 16913031292) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447589) (lf 9150512888952648220702) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 14161477688) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1062950677867495480) (lf 2072701) (lf 2072701))) (node (node (lf 954862087049461892) (lf 9150395787665754980368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 6936741458422261956616) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 8560090982201348735014) (lf 3359023) (lf 3359023))) (node (node (lf 10805829777) (lf 98966247473176) (lf 10805829777) (lf 10805829777)) (node (lf 7969930299079227113608) (lf 131955623329876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375481) (lf 8707800054874742849596) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006706695) (lf 1080971123556745246) (lf 1006706695) (lf 1006706695)) (node (lf 7449600043) (lf 1135030259721961500) (lf 7449600043) (lf 7449600043)) (node (lf 1728711) (lf 122606956314666) (lf 1728711) (lf 1728711)) (node (lf 9298276040563618382004) (lf 7010609506107596963860) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 927828394321764490) (lf 5829855753602429288464) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544570687526) (lf 1116987273641295912) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 16980386013) (lf 1062977070374420584) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 1044949473497514064) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560988180) (lf 8855446040869469945872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564857) (lf 9298276000423524368428) (lf 1564857) (lf 1564857)) (node (lf 15638257863) (lf 720654015100207116) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 8707908129171172032550) (lf 3293509) (lf 3293509))) (node (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297862) (lf 9372081009808703979598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 127552744914956) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408255) (lf 129757942218856) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926016521) (lf 131954482479144) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170899) (lf 1144001175226744862) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 1044957720103157796) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 936838893184614436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 1008885487810871312) (lf 9731940489) (lf 9731940489)) (node (lf 12416622745) (lf 16107044904) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315920) (lf 6936606350433440595976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 6936741473815424745508) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 1080947480969052184) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11953940565910645915652) (lf 8265069185507607035956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807456308923179341512744) (lf 747685508469276684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539285) (lf 104465013653546) (lf 3539285) (lf 3539285))) (node (node (lf 31338833174565) (lf 9298275989428408090648) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716465226540187664) (lf 122606285029384) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992464) (lf 6272640660667535507470) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 1144021517937393688) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 139646432772124) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 1004403881369075724) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 801728704534691860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403045515) (lf 1144021519816441908) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007699) (lf 14966669354) (lf 1007699) (lf 1007699)) (node (lf 8389615723) (lf 828760198708920370) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801187861) (lf 1116971880478474256) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 6936714436824497684488) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 104464611000356) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777399822) (lf 1134990677302902808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120437257) (lf 138551887888456) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 7010510422517748121612) (lf 16040943819) (lf 16040943819)) (node (lf 3342701) (lf 8707746009480191049784) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 89620801191966) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 1117002666804314140) (lf 12684992677) (lf 12684992677)) (node (lf 729111) (lf 1004407180038225934) (lf 729111) (lf 729111)) (node (lf 139104933028069) (lf 7010510426915794632724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 43432789811215) (lf 1117009268907638868) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460773) (lf 9298113863140357341214) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056395) (lf 1062965523153518652) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 936852087324147772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 204823) (lf 9150485859658302554128) (lf 204823) (lf 204823)) (node (lf 1564735) (lf 7822347323339725979692) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567))) (node (node (lf 123705863905425) (lf 9150395792063801491480) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443753096) (lf 131956428636256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007368016167084) (lf 7231970430594467725324) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473785) (lf 129754989428796) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11208302727) (lf 1134996726899245086) (lf 11208302727) (lf 11208302727)) (node (lf 7449403407) (lf 1144046255204073500) (lf 7449403407) (lf 7449403407)) (node (lf 2023647) (lf 122608164274236) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544167936022) (lf 1008905279020367912) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 778319) (lf 1071986468652433516) (lf 778319) (lf 778319)) (node (lf 14093884494345342271550) (lf 15570567272) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88520954929289) (lf 9150666003643397701648) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685090977) (lf 7600959377255090946100) (lf 12685090977) (lf 12685090977)) (node (lf 16040911015) (lf 6789041407241773760524) (lf 16040911015) (lf 16040911015)) (node (lf 3408201) (lf 134151559610406) (lf 3408201) (lf 3408201))) (node (node (lf 125906229502117) (lf 8855364980474223640600) (lf 125906229502117) (lf 125906229502117)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 81373390077966) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539327) (lf 134156257230956) (lf 3539327) (lf 3539327)))) (node (node (node (lf 84122371432583) (lf 139648916504616) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 7600833264370896437278) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 14161313828) (lf 8120901657) (lf 8120901657)) (node (lf 113643491687329514818043960) (lf 11007164452) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715081) (lf 1143993478645252112) (lf 10805715081) (lf 10805715081)) (node (lf 136351858458776) (lf 1080977167783411752) (lf 136351858458776) (lf 136351858458776)) (node (lf 8302034753247350751392) (lf 78074452492296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375377) (lf 93469494558756) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 711652306692849688) (lf 1946378251) (lf 1946378251)) (node (lf 954873085387358340) (lf 8855392017465150701620) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803301) (lf 846764700271607820) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359067) (lf 9003074050948594499626) (lf 3359067) (lf 3359067))) (node (node (lf 57728185999399) (lf 774706000279355420) (lf 57728185999399) (lf 57728185999399)) (node (lf 132506252353743) (lf 950360685572194312) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 91268994875406) (lf 132507192107241) (lf 132507192107241)) (lf 1080953530431176720)))) (node (node (node (node (lf 1597575) (lf 94568939094044) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 927836086473162780) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726248130400632900) (lf 1044957718492545036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 882793497827508244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 1135017070347386952) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 9371846796239801221150) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007643) (lf 1062965522482430002) (lf 1007643) (lf 1007643)) (node (lf 16980599027) (lf 1062947379332612146) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516071190661) (lf 7822194185559232315408) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570745373) (lf 109962706092076) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079))) (node (node (lf 8191075032088930599054) (lf 94568200896536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 9298276015816687157320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 7010528436916257636364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441009) (lf 9003074058645175894072) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 878296495940796446) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 15033171996) (lf 15906349229) (lf 15906349229)) (node (lf 581655) (lf 950350790772703252) (lf 581655) (lf 581655)) (node (lf 136905641205941) (lf 93468420816916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 113809185431691) (lf 1117015865977405536) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857885867424759956) (lf 9371954882630858309662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 14161510460) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 12617777212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893319) (lf 123154966773776) (lf 10268893319) (lf 10268893319)) (node (lf 8523341855) (lf 9298113870836938735660) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 104462731952136) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 7010609516003201613862) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 61028331806735) (lf 136355548954736) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399366828) (lf 9002857861673805905932) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3219847) (lf 114361960628286) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 1144003926154002462) (lf 11208417415) (lf 11208417415)) (node (lf 1360147564766511118) (lf 810734797835272222) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 2023575) (lf 130856850292846) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 1225023080250851340) (lf 9297843639466133225488) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8120639541) (lf 1144013269854748712) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 15973736558) (lf 1827023) (lf 1827023)) (node (lf 1148555359906676926) (lf 16375873652) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 119307280490633) (lf 9372062961325334003728) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 9371846808334429126708) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9002650696090946486284) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 101166478721066) (lf 3457359) (lf 3457359))) (node (node (lf 1026919682161262724) (lf 9298113859841822457880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523123217) (lf 9372063005305799114848) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080995317913796814) (lf 936836692953399310) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 878288798419763216))) (node (node (node (lf 110510650499205) (lf 954870334929666092) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864371) (lf 9150359766565317345310) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368537) (lf 950362886608748582) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554745) (lf 1044926383753330726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82814444134824463330082835) (lf 86871082516496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845873323) (lf 1080987063388209192) (lf 16845873323) (lf 16845873323)) (node (lf 106994141370981130044981282) (lf 738678308946083848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3358995) (lf 97867541135396) (lf 3358995) (lf 3358995))) (node (node (lf 1269907) (lf 86871619387416) (lf 1269907) (lf 1269907)) (node (lf 5302198343) (lf 9298167918430513791028) (lf 5302198343) (lf 5302198343)) (node (lf 1117024664621465828) (lf 1044923083876270092) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440993) (lf 6936804531906789441586) (lf 3440993) (lf 3440993))) (node (node (lf 57727112224777) (lf 1080950779503951900) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085524113) (lf 1062972116733624328) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194321) (lf 8707709957593427836942) (lf 16175194321) (lf 16175194321)) (lf 878288798956634136)))) (node (node (node (node (lf 1335443) (lf 116559171977244) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 12080021532) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 1098994316951322636) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389300) (lf 1098966279941685268) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 774698310208405636) (lf 14228676692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996995749) (lf 131951999451166) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810635) (lf 1044957721445335096) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 855785095008075832) (lf 17114816747) (lf 17114816747))) (node (node (lf 810731505810817156) (lf 9297933711458680799248) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2072765) (lf 9371846803936382615596) (lf 2072765) (lf 2072765)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 130852890460196) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140077751713934) (lf 9150359763266782461976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 136353267253326) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148749317144620) (lf 97865930522636) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359091) (lf 8707718990081450033212) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (node (lf 4228210727) (lf 17046683676) (lf 4228210727) (lf 4228210727)) (node (lf 1827033) (lf 14161182740) (lf 1827033) (lf 1827033)) (node (lf 139104664330421) (lf 6936804515414115024916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113810124955783) (lf 1144046259834699888) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825623079) (lf 9298275992726942973982) (lf 3825623079) (lf 3825623079)) (node (lf 8389369941) (lf 14966833214) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 1062957274937262148) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1253401) (lf 139647641436176) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 8781695088973470040072) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 8781505954281794551846) (lf 3178821) (lf 3178821))) (node (node (lf 1368227) (lf 9371846792941266337816) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 139654620758136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 107761535320076) (lf 7584211023) (lf 7584211023)) (node (lf 3441021) (lf 134153170223166) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13745036271623) (lf 109964249595944) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974417) (lf 1008893184392364062) (lf 1974417) (lf 1974417)) (node (lf 5973385289) (lf 950352990869733412) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 828752502127525924) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956873) (lf 774698303697944592) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119913) (lf 1135017065582231592) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600517712) (lf 720652915320127496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391))) (node (node (lf 7969714099905612644488) (lf 774702701744455704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 6936642381429482881036) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375445) (lf 8707709972986590625834) (lf 3375445) (lf 3375445))) (node (node (lf 11208507526) (lf 9371954879332323426328) (lf 11208507526) (lf 11208507526)) (node (lf 62128917192777) (lf 9372081028500401651824) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 6936714440123032567822) (lf 1974385) (lf 1974385)) (lf 810737552788455440))) (node (node (node (lf 900799099506311300) (lf 1144021519279570988) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140480991253) (lf 98966650126366) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 1071979318001647654) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 828755800662409258) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 9297870661063897497616) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 1117024657037197352) (lf 12013887643) (lf 12013887643)) (node (lf 1876163) (lf 936836692550746120) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 101166076067876) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 9297870665461944008728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 9372026952319524274228) (lf 13490512007) (lf 13490512007)) (node (lf 1117024664621449416) (lf 10738565132) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3539297) (lf 103366038880306) (lf 3539297) (lf 3539297))) (node (node (lf 1400875) (lf 98959536488476) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 950340894631034892) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175145169) (lf 8707800029585975410702) (lf 16175145169) (lf 16175145169)) (lf 774702703288090648))))) (node (node (node (node (node (lf 1138821) (lf 1080947480969371672) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 131948911853596) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 1004393985764278284) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 738678309751390228) (lf 16846348531) (lf 16846348531))) (node (node (lf 10403029131) (lf 1116999922052169780) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 9150395795362336374814) (lf 64325524332597) (lf 64325524332597)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 1121530463204868280) (lf 1071950180540858410) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 46731190542357) (lf 927820693310341136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065121946) (lf 1144052852273938472) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1892515) (lf 10738532360) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 9002857874867945439268) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1008889885857480728) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8707601870102859120652) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 9002857885863061717048) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 138551552344092) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1144013269854748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1004393985898496014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 9002749779680795328532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94567664820356) (lf 17047249022) (lf 94567664820356) (lf 94567664820356)) (node (lf 101716973625493) (lf 9298086841542593069086) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 14966784056) (lf 1826971) (lf 1826971)) (node (lf 68727732084797) (lf 1098979474886524984) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 954862087250813060) (lf 9297969740255699828752) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091061) (lf 136350985551916) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 6936804508817045258248) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 97867675353126) (lf 3457327) (lf 3457327))) (node (node (lf 123705863954577) (lf 7822230218754297856024) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560226109437932765320) (lf 136353669906516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091565) (lf 8781478918390379118604) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408249) (lf 114361826410556) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2617319431) (lf 1116982328389730334) (lf 2617319431) (lf 2617319431)) (node (lf 7449436175) (lf 1144037459110920220) (lf 7449436175) (lf 7449436175)) (node (lf 2023635) (lf 122607493185586) (lf 2023635) (lf 2023635)) (node (lf 9150688575524852891828) (lf 8707709960891962720276) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927828394321764486) (lf 684626310882066448) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544570687510) (lf 900818886352863272) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16980353237) (lf 1071984269629177960) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902529118) (lf 13959954512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330573028832560988168) (lf 9150593946049359642640) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819308705) (lf 9372062976718496792620) (lf 12819308705) (lf 12819308705)) (node (lf 15638257831) (lf 6051171644292049518604) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 8781695105466144456742) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 136349643374616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 9298167936022699835476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 129751768203276) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441023) (lf 130857453863016) (lf 3441023) (lf 3441023)))) (node (node (node (lf 40134926082057) (lf 136352529055784) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 6510288921) (lf 1062965521542905892) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164312) (lf 1044925284241702948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 114908697043081) (lf 1080943082922541072) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 16643981352) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 76974940848136) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1116976278524887064) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 8855364995867386429492) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 765699906978791436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359063) (lf 107763548586026) (lf 3359063) (lf 3359063))) (node (node (lf 22542605918217) (lf 9372062965723380514840) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 1004392885984198664) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171728) (lf 6936723447322287325198) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1008895936393117712)))) (node (node (node (node (lf 1138823) (lf 107212987154460) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 810742494416699420) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 950362884863918092) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 828750302298963988) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 8855337962174994251806) (lf 33538661720085) (lf 33538661720085)) (node (lf 679963) (lf 950362887414054962) (lf 679963) (lf 679963)) (node (lf 8523833459) (lf 846774597218435122) (lf 8523833459) (lf 8523833459))) (node (node (lf 83418980840614172431630340) (lf 1134986279256391696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661785629) (lf 8855247897879028072492) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 8560027915313891016712) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777367054) (lf 1143997876691861528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8560036924712169029644) (lf 16040943787) (lf 16040943787)) (node (lf 3285391) (lf 107764488110136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 86865915215902) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 1135017065582231580) (lf 11611185293) (lf 11611185293)) (node (lf 974931) (lf 1044957718626762766) (lf 974931) (lf 974931)) (node (lf 139104933028053) (lf 8560036929110215540756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301739535) (lf 1135023667417153620) (lf 5301739535) (lf 5301739535)) (node (lf 134702322458773) (lf 8855446048566051340318) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1062972120223285308) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 1062952876890751036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 253975) (lf 9371846788543219826704) (lf 253975) (lf 253975)) (node (lf 516127) (lf 9371873825534146887724) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 8560136001704948105224) (lf 15906676901) (lf 15906676901)) (node (lf 3473719) (lf 8707691956389057855526) (lf 3473719) (lf 3473719))) (node (node (lf 15100813465) (lf 9297969744653746339864) (lf 15100813465) (lf 15100813465)) (node (lf 15772278987) (lf 136354475212896) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 7674692288364302270476) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506553) (lf 130854501072956) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355786375) (lf 1134993975838007326) (lf 13355786375) (lf 13355786375)) (node (lf 7449600015) (lf 1135043453861691420) (lf 7449600015) (lf 7449600015)) (node (lf 1826967) (lf 122608298491966) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 114359142055956) (lf 8523817079) (lf 8523817079))) (node (node (lf 44531361898505) (lf 8264825971336519286800) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 1080962874132037672) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 1099008065611399276) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 1099008062188847212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520954912905) (lf 9298239956233342550032) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548449) (lf 8855337974269622157364) (lf 1548449) (lf 1548449)) (node (lf 16577781927) (lf 6936615359831718608908) (lf 16577781927) (lf 16577781927)) (node (lf 3424585) (lf 97867943788586) (lf 3424585) (lf 3424585))) (node (node (lf 810742502000967812) (lf 9371873814539030609944) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 747685508603494414) (lf 140203773452495) (lf 140203773452495)) (node (lf 878285499884830736) (lf 134156391448686) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 110510650499207) (lf 900814494413422636) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538930286643) (lf 7822194193255813709854) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272277) (lf 14966620196) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543862660726840) (lf 765703206855852070) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14026940553) (lf 711647908646338576) (lf 14026940553) (lf 14026940553)) (node (lf 12819341483) (lf 1135020364117164072) (lf 12819341483) (lf 12819341483)) (node (lf 1013431976714764448) (lf 720657313366704136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408145) (lf 6789203550022498926628) (lf 3408145) (lf 3408145))) (node (node (lf 10671579283) (lf 6346391613663047041048) (lf 10671579283) (lf 10671579283)) (node (lf 1026930679425286276) (lf 9298113875234985246772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 855771899526365196) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 129753781469226) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 810734797835190300) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 1004403881100640264) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194349) (lf 7674611224670521081870) (lf 16175194349) (lf 16175194349)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204363) (lf 107213926793244) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 1080958476085461020) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762089264516544363790356) (lf 1062965519932293132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 1044923084413141012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 113260301500446) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 950362887816708152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599019) (lf 1098976176351641650) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108257235077) (lf 8264916043329066860560) (lf 117108257235077) (lf 117108257235077)) (node (lf 1423171020843745308) (lf 7822320301741961707564) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 7315726437) (lf 6936723444023752441864) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104918) (lf 7822194189957278826520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 116562057658446) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 7674611223571009454092) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 129754720993336) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 810737553727979550) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 16107044892) (lf 103915460010125) (lf 103915460010125)) (node (lf 974871) (lf 950360686377500692) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 6789203541226405904404) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87420906365063) (lf 1135030264486920288) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 9150666011339979096094) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 14966816828) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527069) (lf 1071961175657136190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546515) (lf 131951059927056) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 9371900847131911159852) (lf 1564831) (lf 1564831)) (node (lf 7449944167) (lf 107761266884616) (lf 7449944167) (lf 7449944167)) (node (lf 3277117) (lf 8560136018197622521894) (lf 3277117) (lf 3277117))) (node (node (lf 319523) (lf 8855337958876459368472) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465414) (lf 138554572243056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 127556100358206) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 1144001175226966046) (lf 13356032135) (lf 13356032135)) (node (lf 1360147564766478350) (lf 900806791724859422) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 9076798002143725928598) (lf 1728672) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 747687708834709540) (lf 17114800375) (lf 17114800375))) (node (node (lf 1225023080250851336) (lf 9371630615761105649680) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825541145) (lf 13422362664) (lf 3825541145) (lf 3825541145)) (node (lf 2089183) (lf 16376291444) (lf 2089183) (lf 2089183)) (node (lf 1148553160883421374) (lf 6789149506826970382372) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349897) (lf 9372080975723843518480) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 113261777895476) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 78074720927756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490127) (lf 7010609518202224869418) (lf 3490127) (lf 3490127))) (node (node (lf 8412526040113556504708) (lf 8855446045267516456984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192783) (lf 9372081019704308629600) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374734) (lf 1071944681774759950) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107212047712272))) (node (node (node (lf 110511187435657) (lf 1116987273641295907) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834789) (lf 9297933719155262193694) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272265) (lf 1004407181648838694) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238745) (lf 1071947981517602854) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 1117015860944044072) (lf 12819259563) (lf 12819259563)) (node (lf 1892581) (lf 765699906710355976) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077))) (node (node (lf 1269899) (lf 8264852997332330070040) (lf 1269899) (lf 1269899)) (node (lf 98531217785703672605851654) (lf 9371954894725486215220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 1062937482385784844) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473761) (lf 9002839868166017318962) (lf 3473761) (lf 3473761))) (node (node (lf 57728185999369) (lf 1116979577059786780) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178546321) (lf 1071979315988381704) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 103363622961166) (lf 132507057856721) (lf 132507057856721)) (lf 107212584583192)))) (node (node (node (node (lf 1597587) (lf 116561319460892) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 1008905279020367900) (lf 12684992683) (lf 12684992683)) (node (lf 9003002018649834406084) (lf 14161117196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434528969722038816768052) (lf 10738630676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 79174300680324) (lf 15033983072) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 136350046027806) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1062965522885083192) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 882806692772347960) (lf 2089211) (lf 2089211))) (node (node (lf 954846693886673028) (lf 9371720687753653223440) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058221) (lf 113261241024556) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 8781397851398063046664) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 134151425392676) (lf 3326245) (lf 3326245))) (node (node (lf 88521357598865) (lf 9297933715856727310360) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590572) (lf 6936804511016068513804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277173) (lf 9002866895261339729980) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074183301) (lf 1008895937332641822) (lf 11074183301) (lf 11074183301)) (node (lf 2886000655) (lf 1008919572671741980) (lf 2886000655) (lf 2886000655)) (node (lf 1777863) (lf 116009483894820) (lf 1777863) (lf 1777863)) (node (lf 134705544077493) (lf 8707691946493453205524) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 711647915559436422) (lf 1135043458626453624) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228325415) (lf 9372062969021915398174) (lf 4228325415) (lf 4228325415)) (node (lf 6241820701) (lf 1062965523690389572) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 1071964474192019524) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31337759285257) (lf 9150512881256066826256) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819341497) (lf 9150666019036560490540) (lf 12819341497) (lf 12819341497)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 104464745218086) (lf 3195205) (lf 3195205))) (node (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 8707800028486463782924) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 129755526299716) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13745036271621) (lf 1597480) (lf 13745036271621) (lf 13745036271621)) (node (lf 16107536528) (lf 1080950779504033822) (lf 16107536528) (lf 16107536528)) (node (lf 8120901717) (lf 1004403882979688484) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822310) (lf 846766900637040676) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 114908697059465) (lf 810727101253779472) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279119897) (lf 1144024264971190312) (lf 66524279119897) (lf 66524279119897)) (node (lf 12986944728738600517712) (lf 6051162634893771505672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 8560036937906308562980) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161576596) (lf 810731499300290584) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 136351522422836) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 9002857878166480322602) (lf 3391829) (lf 3391829))) (node (node (lf 15436406946) (lf 9150666008041444212760) (lf 15436406946) (lf 15436406946)) (node (lf 53331750363153) (lf 9372081032898448162936) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 7010501416418004992014) (lf 62129856946281) (lf 62129856946281)) (lf 900827137522073616))) (node (node (node (lf 900803498022609030) (lf 900827139937992756) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987412517) (lf 7600869293167915466782) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 14966636582) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521933496) (lf 846770199171924010) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7748434236364146507923) (lf 9371657637358869921808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845791403) (lf 1135039055815114792) (lf 16845791403) (lf 16845791403)) (node (lf 1876131) (lf 1044923083607834632) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 7010609514903689986084) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020038606868) (lf 9371657641756916432920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503843527) (lf 9298276004821570879540) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 6272631652368769122316) (lf 7449976939) (lf 7449976939)) (node (lf 3162467) (lf 104465550524466) (lf 3162467) (lf 3162467))) (node (node (lf 11611234443) (lf 109955994943516) (lf 11611234443) (lf 11611234443)) (node (lf 1080978823360086160) (lf 116009215295500) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 8781587005880947834894) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 900827138058944536))))) (node (node (node (node (node (lf 1204357) (lf 1080971123154092056) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 136347495235612) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728707) (lf 950357387305697292) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 747685509006147604) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 1135014320561684532) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 1071979318270083114) (lf 761883) (lf 761883)) (node (lf 8523849851) (lf 1098971778305130538) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801155093) (lf 1008885487810969616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003272882405530) (lf 98967589650476) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 103365099356196) (lf 3490077) (lf 3490077))) (node (node (lf 10551960965571011592206) (lf 1080947480969150488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 131954818023496) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 90169349013516) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 103366441533496) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 139651063988252) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 13422362652) (lf 130303739125925) (lf 130303739125925)) (node (lf 729159) (lf 1004396184921784334) (lf 729159) (lf 729159)) (node (lf 136905641320629) (lf 90169885884436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 950367286131720252) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 12349341752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 9371756716550672252944) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 138550008840236) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 6936804525309719674918) (lf 3277107) (lf 3277107))) (node (node (lf 15100813471) (lf 8264952076524132401176) (lf 15100813471) (lf 15100813471)) (node (lf 8560262138234951729288) (lf 138552693194836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 101164465455116) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424633) (lf 8707908141265799938108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764803079) (lf 1116999920575774750) (lf 4764803079) (lf 4764803079)) (node (lf 4228177935) (lf 1117024657037197340) (lf 4228177935) (lf 4228177935)) (node (lf 1728663) (lf 122607895838776) (lf 1728663) (lf 1728663)) (node (lf 9298262528114529304756) (lf 9002857866071852417044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927828394254614662) (lf 6346364587667236257808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512781245633052694) (lf 12080021544) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 138553499295956) (lf 15570985064) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544902398014) (lf 1071984265401319528) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573028832560971784) (lf 9298167898639304491024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 16577847527) (lf 6124958620587021942796) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 129753513033766) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414894044026257412) (lf 138548666662936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092566125297806) (lf 9150666041026793046100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 130851279847436) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473791) (lf 134155988795496) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605864921497911300) (lf 138546787147816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308920467) (lf 7379472335485979164702) (lf 16308920467) (lf 16308920467)) (node (lf 8120901705) (lf 1062972118612672548) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 1062939682751217700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805715085) (lf 1116971880478375952) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280857) (lf 16912449576) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622460577) (lf 8707502788712033533960) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 7674611236765148987428) (lf 3326217) (lf 3326217))) (node (node (lf 2080612379) (lf 1134990677302804504) (lf 2080612379) (lf 2080612379)) (node (lf 117111478853765) (lf 9298086853637220974644) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 801728703997820940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424599) (lf 8707908131370195288106) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178595529) (lf 1004396184519131144) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662138960) (lf 7010510423617259749390) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 10939072540) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 900814488306286620) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610181) (lf 1004406080392364044) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 846764700808478740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624270987) (lf 954873085252239432) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 9150485867354883948574) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007691) (lf 950367285460631602) (lf 1007691) (lf 1007691)) (node (lf 8523833451) (lf 855781796473192498) (lf 8523833451) (lf 8523833451))) (node (node (lf 99516071190675) (lf 1143993478645350416) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570810925) (lf 9150395803058917769260) (lf 68723570810925) (lf 68723570810925)) (node (lf 1597603) (lf 8781388844198808289288) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572064459407374) (lf 6641602569237720039448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874249) (lf 9371873840927309676616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155)) (node (lf 3375473) (lf 114361557975096) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9463472261) (lf 107212987236382) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 13825064988) (lf 15906218149) (lf 15906218149)) (node (lf 778263) (lf 1071979316391034894) (lf 778263) (lf 778263)) (node (lf 139104933028021) (lf 91269397528596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301854223) (lf 1144030866671910996) (lf 5301854223) (lf 5301854223)) (node (lf 6936804533563976614036) (lf 9150593953745941037086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056347) (lf 1071979319478042684) (lf 2056347) (lf 2056347)) (node (lf 14020088513050138345532) (lf 1071960076145508412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10268893331) (lf 113259361976336) (lf 10268893331) (lf 10268893331)) (node (lf 1040447) (lf 8265096202707324796972) (lf 1040447) (lf 1040447)) (node (lf 16443547845) (lf 9002857859474782650376) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 9002839861568947552294) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 9371756720948718764056) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 138553498501216) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063399415980) (lf 8560136003903971360780) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3539321) (lf 134153036005436) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10134610055) (lf 1135014319085289502) (lf 10134610055) (lf 10134610055)) (node (lf 1360147564766511142) (lf 1144050653250650140) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 2023623) (lf 127558315409512) (lf 2023623) (lf 2023623)) (node (lf 991351) (lf 129752305074196) (lf 991351) (lf 991351))) (node (node (lf 44531361882121) (lf 8855121781696298680336) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 1116991671687872552) (lf 3825639465) (lf 3825639465)) (node (lf 778271) (lf 15839420524) (lf 778271) (lf 778271)) (node (lf 1148555360443678942) (lf 15839002732) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 101715631349909) (lf 9372026932528314974224) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515681) (lf 9150485879449511854132) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 6936804527508742930474) (lf 3359055) (lf 3359055))) (node (node (lf 1026919682631049378) (lf 8855392002071987912728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53331750412361) (lf 9372026976508780085344) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 765699907113009166) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212047613968))) (node (node (node (lf 110511187370119) (lf 13087637548) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579237) (lf 8264916051025648255006) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368585) (lf 1004396186532397094) (lf 14564368585) (lf 14564368585)) (node (lf 13872496542763149099064) (lf 828753601639153702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14027071633) (lf 6346391609265000529936) (lf 14027071633) (lf 14027071633)) (node (lf 12685041835) (lf 1008922871206674472) (lf 12685041835) (lf 12685041835)) (node (lf 1013431976714698912) (lf 6936642379230459625480) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457297) (lf 6936777502612443775012) (lf 3457297) (lf 3457297))) (node (node (lf 10671579275) (lf 6641539518842936737816) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 8855446060660679245876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803273) (lf 882793497290637324) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375457) (lf 130853293113386) (lf 3375457) (lf 3375457))) (node (node (lf 31338833158153) (lf 10603446300) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178595473) (lf 950362884595482632) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 7010591488410552565774) (lf 132507192074449) (lf 132507192074449)) (lf 1144003925214478352)))) (node (node (node (node (lf 1335435) (lf 109964249595932) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 1116987273641295900) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 1062972117002059788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 1062937482922655764) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 24740957921293) (lf 13826023502) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 116558836432926) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 950367285863284792) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 11946688562) (lf 2072827) (lf 2072827))) (node (node (lf 117110136316053) (lf 8855211853688846254096) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548469) (lf 8855337969871575646252) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 7010510420318724866056) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 127554355527716) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104910) (lf 8264916047727113371672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147913) (lf 123159127523406) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 8707628891700623392780) (lf 68727060930667) (lf 68727060930667)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 878300893987373086) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 16643981340) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038938879508502) (lf 950362885400789012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 9002812830075578630164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113810124972175) (lf 1144037463741677664) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424645268) (lf 9298239963929923944478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 1071979319612260414) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 12751994942) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546503) (lf 136349106503696) (lf 10671546503) (lf 10671546503)) (node (lf 2089151) (lf 9150593961442522431532) (lf 2089151) (lf 2089151)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 103365233573926) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 9150485864056349065240) (lf 417827) (lf 417827)) (node (lf 100948774286038799349235726) (lf 139654083887216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 8707718963693170966540) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391869) (lf 129755123646526) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7305658333200028598407) (lf 1144021518340046878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417361) (lf 10603528222) (lf 1417361) (lf 1417361)) (node (lf 1777753) (lf 1826976) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 765702107344224292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1225023080250834952) (lf 711647907975233552) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8120639529) (lf 1008916274136809512) (lf 8120639529) (lf 8120639529)) (node (lf 1826975) (lf 16376389748) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 6936723459416915230756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307817394313) (lf 711652306021744664) (lf 119307817394313) (lf 119307817394313)) (node (lf 1614019) (lf 116560312827956) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 720657313635139596) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539279) (lf 7231970447087142141994) (lf 3539279) (lf 3539279))) (node (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 9298276037806919712880) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788341966) (lf 10738581518) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 774708755769425936))) (node (node (node (lf 684626317392527492) (lf 1116987273641484332) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538661834773) (lf 9371720695450234617886) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950553) (lf 1044957720237375526) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 11141382182) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 8855148803294062952464) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 1135030259721961512) (lf 12819194011) (lf 12819194011)) (node (lf 1925349) (lf 828750301493657608) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 8560118002699601379364) (lf 3375385) (lf 3375385))) (node (node (lf 33537050976269) (lf 8855148807692109463576) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893181639) (lf 9150666023434607001652) (lf 13893181639) (lf 13893181639)) (node (lf 1117020816129425608) (lf 1071944681640542220) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 101167015591986) (lf 3490145) (lf 3490145))) (node (node (lf 10920940896786378440740) (lf 1134993975837704220) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 132506252353681) (lf 14966390792) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177961) (lf 8781505941087655018510) (lf 16175177961) (lf 16175177961)) (lf 774702701744513048)))) (node (node (node (node (lf 7158066364012550996100) (lf 123158389325852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 1080962874132037660) (lf 11611234445) (lf 11611234445)) (node (lf 8117540287063797563540) (lf 14966423564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 774698310208405636) (lf 16107724912) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 138549069316126) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1062972119954849848) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 936849888300892216) (lf 2056435) (lf 2056435))) (node (node (lf 954862087250813074) (lf 98965710602256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091061) (lf 116559775957036) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 91268592222216) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 8560054953404329705510) (lf 3424553) (lf 3424553))) (node (node (lf 10805829785) (lf 9371720692151699734552) (lf 10805829785) (lf 10805829785)) (node (lf 128107132035209) (lf 139651802185806) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 7231952416195958210572) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309941) (lf 104466221613116) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 7449436199) (lf 1080987063388209180) (lf 7449436199) (lf 7449436199)) (node (lf 2023641) (lf 122606553661476) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513108) (lf 9002839851673342902292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7600770206283894702214) (lf 1144052856904466556) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228276263) (lf 9372080983420424912926) (lf 4228276263) (lf 4228276263)) (node (lf 8389369885) (lf 14161576004) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 1098986071956291652) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330428896601853558792) (lf 9298086833846011674640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 9298239971626505338924) (lf 1564861) (lf 1564861)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 8560226090190170095654) (lf 3227973) (lf 3227973))) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 9298167932724164952142) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 114358605185036) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359103) (lf 130855037943876) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 116561319460904) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 1116979577059868702) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 950362886474530852) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 855774099891798052) (lf 2039929) (lf 2039929))) (node (node (lf 10805715087) (lf 9663905808) (lf 10805715087) (lf 10805715087)) (node (lf 66524279021593) (lf 14227767336) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348696) (lf 6124949611188743929864) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 10200776728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 81373255860236) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 103365502009386) (lf 3424597) (lf 3424597))) (node (node (lf 126455045701766) (lf 9298239960631389061144) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843385361) (lf 1004379691844468744) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 8707601871202370748430) (lf 62129856946257) (lf 62129856946257)) (lf 9663963152))) (node (node (node (lf 900803498022609028) (lf 13087703092) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 1004403883382341674) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521802424) (lf 882798996190953514) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 810727101253877776) (lf 1220629) (lf 1220629)) (node (lf 855787295240175770) (lf 1144046255204073512) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925351) (lf 1062937482117349384) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 7674692301558441803812) (lf 3522841) (lf 3522841))) (node (node (lf 10478164998020038606860) (lf 810731499300388888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893165191) (lf 9372062981116543303732) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 6936714439023520940044) (lf 7449960523) (lf 7449960523)) (node (lf 3260771) (lf 129754318340146) (lf 3260771) (lf 3260771))) (node (node (lf 15772000427) (lf 327708) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069898670224) (lf 122606285062156) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679219) (lf 127552879132686) (lf 7852679219) (lf 7852679219)) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p30329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1774354511f9fde1e9288ec07100d6007a3aac4c908c612dc3aa511b805e027a394c7c10e5144663d28668a05b40b43945117a1361e8a3b2c7c10eca10da88ac6590cb61442889c6bd0d7e160429485aca223124c848510f89a20fc423a84e8a21b09d472d510b8f8e1d4e3cb8752a2130414308907aa20f183486151058d221b42881c0610289440631d84c50d7943fe26190c2a1f7059c26790faa1fb04140a150c7899e0cc486350fb8972137c3b787c10e1643e61968fd2a1ef0b8c0ac50f588c612e426f50f38d8e427426f50f187ee13ba877c4d706763f62210c117084143b6233855b0cd943ae26683332115136e23083db09b5314e2ea8c52a1d31a1c84850c38636430a873c103062205f2399c73309e61e343bf50e580c20502871c44121b5438629381cea1b7135c86d50c78d0e431c7e950df88c20f7426e50dd8896114c86dc3351fb143662628420a11f12e48475035880a40d286bd08f02521dec0c487158e721c5286ace991d620a2472e50d3895e1af2868c7a90e55433e25c8465211e050c866c7730df71ea437d50cb8c3241ea864c6570ca61442863c3012121431626190c38d2e1af2860c4d50672065425786d0a143428438550bf8d361a6428850bd806e046c00a80a2a033101480c50bb89aa1a7419d86d6a173101421050b7880a10723bbc7790eed42d60be90b38e061be282ac167025241540c44fe19fc2050a03fc13706f6115203ec07d000601fa858c4c30d79419e2b59066a15f133c054818ca15b189c3198510a153195426a86230c561a4485450ab820a41b6201906ca1531b3c853c5c30b8e1442852c4c91faa1dbc3e0870b1fa5428e23f815ca0ef133483b50a18f821dba83bc4df0ede1f0438587bf20ed4236268908c82df05bc0588192a0f7117c201907a8e631ce4398509f88f615bc341509d8ede426e3e087bea1331a1c7ea876f212f1f043df9090a12b032c0bd509382e2135c7ec8303026a09a2840c10b21014246266865106621b1a847c46509bd423623884c109d9422e2dc86c8a0fb194483e506f89a241ba844c3770751421e3dc87b6a10b1eec3af8416a1071d843bc87bd0d5941ae23f82e920d51d7e3d4875ea10312f483fc40308b2105c7f88fd4a0fb133434390570d8e1edc3dc87c2a0f7105c0a190798eba1ee437c5077831210d436350758d3a1954839c4d5066e1b42838c75d0f721c32837c47720c141b620b875f0f521c140be506b833e04c40ae50698a7e1b3a3aac6ad09be1d543db50678caa13542b385110d36170c367506589261ab2831c6230c561442389c7790e251c0e3dc8702a0c3130c276505f88a619fa82ec66920b71ddc3bc87aca0b3135432a86d0a0af1a1c356505582fa414e38587c10e01414631a904f88e219fa826c0870b65153e2a7854d08a9412e2c685d0a0931db4301801d0a2101560dd854f00a9411e01b80a2a08b1eb437ec7790df9410e2908572a083148c2b940a584b602860508005014940fe229815ea07b14bc320503b8a8a1e2a81cc0bd009e1152801c43d087e400a39ac78d0e6940de29f85d0a06b13042105033811a080a1b1c35306c51db60df82990c0609a23a1c76d0e851a161bd801e86c30d4c208836083c3148c2ba405580aa078233ec67d087e1a12818c5810b5540be0ba8173003d40b63e087a2a057141c2e8502982e60c0a813c3530a3e10441b146ff837200f415481d48dc70514360c6e30dfd1aee35d849d0d810dc61ab8370a04b14fc2ba479d8a7e15ca36dc78d0f39187607885ff0e821b6c37a879d0c3a0b640864235837200e411a81cc8f1701440ef46df8dbe1e2a811c1b9008214cc0e9478389e61b7c3c150218b061614258501f837214c430181d5000e09a280ac1b9203e074427a84f72029407e001800503be13fc101501d8b0e080a393c6db0e4d406e1ab80410a660db21b7c357008214cc1b7501988e2108a80bc5870b5940560ef800d04051cfe3d0873e8f1306e4020853303a11c5e3c487a10e2d16ce2c682028b5f16bc27b85b2a0271bac808c7c10e15403e29586b8818b10dc38787a90ecd030e061800d01894036301829f0c89402e49189410c322542804d0091f8d2c6649189ab00c22d3a561cac30abe2c62578cafd15f6184457850099f9617747e65007812612c2802c6030a4618fa801c4d109ce1b3c25583c28af715ec52a8a8f0aba2a32800c4d108ea0fcc2754fff92e225dc2ad89788af715ec52f855b14b915ee2af8561156915e62bd84f50af13ff6268840508da11527fdc4d108ee13b27f4c4d31fd13fe6043821f01353fde2c685d28d3f163c101460588aa12c430285110d3619722c5c6a10d3e14421d5c16f003d0e961d5843d074916262c5858909613fd623e815e9fe711f40b04ff18ee23fbe3dc875c9fdb05ec3af87a90e093fae38187558f721dc2370c6e10ea910be21a842f0d8d3fa61bb83c89fcf0ddc26883e507893f9634e86d29fc713042618aaa8baf0ba452f45d58bae13fc2ea4fe18e161f0437b4fdf8d8e0c0638987790f91058e2c884b082b3058c220815885ff0c0425782fe9fbb04d40b6819a9fb716842d385109fb305c40ca4fd788d60b643344fd58992116425a84de9fa704b40c44fd189920f8423284e28113119426d4085810a02242584fcf81f209a20e2c1b30389) (ReplayFast.packedGroup 6 0xda236cc6d90dd1415626084ec81130b5404450498a560db23e0c031006a107a3d9c04d08a91ec630680ff08451ea601e84228f4f132c8ee411188e6044220ec40508391e8625e906c8f3713248674797899e41523c6c4bd21551876139861c8f0319448b3477f896a41fa3bec4bf21cd1de60df90488ed70a448e747698992437a3b3c4c921e901fe26b807e89c7146c1b1418b899e062a1afc4c909c509860db8260838f0d4c1af41b38366071a1dbc4cb076d105e20184168827100c20944e189921382363c4cd0d8d063e267818e830f133c0c3418d899e0632364c4cd0d911b1626686c48d9b133436643bd89960ef21ddc4cb07750ed626583b48773132c1dc46dd8ef21b7236cc7a10db11cf63d9873c8ddf1e5c37747218f2e1c8221bc7a9086d1c7e3d4871e8e8b1ea43d346018f82180224ac7c1092903ce3e080f28e471f0439147378e6e1d1237ac78d0de91d1e3d8874686eb1ec41ba46018f361802279c77f09e51d1e3be84f28de71e0427944958ed6125221bc767086d1b763b4843686eb1d1c1ba40f38de603ca000c6dd00011b6636c800089b7132426d51e5825a06262678188a3c7119426ec4c909b903ee14c860301f609a2365c4cd0d953f5e3278fd6a2af13148ab506989aa41a28f0c1af2241409e0159026a06706f4819478b83761e2a826c1bd20994036298900ca03f0a7c80f469f837a1a7a7f2c4d51fc907560dc81d483a706e40e9436986ae0da2305c4090c1503f620580fc839f06e40e741d1837207420e6c1b9039913be26884ee89db134427644eb89a213aa274c4d109d1077e0dd81de83bb06ec0ee41db8376076a212c4050849107e202841e8847101421143b186b60ec21b5c35706d50db61ab836c878b134c1e244f189a213c21c0c3590701080e0de8202878f134c1e343c389a60f0a1e4c4d307910f2e26983ca8daf135436b46cf89aa1b3a369c4d50da509a60df82689f9f06fc7e7419989ae06620c9c4d703253f6626b8fd8832b135c0ca419789ae065a368c4d50da11b5626a86d4a0b31a4482c503b837640ea80ac21b20293f7626b8fdc8337135c0cd51df86f211528eec18709220eda8edc37707d20ea2044c12b08ca13240a290cd01111b8e371877a82df05bc00f51d9a22e19a28ebc02f00ed4756291863f23a714042b95157880a18dc8ab50698cb641a28e8c59f2229473e14582931de947361678f86822305740b08111223905be26b816ea3970e5c22a50858c3242128e4c10522b7132416a915aa37f18648df5085880612fc1889084a38f1d843de50858d5a042c84251c58cfe1a0c3139066a11f1324847466ba23e19aa8e1c55d22e5470605880b5003d44b623584bf225946fe25f831120d9137e26484dea37b059c87c51bb88a20ea28dcc2d7236f193c33451b586663f7a8d9c46b05be01942b08145208a19b28d8c1a102b946be0b390c6a35b193434384bf0622184c3dc86aca3571e9433251a9865e43ca8d3c4cf02520622870c1b921c14696317867ea34703fc85c519f8d2a1a4c288474d8f521d328bdd17b0cf91ce62d1919e8e131ce438451a186161af28cfc59f0a214676261910e8f7f1f0426687bf0d8d41862689060a337416c336508b899a422a83bd077085610a47ef51998c5e465e173867ca1e313440d290f0a32b193c336442188e6108220ac4030829107620e83650b59464e08184bd0c2a41ea8c8c4bd231f041483d472b8e1e1ea4395914ea31b160488a4b178aba158458b518b86e60e4a392c7970e4a095286cc47121b146260dc82b0a30f1a0c2a18454a0db042c83651858caa19fa8c1c10b02f945d615891750565460625c816721af133c86b44218c7610828bfc2ff02ea16ce0de85b2a2fb04a40a1517b8bd61aea8bcc05f02893f4e26783311fa545de0fa8d10a2eb00f40e851738c9e0b5c336516f8972059c267916f22e31dbc385c7c10e1643e626790f8a2df118c26f516d88a2056a8b5c1771ae51d863bc87609a3b15e476546f18e721bc2687cd3b1a1e079c68e474f8f821d3a8b4c697063e18bc35e5165806201da80ec4cd0c9a45920a3c1bd203904fe0a3842b027d459e197914ea24b13440d09124a2cb16e42f386cb21361e3a8b1c493090a05f286cc40521b1458621584290591457e201845d0216185425e84168f2b1e5c3ca505f8882417a8aec6570ace19ea8adc12b219d45662ae866ca2af0d9420e515585ce18bc8a8c6bb22a219fa86cc62d21b1454e394876ea1fb117c87e4421880a131421051518b46167c864514f83b20b228a6c3e71fd1452e3e391498f2e1c928a3c1fb060d4516082817ca287101421047b98cd21ede3dc87b6a28312fc08190e72166050a7efc4cd1fbd44fe16e81030c2644de2359136a27b11ac25f8403020a184420b913ba23e19a289cc60d0d791d563438754a25b100c082912c8eab0c443098754a0bb118c7ea861520b943ce26484b70d0e43ca3aec4bb0eb944de0a190450cd144d608584bd0c2a41b23dcc7b90f491c1e38387790f791d76343864d08061174308875c9fbf3f7c0c4513388e60572882c4d5220944c624e849f060544be201912d8c22105a895c4bf08d61844855512989a24492893c3bf0185449623c84eca24701d47f9512189a243c23aec4170eba1d843dc87790f4a1f0c3de86650d8a)) (q (ReplayFast.packedGroup 6 0x2cbc0d1891307c24ab459984bf09be1dcc3a289950256193c16c8fd7227e183458481a3122604ac3b986fb2572050c07f877b0de21dbc3948335062e0acc12f8f871f120b1c0bb824701a500060008997167248e459b40019faa1dcc37d800101e62672000cfd50ee61d143b890871fde1dbc84d84bd080600043fb87fb12da266c3089219256a457c3278417133e263c332810906721a7418b855b0ab215540b8830304be016c344868b0de5016e35486010b2e1bca000cfd50eea1e543b986fb0ee23fbc381876f099212f42018105225a105c20a8a7310ea21dc3078617034604ac48c814107c20174030805b000205f435386a5038e17942f484950e7615fc29a8746800305a40b580010e6e071a04cc099165e2ccc956907523522cd204cd2ad0132265c4ce90752352267a5a1c6872109026650880811672041483a8b3b16864ab404c4b4385aa2b0204cc6510d0e04ac91d8142810304149804043a55a28440c281b12132010c4ca8167260e2cba021c0c9132604140218b39246e2cda021c129020a12f40b39181211e1e6c3b787710ee640443818fef0df6061c0bd8415028202040118043013203ce8f98b4281330d4c0828403225a21d415c80f3013142665089099132a2cbc8c0907506662cd284cca112606265c84c899ca60741d49829302a613059c983d0f920221dbc847530582ce431c198918116714c0e0828b3b2603456c56052ff8bf213a297ec6f720224b3297dd25907754be6168907aa5ef0c94317917ba5d21aea854c6912152195482c86cf068a0d048bd52f58df60502979c2d1028545e616f9178a5730b3495c8144a5e3021c10152ef9faa4bb6923876ea5d71ca437b52e98bee19f2973c03506e14b961ad84b0a5c714c431f52e1815e061a96fd05b1fa94b763bd86f101a942be19990aea5b712d426e52d98b920f0a96bd0a11fa94b5618086caa2271a441a2834b22261b4a95ec6910caa416436783450682461434186bf0c56188c29f92bca5a704a4343864d247d4b4605480d4a35319448d45099a13241d44cf52cf88a6066a931c06124c51a6e36886d5230a1a0c34d86990a7e148c28852cd865a42ba8acd15915814b2e2c88093040547767ea87730e8a4772964c72f21a21c4c888c7c522214b1e01c81d4a58b193433452c3966a444453652c18d7e14a4882918d0da54afe2948644a57b160428852bba0b63f5a95cc05f15811bce3798743038d4ade34e8302a56b1a1c32686a90cca1774362527f815649fc1dc52b3830a06c2958c0ab030d4abe1968f88a55b4ab44ca8465165d4ab622f8459132d173602f80888b9717342e58510a557059c7e952a98b5e3ab2953c16703114a960858e48a547447c33246dd8dba1eb2940d281030d4a8626191688f5f1c543d7529fa52a3fae7f584dea53b1ddc26f529b86ee0f0a94cd19f0d714a5e3a291b785a646da903c703210e481a94ac16702f94a4e3bb84e0a3a3168c8e85291887e114c0ad415d88a60572909d213082d4a3e2b09172a51b195434151c58caa4712945c6550d9d482632892088c930dcc32452898a660dc2761cec31ce2079c7315005855e401415b528788a60582942c7530ee94a0e0988160a50310cc1db527f8922061a93ec37707fd49ee1ae8414a4f316042d6505588da415293bc47507e213c293ac35d0c1a42da913c061244d034602c80d0a3e704ac8f9513ba276105a939c60d082d49c63048fcea4df133409586510dba1f24362526d876a442c362526b825202ac0a092698df61e9a933c45303290e4e1b980ab07261e9a8f5d1eb082d0e4e3a68392a4cb12ec0838619082d498e2ad923ca4c30cec92d525f80f24976007811aa4b71a7436852598ea61c4292bc6870d89495616e8143086a19a2929d0cf074d46868d0817ca4a3130c274524f806e026a83cd079027d492e3a7909b249549368af86152275492e1da9249891e1b12923d011213644468888fd2a35b11ac16e91aca48b1a1c921c64d0d89490617e84b0a47f02a4199818d06021b1a91ed227208a465291dc6f721360cbc3635239820a48de16c9118a46b005408d52338a0218fa918c08d0b651e9e38787510f4d48be91390451fad48b632686c6a347170436545898c1a468a1e0c58907820ec28cac2d9232948ae1bb83c4a45314bc1b8522782560b640a250f38c9a43ca912c03506d5488e29485aa8107020c0515215a42a1d6a910c47709d13fb625f81051fda44b290fc333230148760948167030d486e0b8819aa43312d43088fd51fe2104a90bc4b909be059c3b79215a022061a909cfef0ee2137a908c3bb22161b22370c6e10f31483e16c8142a41b04d400f520b8c9a482634386c6a40f458c356507f82ce41fa902c52f06d9480e26184ee8c9316ec1dd46438c9213e4321511988be184425d841720f63fbc21a9118a40311dc27851ff89220eda8fec4dd1fe2105a8fdc54b03bd47e62ca86baa3ef469c38987c923eb16e436551f385b243f28f8c47509d147be292836ca3db11ac082912d23d741e40a051e9898211b427451b58c9a1a1c8da51e78c1a3f5a8eec6111fad473e020853303a9459e34886cea1eb1c0c3be50e78972478a86fc48f0d5d1b6636c90b6a19f113c34146d9807e0db204cc6d9013142ae2dc832f0d9541fe1968188a0db1a1c87546e98a4a) (ReplayFast.packedGroup 6 0x10dc24483b6a4c711ac931458988d616247eb448f891e0ed22c4c58902854c368d7896e8faf193c3eb530b8a521902981d0b7260642e2983c17103614c1685c90b701f24c0e01f811aa603127424f8304a5ab0cc496a92aaa5fb1a1c33491170d894bee1d7801ea5f300dc01d841ea38304d48e05271860a49c417f51c1a3820eae09a8199032e04dc1d552f38b823ee296fc46509bd41ce34e9072a5af059c8b88fd4a59b04b40b3833125ae0622961c33502e20c0a960c171032d4afe80891bca57b110422883a6a5773f5c82d908ea5734b7c7eb416d8a0e191209ac16d026a065295ac6190efd484e25a9212a55b09e41625299866a065a939c13521b51ede33487b70d6149ae24f9131060a09a400a82028ab304a42ac46c18ec61b048f952678d3a4374368524d82061d1a91dc269060548e622e924ca46f169435f52278d2e0c0a90cc25f03f60bfa90ac17304d1483688286910cb21af495f86bea3f3182413451f7826e48328f6c10508be479e0b38fe0a3b30fb427751c5825a0dcc1969094a18346d4276843f0882430236ec6dd0cd946d624f849d0672499c8d0c3390da1463e23a83f309e119ae22e866b082d45760828e1ca2b312f4095918ea27f059c8d351198b4a1aea889c46b244d43fe326913c9c230cbc7084785820e1e12865c5070b5942a61d884b0a1331c4c3975095815e4bec0c74fd386e63f4a841d083082d1f6632787d8a0f711042764b698c2618445b4507181ea04e2822c5010c89405e01e8ff18a6207527f6c5b91f713f860948fe1234d3f4e030926a99af1b2c84e84dc936704b409589788a87150c2a08454933b12d420b491788b2117c22d89b281e7148c079487790ee26723dfc7bf09b921de43b8279122d2676758899d1d292d1e86684de968b19343ec4b3f99a21a9c66b4b39a38e415a59ac61512492cce3098b2f8d0e47643634b2b8cd22c5682d84dc961b0c0c34f82fe93a70014101478589761e124cec2751cd1245e1478e5890ef21dc746487b87d613ba43bc27d1cb908a611481469067121c2428fde8e631cc43e547d988ba184425d913a8faf04ac89b479b88ea13b2379c6150c26274a300c3e109c117d695d84de8003000458f45978ade0b9484f867d089e18cc1d4857fa5ce0e822acc1030f3505ae31c86ba8133040c97940018002264a02ec12d2599000602e81a7035e284400085970132069c53487d90986069c0d7855914d2059c09487d702d5156626181a70cbe11dc91088770de61cec306915d0ab219f48c2856b0bea21e443d92988ab30d141a590590d761af443c887b0b46467a04cc5590afe267423b8099122e0b94306860114ee20c441991c48c031cec3004099820a12f404c8a750f0a299204cc105097a04a483a8099168d15fe082857e933b2d145398919066e3f942e480c3132b0cb40548df8922f11dc17291851651165e0d381af122e29c439d860d0b2e43fc59f45978e7618340b3845f0b2e46fc59e8b0d08ee0b948c290c716811efe3df876e824b3fc48af411f824a001c08f491b8256244e082879a90ef29dc4188833215121d6308866890e711ec2b783a08f0b04ac30c92f88e8f04ac3cd46a5a3722b0204cc09921962c422b1c25b03610e16094816982ce46d2021c747070a1e142b140019422000402189950d4a05a2438c33323ed1fde348831b066e4b0486146a58986069c53685db0d4a2cc43fb8b3525561c3c3a291e721851fde88982d90fed1a9626181a714da06bc489887110e648843528b3525561944198870f0e261bec3e486cb22d216dc5848b2b02060b441f2813f00c22c520b4c1a714da05a459a8167218e2cca0b4c995034e29b40d7891320ea05a459847fb800a01e20b4c12905b2193c0b487f7866e4aba0b4c46b02d2411495c40438002010c50847d7a20e1cee094816708be041425e91eb082e1d6c3b190110e1242540c34081a5561c4c3e4808082fb18348fc4081866219448fa4043808602044c9416b820a12f40b5817d123a41ec37c86910e75020622f8105098612f40d385db01021f6432887f714e60b643eb47f7820a130c25e812b22d2430c532860d25f11f6622f8105098612f40b38fd30e1a3fbc93990c28103117c08284c3097a069c0408831106629dc3528a7305b2193c3ebd10722751a9626186a48103020434b81670986117c08284bd05b247cc327913b0df21cee306870323410206592812902ce117c08284bd16524164040832b0c1a062483884168de7130c0d787d70fb2246448e86a588ee4af2021c0431325180683a891c808704140d381af008615fe2bf8601246e29d2300c12925fa47ca2cbc12902ce3fb489691ed019648522bfc65f123605ac88c4043834e010c2acca690aab059c8638b2680872c9483a8b2880032844000805d0085125608182dd0f35010e9568b2f0972010c59884df0ee61d1424a899480872cbc25c8995255a176c26f876f2022426c83a812b2586010c584853582060b443cd40438c5e0b94021867c892b46542ae8ac082fb47cc48c416b85b224620b4c2cd22b10426317867c80870c6c02180f38a421aea04cc2d11621020682c8345068219f435d85210d761a4432a92790d9d01765088b210102264a02dc5530bd1010e34b831b02e20cd418290170d7500069568a11008602640008a6d1662))) (q (q (ReplayFast.packedGroup 6 0xcbc79440298d220c6c3358029003214240b286bf0fea217612c8b168feb441432c90590636059435d866b005213ec34886bf098a191430684c30966004c32d864b03be4d1442e82cd05c6228443287f5114d217625988b3114221749a7889e916722c4459886110bf157416b81d91e5520262f685ac8feb4cec42f881112361fd20b2c1650cd600a428484fb06361a4436985ed0b5a1de6110930082cb19ac01491050d22142400e84fb06361964369816504d217b456285ac82cb441421f877926921354335802906b6111434884b102ca1654284801900260c6c36985b50cb6113c82c82e306a206a40cf85ed0ba602f41e283cd113e2024514889c9013211c9aa90f88ef319ac014800b003a0064009831b220a10fc348877922024cc23bcc69106361af44d9860d0cd600a482c8779101222e24d9c6910bda1b4a404c80705b221923bcc31b20b21354335802906b644142228691096205c435e860d0016142427d80130cb6176c2d6822f03be4d14404877904ae01dc4d9855d159b2b3477b8edd03d23432566cacd03c607bc68c4acd9a4e079479547798a1213ec3bc8ac584420bfa4d9c7d510be20bc408873b0fe9229e400881f22b2229a432c8a9100e456441046c188d612f408286c1082d202640488ab104626cc43282d5232128a62318a2906bd2b0e3ca877494534c5c3ba4941898a0dc2335c1bd063606fc17f46378a5614bc35d45a7945215744fe40f3940a156c4fe40a5959a156c5624029a6c645fc18d91050cb61964325843f0d221b4c82c8d9109ee144c07986371b2e02942d38ac31fb6095c35f86bb0ba612cc30686390a5e14c4014894103b22b1c56f89ff02162b94169866a92833c8c79a8d8d1dba3f3c7168177051a286a014c31b0d76183434886bf098612cc24f91050cb2113c229843f0da6416418182691f9e003c00380291c9a38a42af855d03b2379c6d88941021638ba6d8cbad174a0f846d84de791ce28ac1d383a100ee0efc9a88de713e938a618d86910d7e127c882844f08a610fc36990591c52239452381d90ac228a41d383a100ee0efc9a889f31bcf0cb40548de69c530b3c0ec8ba3021638a41a78e069c9b2d6c2ae8b5c9c8b07646c7402980522b1a38dcd8f057a36e2014cae315be27fc0858e270052071438d87431c8a17847268e4b08020e0c0e34e459c8a0a0471e834f1c2d36c608591fc958736c49b18d911b2e441418d84f70cb22b0c8c6913104d2005458bc20326012b0e34886d3220a196c27b85a7087e18dc9b4831b0ba62b04079844f20b218e435e86bb093614b4295936715864c0481983c501da33f473981e51cc92b0e5608b1715862cf26d8cd9104ba169e3489105063613dc32c86d30bda096477140a58b4e096405245a78d2244146c8831b09ee196c22786d30b4e1afc24d8db1043e0c6c34893648b4f13dc2d3852901421af406c80e909360f142e94d979b2213dc18d91050cb6113c34886d3040a3ba48e885290d7a126c9358d9701414d9e227843f26cd49ae18d8ee90a5213dc296926b26954d9e1f483a0a6974d2c7758d9904263d7a9a5d34b041a081c6c3534ba6963c1a7accf591dfe08246d64f59841a081c6c04ee79eb236541098ee6a4d71a4418d86bd09360814882865b089e1b4c81982030ba6021c1e2825d01de3acc7adcd7b1e07084c7354ee9840a13dc18d91050cb21a44771c6bf0d7618e49354db1a20a196c22786910da6028412d8d97a6ba174a6c8c31b220a1a443699367222935fe6cb8db11b22082c6bf4db184223b8a6cbcdb11e0608247ad4d859b0a08341098ee89b0b365c1038d84a6d3095c0d48000a6cf16042c69365a6021afa9b1d1050cb607729b0d3010d794d7e29686baa6bb036407483c4a6b7001400a811ca6b3000c007811ca6af3da41038f168117064404580bc9f37006400580a29ec344c435f4db79f364d5c7b0820d1b6d4d5e10782191b253e6e7cd8f55042236a29aad3170e2135760a68076805b14b40e84029805200b40128d5ca3fb11648fe517f84be0c6c898917ea6a71bc43bd5351833e06529a7c2d7267545fe12f831b0d221afc9a7822122fd4d3e12f831b05fd4d3625c933aa69736d41048f5ea69306b483053478a62073a9a2c0f30ae54d0e6b282071ac13b8e10b8ee2a41b00e40e6518d8636441421f86910da6416490686bf0c6e46328bfc31b0d221b4c8bf8302a01f02149274637898a18dc80790b6a68335ec99fcecf04223a2258acb150cd94cf60ec8f30a677118c2ae919b09bd397e0ec8e6e9c6f3a6c1378e5e8e1712e40b392950e161c0271ac0150245387e71a8e371de20a2c70f4e3785120a1c71b4e359eea38d41498eeca26b117489a53398036007488a53378a5a073a99ac0370245060e2a5878a82f305e424381828cbb150432e533391960f844e153318236007c1ab841ea65f00fc00f532d88c6137a995c3b909061372994c6d30daa196c85f53278672470205dc489086d02e605d80b9003d4c960508d7aa647193c5425321807a010420f531f8a0614242e9531d89ee174a98dc1df0daf196c2a586d6a6330d941d34833825a193c231833110664bb697684de8b131d1437d8588836f06d40db82c6a62f1e542f2531596be16645835313862605fa988c1bf037a0bfa987c7110ea61c3c26780ab06e6) (ReplayFast.packedGroup 6 0x35263ac4b508b24a7a638c62f0d7531be63088a298d331a44408611110d2fe628184fb0aee2fe42b94c698c2a184c4564c678c32420a631d1c7082d318644f859910dd31763e190870d51316623684c1216d30b61ad850906b2140c1f68c2c98a70d5c1ac850309f611d41f98573074130866108d0f03da07cc76f4c4d85d219546864c4b86ae143427d8473083e42dc08b864098830ba423f9184985f052422a4c2d8ba20f0a615ce1f1c7e09bc7124c29889a0582612c5d1079512be25786be984716ec2e088ba984334ec7a281e51e292fe61fa8bf8983f0d5c1ac8c1988fa0e9a60bd2bd1fe5303e7ac8ee68e1307046bf82151b090bde17b84b083031c240c04c058d2e1afa5ffc897079e22325fcc35706b201d423e83a287df0fbc1ad835925b12fb62d283290d7521ce1ab835910e52f8e238841e97c30ba4851478d844216b21d7c62f08fe0b9c8c240b381660ebc1e2471d8982107a36fc09714d11ac622f878c8d3711dc32a869a8d571aac24286b08b3b12e4976454b82ce3c8a269c4e12142062a251c4850926435a126c729058d037e2958370804b1294251824d1bce09342ce854b0dbe037c1a3802518a63082012c02517fe08346254025804a30846238ee917c62b040fa81e9189e40ec62040df89a6135c06f46df8a96134c26b834301bf30ac06180df1899152e2a5824d004a2f8436f871c97c3152c1268e4d18591c766438caf041a081c1078c1918d2309c665454b849a00945f683430a961c74669454b89a613542ea85f115822f842a5823d18fe07ac6414be198523bdc5f0454b98fa134c26a854b17f12fb61268bed19012fe60ef85d90006304a5f6c245047a32dc0e58c74849b0094607824d0e2e161c7268203001a2fb46158cb70496076c63a4bed849a32d460b80250b0e080c002802d010e2fb460f424d996a33445fc8c59182e009410c821504992fe662c8c17004a134c26b808d2066031c62984f7000607445e0424d849a308c5fc9015209a30941248c2e849b09341238c5d209a301262ecc69202a31ea62ccc0f1975305e012832d09aa135c1978a76981f0d1c62b4c01815202b45524bc19782303c6008215182d314e26984d71c59310e0df81bd060d08a60438228986313fc1014c2d996a322c1078cd0985330a46168c6303c631da616c1eb03e23162614cc711936079c62e4c27807200b2609c4f703a1302e2938bf7807207425fac83310152fce006820297db084c6364be78a4e2f9601981d097832f0410b821319592f865f28c5d17da07cc64d4bdf89fe16b25e0cc610432319a59fc8d711ce23ac41988e294b30b548f64025863a0092250c29d060d06ce5ed85c11781009626984d5004a06cc12c834f18a5072e2a581dc8367009426984d704ae0d0c1a780c318420934626402598de30c459f8a5904d6134c26a82590baa00940d98bdf194231a40e58cc503ea33245fa41cb8a8a077c00984d309aa17540dd84a30942072c11785730b2642b45fb905897bf30c4637826b14b22cfc01284d309aa09642ea8bdf184e44147714bdf84d6296459f8c6f004a1c7612686df848a16766408347188506ce1358a59167e009426984d504b217540e08be10366167436f81f1048a320a2ceca5909a6135412c85d5036615140ef804b0b3a07bc36fc24518fd16761228be6836706cc650402589a6135412c85d5040a086c110821f004a328463481b383e207bc662917f17e9009663681b3193e009460541b383e207bc0d9804b03be15146098025198506ce5ef8bf3004b00942be851d03661c7436f859c97c330a461181f103de30b48bf8be098df30c452c84d309aa09642ea8c6e9dc730841a38c2a98df3b8c6378c2f18f608f46434c6f98de092c11f8c2698df30941228c6e9dc7086c7718c7d049630a40f18c229dc731ec65081e318d130c626984d704ae030a5fbc4a3089609943054bf18a8a0772028c05103b52cfe59f84d309ae095c6184b3f967e32ec26984d5049a09647714be597ca07d40f78c6297cb2fc40f88be4967f0d0c59f8bf714b136c602581de97ef0d1c6238c3f03e2078c0f78bf71881332602581da967f08bc10d84a5094636c459f4bf797ee012c0ef8545199145fe025854503bd2cfe59f8cb494b345fc26984d704ae09641a380c3234a296461051a589a613542ea84d70186243c4768905121216e40578c2ea31b20cc4f4517f89aa135c76e8cba94b3134c26b80ad01522962882c243048230ba83bc2e5234934660bb8d18a0b3077c00985109e471a1c83b4ef7809647ea774c4d309ae036c0614ee38baa334a693c64d117130166938c049dbb0cbc1968a629c9b134c26a85ed0ba930c60618c309c5b03640614d2789a613542c68d269c53059c25c817a9bcf0cac1824db1853e0c1a6cbc6830cfe159c8564d9188b24b6a693c54b0bb134663538a089a1b11fc34142c385060a1c78242c1858610d416047178b0e0884819459b8a3a071438b859a838b00940e247378e6e1b9a5c0c60304d12c5e5c383cf17312b161e88b8494530f541ed8b80936711c4262862d216d22e62308373079e17041af924b0edd229e028931a873b11841ed87be806b00d4292839d06d921962c3852d044e16b23fac55d0ab62b5a112c2250072028a335c66b059e0b444c4466b93560b54567416583b2)) (q (ReplayFast.packedGroup 6 0x964101493f815e24fa9eec0a9066616e4129527f815649fc21983ba98ef02a463b53db89e61dba9ecc18b04a6452438852858d9e1b442da832b2656062c243849109ba4a141dc528181564a02995c71120221d4c3b7932aa23f1afc35e85a30c89199e30a915f223e199a79fc3db1e1b059c25c917109b934de69b8f0d03ca3cfa7f5c55b190d38a625c8feb1c514a8e9518416824b04947ea53d7807e0e8a9eac1c31df54a1e21f9286a7a7193c16b93aea7a304bc087815aa79f041420b519382520b748c953cd89723d129e5c0090036046a9e4c2d90b1244429e3c4630b394f1685c842508de406a1e0c3c10da14f0e1058e7ca78300f409153bf807a0732773c56100ca3b9a9decd051cd6079473b40fd821e03f29ddcac30bcd44862619120a77318ec37b53b7893a1b429dac5b70baa3b429d9c1771af54ec6199818aa75f04b4196914e8e5704b4196872b21f14eb62319171270d1b861b980af0dc11d5e01b811c830f1d5c38a8186a757166475653a98a9e397a9d3c463270e4afc3b753a58f5a1ddc9c653a3a62a3b3a9c7c30f271d319e25d8c66a1af12dc86b5097896e425a43ac45d10e94a3e233928ea74318448dc40fd82e603f29cfc48302fd4e76018811ca737153c9ccc1d91ced4e5e1ee80d6a72b11e45e2539383fa0c1a9c8c0ab0186375a370c5bb0dc14e3e2cc86aaa5f34be404e5003a00617241f5849b093a0f0c22786cea7131dbc9c48fdea71b118c9c3512f897644ba36ec4670ab60dcc20186dca7174e2c5c3856115c54e2e2ae855b15a94e2624384dea70f12dc26f50ed896e2cae2318b2a8dc3179c37083baa07b107c81e90b88723156c2338745072210c48764bc587ee13c25b4cbc516d22dca93ac52b06d11ede32787b690370ddc1f4881a978b09ac5b48615178940d623a859187ca13a21d8c591076131763088c5c9793156c7164b6b89ea174a37bc46d20691a165e48b6b16f119be1ac86848aff0f941bb84750afe1bda1c8c7450e9a19bc93a8390a00717241f5887b200613a29c2c5cb0d9d4e0e2dd8e0098cf041c6334c7d856e14a463e53818666482a821d0112136410a9bfcf85051a3be29bec4fb0a1a19025e4cb6b0c2a2f229bdc4fb0a0615ca2d4c4f50b5115c627d85030ae1309628183590a120d6c612513b88ba44ea9bcc2210b5d4a2602480bc80830104944537780ca34f29bac07d1a094dce31b8368a68b41a49a2537189ee13fc2b9536f854a4db601e81d2a6d714a43c65369a5920cc416253678c9a47d29b2c03d247913f627e850b0b59153e0ed81dd00a6153a902c46d206a481438e53638d2e0c1c11486bea6ab1e8c9a8d09b1dc54d3e1a18eb6a19713e48655157866e455c276534980be157477353318bb6157405251ef873247ba98bc5330dfd4bf607c829704d144be22e912ea5f716bc76745a989fe16a296dc2d9226d4b6627b85070c810ede05583b6a53f04a416e864d226d4a56024807698bb1a1c62e527d89ee141c31f526b88ba11ac4e752678a6208b45fb51fda3fa269c16d8984a45348a41d2526582524ac262ecc5d2415492e21d84b0a20b180c88251798c2645e291ec52d03a9050e1988142a14f193419990a6a45f07f4182522b8a62074a599c64d166547f616e82df159514f61968df889e7404402e42c98a5218fa130c2c50592098429e84f2a2231c3c88851fb85b2193c3a290d11fae0b14306825f0565474637d8ef6a34b0d147594e9f828a0e3c74f5195866e3f928bec7b5213643a27b3c33706a13d467a88f66a2f3118c26f87730e8a1bec92a516d874e49f41d25157887e496a884c377016544162988640a19b0f1c1e583770801401e26a869d200e0c125b5c6110c262daa860c1c31cd505b627b816ca15706e4157441d88de1072853c4a30d8d26a616c82d31351425e8be90cd25bd4216249818aa107156c2ae89009fc3000c00280bc8def11d41f29088828704ac0a18fe10dee124c84b5043a45a124c8d34f6b94ee2cb4055891c9ea33d443318f6a8b4f0d64203845481e7169c2b080f29f6b410c2908bde81fb098c07e4f9d89ee13fc2bb40fd825e03f20aec43f02b93e666998fb503e63c2a721ce431f3210447ce4f8d887a45b260fcf971c8210447c64bf980ea2fe460f481b87520e8c29283708e4f206c40e801e89e71c9c27946678cce10a4337507b9096213c00f4199832e066424f907aa0b30fa4915504d8cb209a280bc4cd21361d94245922c9eb30fb4275843d08820f1425681928b37085c2cd4f458c9e4d3a78ac64d25f9026609580989def11ac8bc4ee988d648ba773c46b24791e362c3878c962f28a458b4ac587aa2b126aec0311ab93b8e32890aa85870a2c1614edf8676499a726c2e525ed38b623591949bcf12e494a437586aa0dd269dc32518e1343e0989350844b021c1124cd380660732668c4772309332e22f926489c7009c271475d899a1d7263fc13118fd1c76236871c998b11e49a44cc3834e430265bc2ad202d32be2619220995b11bc8ab4ca18d2e327e18f9100993712fc8844c75821631d2645c3c9078e0dfc97d4c8789b60f6c641c7750f2a17a2640c1ad20a931fe0cf90da8783196c32c90bf214e1b4a047c4b1011e0f023dcc64d0f72415a1cac04d072a0e0263ec2b7055e180c31f4c7ba37e124c8424c7780c2) (ReplayFast.packedGroup 6 0x18b408182d1226e29caa42c55d0bcd520e30684c521855206532947f88ca423c3b990c58df6026202dcd3b0cfa165402d431f863e4312832d06502fd318e22d84bb18c64e3a53fcaa914fd51f60df81bd0611402e0988192978f18645d24b3595522a1253fca7f150d2216634888495571a9c2f44aa995562aec30c8aa89557184c30a8aaa94ff184453f48bd8abe24aa3d9c1330f6522ae8058b351261221645588850c3222f2342c68517ae2ddc30c8bc6966b184459a454188e213142a0512fa38e44baa3dcf871e0e078c79b46998be21a629bfc54f1e6d4d1603e93bc9c773ebc3318fa88d231a449a2476b9c761dac9bf4eed851e3bb27b9c2791de13bbe7b9827305123bba7b9cef504fa3dcaa3cc7170d75502619b8028a45f007c817922e82d7168c0b545c58b8a4a6a620d4090a4631028c1c4bd230514760d0944082a3054428e54778456334a28ec03101b64a520e2c51d042e071294cc1a725311d3623383d30e9a1bec8c58661220551d63269414a8e716d48ca5471865e3e229f6c4bf06264fb2a37c33321e5410e1999042a8db13d42a286470d0151ae16793aea8d306c41a854678ca63f3a84ac3732129519623b82e509860c9469d862f289a150265cccb90a9e3cf2a31c33f06923e228aac47f22a95186847945fa6a21dba879c46321e5419e32a92608d9f19543674699a0ce1a64945545d8a02191aa2dc2e72145150635e867d0cfe15048cf54599ef63c1c13782e91f0d01be099806f1fe5483e095920ea8af3eac783820b1ebd515626194538b4a514634b83210d7d513e3bb8766a89b18cca25c5210cf9511e74c94471cb6085410382131d4639ec1148d68a88f511c6b48177043238347519449807a00b2a23c03903a213dc2968ea3041e086473d92f11ad15116a228e0f1d620a2c74c5445a88a38341428e1aa88b0a0c1488ea4a8870e2c0e3544188f213c2a1fc5790a4603ec14c86030ae6150c23786448bbf08142d643e38bbe0ecc1f1543d84f609fc734543b84560a8c0e754399a8635941228d76a86f059c3954d85801a001403d4d7f801a001403b4d7d9afe361410c820f1af950d6759833f1d6d50ce0d2918e831b02bc096818ca3e30fcc8f8510388d2440a337c47d0cde007c03783a2a6eb03240309374933b03fc4ce5431867200a283cc1ad2251332e083907919953d661f68f58816b04cc0ce80b503254da632893688deb17dc2bc410d821a1bd41b14e399c720a1c13d8f769c7339041378e38a85f387413d8e96a2db50a48b6840086f30de41d3542d8032002c04f542b85423f3aa14c47b08ee10023b1c00f002a03020c0c1810ec5509e25a84b9146142960b390a4a84b059ca11c64f0e55508625f8bae962b118c58a50ed8c26193c876541f8c2643b2a0ec463242d134e0b384d2a1ef06a403a90f6a8374d4c0695419867605c492d8fe508a648c40cd47378e6e071aa0bc15127795056231855b09b6416c332533183b23cf298dc0330a4e074a5a6c40b080a048a052d331014a15845a652cf923e0f745a45143855a4db27bcc08f259d229e98d88a7026e066a7bac47322853c160d680009de33c147788f7905023dd2782d4151e0a09bc7c2541584da09d477c541388c60d7aa08c74f2136492212ac1d904a94e2632b86530a22418c9c445838b0e160c182540f87860f1c1bf80bc97c711fc33f46418c8e2f8c320422384460a8c0e64e219c4209fc77c4e619cd238142088e60a1631a448584c7182061e5a194c32918e14a063a79011250150167298f97050e3c7207bc0f7023549fe20284090c8d49261dd83b9086249227acc0b71eb2069424d849f078a11440c9510b8d96442c1de418787ae49fc3b79405030d12460c6818b086610d42488493077a442c3664f3b865e076479d46cf8d3a1b3a010c0210a2a50361c681c6a5274a4c7714e3b9c7638fc1478e20a817042c1868d5aa8130ba46865407898a18b4861540387ee4802995c587206512560948494a5c74b8c15950bf8972137a2b6c1050f2d15a62b68569217d49fe3a7901124fd109e388932b0ea6109c1dd418789c20d7c2418186a3ff12dc27043b7a3fe1dbc1db4f59834a3d624cec459133922ce9bd88b28b130b642c4459788f6165a92ac46b24a94c3e1e9930ea3d7117c8f55093a622424a9f7c29f0c06191a92cc76f085f0ccc21750cf887a433a842c12d27dd10be8089085085d0ede05583d728060d7c2438483084e062c92c83b6830f10ac0c3508581524212a02c48709c1061e055818707711c9605481d90e4a1c42a01c3d709c247fc3b75285815e4a12a00c55f190d10be84d9011066610bc85753ff8c324e3a850c05d214213829fec5690d054fee35482850d5d4fe634386aea7ef3f7c5ee53f59216018456c53f38816102413453f185aa1e029f5c05f27d51b261f085cc89470ccc2dc84a30d921f248d3c7770e264b7c24391a69fbf119409483310ca24bb425184871fbd4fbe3288fdea7db1664357509788ca425a949d2930f914fae16a8144a7d3004c00c8359017a0f129c4c56b0cf947fe3a79011015606340c5843323fd410e251812908c619348219388a5cb007c1f4c3e92211101e20392e4a5c74b8c15753e787c20d7a9f2c55b0bc542ae0df90aaa7c701bc7fa46f58dea1d029f0c5991f5547468e88772a7bf)))) (q (q (q (ReplayFast.packedGroup 6 0x13e42938e0919ea3a043108ac703da077c73640278a2a39fc28d802107063a8c72b8595040a0b3430f8e87038e009c0e681cf007a00cc2938e0919ea305c740828b03ea04f44bf41c78b2a3a8c72b80210706145473f851b0c3e3a1c1028e931cfa00e460582850d4e07440e68e8109ea198c30e8e09053a39e42ff861b0f3e1d0c15d8e6d038e008c6d88cf48c3b302c740802b0c39187e1028e9d0a62009c0e880391d25009e01382a90056382228acea31cae0d861028788804f0aa41558e091d0e14541b04021804e33d47518e570b2a08143c48e7f0a36008c0108e810a4e438460581d11d2600f41558e091d0e14548134021804e33d47518e57040a1e2473f8595071a008401e8cb7039a3a1c15482a51cfa39ec35381f50d762b6a010c02719ea3a8c72b82050f1239fc1c680230a361654704861d1d263594010861f000e14549a381cf1d0e13e45a4862184fe09a473c45158556145230fc7891cfe073437685159d0e104428a461d8f1239fc28d803924ce0734743826b08220d843a086db0a2a39f435386210c3e198c2ff8e7b052a39e228ac29b054639e430e8e7a804f3a8c72b820517ce3a0428a80330b2a334c5f285310a663a1c73f92811d26359414d82a90546009a940c0e31d753b36006809a9d77361404d4ea384163a2274ec205268d01a639b80689d2752e46b58d65041e35d267fce571cce083c72e451388223b02271c4e3042a4f0a271ce83040e3ab2016ce9d005a081496c94b919fe00cc6698be50dda1e24154829b0546144c74982111d0e39fc013ce091cf239ec20880270c3a138a749cebb1d9a385c7498ea3004e4a0267fccff042233d296cc02d040a14b45f28d04a50310441b1c61d06c500b60168e9d9d1208247354e13819e24a24e8c67b0ca609a2192c3251cae084c73e4325841a082472e402d840a0c94a5c852d195a00b40208e13041a0c9475494b900b2081470794c5299652f40ac94c2864b384c4e8802d040a3ae474e852d28764a0433e85f721c20c942d752818a5a1adc15585b11d7f141c3234e9d840a52cc1088e1700823aec9408ecc9c27384c74e8eb98552407a74ece9d1c2600b41028041296652fa74ec3491c27274410294b91c260b9499b4e13a97214b41028cad297a39f402c8e0902b23ae24e8c02d00b2081499f8e1313a239f474e8e87196e532c7048159297a3ae60bb813d12bd3a767098205005a4cfc4e88e7d008239fc2968e9d1cf64dbc7048177082228c274ec205267e384ca638e810cc651224e8c0411cfe531c740852d00b21bfca1d93171c12056473d8e87082204f433189d09c27081499f94c70a5a00b40208059041a4b64a648ea91d7e3ae437f943b1c26056474e813d0cc62712a65c2a7266d4c5e2969316a993081499f852d005a32b4a628e1ca98f17dc7da54c5841a14b402c92811d6250ec0ac8ea5298704f4a60c8cb012e257aa5fc05902b238247438e7b1cfe04f420889bea03f08149df402d805a407c99f92d98a62081496c931785561bd296cce89041a3aca80fc531040a18d423881d5000e4c8424e849f25b2407c18352d9867e2e0418446f58d6e4b642d8402d840a00b437a94b9262e512649b8097146d4c5e2389449296132b601e81d08deb00b437a8937040a11c465684c5040a4cfc29685af28764ba237ac205019e1bd4a5f4cada78a4c5c85b46f5898a4f1437f8533195a42dc4d98b8908e601844e2402d840a00b49e286f5098a033ca5fd33f0b5e17e4762402d840a00f4a5d802d297152f673d820d1d3152ee01e82a903991bd610286f5267d52e6a5c8e83041a3ab2a5cc219042239f2a5bced31d96198c75346f58cbe1e24211846f0dea3b04765838d125152d646e861311d152ce1559346a73f141c2d85281882224c404b8a309fe3081405046ed85563fc2069c0ab02ce025c06986eb0dda4a04381939ea9631e242115249825616223a9c7150f961c443a980ab0b6e4922875d397060243aa929c47b24a552be1939236a3ef47dc22a54ad885e1bac96852118b8248425b6c4b5096e2db2a55d0d122c12cbe22e86110c9a2cbaa54d1630d8d529e0828414a94b184490954a38caa496aa50c1af1ff5527e0d79054a2f312fc0819178a30b0b948c253cf897a4f3a2c8c4c108da1642832c09720c9527625e810502f5526e23b81a709e152660d390608d9b17043665497898a12c2a4ac5c11da10ca67ed8328a92711fc173815ea92302b4a08548f83565102a46c15902ba0e7c686548b8cae194c7ed539781524ec20b9c2ff060a05cc5c05385835a0b8c18b8f66a627025c989407f80fe007a313c061272d15a6172847b0caa461434186330c4e15a49c2548988f60ea28a1c3bf0ba91906298914305fe4c0414f860320461902a43c53122850e5e22a839702c15206839835105c64132a2dc655276e3feaa06c51928193b6e0b8869d06760c1269bd45b1db607b469b545b838207cc69b46d78dae07721decfad1ebe08fc79b40bb8e221d4c38784cf06e602bc05d83bca7734fcc258410f825e043ca2d513b8c2a0b7489d510192da27ac8808a6f19425202880d10120a944de3c490b686db0c9431d84c52772316435d86bd023214ac34a836ca2030c6c34b910086db0db488785aca20327aca048a770ca225b40958001098a440435e8a650c1a) (ReplayFast.packedGroup 6 0x1e822a5c3330a95426624b84990a854126a0d84dc895f127c2574f618d2e3d8214dc46b05ba0a6a7f9c22b296539c60948e709cfb0c6c18c85ae9caf025c49d4e4b8a52144259ecff308fa46ea58ecfa11c9605dc6dd4a758a624fba50ac21b17c9016e172862f00b5284e08b9132941f04ac32892da93230a9c9af81d090f346248ba486d859e4f5240acb0d0406204e28382688ff32b0419a87f9034615dc9cc47f9958231fc3fc82d5002e06ec0df81a302e23b7c19a8b0d10f20d240b247f78c9e0b5c58a46dba6aa470a2c4c1710d2e436c19a831b032e0d4418186db060910760d38a7486c72c9c01f818506c629d21c8c127243500fe593910114d23314000846d035e130c01f88c707221fdc48c43919d92502448e403f998a000423684c3072210744cc803f167a3b24a048b40883b3314261909921ca0e4420e800108da0fac4c987f70b122c923fbccc5280e000220ec95b142a2834168919d07d6283c73c8a1287233314000846d21ca130c84c85db007e0e4440a895b1026285c76487f7143100fe66290e5098600042688e7d136618b4086803f0696107482486ba87230f342368cc509862c1c58e83e51cae2c94169886d132250241c89111133d21b69318ec910d92c76592846d198a130c58e486d90da1fdc58d4b1d932616260b3812d0b121c3c9588b1c86c72c9c6628362a2032c9c534910120de2c92880c911198a04b44c9864f23662b02247c37307a216dc2479242a1cb0db400050b3820612f489d509989de47a4000430186024e5a829d1431da1409e0d39054a043045c21150199e8a2b02764c12927913a3e9ed8fd496470f7ca564b138c6a1bda488cb23162628448c78e8f12222ca4661944114d20f949c88b1c9d1f463c4888e8f18fe3b22747ccc50aa938de71b8e8e9d23176c97d47b788ba18443db4b2396261d0c5918a110e864064661899316523a44592949b07ca4ed458e4e9199862ca423a9061164e3a442dc92449d2311d48308b270f861f147f7912d163e130474890daa03328444c99019204e3b248105027a042409c0b3847520c241543a185af1d9e2ca45918b1f08be1cec8df860d0c224c548c28b24a04f11d48308b26a0334064810d18f12211d76082875ca03311d483085551d93032475dc0a10dbe35ea751c3eb09e13a46093858894eb438c8304363834e0d8c53a4e81834a500a246d30f086e12349584e7da0de4364000452f88ee443c1f8856f213e130433e844f0a5d39ee23490e49cf302ac1e98373025249a48814e7387da523a5b5c58116d649e2738c46900c20e4a736c4bd228914be1d094890a5e4b9a626c67d023247ba620c1ad2402313483c849d251617bc83486551882463c2ba46b182ce1ac272bc01d0016046c9024dd38ade374a6f3c1671bce414c0c44dd388fe3434227867d07420ea4316862b25cd35ce3298be282c7058c1844d698c0650aa6b3c49d0b25359673981f11ca9340e32b85670d0533f609593f0821b131420289b30c5a436433e904f06ae149401f93cb0896195c32980f70a22467c0864cfb99ee33247374cf59d16443474c4cf38062497a676c075224601bc0ac812f265d31c686882ca934b42cc87e4809804650322d3c013003a04e42d3479f865a187a20ec405136618b486c83670d7603dc810841c8e8749dc88784c100011d0623280988dff1194376c12b27d51b6e07d94788c4304ac9f89099215d187e25f831118e118769d7909900b9186e0ee81cb0a9a1b522f0c1dd0396196c8b3457783ba01440ed850300060eaa2b6c167237d1456291863f0a0215da1c4d337268e1aea1b1c001034e4402155c1af23b10aa625e856c8537059c0949140838f0fc48f4410da0421ae2078c5810bda488a015c5811011009ea0780c280433a8c735802106c23b02010c02104223a8c1028027005603c473582a321c208d46b940f19d4639ac0e3802b004e0084108810d1ae603c4154823481e3081401c86ed1d923a84011805906ba38540ac813d051610440788e91053652dc1b140f18822146c078410d838e008c013851b0042084410285270dfe0e0c6b48d5721c204f413582ab053635e40868d6687070814605410d882203c6078810c838f00ac0108211040a071c1c18cdb181633f21c1c20517ce35cc0718ff08057009c01082111d46081428a8383071a0e242f083490055178630d8d6119e6178401b8eba8c370aa430d404b88e642da015c515071a0e0c013802104223a8c0158e0519da38346ab803328ee038c03d829b0096382c15d8e0680573a8c735851507120e34013802104220814015861ba8ee336c2f080a086c726ac80c89a4805714541c68383004e00841088205055600ac68183631af100ae28a838d070600841088205005633dc6b4836380664a02015c411004e0a6c015851507120e3428d80210422186c1b18d668c373fc42f0c0e301d233ea28ac0270042071c10885150bc20cfc6b645e18476090c1208d631aee060c6a14515840a0284102803903a213d42a9835d01c6036407483a5014600340ef85150bc2096c5c345159ce208f46e941c79d4639aa013c021041e3aca010cea30b2a081472b80210706145473f80271cf6071c74980390c3a07341528e08838f009c73d8ea31cae08141518e9d1d0e0a8c0e681cf0006001c01e803309ea)) (q (ReplayFast.packedGroup 6 0x461440388210fda183439d88a889230d7c0c288970016007400c80130b6e227466281af230a02fc08e8e011ca202ac3e687cf020a24c20c3c4910fe2308c0c34491a35612422b8c12907f702bca0e43f587aa12421afc35f113a20ec0b880190026169c1fa8897031a20ec1fd81a708a6197c629931f2176308c32f857110b63b1a1fac83b07f6069c2208bc507ea20ea2d3c0c1253112062fc84f087f720ec0d390da879f1d443e2848e86bf20ec63f85f5031a118c26c84d70cbe225c00c801302e20cd458681a30ffa12041e7835f0ee61bec060921b103a205c229860d0e4e0c5c69383fb031a169c8dd43fb8a06142400c80130182486c22992610bb2225c1e7817109b21a5c1fd83051f82080c5f68c22879f0f5c1e7481d903a1ff64478b0d03460cd40b885f5031a197c1ab801900260d34060921b0882114c93088b918561ff420f48b98a0614242ec84d9141e225a3fecb0d069a068c19a81710bea13640c6889706ae142400c85030026030490d845324c217643fe88b9216e283e24e8eb517fe0fec6118fc09173183450747fd8ffa193c45c880a9b9f42dc156841e961b0cd400c8013258203042fa83352582029c0c6865f161a4374930889717fe22948d9876f0b825042586c17121b6110419a83570a1200644478c2b062e2c322fac18d0bea0cd40d192c121b61104408865f0a0613ec12d857298d3226c30888a290230d5c1ac83a101ba0e9a393c50d003a31a434b831b247517d63ff85f50c1a0634231889706ae1c9c2378423216e03fc259881109ba1dcc37d8463241d1c9e44b872710230f5c3f147278ffe002c00e80190026373c39387cf096a17344084dcf8ffe423c3b986fb1b9e06326bec4111abd17d60c6865f103a223c2378c2b0bea1ffa586cdfd161a35f420f4b0d862e0a8412b8b0c9bfb0c5c1ab8509003242dc6bed30104ae080a2fac18d08de0cd40b8846306ae35f450785f5083d283e18b80ff05420c0c34e92bb141e209a6bec46f08c60d5c85b85f5896617d2615c3570016007408d937d084520760c687ff103a4ae40c6481da576207244fc1052425223e26284068f633f5c3d8920e902f223c40b91f30ff921fe18d86ba90bb142428185d323290ede23a835700160d64009927707e20e8c0d781ad00ed06361db818d1075109e0d79402831b228483a88a5031a0edc45088970a12006428180130d86109c42e889f017e35f4272887f0b9e17040578dfc90ff22842138d7d1c3e06340d684c10986127c24e887f068e3ad243fc00b003a047428684fb06320c5c0ea864704d230ac43f4eb58a1200649ef83049c3f143400e82e5068a0d2c13491309afb006444f8013076e02fc36188970b82225c6be8dcb815e37526bec5090a06176244fc18d11421b0c44b85090a0606bca0185cf292921be0d7918e90bb11dc1ab800b06b2004c1e69201035e06b442e80770745217643983d31119109e450818d20f2443444d8819031a228400983b70032528405f8897084e528483c87cd020a002c00e910d023a02bc6e54427801606344509079003a443408e8013076e0064a5080bf112e02ac89d87fe8317059c0c543b7876e06341fac019002603048f7418d831a22721dbc18d1142225c284850300260edc19a9075116e17640ef85c11e7621821dbc3b7198622921dbce81112e142428186c30b9e227c19a85b7065e3ee20c6c8a1076e06341fa906711490fd644b85090a061b0c2ec85c103460cd41978eb4831b22841fa883b112e227c1ea85bb09224c7c45280af0caa1b54195842703190fd61db88a1112e0fd45ff886f107635f4230849110b935f61fa86cf09222252437c83b07ea22342308bff112e1424281885d0d86176242ec8a50caa1a7494243b79142225c3f1885d076e16d444b818710750ede43783b70d9e215a437c3d7092220ea42ec8a120ce2294450885d06ae26cca1387e3112e0f5c270876f1afa524242ec8a11146136442e88970fc60f5c83a889f1c3e229242ecc7f112e1f8c0058019013a1ffc63f800b003a217408e889b10de206408280971abd21be12c886e90bb12dc1eb91e30ee61bec19a885d10321d0443f485d88e20d5c28480190c6a0c5c42e90b6892302bc2e08333084e12421dbc3d7065a0eda92fc0af2761490e911880aa317157c8c550f5a1ea1dc2911c12902ce4b828f7c171253137de2e0832f1bed476623e835706b24dec1d051758c2206b47694dcfa3e6226a6e6c46f112313141ab800b003a45d420f48639b9a373c11f8dd490b7216c2ad856110c5216e448855d10b546ee4578611117d46ce6c8889aa3570f5c1ea87eca31318447105175a2ea42da8c2c3570016007438e8c5922eb18ec08d514581561fc28a0c0ab1c0544ee0828dcaa2671c7465b8c589c431ab484391aa9c3f225c28485030bb616dc2e783ff1f811f76284850304b6174a1e7c3cf0fb930ae6158e1f04e609f47104d7d8b82225a384c7091af93bb677891331dda3bba899cef1050a3bba891c2871d1521ce0d787e287eb0fd4439510d86ae002c00e871d18b218d408d44078d2e101a2d3d2610b4d440e31a8cfea04311cc20f440789ae05c42034ef988c65292625c4c1189533fe23990209857387c615827104f63be2271c4e319fd440619c83508b13068c2c450e588ca46a23d0c45b0c32) (ReplayFast.packedGroup 6 0xd2412b825926223b7c9608577065e2bfc57c890f07c239dc762824920a509d613a8e96862b0cb452d42bf9a1e127c89241c58686071415f8edd1d6d0afe1a181c506923adc759832f10d615dc73b823b057e3a2474b8221043e0a5c14c8ecf1af6387476986bb1a31071617183431d6e07141968edf12d507161a18eb704b2095c0e282e5065a3b7c4158a5f11da20bc931919520e629540e5843f089e196c73b823b048e3a246eb858d011a3fdc893911525122f1c84441c59d6e0cb41978a5d1dbe2bfa0a8c25711fe0d0c1a48259040a3acc75b8e77047609241238e891da2375c110821b043e3b3c7358d7b038a1c6439a83151c3a054468280cf1d8a450c76f91269fa70b8c03e4fb9835201c40ac4f7d82664f8a714c129211e485c714877301964bd27bcc32f21e502ce0598a0087831a741e04f7388fa476a3ffc6fb0ffe03fc4434ef184de09cc78e4eef84064b2c0ba84b09ddb059c89a4085810a411a75fc4451ef13ad619a831706a13a7e25f92069d070fac900489f8676227a060c08d01812f7e27a8bde9ca322d4015460b8c46182a71fc0211aea3a0c1048e669c4b149c2b94e2388f60e8a70fcc651d6d384ea318f0b04de3df25e3cbc70af1380698792b09bfb000c92e4de79df609c4779416f800a48d205ac0b502dd372e30c86b087df0d6401f83ef115a17241e54d27847639da65ec49d09d932160ec82cf1e6131e62318613274a46da634c34f1ced319e22f8c6698cb3e241a58f9e85bb0b7408386151c7d30ce2208c3320bd148e2928523216d316e808876f217d314e003807a8ed312e43b44c4b8caa11dc6688c338a461a0a616c4732079068609881a1032930ae29685290585309e08f92a4984b0a14141877e98470e6c9124bff987233342088cbc862b05dc18a4bf9880a01025fac2bb18652fbe15d8c78978f14941d14b85893210e497f4b318c32184c5984b09961e184458448b9806e2d3235bc6b711712c365868c65041e316a586c215040e3212561cc37027a2fba507c43924950f8e06683e2927f406ca4390b6917f059c34390ea917314a493f48b589ea13dc2e848b187ba0f845c348af9e963f1c0f68d40915b004c00c80bc915349647ea48a592520f845c2476b8716384a39fc08d01790b0e3b5873f0586388c1448e468eb31d647778ef090fb003c00a80bc8eb33dcc776473f8ed60b0c14082851c490bde17c82f687c721f41c5873f0eb20f8a451c0f90239227e0b892b6912f02a449f489383464c9a446c459113d221e235920e818f11a4063488188be529a43ec51b2885171622f93ce875b0eb42e248738972508242ec4c310f51f361ad87cc90b7309401f481d985a00fa3c5c22d181508de11b8c268763024c1d843ef87de00fa219c78b09fe40ca130c43304c1205e2348e9e8fff04ac8fd47fd88ba4a8a3f6c31b26c51f8e32690168fbb04b49b447cf82ea401a3e6d3e9007d1d4626192368e4f179c5618d908a8b195c2a28d0c8d83059c98945f5825a379a2ecc9af020a28922e7cfc31e3207cc69f45a7807a0a940e6457189ee3afa269d33313810eae0de8005003202341d544918c262f1a13dc27b22450fee0ec89fa876f076457e435f89f2474a111c4b909a506ae8778453217502de19a80b7258106360d59394830f0ba423f819f25050446091801f0266044201fc3fb030e0d7c40c8167007e063444b812d0446124441991452839088e0c683b707f6225c28485030bb2096c32f850309f6308c5fc857304450fee0c6881907f61d9c3b79011237a0d7a1fdd1950fba0d7c0c38337030a225c00c8013017e1f9c055853c876f225c0c6835f007e20640c38167076e0fec2b88491916a431c45b43fb97ea20021dbc897031a0d7c40c8187076e059c839864b0ae20b643958860876f200409683fa8447216c7e24187807e063432f850d09f6088c31f949f0a1a00fc27d818d0cbe088c31f8c4b06be225c0c3885d10320d7c0b3803f031a225c3ff81290fc64ac438a88a3184622943e59244830f0d5c38e80ff076e1ffc2358186844700fc4518897031a0d7c11184910026061400c865f076e314c05f861122821f8a111c35718b20d7c40c8167007e0634005850d003a169c0d685cf115a431c457869d066e455c9c29073093e1c9c440812304d2057470d91311d2a0c24111943c8b9f206444b818d06be00fc2d384cb080611742e783730bea193c0968765086e1d6c387915f2556221c9c288be8beb06341af803f103245d42d345cf88ba059c44991bf10fa4e1486388948b4f0d5c62c8c690922002c1ab8c59003a04743ff81050e7621cc70d449186ae316444d41878fc61ffc44680c787a63f4a01fc03f06be063444e94091066229201fc0c7098647841af8185018e063444b8019002602fc40c94551f360614351803f030e12440558d548923130c66290c3230a1f3430686c11261061e04b87e2818f50240c385090a06173c1af8185112e006400980c71846372a1fac43f22cd061e1af818d112e12440c385a707ea20822d3c46302ce42fc3b7901124bd061e0c6835f0922118ca048897104e42fc3b79011030e06a4921418789220d7ca048187112d124628485032812173c18d869706be169c24888b7098633140d788270d7a461440587f10c1a1cec45745a79162130c66281af0d7a))) (q (q (ReplayFast.packedGroup 6 0x95c58f43cf872626fc0d680c7174e4804620918f079a0fb45d48b8321aa2e521c9cadf072624c40d7918f17060f3c5d2940324022e8c1e683ed0abe1b845ca43cf95be0e4c49881af231e3b9c5c1414385b2050a1c9ca31018e2e9c0b38393174604a444d8899117e02a463b8ba9243a2e0c386870f0e221c0c37d86ef0efa2d5c56f8ef700be2e94968856907b22e521c9c1290276031c5d38393172a400c1f58ba925a62e947419221146212cc857870d0e061b0412c8000872704ec0638ba701560e4c5c1910f096628c490e870d0e061b0412c8742872702ac09484cf08d201841e983730f4e0e4c5d2874d09190e4e094846907a601841c985531cf20b3405584770d0628c4325930f2439031e44d8899198a26fc20e8a97079e2e8c8ce825b170624c43578ba5195e51941f58a3116ae2e5408180c68d5f0f3c5d1919d170633144df84c30d5d1d4e0b393968d5f096c49880612186183477443cf883a2a5c66289bf025250245d484cd09861d4c49882ab035e52848f88b9520c22e945c185b707a20dcc22b864d079e10dc24586ae8ea7107454b8cc5137e50245d48753170601845914753998a26fc20e8a97025250245d484c308ea40d49288a31172a0f340b387532561373e0b884d70676498475f8fe49b8301d47b94c7787be02a463b9013243924fe6e7893e9b5f3c4c5734d839b8236bc78082191b0536be10a82171b5d3c4e2cc938b176537066e08f1304263e9a6e7d01b1b9d43561b9868721a91abe244926c8d531a1c328812d066242443e187c5210e434435486af27f64ab286ac333015e48425e1c46900ca462a598c5b90b762f0a49fd321127e48ac9e24b0996622c2285dc1e71e4d42de6988f0703e63ea2854cdb51f5608447af5089a0c61aea82dc2111a513e5ea1384de9f03068c05b4aef8d2e2bbc8614ef19de23ddc77982891f013bc67788efb04fa3e5a051c003001a028a823d02f060d2bbe24f830687870d641ad83c3007d0c5618a8aeea053098c814502ba0560f0a81bc9ef106628ea815d23125960f12084c2e5021130164e981d095df2bbc52d8a0323da2612349c4c50d2618a435e401b86363012004c0090036047485549a582ce04a44d2949ca02f1014a4b500b8012006c0914c2f88fe340c831938917c5054e0a98b4d185d060608584bd0302457a786c1cd29763ee2750d0c90cfd38e616a81648bd7047c8ae4425898a10922c0c5810bd640da6f3ce391bce389a742c26f1efd39be80893969ccb0054003809a95930f5c5644e35800a38d270cc087208d0a4ea02829305120a2c71342939c820a4c77d4d658a624b1a1cdc4f5246501e68f484c108da101426887c100f240d41cd871d02de03dc8544d19869a3b3a67dc64f28291e7615393468ae741d419b85730f3a196c36a4ad9866e3ada509c3e108c6470c82d941287eb0fd46b28e6e87eb0fd475081e31cc90fd60f381eb1cb509d61fa906084470b7c8f641c580be0b5467d415182a207141918351066e2ba40a88ea7038a0c8c1a8825704b2088c4848e19066a2972111c15104460714191835104ae09642dc8ed10baa22d4417827514262b648a183e5066a375c03e80a91a0a25ac0308a5495b3415427784f124023b1426184750f3a18fc1ef94b715b1284ea2091292286127c6eb80a92016295a13ac5b904ae194468c8e8484470714191815106a20cac12b82590446242413a890f120e16e432891f50f921ddc7ea8931142604c47424223838a0c8c0a88351065609647868aff15f20f8468c8a630152088c5055007866a0d42786c1c5064605441a88ea71c320cd452b4e198ca20cac054805d1bae1c5402887cb1cee1b2c15d823f1d2e0bd47444e1787c24b747e84e159c2e38642ee8e149d0b236448792d511d939d61f085e89bab045c0ac48639baa092c4314dd59d0a39d411e8dd49d3305c418245c5916a1e742bfc5d5116a15fa13ac257118a09d4483905504ae07140a889310b8a3ad447645c584ae09d4483825912120714191815111b23d9c4878333227e1c3438a8fef0f961714836860d063e243213ac25711b2095c12c827508ca095c74c8f0d11d93a6625c825704b224240e2832302a24a4c880890e838b071419f8151158e27465e38e9913a251140038b809d332f1c7e78d6909f24db439a4e8d8ca239a6343812d247d33d682a8122978f33d47348e8d178e0a041428e59290e3a52734c26f04e609b41388eb11cba521c7074cf59d323a2c67a827704f23834a438ea49a330cd40e24bc79d163a341418e0a93a35114915828c90d7521c98d867c905f1404815482b85fe47e4182428d851a3a6472e82871c1d0a364158e5b051a3832415c2810506381239ad0d50e6a0a3c1428e5a8e6b3a941408e688e3329841998b048aef118c8db427592060f8457141d389f2074a0e2c15106320d420a8c25704b20d241a181c5269e054413a945b1ff63b7424f8195026e066409a849d08ee48049809131212603045c089d109f214041f2857484eb05449a781c506860d2412b825905d6510483c82bf093a3b7436886d30cb6196498091311fee09a47e783e5001e001c03d929082a34d3c0e283430692095c2bb8eb318fe3b7434e86d702a239dc11d82471d12375c10d887d1cd6520413a4577a69e07142bb8edd20ea0baa2bbd34f0686) (ReplayFast.packedGroup 6 0x2da1e8c3d10ab6123a645c0a11b691e3e22e86111671123e2db85e70f1e1d3c84d848e966b0184031898c85470a8c0e64a7f94fe2cd2619c3c3191512be34b84ae87c7008c1f143098d3a0c225cac2e3172922062298c328b8f0a7c88243e7897a22021d6c3e70759170e2e385c30b9200fc2884cbb81c2449a130c43104c11ec623587b0872f11f41cb4cb98a0251b24c8ccbb19711506316854085470a8c4c847b789761eda676c35719d919de33b943ea1a70814a2350cd86221e8285cd0cb0d751bd629486f49a6f016469b4a7f8cbe29fa738c3d31ce11b0625f86c0a15f1c0c98950a1a39e44ca829c0a9015a2a8a2c9c1ff0b2540765e98aaf235e2f42809d2870d0133de02f8cf69f4f0b9c23f8635022e440c0ac815d1f4d1b662c9849b0db242e201ac2e70c6a00d27ecc2ff242a0c127dcd1af16e900d682f80348ec71d8c7ee4bc38b822f0a01ac635022e440c1739493006a19f27d3c0350d013e5e2ea80ad27052efe1b384228d971b2c2e08bbe9ee707645734f1383b22bca774c1d915c11ea61e2803e8d2b473c3d4436586ca108a07ac69521b218b4238840526064f2c07a919f2192150c33d47dd84be1f72773c49f21a50abe08981c9055d365e8648d969d7f46bc4e34eb1842e35aa754c1d915f13a0e22d8b428f07042c4d145bf820a39222dec5bd0b7e1e0a714c17701ad384632892d48c1704cc035816084cb1a5c32982650c15374e25384a9228d0e460a080a70721373e8d788f49b83042c2ec41e18cfe07843414b399672105a062c651099a4aac09680c486430c8488c464987a21922657d261195e0cea687c0eb01b64b02657c65b1fed31de7078ea908223ac218ec31d1db50cee19d8fe49883498419d845324350c2619d8171061102760178d85013912be2578c42978702b412a43ef86b60fba5d4c10b25691f8e28385d28f2307646c5474187a22f0a047c4c7011d17fe84787730df61d143b7909b0e521934235832f02560b6495d87411c5a221c91682c50fc617fc28b81010d1e09822f2c1d922c2470a180c33306010ee62f2878f0f221d3c84390df07712e9e0d683508e8706a41718742974b157480e4ba38aa637025d0d2bf0e011d0e23f8d3b20ee095c8cc8bdf289a1d0c9434b9582263ee202dc79500b52e0e8088333227d2d5e1978db896470b9469d944d0f192c7e86683fe95bf12ac2568302952f126c25586bc94631bb44dfd2eb19f9226e0b38870913345f482b4301860247d240dc32f0f251e5e04b8d7a8f270d1c7cf474d87c24282300c4b90c011d0e03a85748c9302bc32442918a4e14c4340428385060a44962471183b20b5c79846ef83520e4a370d45f0ecd165e03e8d2a8ad3158c1a8454b86661e5a29ac4b90a9514766bf911a89c34c4c24993ec89134d443da4469866a0fde1978f9e879f111c90d41a587c24a4a0d0c3192831064ea0c8eda818f025c0bc40b7818e2e840d08ba508c602dc4988f970ee61bec1e781a5152e31fc86d89bf024e3bdc56f40b783262ea40d08ba50c9a031c5d08463079e3e5c3b7909b034a2a5c05b8b95065e468a0d2c1a1174a064c5d480c710662e820d0c1a116ae0f3c0638ba11462069454b833518fe3f644df81270a6906965188167034a24c40d08b57079e064c5d48469137e0ba49cb87150f960fdc18d89d088d3031c5d08465020638a21fbc193175243a45d341a583422d5c1e78193175228c40d28a97066a31fc4df811f020638420d2c0c71742509c1e781a504b62e8c26d84df25be13845c18457137e0f341ea807505d22e540ac881b06ee4f5a0d0c31703262ea444d889907ee26fc63f847f152e06845d3915520ee2e8c3258a310b724b520d0c3f7137e03f423f82e5079e031c5d0889b113206843b7938723fe11841e68b830b2e2e8c1ea83e1172a24c41f48377223a33b41d141a187ee26fc63f81a1152d0fde17283cf07ee3ad454b43f783262ea40638fdf17410f3e51883cf152e05c419a8d0f137e031c5d081931752423c3b7872919fa2b7a1e7ca3103262ea43288167079e096c0d48ba310e226fa1e7c0c7174228c40c98ba910662e940b390c7174e4aac38a87cb20221dbc0c29427126206c43b482e91706064c5d480c71742138477183cd1ba62e8a1c9c32d15b1064e0638ba103262a5ca048ba720ea2e949c681a58ede068680891bd1461064e0639431098e1a746e740c787262a5c0d380c721c613c2063c393152e47bc1c98a97034e031c5d18cc3175216e482940c787262a5c0d08931034a3d64878943328060fdc5ca849f17062e94a2084f106e6119c4df8441032a064c19580a707262a5c0638ba719862ea432786870b8249bc244910a83430e4c54b81a724ee2e0c0d09375137d068693b8b8307262a5c89281310a3a127c1e683eb03262e54053837307262a5c0d0832b018e2e9c6618ba90d0e48421c9c185072626fc0d683cf126211a42b483eb27222e522b4c393137e06b40638ba7174615a458f85af0d5f16647674569872626fc0d69129093211e4268939b02a111a61c989bf035a51021e7c393137e06b423c8bc5072626fc0d68479018e2e9c5d183cf174a11a45d484f1231e0f345c185690f26095c58f859928e64f922b4cb83174a2e8c2ad84670e8a45cc56f446994622e8c0638ba70d0e42443e1908727da)) (q (ReplayFast.packedGroup 6 0x3f2c7ca8cb71ad23a1478c470598fe2a7215fc2bf0d8f31fc54f42bf990202dc0d6868716864474214845b0f6a426c363832b057e2a6c93b8a8a8de7081438380b7023e1bcc3c185af0e0a3b3c5c1cb8313851e0e1028427014253043c18d5e970716644e346f38c86047c05b86f31345263e05b8643023e1bce0858e530c321bcc4f1486b92de2d0c4bd4707a0aa1c160d389728837106c0bf46a98b321aa230fc0a11abd0fde03c8bb1139206b41fb85a116c206b484680b7198a187c49d886f177a042c30c8bb718c62e3230fc4271275168610280c921d50fde5b08cc51902190c05b81ad02162f741fb85a1177a2eec5db915f238e4ffa2d0c0b7031a16821fbc2050192025c70d8d791cca4cd21c2c31b184d0d1665b8f0680f301e41a283850c3e0fdc5858167218e0d8a1fbc70502761c1c59b83f7164e0c6c7414707820646b44c7929f164e520c05b470587ee0d8a30fc12902ce061459d8b1106c6040c435877d016e1c0438284c1293e404437d891d243a39ec7b5903516350e1630f8079068a1c1c5c1838516e20ccc15480b7280e383a1c2c61f00f20d143838b830c9a0e145b9869702ce0ccc43882a916de02dc26294ae870b01e41a283850e0d2e0e5c18dfd063204fca038b5e9bfb0c6409f846d098244449248b5c970712fc2a580ff020a02dc37b860d22162e0c3da470796c2187e03c834505a20c641968cf28b7f0ccc15443f78666187a1a2c707068a0fdc5858b3b00f246bc2df8b270216501c05b43f7868a2d64383834500f22ec412c8dfd280e0fda6fec081235e2f32383c34500f21c1c59d8b3716160cc4169907d164e0c6c679ce211f0d1c1e67980b7068a01e46fe8b710e0e2f4a6feceed16b133ce03c834519e60c646fe84c50d2e52bc74f808116dd3a7e1998e211f0e0b4c0408bca9c4346947cf4dfd99e6061480e8dfd1c1f3ee45b94dfd8666059c83e82d321e133ce5e98b7505a6059ca118af898cb1944771873128d516fe0b389bf248e1c048b1434580f216fc3518363198a0c9c1a28e83134526fe1989084868b0c9c66289a3198a309c82a89c9138a0cc41698c65068a3e1a1fbc9bf07ed1c1e0b389bf230516fe03c87071d7e06b4679908d016e16fc593891108b62d0c5834cf380f232042df8b27161231ee8be910a96cb19348864a6d8d0e193422e8611014a38824dfd2470e0104360b3810c922b0ccc7cf47078e0e26bc2df8b108e0f01e44e48c81016e06b40b385bf164e433448845bf835a0c6475945a192a6150e327910c87ef059c1fb441b885e1c021fbd183016d061e67683a2821b18648c180f58e0e442a05fc33120f901e60c380bf00f20fdc5408b0b064e135c441813b027e131408682eb136618b431b80f50d79043609d8f87021a0b645b843f7830e02fc03c83f714de0c9c09d82d1184e3e1ca0382ea87ef061c05f810302761a5c18d833502e20c0c6138e490d263f3a1bcc697258501e63518363064e01e409f846d293229ea09fc13b0b7d01e6351836302760c9c613846d2932040c7248dfd20e211b4a4c93cb1bfa0c9c349949f230a32cc26184d10d2e430ca28841b0b423f6c7d080790a8634c47d48379071a2a2a05fc187017e04fc5b98b7516162b2c1fb832b24121cc467e413f830e02fc09f8a6f122a095c47a4915820604ec06481b114b6017c18c8e0f19f237f48b2413f976229b409f87f9122904fe08182d11582017c4df813e94db2ec419a83f786320fda40dc34d1d4d1be67c385eb869e3aca05fc6f90bd602fc53d45bf816e047c2df40bf8df217ac54f86f90bd62a843438c67016e527c4798a690d0e319c05b949f0982040c23b813b103640d418c8e4902de37f497c80bf1b6a37d406591651a61206e3438c67016e527c081813b0632206c4cbc06100be29522f5c13b034e42342f547d78b7217045b246f9932e29ec4cb86f9157e2aec4c780b708da3f8c326810324920cbc3eb46f9932e1be454e4997834e04ec81385eb8bd602da4c7c64d216521ae22f8c7a903739246798d308df3184c0818e9f0f4a1be492a47d78e0a1f14a54446985a2040c30987d6830f11a44c7881b132e29b41938a99196a32cc174847f033e41ac0c381510a9e21aca3d4997934e265c1938e82903711a44c7881b18fe29bc5598aaf0c9a2a0488680b70d2e1314a578aad155e0cbc77187c50e8a434452d85e585ae179240dc469131e25d44cb89db064e269c61383350d2e0c9c0b88303098a206c86d927308822e04982498f8d460d8c4c78cc508ee0c9ca4c896f1d07501c613498f8d460d8c662898f064e25f4261945528a225dc2dc8fad0baa160481a8fff1f51263e193910488d311a44c7899714db31fc537498f88d22c9c88c898f035a32044888c7f14ca29dc7418a6c931f267c4b6898f034e42344888e83016d44665939123035a31fc4888a7314ca29dc2338b432231448e4cd899f2206263a5eec6190c2a2f7288ec619221712fc82b4469a2160c64234911b98fe2a62234c9db08d225d288ccc81016d309e61380b6a21b0b4c91c510b86324434885897d065e445e3c98eb2a21b0c64882510b835a3aca882c1a71d6541f625f861320f9440e25f861322030cbc83e50f38c9a47d488b91c2a1e3508c57b40bb88ce02ea875c0a10f2d437e04b8932a1ab1a1c9f6448f897a) (q (ReplayFast.packedGroup 6 0x36b2685c4f51a1536ae2ee90c9213d342e27f85b0844f161c113852d1809338e6858ce2962f2c5c5d54da99eae38c42088f5c9453418c75047ed94521fb2691d3070961342e69182091a15013602683a08f530d641ad87a89ab7161c6ad47fb801a1fea6b5c5871809356e34b8eee9aaf15bc03d4aeb9ab636ac2088db2958b111c0af46f98c4642e22eec5292895166e77e8f55041236a22bec3251ad510ce6ab8ac5202a355c0e58d57158a3c1c7d58fad0afa374437c8e531f52177473d8aff0b822bac2cd821f014210cc96580e9078d39ee12c825b158202847104e5397e2355a710c2171b69166e2cd8db48df33c1c37c8d5692e325c40a846f98df207bc0f88fa922fe34c2562cd5703962b126e8c1cb232933e66e88cf897e713d427b8bf303bd383e0018ecc9bfb0814101423b8476445a1dfc53f077d37466b580cb1ba119d6019922a8ce319c433a91cb0f65355e79b8eb3069e355c3c94df397ca2f9c298867c88ab03ec22a4ddb99f235ac0678eaa8a934b2c2ea904b246215224e9c1cf039a13dc4e94c6786860b9491d4ac398ce4652452cac319290e2e1c588a48a9315241e24ca7994e40e21efc3df114901864818ad500c2260a6e7cdcf1e02342c0fa8ef49b9f373c0f781f11a59373e7c181f31a49304e8198fe1182536b60ee81db09ea000c0e84d4d9be6353410b8dda9863076c0ee800d186135e67d18eff042e36b249fc46d127d302e05487828297055c0a584548efb1df44f44633981607340e882e50c6619f2653c4d723ed0106020839923d11ece03d807d08fe1eca61bccb1194e104461b4d6f843609726abc2bd1f0d151e2f98cbb077e450c2a3926098f7086c2c68c0498cf163406e4c63849637d438b83bc81bb087c9784049809203725eec20503a129b64588a6c96cb14b41178be4958b3acc7d68f5f12e30d1c4b840dd81ba01ea536c93507b624a2516c2451f59265e51780af13dd263e4f780ab145d25c61218f9e922b23644ac806113f921ce5048063145921b646f89ff00c6289a1dfc3bf1fed206e102809e8fdb2b145cb4783932e25c4031896a8efb23644ac8a011cf227f2383c0a9015e2382382c2091b691bce2dc89688d2b28d451c85991421106e0d88eb287ef2ebc1fb8b20868b025c49c413f9aae35bc2088d7881ef19343439188817f04c48d8407980f2081405f813b057e03d407b816f217a0d1207bc41b01ee03d415f80bf027e527c5ba813f293e096c5b790d916e2193475981a311362a0220dc0f7057e106c03c40f781ea0afc05f813b00f2040c724811f02de13141a28037023603dc07c87ec868b08146da8695040a3eac35d821706891a569b28f0704121a52363cead1d62397207ac2bf017e01e407a813f0836527c5b98b75040a096c5b785b90b323eb47d588b52061106e1028c8b012e247a07ac6f300f202fc09d82bf0206392420d816f040a1b1c08d81cd01f21c1478380f51ef51c1609d811b034649ca363c205006e00f43638db48de701e405f813b057e040c724841b02de081492790df1b691b1e783821704123eac34ac1471ebd106e0b7811f040a47a48508f07293e493c6da821704123eac7af85f926f10fde2cc8baa857f0c6c15f80bf016e041409d811f069a387215fc2bf16b241540d38a7b16c246bc5af40f584fa070c57b8a5b15f2059c07a43858d0e319a15fc0bf05a20d2440d40f581ea1df2086c4c108da0d3427640bf821a02fc5ac428999a6073401e8158850f4d1c34a81cc817f106c03c80bf070a0afc0d482e908fe0814143934719a64384809428785d251647c38f0705120a1c7d78d691c910afe05f8385083604341fb807906360ba463f82051e1a0afc19f83331e163e2414482cf18f62bda15fc86d14b502fe20d810d07ee02fc15f825b0d8e2f2c63f8aaf18ca2bd2363cc7f06361bcc3638a988de70c6c1698f868d8f0d0c48a42bf8636275c328910d05a602dc15f8975066233ca15fc4c503460afa314c4f9273d16861998db8817f0fdc086862918fe16845d780bf1759168608683f70b422ac2314c9d72206276230fcfcf28b1106e20d810d00f2081405090df0d8d106e08683f700f2437c314861f0836251a30fd0df0836187a354cc7f156118a61c2810d2235187e0c28dce8b43440c557441b90e6059c20d4385821a270215fc31b0d2e0cd493990db212611043149302821b0fdc03c810d198a0e144d1410d857e187c0d686f30b42043448f818d040a16bc9d18b5a821b06b490083cd211a02dc7fd84b302ce1aa4437818d1ce604345da8b3117162e74096833121291aa62d08705126a1aa449c4705a4ee24e45a1845b12511bce3798c81016e123c382886f031a2d7c5368b5c8e0b06b42d0891e8de706b464080b7091e1bcc437870516ca2ee2382c10b16861e3c22d8b888de702dc08582050142123c32185a111563724a24878f1271187e30f91af1359187e37982050c3e527c21380b7023e16bc5c1810b1c9d187e10280a1298236d438280b7023e042c30f4705869a4232379c9a3131e0814a4f80a1298241541a68db4857f0afc66286f312de0c6c88246f3857e0e166628385198a0814a4f94c101421b1e18d8db48c3f0814a60861e857f1bcc15f8c7f14f50afe64082bf0d8e08142ed85af016e042c25e86190b321e3c38282e91c9e) (ReplayFast.packedGroup 6 0x3e420b6c46f177d04362dd83d50771034e0108ece817f11bc1b240bb8c021dc4381908709c102ae05f9075063605b405d80bf01560c2c18b949f016e123c4378cc301a62d745dc8bb3153a2e24248810b08b61ac420b89c50eb639cc3a786491735034ea4f8643016e21bc2bc938b01a62b9c5af82db0ccd034e1558fc681770c6c18b80bb035a11e427883cd017e05b464080b719860c2c0868a9d06460f9418c80d2821b0c5c05f80bb035a05b464080b719860c2c321810d153e3bb45af410d85563b4a069c0d3153902ee08680ba81a724dc5cd80d3164902ee05f8cc302da0c2c05b831701760afc5ae8bb91b962712055c16d017e0c2c055831719860ed416e8181190206b405b9277031a2a74191c16716ba2ee43d08b88831b06040d6927702da320405b80bf031a0c5c801830b0646059c22e913502ce2d5448f8b49025a193c7004323817e330c055831914d10606086818085bb02fc23b865529460d04367418182da02dc0c080bf062e02ac1da8cc306160afc191831913250afe53d89730f0a2a7a0e3c4cb1789060605f816d062e02ac1da8cc3061602ec08680b68177117405d84cf134615b44e340bb8cbe29ec16e8972815702fc83a80bf02da0c5c21380ab16ba0afc1969003173602bc0b3812d031e1c34381879f0d820cf2055c31b017e05b418b9003061641cc8ca864b0b6a0d2c05d8c81035a063405b9277288211741e680ab173a15b45aa40ab82ce071c0c0891f01562d220e3c167012e471449440bb82ce400c4e389bd134602bc196812d031e1c3405d87031fde26c4360915f10de071c498434b8696133e0b3919322562d7a213c31b017e330c18b8a7b153a05b48018a95040a2a7c309842712e632040c68643014223cc06186df015a354a213c0bf062e465416e834b816e17cc8f442dd82761034321811f05d60b7219ec9c5031a24da191c16720061ac437b860d1cda0b343808cd12022488c5cd42ab816e1844275416d862e02fc34e8323035e527c19e84c3064e096c13a906f05562dac35c816d0ba613d4822433d8646527c0d78317017e1a741a584770caa109ca51928b24020cf41f68c4b19a21a0c32390690fc50d2ea4f80b710de330c1a58e73031a286c51a89ef146e289c51782d30c9e04b436e434ba93e02dc50d82eb023e190c4af82dd146d0c8e05f83230696133a1a0c341067a48042f78682899f0c6483a8a1686970c8c1a583b58d460c9c1b1434b862e02fc661865f06460c6419b8a0d06c6184c16983b50b5e1a547e58f950c860d2c82a43b593d6400c38380c30a790c8e10280bf06460ed418b8a1b017e0b4ca048e7d0d2a0d247ca4323817e0c8c1dad075146d0c8e05f9003062e286c66189ef132e030c169832d066e0d246f740bf8cc228ec33080bf069a3fec2599055016e41bc191830b13de28e418b8a1b0c3222621c2d1e9016d0c8e191838518fe2722191c0bf034e415405b845f070a526c1e68477293228ec5de8105064621bc7ac8e81171a2e7c5db83730b760c5c5b08619076a1d045744323870a069c05f847729322ef451d9055016e1e145b0832301422ca472b8d7a891b16e47e443858cc20e12241ca4912c61e1450f4385862e069c05f8ffb0966415405b847729320c2c51c8a1b0c324402067c13b00be245205fc661146e0c6c06780bf293e237a05fc0bf061628ec2418a38817f033c18b81a720aa02dc05f81a723de436c22080e109e102fe18588eb11ba23a405f83851181120e05b861115ba415c3da909b270227ba067c10d0cc2033a233ce1d0a263b4a067c0cf146d0afe18d8bb8819f119c66283170c8602dc8ba82be817f184483c84b308f20c2c067878f20ae0b3407f87b5017e426c9c08904857f119c24684d906160afc0d680c90646120a246c467198a28e2233c66108cd120e050879706c5119e18d8a3b016e0c2c4af8a39070a0c5c50d40ab81560dcc23384cf025a193c24687a687a72d441e98b66876b1d243a5874f1fde120c1da45558aaa2c6a330c4d906160c5c15f44cb887e41ca1e9c37307a6132c2358129015639e473887a70cc2123259cd0e309d9120e241841695bb12ec05b4a2d8b322a6a1cac46d2491052e1ca814a936f00b46ba497181fe44bc355492b974205fa482c2d313d91ee691892c08dbb132c36e46f78252059c25e8105216a43f2342c60d0dee1a12275c49116b910ce25d8b3887930b7c04b89a4877b338482d8d2087670f241e3843d093613aa1c7c38f00be018c4db438f92560194468423ba7ea26220e5cb3515b9033e25d861108ba1ee2066c45d01ed032e0658d95019a3522065c0cb019e37b20c1cd31086608ec0c1825b0bda17e42fb82591f4a3ea41c783bd1582072c38b8db31ebe3c1c1048c8a83973eb46fa80cd0766072a1dec433030617dc12c823b1b5a42da0e5c901229a24120c1c23b086608f47af81cb030640ec6d98fad1e0e42dc1de897104b90ef606c82571b6a082456041cb886608ec11e81cb1ebd08f61108bf30f19072e6fa8a2d039608ee2198f37047617b41de423b9e6e10cc11e8fa904760ef66318fac847710cc1de871704763d7a1decdf51a6207b421982471f3e1e4c0a883371ca108f6219823d0e2e38c41de423d9bea3cdc2198521047a1e347af4e31886614842b985809ba3081493c4db3845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19240b8811900fe0c5c12d8145076e06d40b58697055632843a083050d76098c0a38227000a047415b41b58722025c16c82b51e62017c0da846190ce17fa1dbc3350c920284a60871b1b4d05b615e8d8e828b01fc12d83350c9204640a2846502da39341db8a3115c90ede71c890a82db01fc08c83350c92096c0a28465062e4c4425c82dd0722025c0b683b710d22b6c84f856f08a6195c33e921b215a029c1d6904907ae2bb21dbc119066a192403f825b09220e4671c890c85bb25445188b00828b051404b82dd1c9a2624050832f0f210b764f1898b065e07646c58e0f23ae18cc16e431d99fa2432163c2d702c90ad66d3851d1a5509466e18da70cc63722126ce3b1f0d07e616a8b048367279497b89e682db1da49a98626828b234c72688d08233046418b807f04b2064c12d816d15d204ac84787730df6119416a86ff028a247402c80d482f3025c189817882db439408cc33500fe0c5c12c8649032604640b6898d133e0b5c0ec83130bd63c9a0b6c07f066a192418b825903263de408cc31704b204644c6899f03b20c4c79b4119862e09648d4845908c202dc08c898913360cbc0ec83131e65046617286350cfa15bc4d840d78392046415a40d58626060a03fc0d5067200a406b807f13be0ce4014907517ae193c16c812b062e227c12f846509720edc163929d0e5d01fe06b80d5062e05b444f826303660a6414b824d059a3b6c19c931120ea201c4ee8987271a193c0ec87730bd607e43a28313136a21d44cc89cf03fe07f403f41b381ae03540b8869d20ea05b419c88a70366093684787730df61bfc57141b393ba1c444c3416d81ae035418b889f04be41d43a4816d04ae04ac4a58909211e193c16c81d9049a1dba0b6c257119d035e06a8339005205b43a180d707c212e424790e70ee61bec37f8ae681af09440d9816d07c247fc3bd86f10ee61bec3a480d506720c5c06b834f02a1035e02f80d70bd5094e31e8119056d09460b683e123fe1dbc391874901aa0ce418e81fb18823f9405385b50a8e3e3c12882bd04a5035e23283e101ae385c0bb83908e9707643248c68836706cc25c8f45130506ce3a480d50e8605b41f083390c920c744c481d918823f942a38f4082db03540d9874904ae423c3b986fb0e8a0ce418b84b920ce24dc988831d113e07fc0fe82631e8a47cc44392bb17921f5405b80ff0c1a240403fc405017e05b4237911500fd1d2606a831703251d0e83380d4836703543a190670972095c0d9474381aa419c18b84b906721d0c0d181b28e8706ac3dc8eda81ab136406a40cf8192033a319c0390c651d0618b88788e4f1fb458b43df81920f7a390c4c1127d0106020901a855f0c5c157470d81562e9a004c31700111bd618b86f48def02ac7b3416b862e05aa36ec0ab0ea10ad618b82b485670c5c15942b7862e0ada158c31705611ade18b86b68db30c5c45c46cf862e51da1aac0ab2161098618b90aa846b0c5c11a4025862e009208dc35504c10446088811a8d8313dc36c46b984d62742333c3170ffd054e018815282c71a840b146618cae461a32ac657197117be18b92e28bd30c5c63e45e7862e40122f1c32f1785160612d874289c30c6c57744d3897e4c4a155c60d0c760aaa247c9e31e8a262a207d019133506ce4688f451189035606a81b3081e123c84787730df6328405b91f31765123e18b833502e21a5c5918304881f06cc4f0832f066a261c1ccc649266106ce06a81b30bce0e6465084e0873351845dd908f0eea1e5418b82e5021234ec2ee85530b2a39d43f887ef0a8204ac05b891305aa243a0d9c5e707322724231864d097206ca1ccc5e701aa0e644f288d5021234ec1f086010aa6165464143998972123c2dc862f021234ec2a985810b2a3f342698fc10bc610041cc879913663efc3bb80b7081e13722f3c58901a9138684787730df647cc05b448f8972069446841b38b720cbc9998cd681ab03540d989df17b6423c3b7872919fa2bf20d9c0d50bde270c232908f0ee61bec872894f0dda2bfa06ac1b301aa2c9c12b848e81ab17bc32a80d521ca423c3b986fb0972138437f8ae889c3254c7a2890e81ab423c3ba87950ef61bc418b82e509c219f482f8553066a439490d80a72076199c1f080d50bce17a402c81830cc21a9c1248fba8ccf0afc48746558bde12e432a866713ca3d144c646678b72194492b87c90eee4e3430088d08cab17bc18b82e5066a195446a83e10c022634324877b0eea076437887951e623cf479b82b91e4a198431a8a751ad23b8471781ef1c51198633e8f4b0aa62aaa32ac4b926664a4a12ad14b04a9192602881db026e486a2f7c1b30bdd191e23190f28bdf095c3fc453d86263aca289c2bd1e6d13ae19789e089c3183431a82aa899f12e424441b38366132e102825c89231194518448f89721224847876f21363b8c4aa86c91609122646981a513cd06ce0d183171f020cd42ea8d0f03060c4c7688b310365109e1728eb4870f100c08283e70eca0e1c0a043b985aa3cc21dac9f7020a25ea1b2c341016d0d2e7c4899103c63c2a0c6cb03121e0634505434188b246a219ec48927f10c8e8b0938685bb3ca476c81ef1a2d0b6e1ea85bb0e4d0afe16a933c8557223405b41f985ae4a3c2b080630f561c840fc40bb897e02ea0c6c4bf271a42bc3b8418185ae) (ReplayFast.packedGroup 6 0xb6c79583cd15222a942b98525221219ba2dbc64f000212e4308941504ae3d143088a55158243dc189859912e116260d480011ece2af2264c0b7000213242abcab5157225dca0491dd156d132605b83e7800212e41f384c9076a50247a28a628993000425c8611111a13221f3c00107cd137626e92cd016d14ee18b902889bb019c05b800115362a7452b84db88b21b6a264cf4512d50ed600083b487cf297c8e4897880cf02dc03383e708b24b5c83a800111fa46a472688fa87cf096c033439d86564294000839d12fa04148ad8a62873b116425c84df0ede1ca4000839d12f633f4530439d88b212e426f876f213648221c3d2ed129d019e05b806725ae0d4e00088f285c3183c1a94067816e4b5c0334141a5ae02da033c2e520ea02dc22c80010972019c0a08387073a0b842c08abe873b160455b4387909618bc1cc42e18ca20b940d4847f0c16043c5ca85b9065e335c1e683d507b6095400f8a8b00ea0fa494390771549050617281a908fe182c0878b95062e04ec83a865f04d6116400084b902822ae442a885310a2215c00f83750ee2421c12b8a77062616649f68f870d561a243458617070e2a4ca008c8705c2155c399438780ea060a1bac4db09ba2a4c1ea83e9154d05060a080011535050632886870352182c5ca8459000212e42dc832f1dc6335c1ce87c3079a0f54843825521aa095c4188a6725ca29aa033d075016e00044b98aa1008f423c3b88fef07ce1dcc37d810508b204ac0a0802322b6223428f876f0806132432883870eca011c39b806686a7116425c84df0ee23fbc1f387730df6041409581410046456c1a9876f2136100c00084c90ca20e1c36287650a76011c03386e50dce0dd42db88410b79151e8d4897c8a7f042c28ec11f03623872281c543150d13ae16c891a899f521c33a8158891f1d844ce815888c338942f341818aba06021dac3b512f62aec1fcc2d90e8d0efe2a18a7887770f3441a839d07aa29e453e807506ee0fa40c3417da82a05f47f540c78216031a12ac5030a1217441e1419d8b72335a098c2551dc502d6098819d0169098e2f1914b04c50ede3069150873306fc0dc82b0872f136c1ed855f27750e4600e83571366048a068c0d102b10dce1a485ea86cf39dc0288dd6867b0b5c75343219d4e3a5c18ec2bb1ced0b767538e7718aa07ac765857906be19741cb42b5a10622f2088c003001e0442155d3b31c39065e6728da703ea370a03fc65723bd000663f800128fe01fa058c33923421b4c2e48763209a065a03fc00100fe423c05887730df61bfc56340b180fe02c448f428f887e196481e41fd84d22e0485c41ab984a39020d0c1fd1055031e18680c6832f0c240d0889e800301fc19a800128621a7405881ab032e0a3c155889f1db60ad48d086d3188241342e4800f01810ad663c89de85570004150c34d1dbd0a3e0008335294627120d5c001066a528ca1884b90356271463c848e836b31e459341ab80fe000419a94a3097226ac7a2897e800305c403f84d7000206ac18d8697036a26bc4f2854308c61d9c05b8773202e1d148db860d152d06d600081ab00fe271423187670ee21dcc7f78745036a457c05b84c5220e46da0dbd4c11b69000619a817100fe06ac18d94070d2e02dc08f8305036e309c085830d0efe3874306828f00021aec713832110c906de03f89af036b0cd4197839912fd06ae0cb81ab13ce06d44ef81b7061a0a6612c8b26836f0cd41978eb7069a3e7a0dac0b1099d06ae0cb81ab036a270c12c89c906220cd40db832f1c3e0b3c56041b78162025c0508b56836b18043b7909b1dc627220d5c0b1119504d625c81a48163096c09a947f00fe02c419c94a305d6096c09a81a30d3a1364847876f0ee61d3c3a286fb02e206ac8778f8125822b64a3e88a70b6a1104093803f014e224c0db8b5d1c5a0b643d883670e4e0fe40da8817169506de05b811f020a244c15e8e06836b0eec1b98b48826b065c03f80b10672528c0d1813528621a7426b84b909b205c40d590ef1f024b04a3e8441088e114401f81b51126023c14c81b706ce01cc95e83a30a7e0efc2e9881306110a664ee89df135243b20dbc9c505a6193ca0f810d137106d64e183d5137902c612d80b0832f01fc4d140b18b1202c2086c3db0ab62c52058c1a300fe12e40b8833504ae3e049398197014e02c408c830b021a06d40db42638ca20cbc36641b788ca17548478ed10ee61bec04c81b6836b1194847876f0ee643140da410d8baa04344f084eb25e6272a086c5d503f2279c086899e83f30cbc7f641b78fae2dea0dad35116c106ce2a781dd080a1952086c599067a04344e64119902a20aa03fc07f04b204620c9c445011d051637d86fe823306cc0a28119062e05c419a8193036a2ef20d9c145062e06cc0b88335036b1a5c181830505321aec0a3834f075506ce0a282e5059a046403f84b9066a19240d98465036a1934996876f0ee61ca437d825b063a04ac0db86ff08c106d612d82dc8367262c0b5c1d9065e3cf20a2c11900fe0c5c0b88335032619240b58145036a096c72686971942028472b8303060a02dc0d98105177607e416c8d5883f30c5c15088a30d7600140a341b3836626340ec82d71b1106d64f38b0503f2076486981a312aa025c02f8d890a3a344a0b5cb271942000475a4145866a)) (q (ReplayFast.packedGroup 6 0xa160a080b708b212e426f87711fde042c000839122be29ea0a0c141050a00bca04800115410a1605b84590972011c26f876f20221d4c0178067097200040238397016e116426f87730e8a032426c8285059a0b8c96281b10c1a2fb475d428580ce096402383970192000436f80a1050a295a1cec2d71f110e5e05b84590972011c26f876f202200bc085800128120e5c02e8abc872f02dc22c84b9008e137c3b790110ea6042c1c8c0011539062e3b7901103150e26a04802e86eb059c737876e86cb10bc5dd428585ae369a0d5c1a51579061e16b81d90bc23cc2085c02f016e019c18d8e4d030e11fc1748285021606aa142c06704b20a120c5c0a903150a16033802f0636061c174847f1a0600047269409008e032405b8459097202840ee8389050a0d9404b8d7b1b4e363c6c3834703c63b746dc42858192028452986df1c89061e26c8001005e019c7268047019202dc29f8067005e011c0648e4d281202dc00084d90a3a04140c3896e835706ac3bf900b050a0eda14cc00f18a50a16005839084f32f8ca4586ba83571dfc72082851c91019e0a08066818f06ac5414067805e50240238001097209e454d402f86ea019c05b802f008e116425c84df0ee21c0c063829886eb02dc5d4802e80cf050405b84b9005e042c0238ba90efe00045549075017500be05b84590972011c26f876f202200bc000806700ba2a1a033c0b708b212e402384df27b6019a1b2d2ed1621019e05b84590972137c3b98745005e019c000836515120cdc83a8643150a29fc99190731df221d47dd843f08a6196c07f82cd057a057c6d88f4a86bb1d345bc41ab834a2a22017c0b708b2011c017800109720b8454f402f80ce0b8c18b8047016e116425c81ab005e0cdc34e90751ece1b5c26f876f2022017405b84590972096426f87730e8a00041ae831315824e84539402f828206ac03380b708b2000425c84df0ee61d1401791a9157a18448dc8a62805f096405b84590972011c26f8771210e1c0c18b80c900020dd404b831309a6060c6da84931c1e00bc3568d570c1a465a1bad1a914ed0d767c385130f2506ae0a080b708b212e400081ab20ea137c3b9874506ba2ad430891b914b90d7605b8459097200040d5907509be1dcc3a28a9d2386295a0d5c14103550b869ed84de835712e400080b708b2011c0d58279834a2a820bcc0c901863e5c55340678282019a092c40f1331019e26c8001008e032405b806706ba25ba033c0b7008e09e41da806704b2116425c84df0ee2421c3818001024a25e44b6861106264192092cfef0e0605e2033c0b704f20ed403386c300020f9c2ab4067816e011c22c84b909be1dc40928fef0e0600040338179820a44b40bc8a7284f302dc26c8001008e03240d8831720ea0b941ce8350835746a455c4125816e000422c80470a8e041426c80c90362456c0a840bb956e069455f4067800225dc05d896c808f02dc0338047035609e41708397281211640928374872f02dc0338047035609e4a0482e1124620cc493435d820a1472170c00111e2049447c42798356011c03380b71156420405b8067008e06ac4558459124a248c9c687730e8a46e447f41ab8356011c03380b7000212e426c82e1021631d43bf8c250c1a09e428e82e917c63904a338f7685c341d422c92ed124d07de97689548357000402388f2830f11642ce8dc0808f02dc96b825b008e019c05b81ab05c20d742a180010972116455a9409157a061c12b85d7059a29cc0e186510b720cbc77181d9072e335c3e28a8f07aa1c7c5518ba303ed061e3288845035216e41978cd7079a0f541ed8aa3151e0fa41bb807508fa061a1aec0b705c2042c033804708b2000425c8a7f082e3fbc3af87a50f760d7412b91b7156a4e3c539435d8a062aea170c0b700ce011c0008a8515060b84a048a8909b6294a170c00126462a1405b81ab035212e453f8503282a0efc03a825714ca0c4c2cc87b70d560b3424787bc8357116400084b90356042c26f877f0ee6185437d809912f106ae0008a8509d625ba023c25b20ea019c05b800105c20c6c02381a908fe0ba412b83510c161be419581db051206ac085835d061a3214560435d8c3e39220d5ca891506299452985b91dc60764a3d87c71dc24524103824e808f41d403380b7000206ac0238a888357019c08f82e1063602dc0858c27061a06ac16680010e8e095c4b640478002011c4b742e1a0ea019c05b800105c22a84174847f000212e41dd8a87156e042c32884590b720cbc7718cd70f860f341ea83db1fde2a94548841500ea0ddc1ae8e22877706a422c800109722d0c3438a830ca216e419783bb19ad0b8622c80010972132426f886b0ee61bec1708099150d0b8644684b908b2137c3b88fef020a105428f868705c113260008dc115124ad455f4067816e4b5c03343538a6a2542033c06706a50dd62ce895280cf096c033410d8e562622033c0b725ae019c086800111ee23e49e688ec821b019c26e80b725ae0c5c00084c905c6043455a8ab9066e1a74a048ab704ae297436b8a7105ae07641898f26821b132407e81a9172a0b8c18b80b708b2000425c85890c9e16dc2de940910a6215c53191c305ae15743d68b15021a1ddc1e68a9306ea33b433745bd8c9e212c55f8a61109e076419b869d05ae157436b8b15021a) (ReplayFast.packedGroup 6 0x11ac5184417882e290226fc7670ee61bec23186ed11f907de25c837503ed13764748a511462259a269c31101e913268218966890f2be452d8a03235e2bda234d18d141510d61888fb8883f24841888946882f27c452184c9148a43443e2938085c31d9c3b987450ede404425c846303ee0b8421a907e85c3118c3348613082d07de17081f6882f118c2ce861d124d0c56231831513f246a44fb43158c9e118c0f387730e8a19a430e94b483cf118c26f938d090e12144df8a5082ab0c5405b414f949e239c4fa86510c3902fe20b825704b2053c26982e30362107c19b831920ea055405f869d0dae496c32582cd08d23b2c73b81e71cd60a94116812489a7053c83a831909a62c045678a07062217aa269c319066e41d40a7869d0dae496c32c8fd903fe055417581d30c960d3c06e82cd08d2505c092415584ae09640aa446991ce18744fa4155866e1a7436b814f20ea0552217caf50002281a1ddcaf514be2b3c50385591311064e57a8047140d05560aa8192863b00641dd41d388e60c740e943bb801a001400a83ba883f41d41c98a5e817f41d42bc846f017d064e57a83b7155d055605b8047096a239c523874d13e9053e19b869d09aa053c0aa81710da6496c0c98c40862b134c2344155829e02dc83a869d066e0b3412b841f05c614ec12c81b10dae0c5492d864b085e15740aa91d50ae6149c29293bd273a119a26dca3f12c24d24471441f829e02dc22e841f09a62b2c52d8a030ada2bda269c04713f631e4504441f829e0b3412c841e89934f4c4f8448fa0ba27b430e88dc883f0cdc92d90750c86107c5b483370d3a1b5c7748f4a883f192c05b804720ba107c50f44699596150c501442f885e2ab4a1b8a3e885f02dc0238a4923ba258a20fc4b526750c5605b8315008e25648ee8a08829f053c20bc34f1dbd10564f48a6114a625ac8bc8a5a88032a041888ab0851f2dbc4ea8a3f08d22f320a7c2590632105423980bf029e0b8c200828f155a2adc63c8a82880329845298c7914b50a3e2ae8155869e3b2a05fd075066e0d7c05f857325fa44c4291414f866e1a7420a82e308e641d418c86ef072605540a786d324b602fc227865b0cb20a3c7ec849b226207fc7fb904d10fa4ce41e293190801105612c8257059a107c3278415082e04ac55689f311ee29748e8908e882f193c20a841714b64d2447a441f83620e4a20bc41713d227dc20dc4b71e89105e25c8f4514ad10564ba895712ee4d344b5440f92ae258c836914b27b90fbe4ab8e6912cd0f9e52281f9147d0e4634e839087b74fdc4f143bf865e2cca1c8c25b01610c7681194872456107c0038b812261074e23990230096108c898811503a63f3a085c8ad10b503c612c80f10632095c085426184d21d62085c33709b20004a3440a5814a2b3c5bb855f169d03c60b3825701e2042c18e418d84361902078c07302ce43ec23290c7135d01ce1ba80f100e60b8c023811704c211cc00083650c7a063419b83ef07810636023807305c60dd4078825b077e045c239816706ca18341c88463271a1dcc3a290c703190e460b390c717750dd612c80f081fb03f408b8473062e3dd467f82b7056612741ab81c906ea3df41dd40f180e6011c1c4839104ba1a7419b82e3077e045c2398317172a06a487b8dd502ba15e436b836501c61b5431e80f103a20fd456083131b0636bc7564391808e01cc1718389077e0c5c08b83db06560e440d48dd501c604921edc04705c60efc18b835103520cb41c843bf822e11cc31a8364831b46e40c68ac086cb0adc1b282b2871301cc1c493a7076b095c023803509720ed419b869d0dae0ede0ec832d1e7902fe2bc857309ea02fa1dacafb0e9a242a1cbc5270ae50e260238073006a059c25c82570a6a0e221c8c16709723c8c1c4d3ad021b2f643a6895280e7059c1c48073059a0b941c8833724b6192c9d3810c8723059c29a898d28462792039c38900da0c5c00084d9072201cc2b18f6680e7136400080730626096c20d439184b201b626c800100da06c41c4839306390e260b38390863b12e429a88d50e9a2782092c2ab1d65035616c8ae480e746bc4cf406d82ce0c74172806d06560cdc86b83b680db0c7417282cd062e12e406a8059072e01b409283130b5e2e0c7d5406d85ca12e41668059072e0edc0b3804700da0e2492d864b0e5501b634e853b062e11bc0368073076a0eec1ad803f102241621ddd311245d035618e82e5062e12e412b930901aa04921dbc4b90a6a26344f28f4513c10ed623782e5062e15cc27a8523017e0a5c89840bf8ae6410405f439788ca04a437192de863b059c18e839706560cdc86b8535275a27921cbc31d062e059c25c835104ae03ac0c18313024a0e4619690d68713059c25c838922e24b7a1c4c9891302261c2318f3e86eb0a7480d8422863b011c83a8471080a0dd41958347004a3a9c2a790510c960c740b390d70a6a43e44c6870f03b204b46384375808e18d4238831704ae0dd418b8257008e11c420280250a9e18d483a8365056e03fc1c4947b06260a121c4c0011dba2b0418985f486eb44c489b82b086cb0a74a584285a35e2ca20a0ce5904e2396a085d0f5211d011e0a080b708b212e402384df0ee23fbc085828507120d948af8b61016e116425c804709be0dd4142436588b212e426f83650edd))) (q (q (ReplayFast.packedGroup 6 0x91c7a542c1949223a49a48966828b12dc9c68f450ee605144b141f992d211945a386fe829f23a44758417118103ee1f08a34817f293425b82c112c9003e12b800e80ff047c2334053878a0f1c1be904a801f014c34b8319001e0d0c12c853b07361db431c82ff0f1a3d82007c0530d2e0c641a1834f073605cc1108f610c06424c029834307360c6434b817304423d843b68007001e03ec12c86bf0932125c33b81030986086c0ff9311069e0544a0482cd021602fc17490890c5619e4339807700fe25040fc916d06fa1c9c76140bf8736054412c869728120c6435f8f61098a4c043018d69016e087c32288b5017e011c1558078817f02fc0a7439b8632430c3bc86ba86e3281c2348a0286bf23645058a05034a280a0fcd3f308a9068647a894318ca248209bd44f0f5902fe327848f07cd014e02980bf034e054402980bf034e436c09b8127088247bc93990dd066a1924661817118fe0c64166825904ae415427684f1016e12748989301228603ec10f8221043603041f2807d06be0bac2bc829703f206845de832f1f3106860d082c5871e34120d0c0b7034218448049191149507e62bc81f9216e0b14155896686bf19ec63384f90a0215d20fcc9e503f22772162c65f0c2215e4457415b8db6056a0d0c46b016e43fc30881a10b723c52029c257069e014a062cd411a6a1044678405991fa23ec28e88f880a702fc1668053240242347fd907505ca0ba423b834309a212642a7811f016e0c6498081fb043e088410d825902a2049402c407b91aa03144694059a77a047c02c807d073e15fc03d8eb684ef235c47588e10e0e37da03dc05500f6117c24184dd1c2a332c2ec833313d901ee4b3840f12d1015646b833111d5014e1a180bf063201ec171815104ee015414b805322621e6c9a24277852a086c17f4055817e415405b805503b6000c82a81dd073613d41b8846680ab01549de815080ab02fc82a80b700f60c647e9879b08ea127489884f10a761db4611846680a707740ed80550a9a4d640298ffc8343258c28e8a4882b7233c4a68417129d01ee05f84d106320bac23c807b034209640a88c8120f202dc24c849b22624c042a793790436505c321944108f209dc7c6815b026604bc05e826906be20bc61083cb216e173c45786a716621a1213bcc230c86119a0d0c175002a068212fc4f904d101ee23c83190d3a455c92d86d32882126c898930108a6196c826825f04b232ec0ad800f000e3fdc7f3807a84bf181c97e410383ba076c280800f04d1035e6e286a71b91031621688c2817f0eec13b80c5066a05c463f80bf06320f6c06b82e500f21924291825f15ee2dcc67e832f03b2040c3968e2b229249c40fd824f04b216e45e6425f98fe148c18884171595035e1ed8277018a31fc06b8af717a227643278cfd065e04ac39790d10dfa1f1477b89471f021b2a06bc0c504ee0f6c2188c7f05d60eec18c833526220b340958651086a10bc430913d065e02dc90587c50e8a43447eb82c50c1a097c898846f120e068c06b91c088df1bec889924908de2b5a21ac0c507b609dc20b8431866a192463f816b13090f6e13b80bf17610eee0628277017e31fc18ac961148a290c20b8a0284ef031413b83350c920d3c0b581508583291c36488e685370cbc3234277818a000405f83350e96282a062c0bf062a09dc14d8487059a149417280c4853709dc05f82cd140627c4521842d148909de18a80bf063209dc14d82e505823b74166851f14c62984872896a858309dc017829b08e20b9418a80bf063200bc20282cd05820efc4bd924d150d0b0616682c10a6a43944b781d90a7d0b061df83ba853709dc18a80bf053609dc18a80bf059a0b0420083db12f62aec424884d0bfd0f6e41983da88030efc55f42c1858209dc18a80bf00e610048728f7912f110064be8abd04ae137a160c31505d509de18a80bf06320b3421882e5080209dc4fc8957082e27da13bc27714a23f7c4b34277885a25a451281d9065a425c67991a704ee1cbc1604431862a02fc21889591416281c82189e8886302fc18a85130991105e67e832f0e62482218ac0bf059a0b8c1748315064603142814323882e280a18ac2cd063202fc17182e9062a0c8c76e843519e610c429a8833160110c6569831116090c8e1668319017e0b8c1748315077e10c454f81d9065e48243e287c921a21ddc191453f862232d49bf4431957e2a240ec83111e6e10a66648182877f059c39591bd0852316a18ac431062a27d44fc89f713da118c1df44319dba10c218ac53f085a293412b83148a7f28945288a4f0c26118c9e9902d23711496166852515662abc4ba851d1561149629291af17a24b249e9452582ce508c5e9452393b20c444d3451fa30233cc4bf831113150eee4be924d15110a6e14d8a5f14c625ac414882d0bfd0a6e166829b00e62c1490f898a85370eec3b3909d0535144e28989f513f2255c28eccfd065e43443e2920a8a2712dc289946f1fbe2592289c969149e4b7c8a993d28993293452884c913ed140e57b84d3159510d62eb8a6314a61d5453044319416281c50489fb08c62cca216c687212219443e290d1275d100650589591fbe27a2062c0f5080203d4a1b8435085210c421680c517a910564bb81a511850a6e20a829b160a429c4c5429b8a6a263414d8ad289d7) (ReplayFast.packedGroup 6 0x6c402a800f008e12e4239818d0696043c07e832d029f06ac55a410f808e11cc3b387730e8a118c0238405001e0b5c8b9810f194a154c2a78392821f118c0fb82e081fb254c1a988f8814f029c02481b100aa0cdc34e825926221b5c0879073232a10fc2298659029e03f455781d9065a264207ec33708aa003c02383b501fa045c31e8ab5108e057c2e583e103b24a2482983ff1bd1053e19b869d0dae0b5c0a74153816e18443fe80ff08c2057c9448dfe829f003c99e410f866e1a7436b8049036201540079073087e19647ec821f043651ec1a5810f05ae0b3c1968a84821f3cc477d8da703ca05dc695814d1c81029e02481b100aa003c19b869d04b21b5c053804708e60634a3d90730696196c08780fd2082053c1da88f8829f003c3b384310ede0e2439483ba821f0cb41f240a791ea123c4a2405580aa029c02481a7035a053c087865107de105c31089f6821f25a44fc81d905aa0cb402e870f0df643448b086ec814f0154053831504b2043a0a2c49112c9043e0a9810f028a053a0a9c96708ca13720a2c417096e06944b1410f91d6294425b81f8814f01240cf805504b2029c46f810f13e227dc4f984b70349043e7468a4901e302a407840a789062942036cf171f2207bc69e40558092003c02a81ad198601b404ec347294501b619b869d0dae1c444b289f505aa4aba02ac09d20ea096402a84db05820514036409d8092067c83a8259013a23a45248a4d1426290a04ec69d066e41d400786d7013a27c42478a40813b12dc04e850313e90276247851280db238c472841b11cd01260a8800f009201b408780a7013a02ac1a8832b066a27244e392090f921c4c95589728227278c4ef89e7017f0b5c089407b80f602fc4f091af12ed02fe0a982d7017d054e4f288bf12f102fe32780bf02270764771832f0db652ac3e240bfa86e25f203dc07b05ae2342053c10f001e01b412c8049014e02ac80382d5017e235c474842d11d5029e460896912c603c405380a923de255a087c00f0dee01b60a8806d021e01240078259062a02740894131865e0cb4559411393aa276c46689d9117e03c44ba80a7066a4b02078c32f0b7204c2036c10f00da012400782590226011c202847101e20b5419140f189720004007815301e212244ef4153882a25f2089c153066a1924960811305aa397a089c9690226258a0a9c15308ca137420b848282a723044b389571d1a25a2089c8c10de60f8419781d91e76450c79c410fa0ea01b205fc1d90389027616a8ea680db003c18c9007013a012412c800f1d4e0b5c16a866b13c625e403689d6813b003c18c804904b23d9c02a835106560cd40f381d280ab02fc520404982a2054c02a908d20ea3fec24c800f01560d4424f849d0936480412c8c7f0216012408980ab09a20ff40ae809c809302ac7f082cb0092043a0aec0ab188611fc0ae8d69060e07fc0e4845108a622041e590250d050726268847f02c219840188299215a33d20aec67f0cfa113c32b8575116a0f2a04ec47f02ba05648518be303c20274440945c8227003c0558ffb093e127424c84d108fe153c900948d08de086c250824e813b11fc0ae948d0f6602740f082af03920bd42d48238821f043c621847f02b24a1c0b0811317c604cc00f8d6927250d760548468859721f47f0804919ea056202ac319059601540a9835d128e09645e6907517aa16e4354832f0e4a4aaa1aec00f04b2011c00090751f4e10ac25c80bb06ba0b3c5e387dd080110ae47d8955129a319449242cb86320b2c0a9805520ea31fc54c8167218e2ec2165c15300aa011c7d39075001e096400084bf059646bc21588f107ca473228ec3bf0e9a0b3c5bd442b8d72031a165c6b91512249c3a68b7a80ab0154474825914920b2c5288ee30f921c4c02e8c7f13ed0b2e83a8152849f11fc267867d0cfe4c6c943405582a60c6463f907504b2015419584830d0e237c74689f1049e27ca02ad07518fe120c34380551d1a27c44f9832f049f12dc1f0908b0ca21efc3e2842b08b243443c080b7059e3e9c4f6405591ae0154472812d03b2194487485b90f8a1f1c868914905964864127448391d629144fc84831495144e4738a4d1482291c241c4b70e990f9647d831111e1012606183e50091054e12c81528647311c9d441e78646079c3b787290c9e04b416b914e87270b5c0ec81651e56157455c42dd91ea4f3447b415382a2120c1c9800f06320cf451b8473080a315c753854f08be39dc16e822d03d2114422981251a0a045c0a94483801e0c647b3443190be23da0e9c9f713e212dc281418d831a03f40e9439398fe0e4c54e8393016e31fc007825902a210c42418aa081ef193425e845d0c2203dc8b587fc886302dc19b869d0dee1b5c21884bb0c22140c0178aad0aba0b5c0ec8f2b23aa3cba281c9f311ae27c42ae83e10fed0e4e24b8393146e2eec8d78bb8867b003c19e44df8c22059c22e84c9a3721ebc8f24497801e0cf40a8448f85ae07641968f288907117416b86db065e2cbc55b446f801e117a234cdf11bd6078c6f0445f9cee39ac0f18ea688ab0c6419b869d063910d621e845102c110c6558804713ed103e20b895287e70fcc2e2929a87cf11ac36d43db948a23ac5278a4b0c9e0f6a09bc463026e46da1edc4630aba466c9f343bba7a625421cfce031f76)) (q (ReplayFast.packedGroup 6 0x43409a81c502b60544326855d017211ac16f866d0f5a1bf486d81271ded056e0e2802f026a50c40868153001e09640ad84c30f3605442bc818082b7056c4ed41c598fe04d6086805b005e04d4557819d998a061e261879b02a201f41624135821a054c02d800f005e096409a8aad198a130c3cd897702a201f40e24135826a016c007802f04b20c9c34b818709861e6c35f815100fa15e42bd822f00d9061e09a810d02a6016c0ad8974826b04d4086802f198a1934361813123ea1f143a290d10bca054209ac10d02a6016c0178187026a2abc66284c30f3605ac4bc4187821a054c02d802f04b22ab466284c30f3605ac4bb413584b20c9c0f0819d1565043612c810d000204d40c38a470002003c12c832f18fe258c0fcc2d9066a3a6a0c3c153021a00040c381351dc61f243bb8fd118fe25920c3c1350536054209ac10d000200bc12c943109b2054452782d707b5043602d8259021a125c55a410d821a054c02d8187026a27d20c3c3e10b72504c3ba8795290a0542086c05b001e00bc12c8187156a043455c418780b600bc0c394091579061e02d802f04b20c9c0c381e182a215743488eca830f27e425c8f4502a1054e02d8153030e0784017825918fe10744668151128a0f9c4a141e1801e00bc12c832711f223d447b81a183f20cac1a8418789b200bc193800f06a2054402d8259066a23e416e88d682a7054c02d802f04b2253c0788949198a130c3cd88d502a224b403e8579056a4dda0a9c05b005e003ca1888f9021b061c0a840f191fa0004475405b834200bc0f3810d280e016c0a9906f0152054412c80f11e260d9a02dc327001e501c8378259176202dc1a8832b008e445c7538fd5149630943ba83e100b628920d0c00f005e0964086906f051e250c3f281e7030a0c9ca038253021605440f081a10c5e45a4132810920be4264194428f805e0434a03804711bd094e47580471291067612c84c30f3606740a841f9a4060f345d28150821b003c017825903f2043466284c30f3605442bc807d28a208bc036825302d6270a129c55d0589043612c810d092e2eca0d2ca4b147e20cc5234113825a293c520865102260692086c10d02a1087e1f093db282504360fc81e704b20cf40c28253043e04c419884b90219094e0788a4e843f059c8f290110e2a1dbc3e586011dc62ec20fcc00f005e096419381f9198a130c82a879b02a20d4405b857900fa0caca28822f00da0ad44728a59119d07e60f3825903f223944a1894b097207ee231838683f3079c0fbc1f703f220cc49d41f99292020447141f792a6020447341e7a81200ba0d9c8b103650786238847b08fe50a49b9807d1d8a3b041c58d0483a7157c5c941c989260c020e2c2df19ed06ce1ef8baa835702a41998df8833b157468e416b8276003c0b58150831b0f840ce416b85aa017c2cb415d9e62347c0f78ee082b74d240a84155859e0b5c5424153915202da095c6511135044e242923e8177335465f84111875029e19688fc80b30cb45404055944a4bb44f6404991ae23ac41988e6806b0adc07c82b0805f096401a8ae700b2012401a8055005e069c52b91af15d100be02a804900b200bc01a800f20ea069c19b91950c3602ec0538a5e817704ac16c8c9b1f123cc405b824723d2449c6f840a7865a03547c4408f85b24aba02cc02f00b2015203dc33528e1016609d8049036200d40008ae080ab00d44ff402f806a012401781ad130500be01a804900aa00bc0cf8001130900be017803514ad00be25f8035030a059c01784871dba3c8c487874d15fd00be0248035030a41d402c869d08aa0cdc18c81b102ce003c8399195087e114c227864b0cb619642da802f01520cb46fc93d9251207ec0af81171fb100be0c284bf005e2bcc57a8155065a02a40a98df90aa61fd49448cbb07510166485890718f20dd447f4055806a01244ac88d9140a280c0cf84b70e9a27a201ac319009200d40d381ad09a2003c02a847720ea0d1c02c82d51946153c99e405983b22644197832d12f901560248035034e06b402a800f04b2029c03d805900be0b546958cc92679016603d8059011d029e024800f006a0d1c0d381ad0c360afc30d933d05ae0edc4bc408f92a22554235815a80b3016420782d5284901ee03d8112806b003c0248035033e0154000808f20ea0cd432480bb014d03f632b847b27f902ee19a816a814f276c75483b8806b00d4047804903620d1c83a847f026207644c84035811e015483a84b9008e01240d8847f001e029c01a8259068e063405d832d069500d60248055011e06c40538047006a41d423f800f04b203f465281b3267903f625c82cf018e46bc28e40a7808e00d405388fb124a0b3c1df40a7808e00d483a800f014e0c441a3818d085251ea053c8f10a6a249a047c0550092029c047800f00020cd40cf89d70c920afa047c08f00aa029c0008049033e03f44a38bd509d6276207ec25901f9043e16389da81fb023c02a80a7000201240cf80fd13b625249a48bce81fb105c05cc0bf13a9023e053825900aa000419c8049001e03f430d88b304b20ce40cf84d7001e4c1c76d869d20e64c4429d833b188207fc657821b088a445405c8253011d03f6000819f23fa0a3c7c385232692107a053c0a700aa0124007834701fa4074098839c81fb01241a38259014e) (q (ReplayFast.packedGroup 6 0x6065088b25024e1034782817905c60d8ca2086110302063407f815901da44a424e8a11062e06240c3418d8fb2062e16b8ac08313028476981251af635a496186de83030c5c5088127081a3c141718351065606041b14187a70a24720c0c4df158105a6096816882f3049c1b1861108ba1a9409383630f4a3fbc896899282ef330c539416b83b205720adca1100022c82093c0b7204e02dc82a80b702b6049c0d788ee824f02dc0ad949f035a231c0ad949f11b61304093415ba04e29a4640815b02ce054c23684c106c646bc4cf92490e1e4994596816b16820fac274416b898211b4924870f02a60d8c8d7816724ca2cb435192630b2215520adc15308da13044ad8ec91431049e196812682a70cdc8ca846d019213042748185224e26520a8d45702a23c641078eea82a3081c10a8f6c829f34dc69c414599ca361c0f98dc28277131435f4135826a351410c8dde826b08541098d50826304c410a82131ae904c66b082191ccd04ae109820d1dd5044e0528c4e821f0c340e18e5c821b184430c8a208213003c12e40fd864a4d0c2be40fb9e2e3ea41098dc281e339ac76782171af503460e5890e818f20d441b801e817f2dfc5bd8cfb16a502e625c84950c9e2784a0a89ba8113400424d83f2801f095c0074081800225742e689fa80b706cc5368932809303fc0bb80d0805f28940008b74801f00bc34b804900b60c9c00784c32542006c86186230211003e12c804920ea00bc02d800f010218bc1cc808903620cd41cd4089805e012402d8327001e067c0858278810300bc34b804920ea020402d8327001e02e498381b11886135c19a92c3063a0e6c0b993f3170218ac0ff8221000e00743b18fdd2112432400d837d194e03f42598457011227045708a311761022600080fb12be0d7c436808881730124017907500b6067c085834708fe1a5c193800f26220e6c0b9862b03fe08848648a2900363d843419099025e2e02053c32f014d020601780490102130c950801b2186188c017869700b60c9c084408180b6020409d81b111be0004499408180b602040c281a7033e04aa040c049005e41d40408cc528aa02e446140818092020447a810d02550206024802f280e24c434b907500b60c9c00780810b4a514c257849b0362094c05f80470fce384461785b50b2502064988253017e011c0408942817f4bbc471407b93ae04c44bc404983ce044c024805b00f6069c54e802f00b6069c2619453064e003c05f82d91f0e031c078832f068e3e22078cab902f2498c81a8a92818f23f447b832f1dc61f143a280c6817f00bc02d81a70986514c4be8977017e25aa063c46b0df6199c443828311e101ee08781e70092016c0d8807b0132031c12c8bd317963b8c3e290d119fa2bd2063c001149e0514217409991ce00044a2407b8092043c0f38099018e096416c805b0362003c03d8bcf26922be2063c259021e0b64007805b009206c403d805b009206c4000810f05b2079c1ed8a0a8133016c02481b1021e079c089800f01e22524471832f01321f1412c80c6813311ac37d866701322482078c2d9001e01ec078410f8092016c0d8810f13ae04c60008964821f0124089812b03ce016c0d8800f066a096409a86490262043c4c2413593aa00044b1413188c64f9c000876f26a225a2095c8c3119a0004460412785b204b495391ed0e1e0e5405b4113822604b4024805b005e0c9ca0486970262130c36e94512186183409581271776194409a873b016e1a4c64f8109868e042209aca47247e124c438412793ca1944093412b91a2254c4a5812b11cd044e02481e70c9e00bc34b81130262130c36e90c30c1a049c7eb84f30f45049e0968127139238442dc89c2824f25a40938962826306140d8805a824f072491f4113805e1a5c02d92b309861b74861860d01723f5c3d19011248e43e40b388ea817323544608081119d012602480b900b6067c0178cc5153102e6024802f198a2eb405c81e700920964017805b033e33140988bab0c9e059c09681890e2a1f2c8fa8bb0818f25144a49367128502e6024802f198a28ca024c05b033e00bc02481e70172011c262842128a6044c25c8047098a514c0a780c72186049c30687730e8a15da05cc04900b6067c4f7404980b6067c0178cc503ce012402384c50842514c05c8327008e1a4c262869728a20424195818b024f18043b38bb2821308847ec404983ce016c0cf802f198a01240848697034a52bc2628e8f016d044e47c88f711ae1b8447e4109843e044a05ccb3f097207dc0fd894a80b700bc02d800f064e401a02dc127001e00bc19380b902a2016c75386b905aa07644b78e7717e20422093c00f005e0c9c05c815100b6049c09a8c7f20de20fc41e827903b218bc2678f371e623b841408a80826b15140ee412798fe00bc05c800f064e0d440a8805b04b204340939407008e27ca093c32b024e501c02380b713f2116425a86510319049e1d785e1049e117a086c02f064e003c3e987d111ae09e431680468173043401782590172049c0ce8bca824f02e40178135286204340e28127038a02e40c3802e824f2f4c4eb8ee30f8a434467e81508173071405c802f026a50c40868153001e096409384c30f36054403e816b05ae34ac03189b4824f2f3c4ea832f03f102e60178327001e056c0d0825902a6) (ReplayFast.packedGroup 6 0x42e0858f071b0e086478c410b821638847d5410b842a042a088d4351cd6081c744410b84263712078cf0f042636f2070c1310d8d03665168a9e818f09fc75240bf817e0c5c00789d3069a003c04e8021018d02fe05f800f062e0c6c5ad9315018f39f468c40bf9cfa031c1a6833f001e027405f809f01b24b04860800f013a3b7456180d2818f0cfc007809d1f6e384c785820b05de3d8a05fce7d001e028404f40b986923bc205ac0b5173202e41eb8baa817324d405ac0b507aa0f6449940b5925e0f845cb409b9d1239ac1048d7a802f39ac74b827d1da5004e2fc8152802300441a4834d037606fc1904011a62200440de81b9037e0d0c00b8013050209b47794017837206fc7838f7b04de0d0c7c34011a622004419b888880231b0c0088b5b0a1606f40dc81bb0a0a0d0c2e88859002616e478d81e31e91004612d800f013a005c00887db26220cd441a80bd0152026c0ec8858813706f40dc81bb1bc637941038dd8803b13d498e40198d2e026c18d8019260205cc8614019801e027418d801d013602d40d483430512006405f80b902d6216205fc0e301f902e6005800f05121a5c18d81590172011c34981151f9e411a05cc9fb07f6057200cc01100d600640ac40b5801606a40dd81db1992040c00682ff068604440ac409b803a096c0d4809b00ea01ac03880ed0016003c34b8c31259606f4a04902f0a9202e40239407202e15e4089409b801e1a5c00e8c3104b60c6c0d4809b016a16cca0480b90276011a05cca1f144a0fec2dc8f48816b002c0d4800f013a0c6c12d801d01361a5c0de8c3113a64b2c0028015010e02445e080b5202e011c71a89ed02b20cb41fd83431e79026e00792cb028e005404886970136056471a84731852405a04dc697001e0d0c0fe8302807f27ec5678ad3278e294a00eccc516b10066005800d0221004e007809d1df63e1c1038f52801700fc07884c50016042c00580f101c2207ca04882710660602005c03f01e21314a04818106ae050c23180b90842012c306800b217e05a43b992971115002e01f80f1098a0d5c05c804b0c1a10840a184b9000250240bc81810136002c00e80190026215c42180c70c9a0b4ca3a8b2b10720f348ec40b9828600040788181007e0d5c0c480ff084a183405c92bb0fe502e60b480f1007e0d5c0c480ff084a18ec3068dcd028612e4000940902f2060404d8857017202fa0c4c03f01e237340a1818108c650240bc8189217e05a43b988bb112a202c3a28bc88313050c000818107f21fca0b4c143278e06020a1c03f01e25024070818106ae22dc0b4883f0312108431d88911002109422b80ff02850626078940901c2003c04e8883030f0c3403c4169807e223c078410b880e2032078c0f1001e142427d85b11f36227401f8357015644cc0b440f18302118c005801d0032004c0788825000243ec83d40f19032003c7cd8001001e002c28484fb0b6203c40ea8073107503c60078169013f003c04e834d01e100fe085800f013a027c055803f0016142427d818707da06bc3d483c3010648c42d88e92830f042c007809d013e02ac01f800b06b614241ac84fb030e0fac81585b1285a074438441878216003c28484fb0b5631bca16818a8303026c450409f8302207c0c0800f013a061c0c4809f0b32208204fc09f001e142427d810b031216ac01f835b06b24d740c5409f8312003c28484fb021616ac00c800b013e061c630818b801e0274286809b09f6042c31f8509003237147e58885062e3eac10682031ed906260c381810a1a13ec28781890b8646520c4c0b70682209a0c3c181104a042e08580e10303011c44e410b81c20604a04809b104e208c4068833103d0386a0480e1103a060408540e1898603840c0c00f0032142418d869704060cd474c40e1807e0fac8f087cc813741d40bc825502f2026c070885a82f3096c04dc09b09f6003c00581d082ef0cd4980409b82ee14240078019040613ec2d6800f0016006404d8179013905de284800f0032080c005809b013a13ec0bb81d102f305a41a68e3e82ef17e42f683c282d3142400c820302a5056e23f903f1a19054e11c87090139049ea178e6a813b02740938b20826f0d5c31b8540824f28440938047280e2c9c83a82850316284204ec12702a642340ad8169013a04da0b4d1e905ca2c4c31a8c4c82b70d8c508812702a6316431a86a309b22c1c83a84d282a7049c5088f0502a63fec05b891108b60d8c53491b516522d0c2138b0682a7049c83a8a11050a0d8a09bca1106c61a8c26c84d3160d049e5088181026e056c0bb8b27024e134c58781691621049e0bb815b030205e40c3840d293e049c0a98918830f2c9c782864316123b4a0bcc13702b605dc5088181164e2c2c1888337065a3e7c1968b0b166e0b4ca314177a81228440ad81370d460d8c59b818116162cec169864d02ce1cac560415b826e0604508818702f2056c0bb8b3682b7061c5088181026e05e40c48543024e056a0c4cb0b198629920bccb2709a62c2c5878a6518fe05e20c3c1370d460d8c0adc15b14dd04de0c08a110002011c592818714ca06d42628697063644e409b4187942245bc592418183022c845088189030e062e0008a6883133284023418780e62c9a0c0c31714220d8c5928127081a3c140bc82e306a20cac0c0818b165d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c4887f0a5a074401e8425046e0c6c04e8697016e0694094834726c10696007887f0a5a35aa0d0c00f06361e740d093370d75068600782a3001e1e7418d80050d76051c14a800f0f3a1382094cc77027e083473f8e0908223a1a08dc95d135a26bc000930c8203059c094846b0c9a133416c8331137e491c88892c923ce122c347868d0f46040421b86690cda145c08d400b801636aa0cec00b265106360058d968317002c6174189801643220bec00b0781043e005873881ef002c34c40f380165192076c00b0d350366005902e8167002c88a40958016162a044c00b0c0901d60058510803f002c00f406f80da006403789c9176228ec5de917900022d840398aa080df01b403a806f175e28e4000808880df01bc036809504b62eaa04ac07508d646a203cca1b000229ea03ac06d003227044e3895f000246bc4b9406f8032003c04e85db017e16bc03789c717063eac189895e80df01bc00785db0b5e02fc036809d00ea068c03c8fab01120c4c81b8a3281132ebc51c921f153d01e62ed800f013a0fdc7ef80d880eb176c007809d00ea0fdc2cc84a301b2000451c4075801e3a42037c00f0bb616bc05f809d177a16647d58313147501b6036807500de096c5cc406f84b601d403785c1176d01be03a886f04b601b42ea8079035e003c04e80890626025412d8579001e0274189949f035e02ac037920326e603b47638ebd1a020e345c3406f8af22bf40378ec6812b41bc5da408984b601b42ea80ab035e3aba03ac86f04b601b42ea949f035e02ac03a906f24064dcc076808920de15e47638ebd1a020e349c58b88811334149b98d1d1d820e342dc85bb171d01d612d800f0b5e01d403c886f00da06bc055800f013a02545de8bb917160f445ce407580f201d4437825b00da17540d780ab001e027490080ed0112025618993aa81132cc45c58ae700ca340203ac019138e003c04e859900f20c4c12d81af01564aa2036c25b293e06bc1f69201011206bc1f6920324023d6403c949f016e00640368aa117762e3457484bd13922ef40828065025218448f5406d801e096c0d783ed2406527c9008f5900f202dc00c809d00ea02545dc800f013a0064a4f80b700f206bc1f692012406096c7ac85af015601b403a40958166025456d875d130102562ad809515cd02ce326855d012a271c44d8a9e812b12f405940758af203cc0878075151a26d4199822280eb01d42b0809501ee2ed2087c4bd17ae277455a8313020a152a079caf1130e2bf452e83130d6101d625e856100ea277c059c313019901d608282df168a01d203cc25b035e003c43789ff00f20fb490092030af203cc34a85af1f8501e64ff886f1476096c0d785d500f241bc2bc80f31f8a16e451a407984b6175451d800f0d2a16bc2468a3480eb269455b406f80de2f5c2b08b9080df15740e9406781563aca01dc4bb18b900ae18980788033043c059802b05c60064007809d061a0dca015c0b3198a00ec0158ae08077002c12d818900ce00ac0598cc5101e062c00c85810326193c5028b95063602dc25a8459035205f44fe847d00ea43dc037843527a203fc00f83e9007628046c882db0ee2154c7f7927b182d062e059831b001e06a41358289178e1cd46b4828c831302cc0d484210032043c007809d061a3acc18d80b3801e096c2d7825b017e02ca087c02b13fd02ce01589ff04b600ac571802b15ce003c04e806d86264f8201dc3cd07aa02ca015c00f005600ec17481a908fe0564943810f00d9051610a81451a52078c68d414583de0794796410f852232b207dccdd03c6337a06dcf351e8608641078d8d01ba3c7a01dc1a9001e00ec171802b00da056414e8dad064100ee015818b0306043c07480fb0056062c0d4800f01b611f41d28b3d07520d0c7c6837b001600ec008902f1c3249c206dc0fb01b6096c00781890139043e07d80db0056062c12d81a9001e0274087800f013a1e249df8f8d18320622087c1450226042c1098d111dd607b411e8ee081f7062c12d800f013a438407d8fb5021503ee12d9371001e43840c5809d1f6a03c606e815081b7003c04e80db01e2483478b40f1838208549ab82291f85036e007809d1b8608641098fc3266e3c5a015c18b04b606a4007809d01c601d401582e305d2334c087857901f501c603881f1217501c676b81eb1de901ae0788d788057036c038807500d603b4071818b04b606a4007809d06a2523c01580e10f122f946698531004a33fc35d84c71d26002c00781bd259640bc19b82f900a612c43938cc08057002c0c5825b001e13f486585af17be00ac2c28e4b152d00ae007825b0b5e2d94076948f0352062c1a880db00ea038c0158529031a0bd41588759003106360c580ed291e06a41a880db00ea038c12d800f013a303c39383c7066e22d2015c00f013a00ac3c683c70e4e303a078c0f1042a08646c0406d82d62fc4036818d03e207cc695418da2ee3bea0c5c25b017d0626052830d01e5043e03a80a5021e03ce0798a470abe28aa0c3c26b030d060628384f9001e1a4c2d84141830209ec0a041819c1638341378e0482f337246be8dba82e73dc471984111ec905a66938eb682bb119c05b41439f9e0a4a04dc34d001e026c04e413b8876112c33f41318656044600781110139044e08982070e09044e783820d1b0d) (ReplayFast.packedGroup 6 0x93c11681d900b2038438b808d801e0a0c02c85f90bda17dc1e383f502362b245654081801e09ec14140798056015605b804716da116402a402f80160a0c06481b1005d01c62fb85ed00224ba42ee90cf170206241818551012900be007802f0452021c6fe84f703c2003c02c8214805f003c14180c900b200bc0a38005011a07542f6822d1afe060c0358d631a86092c6bb406b801e0a0c04b821307f63952017c00f049e0382005c00b005e00040078283019201641fd8e77045e076c116823901f900be50e800b001e0164017853d16e500be141800f143a025c00580c9286200bc19783351fe235b2005c00f069e002c0f18e9d02f6093c050867d09f2001c0358269061200ba005c2830192002c03580b1005d01ae0cf828300d6269c56584eb16e101ae0cf8283000209f44ae8a3113f5002e1a3834f030a003c02c80112946002c09b807880170d1ca51802f069e0a0c064800f1fe2067c26b818500b202dc142800b045a07641438191011a1c5c0e28119023e001c3b184b3252a0eb448b828900d602042fd807115950a2614180c9259e2b1c51889c08017003c14180c900b200440a985f90b3e303c00592cf158e270448b8a30850f01648bd8fdd17020de2142c00f00f301e4015411f8d2e4ee491340638506003c06480590c8602dc08f8062805700ac50e428384b6247a015c02b16e5062e174818a842b3acc76782151cd50a064d68925150e0f4c5be427d88ca118c4d5427b81923fc20ebc1d710c504de09b89b281631a74058423d847a061a13cce4d164501ce3518072845708ac007400980120042137cdfd001d09b61cc801084d70d2463342658bf21aea12ac5f9021502be829893d015e23e210ec057003d082e05582c30e3a190a031c07d043a0c4c1058105135623244bf89a10c22018c697420b99de082c723421d950e2b444d6892507922df2105c611163107be5868c891956082c62f41a59a6235043538d3e83430fac00781a703b23a8c21e821c831f1144099873f078905161f590030156003c0ec8ff123d2087405b843d06fe0ddc751925109d21cfc0d683c703a200149ad87fb06d60d1c2f69131028a29d40b380a7031e21b4062418f812e06920a2cff1021501c65668071031e05140f681f51da9063e0a28acd1a1207ac683418d85ce06320b4cfa11f4a36d43b58d3082cf3ecc7d88d330ed636e201dc8e911ce23ac01d8930825b10e4562412785e2099208dceab1ae2084c73140ff987e311c1378c4481eb3bc402c409f9bce0162047c1691d1101760d083170042037417784f703c2049c02cc31b00ba0c5c055830b143a03d483a8b71017e023c02c8a80811f0c5c1c84059830a02ac02e8317232a28742e4805902ce04b45b180af031e1c3c86893d31595017618b826d04d6046c83a8337013e288402e88dd00320bac047895c80bb0c5c18d809f1446046c83a8a21271a1dbc808826d00ba09aa04fc31704f2027c00c89a2813f09b4135804702360cdc83a800f062e00441858ff1017e41cc0be843f013e07bc295842301fe1c2a04fc43f062e003c12a809e84f309b4984826a82370c5c5b0826d04d60c6c18b827900323f7c08d4279862e286c136826b06360c5c0b38279124e431c492427984da09ac0b384b9001e0c2c04b892a84db0c6c18b80ab000231fc511895d08ca0a848d4802e84d70c5c53d426582c607f212ec4710c6a0272102c2050f390966102862884af08149064255840a0a1a04ec20506c9003e007809c84a708146854119840a0462127c20513a509061028bf2847b0814609423b840a37ca11cc2051c1d08ce1028d5a846308145fb422f840a36b2116c205186108ae1028632844708149274221840a42820a3c205028d087e1028c0481470814051421d840a40aa10dc20517bd02161028084841308148074203840a44ca0ffc2051ac907f61028eee83f7081473241f9840a169a0fbc205265507ce10294b283df081437a4083840a020a0f3c20517c9079610291ce83c7081487041e1840a4b1a0ecc20525950756102923c83a708145f341d1840a16ca0e7c20519a5073610293368397081465b41c9840a1d020e2c2052065070e102869e838308bc04e41bf846602720ddc22b013906d6116809c834308c404e4187843602720bfc21d013905ee10281ce814308140e64067840a16ba024c2050b61010e51a800f013a2eac0c38b5b00ce068404b804305c633140d68c7f17b62adc0b389bf248e1214375870102fe05ec05480488087003c04e81a1012e2d6c036804317b606d455b81bb01420d1c2d041bb801e4c920dac00f034e4c92021c00f25420db420e831f016e183420184bd036a201440189e112ee277432884cd02ce26fc0968331222249ac347868d09921d143af84370826199429b8519008506d639d915905b22ad20d0cb5b00da1fa44a687eb129e3314079841d119e252c08088f680cf2eac5db8067235e2a6a033c1a7001e0274189806681ab03544c141298366003c0948531268e2fdc5f2863b0c5e40340d0831b013a060c0da820d1d123d4c7a6834705723d8a0dacd7b1b4e366c1a382b91b7106ce18d800f02524d1c31d862f201a14c45f2818303a200145fb8147001e02747b083471af6086476741a9871e08ea0b9c1731aaa09046dc41a5963a357c2088dc88253)) (q (ReplayFast.packedGroup 6 0x127c27785f91d25018e004806301920d0c01580ab02ee2ce2015c1a10055018e004803f010211e483c8cc505c6127c0058ea3001e03247f8927701560d0c24080631b0a0a6408c40638192030c67c830f061a21cc0314081819200240558081028a21ec24e849f06860c12040c00924ee032403e800f1fe20b340618081014a02c44c7809719b502c606480c319d502960648ff100be302ca608d4281030324061807d0efa025c66d8c0b1a85018e06480c30d763004673821919b100fe0049055007e197c00780ab002649f4017805101ba0382028c00f02a6013e12d8ff0805f09641644013801e02ac89092031fe2004c830885d09860ec400d802f0d66024450740418b0e14b4024403f840a003a013cff1181a2294a604009835e003c7f881ad0cbe02ac1a780630bf617dc8f483850012014435d804f007e3e7437480270a4e2f7410f803d15d608446d440278cbe3e7405581531bfa4d6c2f3820b004d002603185f7035e003c7f880ab021606b41a780630bf647a400483850bee17c41a381af001e3fc40d380ab008204a40e9852702fa2f747f080a51b6e029c04083bd0112083406540a597ba00f432f821f24fa020404482191f263e2c2088e3c8113368c6d28d4b1b3e33841f18da08103197c16b80d480c70d3c1a381af001e3fc40d381ad0156020403181bd028a02941b0824f040602dc044935926b60a7401e80d903860c0a044c3610406093c80a8227018607640de865f09a203045ee8c7b043e000c00385fd09fe141c93e813909ca0fc427385ef01620e0417d8cc7011103061b08203049e405411381d90cbe02ac26884f709f214c46fe85ef012235fc17e80b1198e036c25884e5074a059c1238dfe8163307c331839e814b018c040834f035e003c7f881ad0cbe02ac052810b0b0e051c024935b185617a400540a5835e003c7f880ab04aa47a2035c5310e4249f410f406381020d3c1a381af001e06b4055806b049a00fc320806280d702041a78347035e003c7f881a7035a197c0358361040602dc05280ad04b2073429682c903922f7414e8fe102e502b66cc80a9841e3712052cff104320834a608f6d06c206e42fc85ed16ca14b41d2819d02ce3d4c16f8edc80d706bc0078ff1015601aa040c34f035e003c7f881ad01564674094805500c601ae035807182263662035c12b001d018e03e8ff11b9e018467140558986003c268801b170a08ca028c5f700a2130c00d40518bf647a432f803f0a29013e12685f71f5500fe1a7865f001e02ac887803f098209642fb82c9049900fe0558fab07e20e140d7800f1fe2443c0558347069e00fc6ce8211042e3d3c77a9015049e3c9c8988f73053e18447c2403f835e003c7f881ad015606dc1a383f1070a443c26084b3035e003c0d381ad01564c0416f803f03a217c40028d7f245238ea01fc5fd1fca154c01f8a0914c21c64154403f819a2ba2013c00b0cbe15e40528fa880170164007804f00160734050817b04ae001427b826f1d25002e007828301923fc4005804f24ee003c14180c900b2009c03e847909020382013c04f001e016407e8059001e013c07080270016013c93b9055001e0a0c0648059090217e42f6871708ee11e419a9203070a376c1d982810c86268c01f8313021a033c674404f868e009a017c58704dd009e013800b001e016401781a7009e01e412782fe809f0a0c064800b001e3fc402c8153028a030c01f81351a9900fe05480ad14f900be14180c9001e01647f88027005e03840059079001e016401f402f801601641a8800f05d63fec017803f80f244c2017c059050603240078ff1004e0382015c19921b6013c06040278016003c14180c900b200fc7f885ed005e0734081802702263c8401582491edd00fe1a8848108ee11e4175402f8016069c007802f035a01640a39131000a02440b7910f240a489c50d80630bf24882017c05905fd00ae00785ed039a01442cd8213040e364a013d3f309a2161c17e814703fa0054261825904d1002e017800b001e0a0c064805900e20bfc08180790102182418284ad02ea00ac27185f90bda009c0eb8e76805700bc02c807105fe0204304830502ea1294141800b0c0e41cc30182670a02003c03c810327e64c040648011069e4c1c35e8be3007e0544015816b0bf217b4035805502ae1f049448c3302950206040800f00b200bc03882ff00f23f6434b86a1016201240a940b180b200bc03882ff04d2001c00a800f0506032440d4081801e0164017807105fe0a0c06484f904d20054003881b09f202041a7802f00e201647ec86970d3a0bfc00780792602002c14180c902a61774985852b036201ac015408180b200bc03882ff04d2003c03c8283019207ec07e4079814205ec003825e80e300bc0078059068e01c40e682571d2501c61a3832b005e0442035c04b00a901467728f09048a08fc6ee80511db100be040806b005e01c4174800b001e0a0c0648059016203747fc8ac30a0e001c01b826922623d8461680788163003c038824f069e01ac02c80e081030d0c038406b801e08b4038834f001e01c40e6822900b217ac0358d7a80e3002c0078059045a093c05880810b0e051c2f68717002a05d48ca8071007e046c544815502c9046e1ae8282807f00fc56540818102003c1278059021502c61a38081001e) (ReplayFast.packedGroup 6 0x177c2908529069e00fa028c007005e068c00780472892013c1a7805080ab1314119405186360cd40cf81a3034e135c00781d903ee1a5c2fb921b0366111c01f86b51a45011e18d8335033e068c0d384d7001e09e4023834f25d2076435a9307023d011e2c3805b001d00be2c38007001e00bc0d78051008e512402a805b80e6177a02ac02f00a2001c0d7800f008e51242c38055000e003c039804880a70d1451c4047805e011c261800f09a2013c60e8232808f00bc0558587000e003c03380490a5a14a4023834f0191011e0178587001e0124294852b18b2001c0d6935b028d00be003834d044e00ba01ac00f008e437a017c02f000e00d40d88587037a013c007834f0bda1c5c2fb85f9068e07640a38fe5078e0244029818b0d2e016c6e18db91b0e369c0f88edc80b7512401f86b500b6084c6598cb50961016e6358c6d0961014e00381b1009e003c0248529010200fc05794491aa900be00380350362161c00780672812177c294852110ca086c003804f069e1c5c0178081007e5124025d04b163e016c6df403f849a09441098efb1e3a198c78b40358b0e001c027800f009614b429085290a5601fc01f80350636502412d834f0e2e03ac077802f049a094402983a504261c9c788407f8b0e012c0038073869e1772025c00f04b6177a01fc03504b65024003831b0a5614a4290852d001e00bc38b80eb01de09041d2805321861c9c262814f032500d6007825b00cd005e064803501f21d640054007800e161c007803f009214a4296804b00b20bbc00b404b800e161c007803f009214a4290852d00ce0964027825b0bda1c5c2fc81d9028e0f1c00a8091011a012c24e8093001e01cc03f409384d61772039c00f296e35ec78185ea809701cc003800f007e019c0a385870092096c29585290a5a013c0258d7f1eb6060a03fd44901c101ce003800f007e019c0a3808d00fe161c024804f00e5023619a83aa80e717b40079195028e09040ec87170a5614a4290852d0126177439a808d07ea52dc0394093816e0054002800f0bd6029c09182e326b5020617485dc80ff001c2c3800f007e0124295852900ce013c0049055016e096c2fc81472402510400280152892047409f403f801e001c2c380810bbe14a4049852b007e131405b8109003201fa01fc007010200fa049c00f0102024c00c84ca8127020405f800f000e161c2ef852b0a52219402781471942001400a80b7023a030a040c0070b0e013c007826f04b6168c00280930122020406d831b013600941718d7f01461acc35a84b1015a060a051c0070b0e09bc04880810636096c04d82e31afe00142d180db009e003c1a192270306430c65082971282029c05b409b800e161c137809301220c6c00285a301b6002c05180cf01360bf443b40cf8146001c2c3826f000a02dc06f8e3508cd028e003858704de024c048808106360054359809b0d6a1acc1a192270c0609ac88f409b837a003c0c09017021e112c22485ed0bee08b42a840818636001c2c3826f0122024c12d9409009e003c1a881b30bee015417a82f9045a0cd41fa8bc70016009497b82b119420dc435a804721be2ff42584007800e026c0278081001d00b651383dd11bd001e007809b009e03f4007852d17ba026c007852d01aa06e41298095000e0a7c96180cf0146013c007825b1fc200b4a1c4007809e026c0078259000e028c296804901aa00142c280cf04b617dc2fc92e91d6a3f84a07802d296e03860578d42800f038429680db000e0a5413440e186860bfa06dcbdd001d026e06d804f0135036e18b80d5839a003a067c5ed0147003c05f8067009e023e094934a809f08dc11480cf001e3fc407380d5001e013c007821b01460d0c1a7822903be023a06ac13106a1033e05f804f037d01ce1b88af514be01cc58040cb822e4082037c01900de032a066cff1001d032e5d68bbb153a3f7c4e240c9856e0b0c00540c3814e31da060cc01112e23ea05ace93001d016e1e680b51fd2016a056cc3d04262ff2053ce61042604fa052c4470886102c10e4081825203f2035c52d007a2f72031c4f109de10fc9db402b8daa1b4c21f8cbc8053003c0338029068e00aa028c00f0012019c261803fa6d6430a015c02b04e900be0338585152e14a42ef402b80ce374429483551169004e7f286d103a211143e74009801202ac015825b001e3fc4009802f296e17dc070402f80260024015802f0bee52da017c009015600ac009825b001e3fc493b865f296e3e74293821f1d25004e00480ab04b6003c7f8927720aa197c009812900d600bc7494013801202ac12d800f1fe2415432f8013005e042a01dc24d015a08641068f508057002401581c700d900ae0158063007e002482a865f010202942ca85ed232a014446b88eb066600ea028c00920aa02942408479001e02ac1a185f909de4c040a3935b0bda465493b8051007e02040158063016e029c72180b1862624e2052c0ab0012003c7f88e930156002482a927700a200fc1a1800f1fe200ac03180b7028a030c05281f9049e0a5489884ef22ae17cc05382770556390a052c009001e3fc405580e080a3003c1b0836924ea0dac27b8051000a37f2040c0ab04ca480a015c009001e02ac661806d1fe20d0c01580810882120474940818012330c036800f1fe20d0c01580ab032a))) (q (q (ReplayFast.packedGroup 6 0xae118808704460322010c47f0319007601089b6802b1e1c39e88088027003c0098343069e00ac01c85f3002a03a426540158026003c1a783430056001c055801d002a1634749401d8026003c1a783430056012401c4015802600540078039069e0d0c015825b07da007410f80070156004c1a780b48073004c1a7834300c500560038013001e02ac1a1834f005600540a99073087e196c27885f31fee0fb426540158026001c00780ab069e2b0c2714013800e0054007907501561a7419b940900962b0c00991310b8e042a00ac03920e61964222800f0156135401f869d066e4654386801502a64c047ec8209056d005634e80ab002607442609131002a4d6c15b8268807f09b401c9073087e196c2278cc3001e41d40558ff10d3a0cdc8ca86f70e1a012c2c681c503b2004c05984e50a66149c1e283a10ba601f40049449015e00fa025c0ab066e465401c9073087e003c98084e9009317cc265403f8352336201cc1af0ded00d67e586631f85006e2618007003500a61a7852e804f013c0148035007e1adc202802706de02ea014c035038201240028039028e00fc01a81c10a5a00a4202802706de12a42538409088a10e4644830700960a7c32281e30d05012e61b820d182201545fd4049806a07042968bdc807f00d403581c0806b10142058035007e00d4202802706de012414f80ba809301740248405004e0dbc02581b500a2078461b84f7041e0374644404b880a009c1b7805d0932012c25380350d7e29d2025c04b001d017601a840908160c5c13440558822306a024c035080a009c1b78409081601245ff829f04d101460ff81b480931014205803f807a0a740914035999e00fc25484a7006a4054644830700b206ec75c8ff30422012201ac405081600d401e8051062e048a028c4a9094e0144014803f00a900d601f84a9094e017436780350a622854183405d807e12a4253805d030e06ec183405d805204b4202802706de015418b805903c6017464b8beb186a32641c6810713610176168805d04e22fd202ec405004e0dbc6478be919220e344d8405580aa017415d8c090432325202ecc8d0432301a02acc730432300a01fc029037212a42538039036a00fc02e806700aa0c1c80a808701060292033c03f080a009c1b7926717fd00fe0da8039037212a4253840b0886111c36c8307007e405404384f7003e079c041805680bb06d493382b3039d01561a6805c805300a411a81b504ae0a5401c8bdd09ee00fe25484a701ba0c1a014c05501aa00a402c81bb1fe6407c01f806700b210242058269009100fe204840b04d200fa033c02900aa06ec0508005287613dc1088dfd191100a602a80d5080a102c01493c100cd00a625384990a6200a2033c05501aa102420582690069015625484a7062e0a9414a82a7006a089c183403589521014013836f094e012c028402f810e007a013cbf9006a00bc013829d062e12a42538051830e0c1a017c035004e0a7415682a5088610e402d83a716ca10e401a8027054a0ab414e805b088a1a0418b8051005e08641088cb1192a32a46448663202a2b940f58c72805f00d401783171956015403890151911016e29381c880ab00d401382a5193a0a745f78c9280a300d40138317005e0a741528c0d180e30240388c89202a0aec601402f888610e43c583a7074203947f84027806a0c5c25484a7005e0a7c02d8439088601541d183a70bf6009c0288067099501c6107820d1829019e00380ef18a208645fe402780a200d401782a7088e01547fa843908860e8c18b802701de312202dc225060d0156017853103ce014602881871911014601a8317005e0a7c6e9404b809e30dc5ff804b0432306a027c405016d012e61b8bff04322fec2088c1080932fec60d827f180d00fe61c8ccd04fe324a01ac443087200d41d381e3001d00d60e7800e805f101405d80b680531afc93f40078052001c1a7834d007e00bc027800f0092083401a825300ce17dc0ee8f531ed23c840f589fe806b001c007804f005e0d340474029800e0d3401f802f009e003c025802900920c4c01a825b011e019a01ac00f012e247c01a8ca100a500a6025803f001e025c0038347069e06bc0d381ad0fc2247c47994c10052512407980ed00ce014c72b85f9062616fc1c24029801e001c0d7803f035a530404b81a711e61f7c02580090052040472b404b800e013c017834d001e0c34024c00f03062d949a54047949a0b644b3403f809617b4007804f005e00fc0258007069a0d3c1a3825b008e04a40248bdd0006001402885850bee17e417f85c704a2160c0b8808b281e02bc6aa40518c824ba2025c007068e003c0238dd1005e013c6cc8dc7048636e201fc02f000e013c01f800e808f003c296802f000e013c01fc34d00e100be003804f001e161c0178185034e068c0cf803f008e012c03380490a5a14841a792e904a210bc0a3824100f6026402f8d7f01f63382025c0070636011c54b8ee7281200fc0178335033e068c0d384d7009e003c1a787170336111c025805500a1012e38b821b0095014600781b3028e4d6c0644047805e0cd426b8587001e14a402486b50e2e0f3c119403f800e0d3c2c3800f008e012429485210a5a001c01781a3009e1774a24834d007d011e003802f0346161c027800f0636011ca24805110ca) (ReplayFast.packedGroup 6 0x6e01d80c100a600ac6a740159ade002a006c00900320d1c0059015000a0b940d38129001e0104009822b04760d842658017053e01c491085fb001a34cc76e801500ca01640f58066801b003c265801b06c2002400282e5047600fc0058019034e08f40d68013068e01340d587828017001c002822b00710016007800509950026007825700f1001600380190252002c002834700e50016007800b0a622f7400280091d3a04a42e3801906c2087c0e1927d00f606c4065834700e1002e004800f1fe200641a3834f001e0d8403c800103920acc02d805f09ee40546fe800d1aba008a004c019001e0d840058203035a002405b94490066001c7f8802f02f200a402a834f053a405402d8014805f003c1b08203001604a4298829f24fa2f7400283471bfa017a00cc0cd003200f2011c015006d00660078d7b0432083476782271d1100460088018800301e414f8001000e21fa008c023057a010a000c00f00f20a540038019005e01f40088c7f00010066025804e8003011c0008030802301e414a8007001e00a417a8057202a01f400c8011036203ac01b8361002a0e5c037401980f20a54003800f00520bd402b829f053a00640ab8361013a02dc0bc805100d210447e58219008901a603582191f79014603482191c9d006600c8007001e00a417a9015005e01e414a80370046012c029816c805f01fc03c8295053e089c80a808100fa003c04281d30106013c03b8051005e07ac5724085801e00dc041c0230096035c10c82bd1e8d01fe03f800e8103003c17a807f800e00a203ec079053e0a5414e800f027609740078027000e00a426382fb03b2490203cc00f00f2035400781cf006e078c0f2807d0052405400a407d801e0d0c127805e802300442b4407b80224b0a03bc011049901d60088ade80e700443204071802244c2035c0111f4101a60088e4880cf0044696406580223452030c011060d017e00882fe80b30044692405780220d4202ac0111b6901460088fa8809f00447c3404580223eba01ec0111d6500e6014800e8063276416c8bd08053004401890a880473edc10c8db8803b04a4007801503f20d3c155801d140a1abc504401d803a08646e18ce503da363a00ecd3f1f8607b47a34015801e012c00a81970432007469f4015801e00a401182191e8e005474e829f05763dfa011cdbb1b8a370c6728d8f0a360e34011804500d100a600780290432363c6bd82bd068e36e2014cd3f002a04f40e58e4e8037006c46f8009001e3fc4003800b126e00a417280170c6a24c4058892908b624e4008800700261834005800f1276042c21982ad020a04940d688ca806f00440c1402f80223cda015cad512060f7457040219fe200d200fc0110429005e33e8011007a0e0c0648037002e09b42b785670ad6417c00f8471209e113c0c480951fe217c404180e303ba1b0402b802e803f004401e8383019200dc00b826d0ace15ac2f880390042021c00f8757002211fc01580e70c1500e600880170192013c6b98120804300440f7813b019209b402880210072025404240518022005c3ab80c8807b15bc2b3856b20be17ec12d81dd006a074c5ee81e3007a0974028805500c2004435d81a515cd015601a8361007a096c0088169016e307c06281e90087363c10c8f468077014c060808919b207a46a340358022042a018c0311eda08646cc4031841a02a200acd3f1f7a3f0c7a38035002900760fa8fc28023001c008800f069a034a008c17f00b20bbc008801d0171004618b831b05de0d241a681f3007637f402180110c86101417980308087016418b816f028100ee18b831b09ee49fc2b881f3069a0d2417982ef0063016407f81410832015200ec34905de01641a6805f062e407c007400b8016003c0bd801300da003c7f8800f0156001c085400b801e00c480f8013001600c4296800f00da00ec7f88d6f003900ee009800f00da3fc40078031044202dc00984d90016010c03280ab0a6214b429381e509ea01b41a786bb00762d74128824d00a60c4c50d403b8d76019c30a803b20964022005c065015600c4298852d0d76003c110801300da0024005800f03ca407c12b80b700cf5124575940b061e2932032c0ab006214c4293800f08ee19f403c834f068644c42764031800e13dc00780ab01e2003c055810a8023019418b8011170204bc6b4834d17c100461748019017e019418b8031001e0c6c74e80110ae2027c1a68e35250e088c6fe8d0d0bee38fa008c31700ca00c423f80bf1a060044312863100ea019c1a6815880cf101418b8011022a10641a6833f02c2113409980d902c500c618b80650cea019c02c809f029a31fc19f80311dba38da018c31700ca19d423f80bf1a0636c404f814d07ea0c5c0328675013e00c45a6814d0292016407f867080cf02fc23f8317002203dc9464065862e003c174867d03c62f8c329805902860c5c007867d03c603d2031c68704c5017e02f80631c3609c474a406384e60a2c70540158a32005202fce8b018e3832014c02924ed017607380d2802b0e3429c80150ac9015617682ef024d0146173949303a60ada019c36103a600ca026c0d1009a24b402f89ba809b034459a8065119500ce019807d00ee0fc423a804c809f005c130800a80973e5410c8da680930b9c0ad403f8ade494a01cc49b1acd)) (q (ReplayFast.packedGroup 3 0x4e003800d0016003c1a3934080230014004800b0002003c25584ad03b20182006c009001e0d84002800b000201c4006805703f208149e2815c801b003c002800900160004001805f202a001c1a780eb002200da005c009044a000c007800700b90026001800f000e007c0738034800b000c009806c8007001c0018021001d000e007812906c20064004800505ca002c0138347004a405411d822b001a01f401b9075044e01d40388015007e005c29881cb043e2f7463d858f0402058c001807b260e02f423f804902be17ec0c7801b062609dc4c78023005200b451d8063147900a66a782191bf5008e0158edd1f65) (q (ReplayFast.packedGroup 1 0xc0048129001a0cdc19a806f000a00240058129001e001c00680270026004403c802505ee131c0018361202a0d0c12d8001047618d401b805b0039) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30329 : (runProg 6 (evenMask 217) (s30329,get4 s30329 0) p30329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h38 h64 h78 h84 h87 h88 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30329 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z5081 u78 78) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2101 u102 102),Z6044,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2916,(R (R Z7171 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z195 1),Z4448,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,Z5242,Z1318,Z1318⟩,⟨Z2294,Z6420,Z2294,Z2294⟩,⟨Z3102,(R Z7327 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z460,(R Z4790 u84 84),Z460,Z460⟩,⟨(R u93 Z1514 93),(R Z5415 u84 84),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2512 113),(R Z6776 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z7456,Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4943 u84 84),Z696,Z696⟩,⟨Z1833,(R (R Z5789 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6940,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3773,(R (R Z7732 u64 64) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R Z5124 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2204,(R Z6108 u16 16),Z2204,Z2204⟩,⟨Z2972,Z7192,Z2972,Z2972⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4640 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1343,(R (R Z5291 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z6560,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7357 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z509,Z4833,Z509,Z509⟩,⟨(R u93 Z1554 93),(R (R Z5483 u38 38) u102 102),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2549 113),Z6808,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3512,(R (R Z7500 u64 64) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z810,Z4982,Z810,Z810⟩,⟨Z1884,(R (R Z5823 u38 38) u102 102),Z1884,Z1884⟩,⟨Z2769,Z6995,Z2769,Z2769⟩,⟨Z3854,(R (R Z7781 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4237,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1162 23),(R Z5184 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2230 107),(R Z6240 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2994,(R (R Z7256 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z349 u87 87),(R Z4733 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1381 27),(R (R (R Z5319 u38 38) u84 84) u102 102),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2356 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3210 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4891,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 Z1654 96),Z5505,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2603 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,(R (R Z7556 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z883,(R (R Z5031 u38 38) u102 102),Z883,Z883⟩,⟨Z2038,Z5848,Z2038,Z2038⟩,⟨(R u23 Z2807 23),Z7027,(R u23 Z2807 23),(R u23 Z2807 23)⟩,⟨Z3881,(R (R Z7841 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z159,(R Z4296 u84 84),Z159,Z159⟩,⟨(R Z1279 u29 29),(R Z5206 u84 84),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2247 43),Z6316,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3061,(R Z7300 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u88 Z389 88),(R Z4761 u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1439 u32 32),(R (R (R Z5392 u38 38) u84 84) u102 102),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6721,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7410 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z616,(R Z4916 u78 78),Z616,Z616⟩,⟨Z1755,(R (R Z5631 u38 38) u102 102),Z1755,Z1755⟩,⟨Z2648,(R Z6917 u16 16),Z2648,Z2648⟩,⟨Z3713,Z7608,Z3713,Z3713⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5053,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2069,Z5960,Z2069,Z2069⟩,⟨Z2852,(R (R Z7081 u64 64) u128 128),Z2852,Z2852⟩,(R (R Z4018 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R (R Z5086 u78 78) u84 84),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6062,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7175 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4466,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨(R u45 Z2306 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3111 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z477,(R Z4795 u84 84),Z477,Z477⟩,⟨(R u93 Z1518 93),Z5437,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2516 113),Z6783,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩,⟨⟨(R Z747 u16 16),(R Z4949 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1849,(R (R Z5793 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z6949,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3813,(R (R Z7747 u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4189 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R Z5161 u78 78),Z1131,Z1131⟩,⟨(R u43 Z2213 43),Z6132,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,Z7205,Z2978,Z2978⟩⟩,⟨⟨(R u23 Z308 23),Z4680,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1350,Z5300,Z1350,Z1350⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z7363 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4868 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1563,(R (R Z5487 u38 38) u102 102),Z1563,Z1563⟩,⟨(R u113 Z2553 113),Z6844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7523,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z820 96),Z4987,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1888,(R (R Z5827 u38 38) u102 102),Z1888,Z1888⟩,⟨(R Z2781 u102 102),Z7001,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3861,(R (R Z7790 u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4245,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1166 23),(R Z5188 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2235 107),(R Z6258 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2998,(R (R Z7264 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z353,Z4738,Z353,Z353⟩,⟨(R u27 Z1385 27),(R Z5345 u84 84),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6688 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7390 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z593,Z4897,Z593,Z593⟩,⟨(R u96 (R u88 Z1662 88) 96),(R (R Z5617 u38 38) u102 102),(R u96 (R u88 Z1662 88) 96),(R u96 (R u88 Z1662 88) 96)⟩,⟨(R u113 Z2613 113),Z6888,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3652,(R (R Z7565 u64 64) u128 128),Z3652,Z3652⟩⟩,⟨⟨Z926,(R (R Z5035 u38 38) u102 102),Z926,Z926⟩,⟨Z2047,Z5858,Z2047,Z2047⟩,⟨Z2821,(R (R Z7036 u64 64) u128 128),Z2821,Z2821⟩,⟨Z3885,(R (R Z7850 u64 64) u128 128),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z165,(R Z4308 u84 84),Z165,Z165⟩,⟨(R Z1304 u91 91),(R (R Z5214 u38 38) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2251 43),Z6340,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3075 u64 64),(R Z7305 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4766 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u96 Z1458 96),(R (R (R Z5396 u38 38) u84 84) u102 102),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2482 u128 128),Z6746,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3375,Z7419,Z3375,Z3375⟩⟩,⟨⟨(R u45 Z625 45),(R Z4920 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1778 u102 102),Z5638,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2662,(R Z6922 u16 16),Z2662,Z2662⟩,⟨Z3722,(R (R Z7626 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨Z997,(R (R Z5057 u78 78) u84 84),Z997,Z997⟩,⟨Z2082,Z5986,Z2082,Z2082⟩,⟨(R (R Z2866 u24 24) u64 64),Z7089,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4128 u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1105,Z1105⟩,⟨Z2175,Z6074,Z2175,Z2175⟩,⟨Z2958,(R Z7180 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z237 65),Z4608,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1326,Z5283,Z1326,Z1326⟩,⟨(R u45 Z2310 45),Z6514,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3134 109),(R Z7348 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z489,(R (R Z4805 u38 38) u102 102),Z489,Z489⟩,⟨Z1538,Z5442,Z1538,Z1538⟩,⟨(R u113 Z2521 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R (R Z7478 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z752,Z4957,Z752,Z752⟩,⟨Z1858,Z5812,Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z6962,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3827,(R (R Z7762 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u43 Z2222 43),(R (R Z6168 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,Z7218,Z2986,Z2986⟩⟩,⟨⟨Z328,Z4696,Z328,Z328⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z6594,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3184 u64 64),(R Z7368 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4877 u38 38) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1591 27),Z5496,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2557 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3579,(R (R Z7530 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z5021 u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1939 u102 102),(R (R Z5831 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2785 u102 102),Z7005,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3866,(R (R Z7802 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4249,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z5192 u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u107 Z2239 107),(R Z6278 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7291 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4748,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1416 27),(R Z5350 u84 84),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3260 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z605,Z4901,Z605,Z605⟩,⟨(R (R u96 Z1674 96) u128 128),Z5623,(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨Z2626,Z6897,Z2626,Z2626⟩,⟨Z3683,Z7593,Z3683,Z3683⟩⟩,⟨⟨(R Z932 u84 84),Z5044,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2055,Z5866,Z2055,Z2055⟩,⟨(R Z2835 u87 87),(R Z7059 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3982⟩⟩,⟨⟨⟨Z178,Z4346,Z178,Z178⟩,⟨Z1310,Z5218,Z1310,Z1310⟩,⟨(R u107 Z2271 107),Z6364,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3080,(R Z7314 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z414 1),Z4771,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1500 93),(R Z5404 u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2486 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3399,Z7442,Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4928,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1782 u102 102),Z5644,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2675,(R Z6926 u16 16),Z2675,Z2675⟩,⟨Z3759,(R (R Z7632 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨Z1004,(R Z5068 u78 78),Z1004,Z1004⟩,⟨Z2092,Z6012,Z2092,Z2092⟩,⟨(R u88 Z2873 88),(R (R Z7136 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R Z5101 u78 78),Z1115,Z1115⟩,⟨Z2200,Z6092,Z2200,Z2200⟩,⟨Z2965,(R Z7185 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4626 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1337,(R (R Z5287 u38 38) u102 102),Z1337,Z1337⟩,⟨(R u109 Z2314 109),Z6550,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R Z7353 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z505,Z4810,Z505,Z505⟩,⟨(R u96 (R u93 Z1547 93) 96),Z5478,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,(R (R Z7485 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z775,Z4962,Z775,Z775⟩,⟨Z1875,(R (R Z5819 u38 38) u102 102),Z1875,Z1875⟩,⟨Z2749,(R (R Z6970 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3831,Z7769,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1146,Z1146⟩,⟨(R u107 Z2226 107),Z6218,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2990,(R (R Z7247 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z341,Z4712,Z341,Z341⟩,⟨(R u27 Z1361 27),Z5309,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2333 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),(R Z7378 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4881 u38 38) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u96 Z1608 96),Z5501,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2579 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,Z7540,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5027,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2020,(R (R Z5835 u38 38) u102 102),Z2020,Z2020⟩,⟨(R u23 Z2796 23),(R (R Z7015 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,⟨Z3875,(R (R Z7816 u64 64) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4262 u84 84),Z141,Z141⟩,⟨(R u96 (R u88 Z1242 88) 96),(R Z5201 u84 84),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u43 Z2243 43),Z6296,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R Z7296 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4752 u78 78) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u27 Z1423 27),(R Z5387 u84 84),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨Z2435,Z6713,Z2435,Z2435⟩,⟨Z3321,Z7403,Z3321,Z3321⟩⟩,⟨⟨Z612,(R (R Z4905 u78 78) u84 84),Z612,Z612⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5627 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2639,Z6907,Z2639,Z2639⟩,⟨Z3691,Z7599,Z3691,Z3691⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5049,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2059,Z5870,Z2059,Z2059⟩,⟨(R Z2839 u87 87),Z7068,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3992⟩⟩,⟨⟨⟨Z189,Z4366,Z189,Z189⟩,⟨Z1314,Z5238,Z1314,Z1314⟩,⟨(R u107 Z2275 107),Z6386,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3094,(R Z7321 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),Z4781,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1507 93),(R Z5411 u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2508 113),(R Z6770 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,Z7451,Z3433,Z3433⟩⟩,⟨⟨(R Z692 u16 16),Z4934,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1818 107),Z5648,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2679 u84 84),(R Z6930 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3763,Z7703,Z3763,Z3763⟩⟩,⟨⟨(R Z1014 u24 24),(R Z5072 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2096 u102 102),Z6032,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u88 Z2882 88),(R (R Z7151 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),(R (R Z5083 u78 78) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6046,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1319,Z5243,Z1319,Z1319⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3103 u128 128),(R Z7328 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z471,(R (R (R Z4791 u38 38) u84 84) u102 102),Z471,Z471⟩,⟨(R u93 Z1515 93),(R Z5416 u84 84),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2513 113),(R Z6777 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7457,Z3452,Z3452⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z4944 u38 38) u84 84) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1837,(R (R Z5790 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2712 113),Z6941,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3774,Z7736,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4180 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R Z5125 u78 78),Z1126,Z1126⟩,⟨Z2205,Z6112,Z2205,Z2205⟩,⟨Z2973,Z7193,Z2973,Z2973⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4644 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1344,Z5295,Z1344,Z1344⟩,⟨(R u109 Z2320 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7358 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z510 u78 78),Z4835,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1556 96),(R (R Z5484 u38 38) u102 102),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2550 113),Z6809,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩,⟨⟨(R u96 Z811 96),(R (R Z4983 u38 38) u102 102),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1885,(R (R Z5824 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2771,Z6997,Z2771,Z2771⟩,⟨Z3858,Z7783,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1163 23),(R Z5185 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2232 107),(R Z6244 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2995,Z7257,Z2995,Z2995⟩⟩,⟨⟨(R Z350 u87 87),Z4734,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1382 27),(R Z5324 u84 84),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2358 109),Z6676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R Z7383 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z588 u16 16),Z4894,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u88 Z1656 88) 96),Z5506,(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,⟨(R u113 Z2604 113),(R Z6885 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z7557,Z3639,Z3639⟩⟩,⟨⟨Z894,(R (R Z5032 u38 38) u102 102),Z894,Z894⟩,⟨Z2043,Z5852,Z2043,Z2043⟩,⟨Z2815,(R (R Z7030 u64 64) u128 128),Z2815,Z2815⟩,⟨Z3882,(R (R Z7845 u64 64) u128 128),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z160,(R Z4300 u84 84),Z160,Z160⟩,⟨(R u93 Z1286 93),(R Z5207 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2248 43),Z6332,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,(R Z7301 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u88 Z391 88),(R Z4763 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1451 96),(R (R (R Z5393 u38 38) u84 84) u102 102),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6722,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,Z7414,Z3339,Z3339⟩⟩,⟨⟨Z617,(R Z4917 u78 78),Z617,Z617⟩,⟨(R Z1756 u38 38),Z5633,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2651,(R Z6918 u16 16),Z2651,Z2651⟩,⟨Z3715,(R (R Z7611 u64 64) u128 128),Z3715,Z3715⟩⟩,⟨⟨Z991,Z5054,Z991,Z991⟩,⟨(R Z2072 u38 38),(R Z5968 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R Z2861 u64 64),Z7082,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z4020 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R (R Z5087 u78 78) u84 84),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6064,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7177 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z231 65),Z4468,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1323,(R (R Z5277 u38 38) u102 102),Z1323,Z1323⟩,⟨(R u45 Z2307 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3113 45),(R Z7343 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z478,(R Z4796 u84 84),Z478,Z478⟩,⟨Z1519,Z5438,Z1519,Z1519⟩,⟨(R u113 Z2517 113),Z6784,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R (R Z7467 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R Z748 u16 16),(R Z4950 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1850,(R (R Z5794 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6951,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3817,Z7750,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4190 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R Z5162 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u43 Z2214 43),Z6140,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2983,Z7207,Z2983,Z2983⟩⟩,⟨⟨Z309,Z4684,Z309,Z309⟩,⟨Z1351,Z5301,Z1351,Z1351⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R Z7364 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4873,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1572,Z5488,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,Z7526,Z3575,Z3575⟩⟩,⟨⟨Z821,Z4988,Z821,Z821⟩,⟨Z1889,(R (R Z5828 u38 38) u102 102),Z1889,Z1889⟩,⟨Z2782,Z7002,Z2782,Z2782⟩,⟨Z3862,(R (R Z7793 u64 64) u128 128),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4246,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1167 23),(R Z5189 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2236 107),(R Z6260 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R (R Z7277 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z354,(R (R Z4743 u38 38) u102 102),Z354,Z354⟩,⟨(R u27 Z1386 27),(R Z5347 u84 84),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6692,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z596,Z4898,Z596,Z596⟩,⟨(R u96 Z1663 96),Z5618,(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u113 Z2614 113),Z6891,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3653,(R (R Z7566 u64 64) u128 128),Z3653,Z3653⟩⟩,⟨⟨Z927,Z5038,Z927,Z927⟩,⟨Z2048,Z5863,Z2048,Z2048⟩,⟨Z2827,(R (R Z7052 u64 64) u128 128),Z2827,Z2827⟩,⟨Z3886,(R (R Z7851 u64 64) u128 128),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z172,(R Z4310 u84 84),Z172,Z172⟩,⟨Z1307,Z5215,Z1307,Z1307⟩,⟨(R u43 Z2252 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3076,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u88 Z396 88),(R Z4767 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1463 u84 84) u91 91),(R Z5399 u84 84),(R (R Z1463 u84 84) u91 91),(R (R Z1463 u84 84) u91 91)⟩,⟨Z2483,(R (R Z6747 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3392,(R (R Z7422 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u45 Z627 45),(R Z4921 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1779 u102 102),Z5639,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2665,(R Z6923 u16 16),Z2665,Z2665⟩,⟨Z3733,Z7628,Z3733,Z3733⟩⟩,⟨⟨Z998,(R Z5058 u78 78),Z998,Z998⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨Z2867,(R (R Z7094 u64 64) u128 128),Z2867,Z2867⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R Z5095 u78 78),Z1112,Z1112⟩,⟨Z2176,Z6084,Z2176,Z2176⟩,⟨Z2959,(R Z7181 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨(R u45 Z2311 45),Z6518,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3137 109),(R Z7349 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z499,Z4807,Z499,Z499⟩,⟨Z1539,(R (R Z5473 u38 38) u102 102),Z1539,Z1539⟩,⟨Z2522,Z6796,Z2522,Z2522⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩,⟨⟨Z772,(R (R Z4958 u38 38) u102 102),Z772,Z772⟩,⟨Z1862,Z5814,Z1862,Z1862⟩,⟨Z2731,Z6963,Z2731,Z2731⟩,⟨Z3828,Z7764,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u43 Z2223 43),Z6178,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2987,(R (R Z7226 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z330,Z4700,Z330,Z330⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2329,(R (R Z6598 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3189,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4878 u38 38) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u23 Z1592 23),Z5497,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2558 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,Z7531,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2006,(R (R Z5832 u38 38) u102 102),Z2006,Z2006⟩,⟨(R Z2786 u102 102),Z7007,(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3868,(R (R Z7807 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5195 u84 84),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u107 Z2240 107),(R Z6284 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4749,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1417 27),(R Z5351 u84 84),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z606,Z4902,Z606,Z606⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5624,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,Z6899,Z2628,Z2628⟩,⟨Z3684,(R (R Z7596 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R Z933 u84 84),Z5045,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2056,Z5867,Z2056,Z2056⟩,⟨(R Z2836 u87 87),(R Z7062 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3984⟩⟩,⟨⟨⟨Z180,Z4348,Z180,Z180⟩,⟨Z1311,Z5219,Z1311,Z1311⟩,⟨(R u107 Z2272 107),Z6366,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3082,(R Z7315 u16 16),Z3082,Z3082⟩⟩,⟨⟨Z429,(R (R Z4776 u38 38) u102 102),Z429,Z429⟩,⟨(R u93 Z1501 93),(R Z5408 u84 84),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u49 Z2505 49),(R Z6764 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3401,(R (R Z7443 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4929 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1789 43),Z5645,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2676 u84 84),(R Z6927 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3760,Z7688,Z3760,Z3760⟩⟩,⟨⟨Z1005,(R Z5069 u78 78),Z1005,Z1005⟩,⟨Z2093,Z6016,Z2093,Z2093⟩,⟨(R u88 Z2876 88),Z7141,(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z5119 u38 38) u78 78) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2201,Z6094,Z2201,Z2201⟩,⟨Z2968,(R Z7186 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4628 u38 38) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1338,(R (R Z5288 u38 38) u102 102),Z1338,Z1338⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),(R Z7354 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4811,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z5480,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u49 Z2528 49),Z6802,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R (R Z7487 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z776,Z4963,Z776,Z776⟩,⟨Z1876,(R (R Z5820 u38 38) u102 102),Z1876,Z1876⟩,⟨(R Z2757 u38 38),(R (R Z6991 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3833,Z7772,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4224 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1159 23),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2227 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2991,Z7248,Z2991,Z2991⟩⟩,⟨⟨Z344,Z4720,Z344,Z344⟩,⟨(R u27 Z1362 27),Z5310,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2335 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R Z7379 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z565,(R (R Z4882 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1614 93),Z5502,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2587 49),Z6875,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,Z7543,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5028,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2021,(R (R Z5836 u38 38) u102 102),Z2021,Z2021⟩,⟨(R u23 Z2797 23),(R (R Z7021 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,⟨Z3876,(R (R Z7817 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z146,(R Z4280 u84 84),Z146,Z146⟩,⟨(R u96 (R u88 Z1247 88) 96),(R Z5203 u84 84),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R u43 Z2244 43),Z6298,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R Z7297 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4753 u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1428,(R Z5388 u84 84),Z1428,Z1428⟩,⟨(R Z2456 u64 64),(R Z6715 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3324,Z7405,Z3324,Z3324⟩⟩,⟨⟨Z613,(R Z4906 u78 78),Z613,Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5628 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3707,Z7601,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z5050,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2066,Z5871,Z2066,Z2066⟩,⟨Z2840,Z7073,Z2840,Z2840⟩,Z3998⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4368,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1315,(R (R Z5239 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u107 Z2276 107),Z6392,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3099 u128 128),(R Z7322 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4782,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1509 93),(R Z5412 u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2509 113),(R Z6773 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,(R (R Z7452 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),Z4935,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),Z5649,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2680 u84 84),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3764,(R (R Z7704 u64 64) u128 128),Z3764,Z3764⟩⟩,⟨⟨Z1042,(R (R Z5075 u78 78) u84 84),Z1042,Z1042⟩,⟨(R Z2097 u102 102),Z6034,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u88 Z2885 88),Z7159,(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4107,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z5084 u78 78) u84 84),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6048,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7173 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4460,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,Z5244,Z1320,Z1320⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3104 u128 128),(R Z7329 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z472,(R Z4792 u84 84),Z472,Z472⟩,⟨(R u93 Z1516 93),(R Z5417 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z7459,Z3454,Z3454⟩⟩,⟨⟨Z724,(R Z4947 u84 84),Z724,Z724⟩,⟨Z1840,(R (R Z5791 u38 38) u102 102),Z1840,Z1840⟩,⟨(R u113 Z2713 113),Z6942,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,Z7739,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5126 u78 78),Z1127,Z1127⟩,⟨Z2206,Z6116,Z2206,Z2206⟩,⟨Z2975,Z7200,Z2975,Z2975⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4648 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨(R u109 Z2321 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3165,(R Z7360 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R Z511 u78 78),Z4836,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 Z1558 96),(R (R Z5485 u38 38) u102 102),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2551 113),Z6839,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,(R (R Z7521 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z812,Z4985,Z812,Z812⟩,⟨Z1886,(R (R Z5825 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2775,Z6998,Z2775,Z2775⟩,⟨Z3859,(R (R Z7786 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4242,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1164 23),(R Z5186 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2233 107),(R Z6252 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2996,Z7261,Z2996,Z2996⟩⟩,⟨⟨(R Z351 u87 87),(R Z4735 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1383 27),(R Z5343 u84 84),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2361 109),Z6680,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4895,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1657 96),Z5507,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2605 113),Z6886,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,Z7558,Z3641,Z3641⟩⟩,⟨⟨Z906,(R (R Z5033 u38 38) u102 102),Z906,Z906⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨Z2816,(R (R Z7033 u64 64) u128 128),Z2816,Z2816⟩,⟨Z3883,(R (R Z7847 u64 64) u128 128),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z161,(R Z4304 u84 84),Z161,Z161⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2249 43),Z6334,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3073 u64 64),(R Z7302 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z392,(R Z4764 u78 78),Z392,Z392⟩,⟨(R u96 Z1452 96),(R (R (R Z5394 u38 38) u84 84) u102 102),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2476,(R (R Z6730 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3351,Z7415,Z3351,Z3351⟩⟩,⟨⟨Z618,(R Z4918 u78 78),Z618,Z618⟩,⟨Z1771,Z5634,Z1771,Z1771⟩,⟨Z2652,(R Z6919 u16 16),Z2652,Z2652⟩,⟨Z3716,(R (R Z7617 u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨Z992,Z5055,Z992,Z992⟩,⟨Z2080,Z5972,Z2080,Z2080⟩,⟨(R (R Z2864 u24 24) u64 64),Z7086,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4124 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5089 u78 78),Z1103,Z1103⟩,⟨Z2155,Z6066,Z2155,Z2155⟩,⟨Z2946,(R Z7178 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4592 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1324,Z5281,Z1324,Z1324⟩,⟨(R u45 Z2308 45),Z6498,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3117 45),(R Z7344 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z483,(R Z4797 u84 84),Z483,Z483⟩,⟨Z1536,Z5439,Z1536,Z1536⟩,⟨(R u113 Z2518 113),Z6788,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7474,Z3462,Z3462⟩⟩,⟨⟨(R Z749 u16 16),(R Z4951 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R (R Z5795 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6954,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3823,(R (R Z7753 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4191 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R Z5163 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u43 Z2217 43),Z6152,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2984,Z7210,Z2984,Z2984⟩⟩,⟨⟨(R u23 Z310 23),Z4688,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1353,Z5303,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R Z7366 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4875,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5493,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2555 113),Z6851,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3577,Z7527,Z3577,Z3577⟩⟩,⟨⟨(R u96 Z822 96),Z4989,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u109 Z1930 109),(R (R Z5829 u38 38) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u102 102),Z7003,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3863,(R (R Z7795 u64 64) u128 128),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4247,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1168 23),(R Z5190 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2237 107),(R Z6264 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),(R (R Z7282 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z360,Z4746,Z360,Z360⟩,⟨Z1413,(R Z5348 u84 84),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6694,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R Z7393 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z602,Z4899,Z602,Z602⟩,⟨(R u96 (R u88 Z1665 88) 96),Z5621,(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u113 Z2616 113),Z6892,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3654,(R (R Z7587 u64 64) u128 128),Z3654,Z3654⟩⟩,⟨⟨(R Z930 u84 84),Z5041,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2049,Z5864,Z2049,Z2049⟩,⟨Z2830,(R Z7054 u16 16),Z2830,Z2830⟩,⟨Z3976,(R (R Z7852 u64 64) u128 128),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z174,Z4334,Z174,Z174⟩,⟨Z1308,Z5216,Z1308,Z1308⟩,⟨(R u107 Z2269 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3077 u64 64),(R Z7307 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4768 u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1494 93),(R Z5401 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u128 128),(R Z6748 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3393,Z7434,Z3393,Z3393⟩⟩,⟨⟨(R u109 Z657 109),Z4922,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1780 u102 102),Z5641,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2668,(R Z6924 u16 16),Z2668,Z2668⟩,⟨Z3756,(R (R Z7629 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨Z999,(R Z5060 u78 78),Z999,Z999⟩,⟨Z2084,Z5992,Z2084,Z2084⟩,⟨(R u88 Z2870 88),Z7101,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4132 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5098 u78 78),Z1113,Z1113⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨Z2962,(R Z7183 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z247,Z4620,Z247,Z247⟩,⟨Z1335,(R (R Z5285 u38 38) u102 102),Z1335,Z1335⟩,⟨(R u45 Z2312 45),Z6534,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3139 109),(R Z7351 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z500,Z4808,Z500,Z500⟩,⟨(R (R Z1540 u29 29) u32 32),Z5475,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u49 Z2523 49),Z6797,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7480,Z3467,Z3467⟩⟩,⟨⟨Z773,Z4960,Z773,Z773⟩,⟨Z1867,(R (R Z5817 u38 38) u102 102),Z1867,Z1867⟩,⟨Z2734,Z6965,Z2734,Z2734⟩,⟨Z3829,(R (R Z7765 u64 64) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R (R Z5168 u38 38) u78 78) u102 102),Z1138,Z1138⟩,⟨(R u43 Z2224 43),Z6194,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,Z7238,Z2988,Z2988⟩⟩,⟨⟨Z331,Z4704,Z331,Z331⟩,⟨Z1358,Z5307,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3201,(R Z7374 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4879 u38 38) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z5498,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u49 Z2576 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3602,Z7534,Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5025,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2017,(R (R Z5833 u38 38) u102 102),Z2017,Z2017⟩,⟨Z2787,(R (R Z7008 u64 64) u128 128),Z2787,Z2787⟩,⟨Z3873,(R (R Z7811 u64 64) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4251,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5199 u84 84),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2241 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R Z7293 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4750,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 Z1421 27),(R (R (R Z5382 u38 38) u84 84) u102 102),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3262 u128 128),Z7401,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z608,Z4903,Z608,Z608⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5625 u38 38) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2633,(R (R Z6900 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3686,Z7597,Z3686,Z3686⟩⟩,⟨⟨Z934,Z5047,Z934,Z934⟩,⟨Z2057,Z5868,Z2057,Z2057⟩,⟨(R Z2837 u87 87),(R Z7065 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z185,Z4357,Z185,Z185⟩,⟨Z1312,Z5220,Z1312,Z1312⟩,⟨(R u107 Z2273 107),Z6372,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3092,(R Z7317 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),(R Z5409 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2506 113),(R Z6766 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,Z7444,Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4932,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1807,Z5646,Z1807,Z1807⟩,⟨(R Z2677 u84 84),(R Z6928 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3761,Z7695,Z3761,Z3761⟩⟩,⟨⟨Z1009,(R Z5070 u78 78),Z1009,Z1009⟩,⟨Z2094,Z6020,Z2094,Z2094⟩,⟨Z2878,(R (R Z7144 u64 64) u128 128),Z2878,Z2878⟩,(R Z4060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R Z5122 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2202,(R (R Z6098 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2970,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4632 u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1341,(R (R Z5289 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6554,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7355 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4812,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1550 93),(R (R Z5481 u38 38) u102 102),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2529 49),Z6803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R (R Z7488 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z808,Z4964,Z808,Z808⟩,⟨Z1879,(R (R Z5821 u38 38) u102 102),Z1879,Z1879⟩,⟨(R Z2759 u38 38),Z6992,(R Z2759 u38 38),(R Z2759 u38 38)⟩,⟨Z3847,Z7774,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1160 23),(R Z5173 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2228 107),(R Z6234 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2992,Z7253,Z2992,Z2992⟩⟩,⟨⟨(R Z347 u87 87),Z4724,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1365 27),Z5311,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2336 45),Z6638,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R Z7380 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z579,Z4886,Z579,Z579⟩,⟨(R u96 Z1652 96),Z5503,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2591 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,(R (R Z7545 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5029 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2022,(R (R Z5837 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2801,Z7023,Z2801,Z2801⟩,⟨Z3878,(R (R Z7829 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4284 u38 38) u84 84) u102 102),Z152,Z152⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),(R Z5204 u84 84),(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨(R u43 Z2245 43),Z6312,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3047 u91 91),(R Z7298 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z386,(R Z4755 u78 78),Z386,Z386⟩,⟨Z1429,(R Z5389 u84 84),Z1429,Z1429⟩,⟨(R Z2457 u16 16),Z6716,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,Z7406,Z3327,Z3327⟩⟩,⟨⟨Z614,(R Z4908 u78 78),Z614,Z614⟩,⟨Z1731,(R (R Z5629 u38 38) u102 102),Z1731,Z1731⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,⟨Z3708,Z7603,Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5051,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z2067,Z5872,Z2067,Z2067⟩,⟨Z2841,Z7074,Z2841,Z2841⟩,Z4016⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4436,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1316,Z5240,Z1316,Z1316⟩,⟨(R u107 Z2277 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3100 u128 128),(R Z7323 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨(R u93 Z1510 93),(R Z5413 u84 84),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2510 113),(R Z6774 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,Z7453,Z3437,Z3437⟩⟩,⟨⟨(R Z694 u16 16),Z4936,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1827 107),Z5650,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),Z6933,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3765,(R (R Z7711 u64 64) u128 128),Z3765,Z3765⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5079 u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2098 u102 102),(R Z6038 u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2887 u128 128),Z7160,(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R (R Z5085 u78 78) u84 84),Z1100,Z1100⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6058,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7174 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4464,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3108 45),(R Z7330 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z475,(R Z4794 u84 84),Z475,Z475⟩,⟨(R u93 Z1517 93),(R (R Z5435 u38 38) u102 102),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2515 113),Z6779,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R (R Z7460 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z746 u16 16),(R Z4948 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1841,(R (R Z5792 u38 38) u102 102),Z1841,Z1841⟩,⟨(R u113 Z2714 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3794,(R (R Z7740 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4188 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1128,Z1128⟩,⟨(R u43 Z2212 43),Z6120,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2976,(R (R Z7201 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨Z1348,Z5297,Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z6574,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z512,Z4837,Z512,Z512⟩,⟨(R u96 Z1560 96),(R (R Z5486 u38 38) u102 102),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,Z7522,Z3559,Z3559⟩⟩,⟨⟨(R u96 Z813 96),Z4986,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1887,(R (R Z5826 u38 38) u102 102),Z1887,Z1887⟩,⟨Z2778,(R (R Z7000 u64 64) u128 128),Z2778,Z2778⟩,⟨Z3860,Z7787,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4244,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1165 23),(R Z5187 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2234 107),(R Z6256 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2997,Z7263,Z2997,Z2997⟩⟩,⟨⟨(R Z352 u87 87),Z4736,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1384 27),(R (R (R Z5344 u38 38) u84 84) u102 102),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6686 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3234 u64 64),(R Z7389 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4896,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 (R u88 Z1659 88) 96),Z5508,(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨(R u113 Z2612 113),Z6887,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,(R (R Z7563 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z908,(R (R Z5034 u38 38) u102 102),Z908,Z908⟩,⟨Z2046,Z5857,Z2046,Z2046⟩,⟨Z2818,(R (R Z7035 u64 64) u128 128),Z2818,Z2818⟩,⟨Z3884,(R (R Z7848 u64 64) u128 128),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z164,(R Z4307 u84 84),Z164,Z164⟩,⟨(R u93 Z1299 93),Z5213,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2250 43),Z6336,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),(R Z7303 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4765 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1455,(R (R (R Z5395 u38 38) u84 84) u102 102),Z1455,Z1455⟩,⟨Z2479,Z6744,Z2479,Z2479⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩,⟨⟨(R u45 Z622 45),(R Z4919 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1772,Z5636,Z1772,Z1772⟩,⟨Z2659,(R Z6921 u16 16),Z2659,Z2659⟩,⟨Z3719,Z7623,Z3719,Z3719⟩⟩,⟨⟨Z993,Z5056,Z993,Z993⟩,⟨Z2081,Z5980,Z2081,Z2081⟩,⟨(R (R Z2865 u24 24) u64 64),Z7087,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4126 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5093 u78 78),Z1104,Z1104⟩,⟨Z2169,Z6068,Z2169,Z2169⟩,⟨Z2952,(R Z7179 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z233 65),Z4600,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1325,Z5282,Z1325,Z1325⟩,⟨(R u45 Z2309 45),Z6506,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3119 45),(R Z7345 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z488,(R Z4798 u84 84),Z488,Z488⟩,⟨Z1537,Z5440,Z1537,Z1537⟩,⟨(R u113 Z2520 113),Z6790,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,Z7475,Z3463,Z3463⟩⟩,⟨⟨Z750,Z4953,Z750,Z750⟩,⟨Z1856,Z5801,Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3826,(R (R Z7758 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4192 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u43 Z2221 43),Z6160,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2985,(R (R Z7214 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u23 Z320 23),Z4692,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1354,Z5304,Z1354,Z1354⟩,⟨(R u109 Z2327 109),Z6592,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3182 u64 64),(R Z7367 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4876 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5494,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2556 113),Z6854,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7529,Z3578,Z3578⟩⟩,⟨⟨(R u96 Z823 96),Z4990,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u109 Z1931 109),(R (R Z5830 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2784 u102 102),Z7004,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3864,(R (R Z7796 u64 64) u128 128),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4248,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5191 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u107 Z2238 107),(R Z6276 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7289 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z366,Z4747,Z366,Z366⟩,⟨(R u27 Z1415 27),(R Z5349 u84 84),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z603,Z4900,Z603,Z603⟩,⟨(R u96 (R u88 Z1668 88) 96),Z5622,(R u96 (R u88 Z1668 88) 96),(R u96 (R u88 Z1668 88) 96)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3680,Z7588,Z3680,Z3680⟩⟩,⟨⟨(R Z931 u84 84),Z5043,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2054,Z5865,Z2054,Z2054⟩,⟨Z2834,(R Z7055 u16 16),Z2834,Z2834⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4340 u38 38) u102 102),Z176,Z176⟩,⟨Z1309,Z5217,Z1309,Z1309⟩,⟨(R u107 Z2270 107),Z6352,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3078 u64 64),(R Z7310 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u88 Z399 88),Z4769,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1497 93),(R Z5403 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2485 u128 128),Z6755,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3395,Z7435,Z3395,Z3395⟩⟩,⟨⟨(R u109 Z659 109),Z4924,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,Z5643,Z1781,Z1781⟩,⟨Z2671,(R Z6925 u16 16),Z2671,Z2671⟩,⟨Z3758,(R (R Z7631 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨Z1003,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1003,Z1003⟩,⟨Z2085,Z5994,Z2085,Z2085⟩,⟨Z2872,Z7129,Z2872,Z2872⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4156 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5099 u78 78),Z1114,Z1114⟩,⟨Z2178,Z6088,Z2178,Z2178⟩,⟨Z2963,(R Z7184 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z261,(R (R Z4624 u38 38) u102 102),Z261,Z261⟩,⟨Z1336,(R (R Z5286 u38 38) u102 102),Z1336,Z1336⟩,⟨(R u109 Z2313 109),Z6542,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z501,Z4809,Z501,Z501⟩,⟨(R u96 (R u93 Z1546 93) 96),Z5477,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z774,Z4961,Z774,Z774⟩,⟨Z1873,(R (R Z5818 u38 38) u102 102),Z1873,Z1873⟩,⟨Z2736,Z6967,Z2736,Z2736⟩,⟨Z3830,(R (R Z7768 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1140,Z1140⟩,⟨(R u43 Z2225 43),Z6198,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,Z7246,Z2989,Z2989⟩⟩,⟨⟨Z335,Z4708,Z335,Z335⟩,⟨Z1359,Z5308,Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z6620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3202,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4880 u38 38) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z5500,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u49 Z2578 49),Z6869,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,(R (R Z7538 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5026,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2018,(R (R Z5834 u38 38) u102 102),Z2018,Z2018⟩,⟨Z2795,Z7012,Z2795,Z2795⟩,⟨Z3874,(R (R Z7814 u64 64) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R (R Z5200 u38 38) u84 84) u102 102),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z2242,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R Z7294 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4751 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u27 Z1422 27),(R Z5385 u84 84),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,Z7402,Z3263,Z3263⟩⟩,⟨⟨Z609,(R Z4904 u78 78),Z609,Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5626 u38 38) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2634,(R Z6901 u16 16),Z2634,Z2634⟩,⟨Z3688,Z7598,Z3688,Z3688⟩⟩,⟨⟨Z936,Z5048,Z936,Z936⟩,⟨Z2058,Z5869,Z2058,Z2058⟩,⟨(R Z2838 u87 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3990⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4359,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1313,Z5221,Z1313,Z1313⟩,⟨(R u107 Z2274 107),Z6384,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4780,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1506 93),(R Z5410 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2507 113),(R Z6769 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,Z7448,Z3432,Z3432⟩⟩,⟨⟨Z688,Z4933,Z688,Z688⟩,⟨(R u107 Z1815 107),Z5647,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2678 u84 84),(R Z6929 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3762,(R (R Z7696 u64 64) u128 128),Z3762,Z3762⟩⟩,⟨⟨(R Z1011 u24 24),(R Z5071 u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2095,(R (R Z6028 u64 64) u128 128),Z2095,Z2095⟩,⟨(R u88 Z2879 88),Z7149,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4172 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R Z5123 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2203,(R (R Z6100 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2971,Z7191,Z2971,Z2971⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4636 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1342,(R (R Z5290 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6556,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7356 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4830 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1552 93),(R (R Z5482 u38 38) u102 102),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2530 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3510,Z7496,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z809 96),Z4965,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1882,(R (R Z5822 u38 38) u102 102),Z1882,Z1882⟩,⟨Z2762,Z6994,Z2762,Z2762⟩,⟨Z3848,(R (R Z7775 u64 64) u128 128),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1161 23),(R Z5183 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2229 107),(R Z6236 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2993,Z7255,Z2993,Z2993⟩⟩,⟨⟨Z348,Z4732,Z348,Z348⟩,⟨(R u27 Z1371 27),Z5312,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2339 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),(R Z7381 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4887,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z5504,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u113 Z2602 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z7552,Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5030 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨Z2804,(R (R Z7026 u64 64) u128 128),Z2804,Z2804⟩,⟨Z3880,(R (R Z7831 u64 64) u128 128),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,(R Z4292 u84 84),Z158,Z158⟩,⟨Z1254,(R Z5205 u84 84),Z1254,Z1254⟩,⟨(R u43 Z2246 43),Z6314,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3052,(R Z7299 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u88 Z387 88),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1433,(R (R (R Z5391 u38 38) u84 84) u102 102),Z1433,Z1433⟩,⟨(R (R Z2458 u16 16) u64 64),Z6717,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,Z7408,Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R (R Z4913 u38 38) u78 78) u102 102),Z615,Z615⟩,⟨(R Z1754 u38 38),(R (R Z5630 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,(R (R Z6916 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3710,(R (R Z7604 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5052,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2068,Z5956,Z2068,Z2068⟩,⟨Z2843,Z7078,Z2843,Z2843⟩,(R (R Z4017 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4440 u38 38) u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1317,Z5241,Z1317,Z1317⟩,⟨(R u107 Z2278 107),Z6412,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3101 u128 128),(R Z7325 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z459,(R Z4786 u84 84),Z459,Z459⟩,⟨(R u93 Z1513 93),(R Z5414 u84 84),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2511 113),(R Z6775 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,Z7455,Z3439,Z3439⟩⟩,⟨⟨(R Z695 u16 16),(R Z4939 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1828 107),Z5651,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2693 49),Z6937,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3771,(R (R Z7729 u64 64) u128 128),Z3771,Z3771⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R (R Z5080 u38 38) u78 78) u84 84) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2099 u102 102),(R Z6040 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u49 Z2902 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4092 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30329 ok30329)
